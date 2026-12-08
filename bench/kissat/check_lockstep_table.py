#!/usr/bin/env python3
"""Kissat Lockstep Ledger Checker against Upstream Kissat 4.0.4 (C1).

Compares any Kissat binary (or saved DevRez/local results JSON/TSV) against
upstream Kissat 4.0.4 (`C1`) across the 107-CNF DevRez suite or 42-canary suite:
  - Checks exact lockstep (`status`, `conflicts`, `search_ticks` identical: X / N)
  - Tracks ticks-only lockstep (`status` + `search_ticks` identical, e.g. +/-1 root conflict)
  - Reports BOTH unclamped W-GM and 20ms-clamped W-GM, plus W-AM and solved counts
  - Separates lockstep-subset vs diverged-subset timing metrics (no conflation)
  - Deduplicates byte-identical CNFs (including `up_hard.cnf` / `up_ph11.cnf`)
  - Lists every non-lockstep CNF sorted by divergence ratio descending.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import pathlib
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

ROOT = pathlib.Path(__file__).resolve().parents[2]
DEFAULT_CLAMP_MS = 20.0
DEFAULT_WORK_BYTES = 512 * 1024 * 1024
DEFAULT_FUEL = 10**15
DEFAULT_TIMEOUT_S = 30.0
UPSTREAM_TEST_CNF_DIR = pathlib.Path("/google/src/head/depot/google3/third_party/kissat/test/cnf")

KNOWN_DUPLICATE_PAIRS: tuple[tuple[str, str], ...] = (
    ("up_hard.cnf", "up_ph11.cnf"),
    ("up_hard", "up_ph11"),
)

INT_TELEM_KEYS = {
    "status", "conflicts", "learned_lits", "min_removed", "num_irred",
    "num_redundant", "num_binary", "switched", "search_ticks", "rephased",
    "reductions", "tier1", "tier2", "restarts", "oom", "fuel", "max_vars",
    "cur_vars", "unassigned", "otfs", "eager_sub", "probings", "eliminations",
    "elim_bound", "hbr", "trans", "viv", "subst", "cong", "sweep", "bve",
    "bce", "bva", "walks", "last_probe_ticks", "last_elim_ticks",
    "fwd_sub", "fwd_str", "work_init_bytes", "work_final_bytes", "oom_retries",
    "ext_cap", "ext_len", "scr_cap", "wcap", "arena_cap",
    "decisions", "bigbig", "backbone_comps",
    "k_status", "k_conflicts", "k_decisions", "k_propagations",
    "k_search_ticks",
}


def geomean(vals: list[float]) -> float:
    valid = [v for v in vals if v > 0.0 and not math.isnan(v) and not math.isinf(v)]
    if not valid:
        return float("nan")
    return math.exp(sum(math.log(v) for v in valid) / len(valid))


def normalize_cnf_key(name: str) -> str:
    return os.path.basename(name.strip())


def verdict_to_status(verdict: str | int | None) -> int:
    if isinstance(verdict, int):
        return verdict
    if verdict is None:
        return -1
    s = str(verdict).strip().upper()
    if s in ("SAT", "SATISFIABLE", "10"):
        return 10
    if s in ("UNSAT", "UNSATISFIABLE", "20"):
        return 20
    if s in ("UNKNOWN", "0"):
        return 0
    if s in ("TIMEOUT", "TO", "-1"):
        return -1
    if s.startswith("ERR_"):
        return -1
    return -1


def status_label(st: int) -> str:
    return {10: "SAT", 20: "UNSAT", 0: "UNK", -1: "TO"}.get(st, f"ERR({st})")


def parse_c1_stdout(
    stdout: str,
    returncode: int,
    wall_ms: float,
    cnf_name: str,
) -> dict[str, Any]:
    """Parse upstream Kissat (`kissat -n -s`) stdout + returncode into normalized row."""
    status = returncode if returncode in (10, 20, 0) else -1
    conflicts: int | None = None
    search_ticks: int | None = None
    decisions: int | None = None
    propagations: int | None = None

    for line in stdout.splitlines():
        if not line.startswith("c "):
            continue
        m = re.match(r"^c\s+([a-zA-Z0-9_]+)\s*:\s*(-?\d+)\b", line)
        if not m:
            continue
        k, val = m.group(1), int(m.group(2))
        if k == "conflicts":
            conflicts = val
        elif k == "search_ticks":
            search_ticks = val
        elif k == "decisions":
            decisions = val
        elif k == "propagations":
            propagations = val

    return {
        "cnf": normalize_cnf_key(cnf_name),
        "status": status,
        "wall_ms": float(wall_ms),
        "int_ms": None,
        "conflicts": conflicts,
        "search_ticks": search_ticks,
        "decisions": decisions,
        "propagations": propagations,
    }


def parse_bench_main_line(line: str) -> dict[str, Any]:
    """Parse one `bench_main --full-telemetry` / `--extended-telemetry` TSV output line."""
    parts = line.rstrip("\r\n").split("\t")
    if len(parts) < 3:
        raise ValueError(f"malformed bench_main line: {line!r}")
    cnf_name = normalize_cnf_key(parts[0])
    status = int(parts[1])
    int_ms = float(parts[2])
    kv: dict[str, Any] = {}
    for tok in parts[3:]:
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if k in INT_TELEM_KEYS:
            kv[k] = int(v)
        elif k == "k_ms":
            kv[k] = float(v)
        else:
            kv[k] = v

    return {
        "cnf": cnf_name,
        "status": status,
        "wall_ms": int_ms,
        "int_ms": int_ms,
        "conflicts": kv.get("conflicts"),
        "search_ticks": kv.get("search_ticks"),
        "telem": kv,
    }


def parse_bench_main_tsv(text: str) -> dict[str, dict[str, Any]]:
    rows: dict[str, dict[str, Any]] = {}
    for raw in text.splitlines():
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        row = parse_bench_main_line(s)
        rows[row["cnf"]] = row
    return rows


def deduplicate_cnfs(
    cnf_names: list[str],
    cnf_dir: pathlib.Path | None = None,
    enabled: bool = True,
) -> tuple[list[str], list[dict[str, str]]]:
    """Deduplicate byte-identical CNFs (and known duplicate pairs like up_hard/up_ph11)."""
    ordered = [normalize_cnf_key(c) for c in cnf_names]
    if not enabled:
        return ordered, []

    kept: list[str] = []
    dropped: list[dict[str, str]] = []
    seen_names: set[str] = set()
    seen_sha: dict[str, str] = {}

    for name in ordered:
        if name in seen_names:
            dropped.append({"dropped": name, "kept": name, "reason": "duplicate_entry"})
            continue
        if cnf_dir is not None:
            p = cnf_dir / name
            if p.is_file():
                digest = hashlib.sha256(p.read_bytes()).hexdigest()
                if digest in seen_sha:
                    dropped.append({
                        "dropped": name,
                        "kept": seen_sha[digest],
                        "reason": "sha256_identical",
                        "sha256": digest,
                    })
                    continue
                seen_sha[digest] = name
        seen_names.add(name)
        kept.append(name)

    # Fallback dedup for known byte-identical pair (up_hard / up_ph11) when files aren't on disk.
    kept_set = set(kept)
    for canon, dup in KNOWN_DUPLICATE_PAIRS:
        if canon in kept_set and dup in kept_set:
            kept.remove(dup)
            kept_set.remove(dup)
            dropped.append({
                "dropped": dup,
                "kept": canon,
                "reason": "known_identical_pair",
            })

    return kept, dropped


def _coerce_int(val: Any) -> int | None:
    if val is None or val == "":
        return None
    return int(val)


def _normalize_json_entry(cnf: str, entry: dict[str, Any], is_c1: bool = False) -> dict[str, Any]:
    telem = entry.get("telem") or {}
    if is_c1 and "k_status" in entry:
        st = verdict_to_status(entry.get("k_status"))
        wall_ms = float(entry.get("k_ms", entry.get("wall_ms", 0.0)))
        int_ms = entry.get("int_ms")
        conflicts = _coerce_int(entry.get("k_conflicts", entry.get("conflicts")))
        ticks = _coerce_int(entry.get("k_search_ticks", entry.get("search_ticks")))
    else:
        raw_st = entry.get("status", telem.get("status", entry.get("verdict")))
        st = verdict_to_status(raw_st)
        wall_ms = float(entry.get("wall_ms", entry.get("ms", 0.0)))
        int_ms_raw = entry.get("int_ms")
        int_ms = float(int_ms_raw) if int_ms_raw is not None else None
        conflicts = _coerce_int(entry.get("conflicts", telem.get("conflicts")))
        ticks = _coerce_int(entry.get("search_ticks", telem.get("search_ticks")))
    return {
        "cnf": normalize_cnf_key(cnf),
        "status": st,
        "wall_ms": wall_ms,
        "int_ms": int_ms,
        "conflicts": conflicts,
        "search_ticks": ticks,
    }


def load_rows_from_results_json(
    doc: dict[str, Any],
    cand_name: str | None = None,
    c1_name: str | None = None,
) -> tuple[list[str], dict[str, dict[str, Any]], dict[str, dict[str, Any]], str, str]:
    """Load `(cnfs, cand_rows, c1_rows, cand_label, c1_label)` from remote_bench or check_canaries JSON."""
    if "agg" in doc and isinstance(doc["agg"], dict):
        agg = doc["agg"]
        solver_names = list(agg.keys())
        if not solver_names:
            raise ValueError("results JSON 'agg' has no solvers")
        if c1_name is None:
            c1_cands = [s for s in solver_names if s.lower().startswith("c1")]
            c1_name = c1_cands[0] if c1_cands else solver_names[0]
        if cand_name is None:
            others = [s for s in solver_names if s != c1_name]
            if not others:
                raise ValueError(f"results JSON only contains base solver '{c1_name}'")
            cand_name = others[-1]
        if c1_name not in agg:
            raise ValueError(f"C1 solver '{c1_name}' not found in agg ({solver_names})")
        if cand_name not in agg:
            raise ValueError(f"Candidate solver '{cand_name}' not found in agg ({solver_names})")
        cnfs = sorted(set(agg[c1_name].keys()) | set(agg[cand_name].keys()))
        c1_rows = {
            normalize_cnf_key(c): _normalize_json_entry(c, agg[c1_name][c])
            for c in agg[c1_name]
        }
        cand_rows = {
            normalize_cnf_key(c): _normalize_json_entry(c, agg[cand_name][c])
            for c in agg[cand_name]
        }
        return [normalize_cnf_key(c) for c in cnfs], cand_rows, c1_rows, cand_name, c1_name

    if "canaries" in doc and isinstance(doc["canaries"], dict):
        can = doc["canaries"]
        cnfs = sorted(can.keys())
        c1_rows: dict[str, dict[str, Any]] = {}
        cand_rows: dict[str, dict[str, Any]] = {}
        resolved_cand = cand_name
        for c in cnfs:
            entry = can[c]
            runs = entry.get("runs", {})
            if resolved_cand is None and runs:
                resolved_cand = next(iter(runs.keys()))
            if resolved_cand and resolved_cand in runs:
                cand_rows[normalize_cnf_key(c)] = _normalize_json_entry(c, runs[resolved_cand])
            if "c1" in entry:
                c1_rows[normalize_cnf_key(c)] = _normalize_json_entry(c, entry["c1"], is_c1=True)
        return (
            [normalize_cnf_key(c) for c in cnfs],
            cand_rows,
            c1_rows,
            resolved_cand or "cand",
            c1_name or "C1",
        )

    raise ValueError("Unsupported results JSON schema (expected 'agg' or 'canaries')")


def _divergence_ratio(
    cand_row: dict[str, Any],
    c1_row: dict[str, Any],
    exact_lockstep: bool,
) -> float:
    if exact_lockstep:
        return 1.0
    cand_ok = cand_row["status"] in (10, 20)
    c1_ok = c1_row["status"] in (10, 20)
    if cand_ok != c1_ok:
        return float("inf")
    if cand_ok and c1_ok and cand_row["status"] != c1_row["status"]:
        return float("inf")

    for key in ("search_ticks", "conflicts", "wall_ms"):
        a = cand_row.get(key)
        b = c1_row.get(key)
        if a is not None and b is not None and a > 0 and b > 0:
            return max(float(a) / float(b), float(b) / float(a))
        if (a == 0 and b and b > 0) or (b == 0 and a and a > 0):
            return float("inf")
    return 1.0


def _ratio_or_none(a: float | int | None, b: float | int | None) -> float | None:
    if a is None or b is None or float(b) <= 0.0:
        return None
    return float(a) / float(b)


def compare_lockstep(
    cnf_names: list[str],
    cand_rows: dict[str, dict[str, Any]],
    c1_rows: dict[str, dict[str, Any]],
    cnf_dir: pathlib.Path | None = None,
    clamp_ms: float = DEFAULT_CLAMP_MS,
    dedup: bool = True,
    cand_label: str = "cand",
    c1_label: str = "C1_kissat404",
) -> dict[str, Any]:
    """Compare candidate Kissat telemetry/walls against C1 and return structured ledger."""
    kept_cnfs, dedup_dropped = deduplicate_cnfs(cnf_names, cnf_dir=cnf_dir, enabled=dedup)

    rows: list[dict[str, Any]] = []
    verdict_disagreements: list[dict[str, Any]] = []
    common_rows: list[dict[str, Any]] = []
    lockstep_rows: list[dict[str, Any]] = []
    diverged_rows: list[dict[str, Any]] = []

    cand_solved_cnt = 0
    c1_solved_cnt = 0
    exact_lockstep_cnt = 0
    ticks_lockstep_cnt = 0

    for cnf in kept_cnfs:
        cand = cand_rows.get(cnf, {"cnf": cnf, "status": -1, "wall_ms": 0.0})
        c1 = c1_rows.get(cnf, {"cnf": cnf, "status": -1, "wall_ms": 0.0})

        cand_st = int(cand.get("status", -1))
        c1_st = int(c1.get("status", -1))
        cand_ok = cand_st in (10, 20)
        c1_ok = c1_st in (10, 20)
        if cand_ok:
            cand_solved_cnt += 1
        if c1_ok:
            c1_solved_cnt += 1

        status_match = cand_ok and c1_ok and (cand_st == c1_st)
        if cand_ok and c1_ok and (cand_st != c1_st):
            verdict_disagreements.append({
                "cnf": cnf,
                "cand_status": cand_st,
                "c1_status": c1_st,
            })

        c_confl = cand.get("conflicts")
        k_confl = c1.get("conflicts")
        c_ticks = cand.get("search_ticks")
        k_ticks = c1.get("search_ticks")

        conflicts_match = (c_confl is not None and k_confl is not None and c_confl == k_confl)
        ticks_match = (c_ticks is not None and k_ticks is not None and c_ticks == k_ticks)

        exact_lockstep = status_match and conflicts_match and ticks_match
        ticks_lockstep = status_match and ticks_match

        if exact_lockstep:
            exact_lockstep_cnt += 1
            reason = "lockstep"
        elif cand_ok and c1_ok and cand_st != c1_st:
            reason = "status_mismatch"
        elif not cand_ok and c1_ok:
            reason = "cand_unsolved"
        elif cand_ok and not c1_ok:
            reason = "c1_unsolved"
        elif not cand_ok and not c1_ok:
            reason = "both_unsolved"
        elif c_ticks is None or k_ticks is None or c_confl is None or k_confl is None:
            reason = "missing_telemetry"
        elif ticks_match and not conflicts_match:
            reason = "conflicts_diff_ticks_eq"
        else:
            reason = "search_ticks_diverged"

        if ticks_lockstep:
            ticks_lockstep_cnt += 1

        div_ratio = _divergence_ratio(cand, c1, exact_lockstep)
        cand_ms = float(cand.get("wall_ms", 0.0))
        c1_ms = float(c1.get("wall_ms", 0.0))
        wall_ratio = _ratio_or_none(max(cand_ms, 1e-6), max(c1_ms, 1e-6)) if (cand_ms > 0 or c1_ms > 0) else None
        clamped_ratio = max(cand_ms, clamp_ms) / max(c1_ms, clamp_ms)
        ticks_ratio = _ratio_or_none(c_ticks, k_ticks)
        confl_ratio = _ratio_or_none(c_confl, k_confl)

        rec = {
            "cnf": cnf,
            "cand_status": cand_st,
            "c1_status": c1_st,
            "cand_conflicts": c_confl,
            "c1_conflicts": k_confl,
            "cand_search_ticks": c_ticks,
            "c1_search_ticks": k_ticks,
            "cand_wall_ms": cand_ms,
            "c1_wall_ms": c1_ms,
            "cand_int_ms": cand.get("int_ms"),
            "c1_int_ms": c1.get("int_ms"),
            "exact_lockstep": exact_lockstep,
            "ticks_lockstep": ticks_lockstep,
            "reason": reason,
            "div_ratio": None if math.isinf(div_ratio) else round(div_ratio, 6),
            "div_ratio_inf": math.isinf(div_ratio),
            "ticks_ratio": round(ticks_ratio, 6) if ticks_ratio is not None else None,
            "conflicts_ratio": round(confl_ratio, 6) if confl_ratio is not None else None,
            "wall_ratio": round(wall_ratio, 6) if wall_ratio is not None else None,
            "clamped_ratio": round(clamped_ratio, 6),
        }
        rows.append(rec)

        if status_match:
            common_rows.append(rec)
            if exact_lockstep:
                lockstep_rows.append(rec)
            else:
                diverged_rows.append(rec)

    def _subset_metrics(sub: list[dict[str, Any]]) -> dict[str, Any]:
        if not sub:
            return {
                "count": 0,
                "unclamped_w_gm": None,
                "clamped_w_gm": None,
                "w_am": None,
                "cand_wall_s": 0.0,
                "c1_wall_s": 0.0,
                "int_unclamped_w_gm": None,
            }
        unclamped_ratios = [
            max(r["cand_wall_ms"], 1e-3) / max(r["c1_wall_ms"], 1e-3)
            for r in sub
            if r["cand_wall_ms"] > 0.0 and r["c1_wall_ms"] > 0.0
        ]
        clamped_ratios = [
            max(r["cand_wall_ms"], clamp_ms) / max(r["c1_wall_ms"], clamp_ms)
            for r in sub
        ]
        cand_sum = sum(r["cand_wall_ms"] for r in sub)
        c1_sum = sum(r["c1_wall_ms"] for r in sub)
        int_ratios = [
            max(r["cand_int_ms"], 1e-3) / max(r["c1_int_ms"], 1e-3)
            for r in sub
            if r["cand_int_ms"] is not None and r["c1_int_ms"] is not None
            and r["cand_int_ms"] > 0.0 and r["c1_int_ms"] > 0.0
        ]
        return {
            "count": len(sub),
            "unclamped_w_gm": round(geomean(unclamped_ratios), 6) if unclamped_ratios else None,
            "clamped_w_gm": round(geomean(clamped_ratios), 6) if clamped_ratios else None,
            "w_am": round(cand_sum / c1_sum, 6) if c1_sum > 0.0 else None,
            "cand_wall_s": round(cand_sum / 1000.0, 6),
            "c1_wall_s": round(c1_sum / 1000.0, 6),
            "int_unclamped_w_gm": round(geomean(int_ratios), 6) if int_ratios else None,
        }

    non_lockstep = [r for r in rows if not r["exact_lockstep"]]
    non_lockstep.sort(
        key=lambda r: (
            0 if r["div_ratio_inf"] else 1,
            -(r["div_ratio"] if r["div_ratio"] is not None else 0.0),
            -(abs((r["wall_ratio"] or 1.0) - 1.0)),
            r["cnf"],
        )
    )

    common_n = len(common_rows)
    total_n = len(kept_cnfs)
    summary = {
        "cand_label": cand_label,
        "c1_label": c1_label,
        "raw_cnf_count": len(cnf_names),
        "dedup_cnf_count": total_n,
        "dedup_dropped": dedup_dropped,
        "cand_solved": cand_solved_cnt,
        "c1_solved": c1_solved_cnt,
        "common_solved": common_n,
        "exact_lockstep": exact_lockstep_cnt,
        "ticks_lockstep": ticks_lockstep_cnt,
        "exact_lockstep_str": f"{exact_lockstep_cnt} / {common_n}" if common_n else f"0 / {total_n}",
        "exact_lockstep_of_total_str": f"{exact_lockstep_cnt} / {total_n}",
        "clamp_ms": clamp_ms,
        "verdict_disagreements": verdict_disagreements,
        "common_metrics": _subset_metrics(common_rows),
        "lockstep_metrics": _subset_metrics(lockstep_rows),
        "diverged_metrics": _subset_metrics(diverged_rows),
    }

    return {
        "summary": summary,
        "non_lockstep": non_lockstep,
        "rows": rows,
    }


def format_markdown(report: dict[str, Any]) -> str:
    s = report["summary"]
    cm = s["common_metrics"]
    lm = s["lockstep_metrics"]
    dm = s["diverged_metrics"]

    def _fmt_x(v: float | None) -> str:
        return f"{v:.4f}x" if v is not None else "-"

    lines: list[str] = [
        f"## Kissat Lockstep Ledger (`{s['cand_label']}` vs `{s['c1_label']}`)",
        "",
        f"- **Suite CNFs:** `{s['dedup_cnf_count']}` deduplicated (from `{s['raw_cnf_count']}` raw)",
    ]
    if s["dedup_dropped"]:
        drops = ", ".join(f"`{d['dropped']}` (≡ `{d['kept']}`, {d['reason']})" for d in s["dedup_dropped"])
        lines.append(f"- **Deduplicated:** {drops}")
    lines.extend([
        f"- **Solved:** Cand `{s['cand_solved']} / {s['dedup_cnf_count']}` | C1 `{s['c1_solved']} / {s['dedup_cnf_count']}` | Common `{s['common_solved']} / {s['dedup_cnf_count']}`",
        f"- **Exact Lockstep (`status` + `conflicts` + `search_ticks`):** **{s['exact_lockstep_str']}** common (`{s['exact_lockstep_of_total_str']}` total) | ticks-only `{s['ticks_lockstep']} / {s['common_solved']}`",
        f"- **Verdict Disagreements:** `{len(s['verdict_disagreements'])}`",
        "",
        "### Timing Metrics (Common Solved)",
        "",
        "| Subset | N | Unclamped W-GM | 20ms-Clamped W-GM | W-AM | Cand Wall (s) | C1 Wall (s) |",
        "|---|---:|---:|---:|---:|---:|---:|",
        f"| **All Common** | {cm['count']} | {_fmt_x(cm['unclamped_w_gm'])} | {_fmt_x(cm['clamped_w_gm'])} | {_fmt_x(cm['w_am'])} | {cm['cand_wall_s']:.3f} | {cm['c1_wall_s']:.3f} |",
        f"| Lockstep-only | {lm['count']} | {_fmt_x(lm['unclamped_w_gm'])} | {_fmt_x(lm['clamped_w_gm'])} | {_fmt_x(lm['w_am'])} | {lm['cand_wall_s']:.3f} | {lm['c1_wall_s']:.3f} |",
        f"| Diverged-only | {dm['count']} | {_fmt_x(dm['unclamped_w_gm'])} | {_fmt_x(dm['clamped_w_gm'])} | {_fmt_x(dm['w_am'])} | {dm['cand_wall_s']:.3f} | {dm['c1_wall_s']:.3f} |",
        "",
    ])

    nl = report["non_lockstep"]
    lines.append(f"### Non-Lockstep CNFs Sorted by Divergence Ratio ({len(nl)})")
    lines.append("")
    if not nl:
        lines.append("_All deduplicated CNFs are in exact lockstep!_")
    else:
        lines.append(
            "| CNF | Reason | Div Ratio | C1 St | Cand St | C1 Confl | Cand Confl | C1 Ticks | Cand Ticks | Ticks Ratio | Wall Ratio |"
        )
        lines.append("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
        for r in nl:
            div_s = "inf" if r["div_ratio_inf"] else (f"{r['div_ratio']:.3f}x" if r["div_ratio"] is not None else "-")
            tr_s = f"{r['ticks_ratio']:.3f}x" if r["ticks_ratio"] is not None else "-"
            wr_s = f"{r['wall_ratio']:.3f}x" if r["wall_ratio"] is not None else "-"
            cc = "-" if r["c1_conflicts"] is None else str(r["c1_conflicts"])
            kc = "-" if r["cand_conflicts"] is None else str(r["cand_conflicts"])
            ct = "-" if r["c1_search_ticks"] is None else str(r["c1_search_ticks"])
            kt = "-" if r["cand_search_ticks"] is None else str(r["cand_search_ticks"])
            lines.append(
                f"| `{r['cnf']}` | {r['reason']} | {div_s} | {status_label(r['c1_status'])} | "
                f"{status_label(r['cand_status'])} | {cc} | {kc} | {ct} | {kt} | {tr_s} | {wr_s} |"
            )

    return "\n".join(lines)


def _generate_107_suite(out_dir: pathlib.Path) -> list[str]:
    """Generate the 107-CNF DevRez suite (48 canaries + up_*.cnf + 16 hard_r3sat + 8 hard_planted)."""
    sys.path.insert(0, str(ROOT / "bench/kissat"))
    import cnf_families  # noqa: E402

    out_dir.mkdir(parents=True, exist_ok=True)
    can_tmp = out_dir / "_canaries"
    subprocess.run(
        [sys.executable, "-B", str(ROOT / "bench/kissat/gen_canary_cnfs.py"), "--include-c11", str(can_tmp)],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    for p in sorted(can_tmp.glob("*.cnf")):
        shutil.copy2(p, out_dir / f"can_{p.name}")
    shutil.rmtree(can_tmp, ignore_errors=True)

    if UPSTREAM_TEST_CNF_DIR.is_dir():
        for p in sorted(UPSTREAM_TEST_CNF_DIR.glob("*.cnf")):
            if p.stat().st_size >= 3000 and not p.name.startswith(("bad", "err", "broken")):
                ok = False
                with p.open("r", errors="ignore") as f:
                    for line in f:
                        s = line.strip()
                        if not s or s.startswith("c"):
                            continue
                        ok = s.startswith("p cnf ")
                        break
                if ok:
                    shutil.copy2(p, out_dir / f"up_{p.name}")

    def gen_r3sat(seed: int, nvars: int, nclauses: int, name: str) -> None:
        rng = random.Random(seed)
        clauses = []
        for _ in range(nclauses):
            vs = rng.sample(range(1, nvars + 1), 3)
            clauses.append([v if rng.random() < 0.5 else -v for v in vs])
        cnf_families.write_cnf(str(out_dir / name), nvars, clauses, comment=f"r3sat seed={seed}")

    for idx, (nv, nc, seed) in enumerate([
        (250, 1065, 1001), (250, 1070, 1002), (260, 1105, 1003), (260, 1110, 1004),
        (270, 1150, 1005), (270, 1155, 1006), (280, 1190, 1007), (280, 1195, 1008),
        (290, 1235, 1009), (290, 1240, 1010), (300, 1275, 1011), (300, 1280, 1012),
        (310, 1320, 1013), (310, 1325, 1014), (320, 1360, 1015), (320, 1365, 1016),
    ]):
        gen_r3sat(seed, nv, nc, f"hard_r3sat_{nv}_{nc}_s{idx:02d}.cnf")

    def gen_planted(seed: int, nvars: int, nclauses: int, name: str) -> None:
        rng = random.Random(seed)
        model = [False] + [rng.random() < 0.5 for _ in range(nvars)]
        clauses = []
        while len(clauses) < nclauses:
            vs = rng.sample(range(1, nvars + 1), 3)
            cl = [v if rng.random() < 0.5 else -v for v in vs]
            if any((lit > 0 and model[abs(lit)]) or (lit < 0 and not model[abs(lit)]) for lit in cl):
                clauses.append(cl)
        cnf_families.write_cnf(str(out_dir / name), nvars, clauses, comment=f"planted3sat seed={seed}", model=model)

    for idx, (nv, nc, seed) in enumerate([
        (350, 1490, 2001), (380, 1620, 2002), (400, 1705, 2003), (420, 1790, 2004),
        (450, 1915, 2005), (480, 2045, 2006), (500, 2130, 2007), (520, 2215, 2008),
    ]):
        gen_planted(seed, nv, nc, f"hard_planted_{nv}_{nc}_s{idx:02d}.cnf")

    return sorted(p.name for p in out_dir.glob("*.cnf"))


def resolve_suite_cnfs(
    suite_spec: str,
    tmp_dir: pathlib.Path,
) -> tuple[pathlib.Path, list[str]]:
    """Resolve `42`, `107`, or a directory/manifest path into `(cnf_dir, cnf_filenames)`."""
    spec_low = suite_spec.strip().lower()
    if spec_low in ("42", "40", "34", "canary", "canaries"):
        cnf_dir = tmp_dir / "canaries"
        cmd = [sys.executable, "-B", str(ROOT / "bench/kissat/gen_canary_cnfs.py")]
        if spec_low in ("42", "40", "canaries"):
            cmd.append("--include-c11")
        cmd.append(str(cnf_dir))
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
        manifest = json.loads((cnf_dir / "manifest.json").read_text(encoding="utf-8"))
        return cnf_dir, [e["file"] for e in manifest["canaries"]]

    if spec_low in ("107", "devrez"):
        cnf_dir = tmp_dir / "suite_107"
        return cnf_dir, _generate_107_suite(cnf_dir)

    p = pathlib.Path(suite_spec)
    if p.is_file() and p.suffix == ".json":
        manifest = json.loads(p.read_text(encoding="utf-8"))
        cnf_dir = p.parent / "cnfs" if (p.parent / "cnfs").is_dir() else p.parent
        if "cnfs" in manifest:
            return cnf_dir, [str(x) for x in manifest["cnfs"]]
        if "canaries" in manifest:
            return cnf_dir, [e["file"] for e in manifest["canaries"]]
        raise ValueError(f"Unrecognized manifest format: {p}")

    if p.is_dir():
        if (p / "manifest.json").is_file():
            return resolve_suite_cnfs(str(p / "manifest.json"), tmp_dir)
        cnf_dir = p / "cnfs" if (p / "cnfs").is_dir() else p
        files = sorted(x.name for x in cnf_dir.glob("*.cnf"))
        if not files:
            raise ValueError(f"No .cnf files found in {cnf_dir}")
        return cnf_dir, files

    raise ValueError(f"Unsupported --suite '{suite_spec}' (expected 107, 42, or path)")


def _run_c1_live(c1_bin: str, cnf_path: pathlib.Path, timeout_s: float) -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [c1_bin, "-n", "-s", str(cnf_path)],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
        return parse_c1_stdout(proc.stdout, proc.returncode, wall_ms, cnf_path.name)
    except subprocess.TimeoutExpired:
        return {
            "cnf": cnf_path.name,
            "status": -1,
            "wall_ms": timeout_s * 1000.0,
            "int_ms": None,
            "conflicts": None,
            "search_ticks": None,
        }


def _run_cand_live(
    cand_bin: str,
    cnf_path: pathlib.Path,
    timeout_s: float,
    work_bytes: int,
    fuel: int,
    m2_alias: bool = False,
    adaptive_work: bool = False,
) -> dict[str, Any]:
    flag = "--extended-telemetry-m2" if m2_alias else "--extended-telemetry"
    cmd = [cand_bin, flag]
    if adaptive_work:
        cmd.append("--adaptive-work")
    cmd.extend([str(work_bytes), str(fuel), str(cnf_path)])
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        return {
            "cnf": cnf_path.name,
            "status": -1,
            "wall_ms": timeout_s * 1000.0,
            "int_ms": None,
            "conflicts": None,
            "search_ticks": None,
        }
    if proc.returncode != 0:
        raise RuntimeError(
            f"Candidate binary failed (rc={proc.returncode}) on {cnf_path.name}:\n{proc.stderr}\n{proc.stdout}"
        )
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise RuntimeError(f"Expected 1 telemetry line for {cnf_path.name}, got {len(lines)}")
    row = parse_bench_main_line(lines[0])
    row["wall_ms"] = wall_ms
    return row


def run_live_comparison(
    cand_bin: str,
    c1_bin: str,
    cnf_dir: pathlib.Path,
    cnf_names: list[str],
    work_bytes: int,
    fuel: int,
    timeout_s: float,
    jobs: int,
    reps: int,
    clamp_ms: float,
    dedup: bool,
    m2_alias: bool,
    adaptive_work: bool = False,
) -> dict[str, Any]:
    kept_cnfs, _ = deduplicate_cnfs(cnf_names, cnf_dir=cnf_dir, enabled=dedup)
    cand_samples: dict[str, list[dict[str, Any]]] = {c: [] for c in kept_cnfs}
    c1_samples: dict[str, list[dict[str, Any]]] = {c: [] for c in kept_cnfs}

    def worker(cnf_subset: list[str]) -> list[tuple[str, dict[str, Any], dict[str, Any]]]:
        out: list[tuple[str, dict[str, Any], dict[str, Any]]] = []
        for cnf in cnf_subset:
            cpath = cnf_dir / cnf
            for rep in range(reps):
                if rep % 2 == 0:
                    r_c1 = _run_c1_live(c1_bin, cpath, timeout_s)
                    r_cand = _run_cand_live(
                        cand_bin, cpath, timeout_s, work_bytes, fuel,
                        m2_alias=m2_alias, adaptive_work=adaptive_work,
                    )
                else:
                    r_cand = _run_cand_live(
                        cand_bin, cpath, timeout_s, work_bytes, fuel,
                        m2_alias=m2_alias, adaptive_work=adaptive_work,
                    )
                    r_c1 = _run_c1_live(c1_bin, cpath, timeout_s)
                out.append((cnf, r_cand, r_c1))
        return out

    workers = max(1, min(jobs, len(kept_cnfs)))
    buckets = [kept_cnfs[i::workers] for i in range(workers)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for res_list in ex.map(worker, buckets):
            for cnf, r_cand, r_c1 in res_list:
                cand_samples[cnf].append(r_cand)
                c1_samples[cnf].append(r_c1)

    def _agg(samples: list[dict[str, Any]], cnf: str) -> dict[str, Any]:
        solved = [s for s in samples if s["status"] in (10, 20)]
        if len(solved) == len(samples) and len({s["status"] for s in solved}) == 1:
            base = dict(solved[0])
            base["wall_ms"] = statistics.median(s["wall_ms"] for s in solved)
            int_vals = [s["int_ms"] for s in solved if s["int_ms"] is not None]
            base["int_ms"] = statistics.median(int_vals) if int_vals else None
            return base
        return {
            "cnf": cnf,
            "status": samples[0]["status"],
            "wall_ms": statistics.median(s["wall_ms"] for s in samples),
            "int_ms": None,
            "conflicts": samples[0].get("conflicts"),
            "search_ticks": samples[0].get("search_ticks"),
        }

    cand_rows = {c: _agg(cand_samples[c], c) for c in kept_cnfs}
    c1_rows = {c: _agg(c1_samples[c], c) for c in kept_cnfs}
    return compare_lockstep(
        cnf_names=cnf_names,
        cand_rows=cand_rows,
        c1_rows=c1_rows,
        cnf_dir=cnf_dir,
        clamp_ms=clamp_ms,
        dedup=dedup,
        cand_label=os.path.basename(cand_bin),
        c1_label=os.path.basename(c1_bin),
    )


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Check Kissat exact lockstep & W-GM/W-AM ledger against upstream Kissat 4.0.4 (C1)."
    )
    ap.add_argument("--cand", default=None, help="Candidate Kissat bench_main binary path")
    ap.add_argument("--c1", default=None, help="Upstream Kissat 4.0.4 (C1) binary path")
    ap.add_argument(
        "--suite", default="107",
        help="Suite selector: '107', '42', manifest.json, or CNF directory (default: 107)",
    )
    ap.add_argument("--results-json", default=None, help="Offline DevRez/canary results.json path")
    ap.add_argument("--cand-tsv", default=None, help="Offline candidate bench_main TSV output")
    ap.add_argument("--c1-tsv", default=None, help="Offline C1 bench_main/stats TSV output")
    ap.add_argument("--cand-name", default=None, help="Candidate solver key in --results-json")
    ap.add_argument("--c1-name", default=None, help="C1 solver key in --results-json")
    ap.add_argument("--work-bytes", type=int, default=DEFAULT_WORK_BYTES)
    ap.add_argument(
        "--adaptive-work", action="store_true",
        help="Pass --adaptive-work to candidate bench_main binary",
    )
    ap.add_argument("--fuel", type=int, default=DEFAULT_FUEL)
    ap.add_argument("--timeout", type=float, default=DEFAULT_TIMEOUT_S)
    ap.add_argument("--reps", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--clamp-ms", type=float, default=DEFAULT_CLAMP_MS)
    ap.add_argument("--no-dedup", action="store_true", help="Disable byte-identical CNF deduplication")
    ap.add_argument("--m2", action="store_true", help="Use --extended-telemetry-m2 for candidate")
    ap.add_argument("--require-lockstep", type=int, default=None, help="Fail if exact lockstep < N")
    ap.add_argument("--format", choices=["md", "json", "both"], default="both")
    ap.add_argument("--out-json", default=None)
    ap.add_argument("--out-md", default=None)
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    dedup = not args.no_dedup

    if args.results_json:
        doc = json.loads(pathlib.Path(args.results_json).read_text(encoding="utf-8"))
        cnfs, cand_rows, c1_rows, cand_lbl, c1_lbl = load_rows_from_results_json(
            doc, cand_name=args.cand_name, c1_name=args.c1_name
        )
        cnf_dir = pathlib.Path(args.suite) if pathlib.Path(args.suite).is_dir() else None
        report = compare_lockstep(
            cnf_names=cnfs,
            cand_rows=cand_rows,
            c1_rows=c1_rows,
            cnf_dir=cnf_dir,
            clamp_ms=args.clamp_ms,
            dedup=dedup,
            cand_label=cand_lbl,
            c1_label=c1_lbl,
        )
    elif args.cand_tsv and args.c1_tsv:
        cand_rows = parse_bench_main_tsv(pathlib.Path(args.cand_tsv).read_text(encoding="utf-8"))
        c1_rows = parse_bench_main_tsv(pathlib.Path(args.c1_tsv).read_text(encoding="utf-8"))
        cnfs = sorted(set(cand_rows.keys()) | set(c1_rows.keys()))
        cnf_dir = pathlib.Path(args.suite) if pathlib.Path(args.suite).is_dir() else None
        report = compare_lockstep(
            cnf_names=cnfs,
            cand_rows=cand_rows,
            c1_rows=c1_rows,
            cnf_dir=cnf_dir,
            clamp_ms=args.clamp_ms,
            dedup=dedup,
            cand_label=args.cand_name or "cand",
            c1_label=args.c1_name or "C1_kissat404",
        )
    else:
        if not args.cand or not args.c1:
            ap.error("provide either --results-json, (--cand-tsv and --c1-tsv), or (--cand and --c1)")
        with tempfile.TemporaryDirectory(prefix="lockstep-check-") as td:
            cnf_dir, cnfs = resolve_suite_cnfs(args.suite, pathlib.Path(td))
            report = run_live_comparison(
                cand_bin=args.cand,
                c1_bin=args.c1,
                cnf_dir=cnf_dir,
                cnf_names=cnfs,
                work_bytes=args.work_bytes,
                fuel=args.fuel,
                timeout_s=args.timeout,
                jobs=args.jobs,
                reps=args.reps,
                clamp_ms=args.clamp_ms,
                dedup=dedup,
                m2_alias=args.m2,
                adaptive_work=args.adaptive_work,
            )

    md_text = format_markdown(report)
    json_text = json.dumps(report, indent=2)

    if args.out_json:
        p = pathlib.Path(args.out_json)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json_text + "\n", encoding="utf-8")
    if args.out_md:
        p = pathlib.Path(args.out_md)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(md_text + "\n", encoding="utf-8")

    if args.format == "json":
        print(json_text)
    elif args.format == "md":
        print(md_text)
    else:
        print(md_text)
        print("\n```json")
        print(json_text)
        print("```")

    s = report["summary"]
    if s["verdict_disagreements"]:
        print(
            f"FAIL: {len(s['verdict_disagreements'])} verdict disagreement(s) vs C1!",
            file=sys.stderr,
        )
        return 1
    if args.require_lockstep is not None and s["exact_lockstep"] < args.require_lockstep:
        print(
            f"FAIL: exact lockstep {s['exact_lockstep']} < required {args.require_lockstep}",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
