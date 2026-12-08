#!/usr/bin/env python3
"""Automated Dual-Arch Bare-Metal DevRez A/B Regression Gate (BLD-3).

Orchestrates paired interleaved A/B benchmarks on bare-metal x86-64 and/or ARM64
DevRez nodes with a strict 4-layer zero-leak lease guard, computes interleaved
per-suite and per-CNF medians, `LeanQbe / clang -O3` and `Cand / Base` geomean
ratios, bootstrap 95% CI + paired Wilcoxon signed-rank + sign-test verdicts
(`KEEP` / `DROP` / `INCONCLUSIVE`), and emits Markdown + JSON reports.

Pure Python 3 stdlib only (no third-party dependencies).
"""
from __future__ import annotations

import argparse
import datetime
import json
import math
import os
import pathlib
import random
import shlex
import statistics
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

from bench_util import (  # noqa: E402
    ARCH_FAMILIES,
    DEFAULT_DURATION,
    DEFAULT_POOL,
    MAX_DURATION_SECONDS,
    NE_BIN,
    RES_BIN,
    SSH_OPTS,
    CommandRunner,
    DevRezLeaseGuard,
    GateError,
    LeaseLeakError,
    SmartNICError,
    check_remote_lscpu,
    default_command_runner,
    geomean,
    normalize_arch as _bu_normalize_arch,
    parse_active_leases,
    parse_arch_list,
    parse_duration_seconds,
    parse_reservation_output,
    resolve_compute_host,
    validate_static_bundle,
)

SUITE_ORDER: list[tuple[str, str]] = [
    ("collatz", "Collatz"),
    ("lrat", "LRAT"),
    ("uf", "UnionFind"),
    ("bignum", "BigNum"),
    ("arisca", "Arisca"),
    ("bv", "Bitblast"),
    ("cec", "Cec"),
    ("kissat", "Kissat"),
]


def normalize_arch(raw: str) -> str:
    return _bu_normalize_arch(raw, strict=True)


def resolve_arch_bundle_dir(base_or_root: pathlib.Path, arch: str) -> pathlib.Path:
    """Resolve either `<dir>` directly or `<dir>/<arch>` / `<dir>/<short_arch>`."""
    if (base_or_root / "bin").is_dir():
        return base_or_root
    short = "x64" if arch == "x86_64" else "arm64"
    for sub in (arch, short):
        cand = base_or_root / sub
        if (cand / "bin").is_dir():
            return cand
    return base_or_root


def build_bundle_commands(
    sha: str,
    arch: str,
    out_dir: pathlib.Path,
    worktree_dir: pathlib.Path,
    speculative: bool = False,
    include_kissat_cli: bool = False,
) -> list[list[str]]:
    """Construct exact shell commands to build a static C0 + optional Kissat bundle for a SHA."""
    short = "x64" if arch == "x86_64" else "arm64"
    cmds: list[list[str]] = [
        ["git", "-C", str(ROOT), "worktree", "add", "--detach", str(worktree_dir), sha],
        [
            sys.executable, "-B", str(worktree_dir / "scripts/perf/stage_c0_8suite_static.py"),
            "--arch", arch,
            "--out-dir", str(out_dir),
        ],
    ]
    if include_kissat_cli:
        ks_cmd = [
            "bash", str(worktree_dir / "bench/kissat/build_solver.sh"),
            "--module", "KissatFidelity",
            "--arch", short,
            "-o", str(out_dir / "bin/kissat_cli_qbe"),
        ]
        if speculative:
            ks_cmd.append("--allow-uncertified")
        cmds.append(ks_cmd)
    return cmds


def jsonl_rows_to_suite_doc(rows: list[dict[str, Any]], arch: str = "x86_64") -> dict[str, Any]:
    """Convert `fi_suite_runner --lanes clang,leanqbe` JSONL rows into an A/B gate suite doc."""
    ordered: list[tuple[str, str]] = []
    grouped: dict[tuple[str, str], dict[str, list[dict[str, Any]]]] = {}
    failures: list[str] = []
    for r in rows:
        suite = str(r["suite"])
        wl = str(r["workload"])
        lane = str(r["lane"]).lower()
        key = (suite, wl)
        if key not in grouped:
            ordered.append(key)
            grouped[key] = {"clang": [], "leanqbe": []}
        grouped[key].setdefault(lane, []).append(r)
        if not bool(r.get("parity_ok", True)) or int(r.get("exit_code", -1)) != 0 or bool(r.get("timed_out", False)):
            failures.append(f"{suite}/{wl} [{lane}]: parity_ok={r.get('parity_ok')} exit={r.get('exit_code')}")

    workloads: list[dict[str, Any]] = []
    for suite, wl in ordered:
        c_rows = grouped[(suite, wl)].get("clang", [])
        q_rows = grouped[(suite, wl)].get("leanqbe", [])
        sample_ms = lambda row: float(row["internal_ms"]) if row.get("has_internal_ms") and float(row["internal_ms"]) >= 0.0 else float(row["wall_ms"])
        cs = [sample_ms(x) for x in c_rows]
        qs = [sample_ms(x) for x in q_rows]
        ref = (q_rows or c_rows)[0]
        c_med = statistics.median(cs) if cs else 0.0
        q_med = statistics.median(qs) if qs else None
        workloads.append({
            "program": suite,
            "key": wl,
            "label": wl,
            "rc": ref.get("bench_rc", 0),
            "chk": str(ref.get("checksum") or ref.get("verdict") or ""),
            "c_ms": min(cs) if cs else 0.0,
            "qbe_ms": min(qs) if qs else None,
            "c_median_ms": c_med,
            "qbe_median_ms": q_med,
            "ratio": (q_med / c_med) if (q_med is not None and c_med > 0.0) else None,
            "c_samples_ms": cs,
            "qbe_samples_ms": qs,
        })
    reps = max((len(w["qbe_samples_ms"]) or len(w["c_samples_ms"]) for w in workloads), default=0)
    return {
        "meta": {"reps": reps, "arch": arch, "parity_status": "PASS" if not failures else "FAIL"},
        "per_workload": workloads,
        "overall": {"parity_ok": not failures, "failures": failures},
    }


def load_suite_doc(path: pathlib.Path, arch: str = "x86_64") -> dict[str, Any]:
    """Load an offline suite doc from either JSON (`per_workload`) or `fi_suite_runner` JSONL."""
    txt = path.read_text(encoding="utf-8").strip()
    if path.suffix == ".jsonl" or ("\n" in txt and txt.startswith("{") and not txt.endswith("}")):
        rows = [json.loads(ln) for ln in txt.splitlines() if ln.strip()]
        return jsonl_rows_to_suite_doc(rows, arch=arch)
    doc = json.loads(txt)
    if "per_workload" in doc:
        return doc
    if "arches" in doc and arch in doc["arches"]:
        ar = doc["arches"][arch]
        wls = []
        for w in ar.get("per_workload", []):
            cm = (w.get("clang") or {}).get("median_ms", 0.0)
            qm = (w.get("leanqbe") or {}).get("median_ms")
            wls.append({
                "program": w["suite"], "key": w["workload"], "label": w["workload"],
                "rc": w.get("bench_rc", 0), "chk": str(w.get("checksum") or w.get("verdict") or ""),
                "c_ms": (w.get("clang") or {}).get("min_ms", cm), "qbe_ms": (w.get("leanqbe") or {}).get("min_ms", qm),
                "c_median_ms": cm, "qbe_median_ms": qm, "ratio": w.get("ratio_median"),
                "c_samples_ms": [cm], "qbe_samples_ms": [qm] if qm is not None else [],
            })
        ov = ar.get("overall", {})
        return {
            "meta": {"reps": ar.get("rounds", 1), "arch": arch},
            "per_workload": wls,
            "overall": {"parity_ok": ov.get("parity_ok", True), "failures": ov.get("parity_errors", [])},
        }
    return doc


def render_devrez_shell_script(
    arch: str,
    base_dir: pathlib.Path,
    cand_dir: pathlib.Path,
    out_dir: pathlib.Path,
    reps: int = 5,
    suites: str = "all",
    timeout_s: float = 120.0,
    floor_ms: float = 0.05,
    pool: str = DEFAULT_POOL,
    duration: str = DEFAULT_DURATION,
) -> str:
    """Render the 4-layer zero-leak shell wrapper for dry-run inspection or execution."""
    arch = normalize_arch(arch)
    if parse_duration_seconds(duration) > MAX_DURATION_SECONDS:
        raise ValueError(f"Duration '{duration}' exceeds 1h cap")
    util_sh = shlex.quote(str(PERF_DIR / "bench_util.sh"))
    return f"""#!/usr/bin/env bash
set -euo pipefail
source {util_sh}
ARCH="{arch}"
BASE_DIR={shlex.quote(str(base_dir))}
CAND_DIR={shlex.quote(str(cand_dir))}
OUT_DIR={shlex.quote(str(out_dir))}
RES="{RES_BIN}"
mkdir -p "$OUT_DIR"

# Layer 1: Pre-flight + Pre-audit == 0
devrez_ensure_prodssh
PRE_JSON="$(timeout 20 "$RES" --agent list --json)"
python3 -B "$BENCH_UTIL_PY" assert-zero-leases --stage Pre-audit <<<"$PRE_JSON"

LEASE_ID=""
COMPUTE_FQDN=""
REMOTE_DIR="/export/hda3/tmp/leanqbe_ab_${{ARCH}}_$(date -u +%Y%m%d_%H%M%S)_$$"

cleanup() {{
  local rc=$?
  trap - EXIT INT TERM HUP QUIT
  devrez_release_and_post_audit "$LEASE_ID" "$COMPUTE_FQDN" "$REMOTE_DIR"
  exit "$rc"
}}
trap cleanup EXIT INT TERM HUP QUIT

# Layer 2 & 3: Bounded --duration={duration} lease + SmartNIC guard
IFS=$'\\t' read -r LEASE_ID BASE_HOST < <(devrez_acquire_lease "$ARCH" "LeanQbe BLD-3 A/B ${{ARCH}}" "{pool}" "{duration}")
COMPUTE_FQDN="$(devrez_resolve_and_verify_host "$BASE_HOST" "$ARCH" "$OUT_DIR")"

# Stage both bundles & run paired interleaved A/B via fi_suite_runner --lanes clang,leanqbe
ssh "${{DEVREZ_SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "mkdir -p '${{REMOTE_DIR}}/base' '${{REMOTE_DIR}}/cand'"
tar -C "$BASE_DIR" -cf - . | gzip -1 | ssh "${{DEVREZ_SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "tar -xzf - -C '${{REMOTE_DIR}}/base'"
tar -C "$CAND_DIR" -cf - . | gzip -1 | ssh "${{DEVREZ_SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" "tar -xzf - -C '${{REMOTE_DIR}}/cand'"
ssh "${{DEVREZ_SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}" <<REMOTE_PY
{render_paired_interleaved_remote_script(
    base_dir="${REMOTE_DIR}/base",
    cand_dir="${REMOTE_DIR}/cand",
    out_dir="${REMOTE_DIR}",
    reps=reps,
    suites=suites,
    timeout_s=timeout_s,
)}
REMOTE_PY
scp "${{DEVREZ_SSH_OPTS[@]}}" "root@${{COMPUTE_FQDN}}:${{REMOTE_DIR}}/paired_base.jsonl" "root@${{COMPUTE_FQDN}}:${{REMOTE_DIR}}/paired_cand.jsonl" "$OUT_DIR/"
"""


def render_paired_interleaved_remote_script(
    base_dir: str,
    cand_dir: str,
    out_dir: str,
    reps: int,
    suites: str,
    timeout_s: float,
) -> str:
    """Self-contained remote wrapper driving `bin/fi_suite_runner --lanes clang,leanqbe` per rep."""
    return (
        "python3 - <<'PY'\n"
        "import pathlib, subprocess\n"
        f"base_dir, cand_dir, out_dir = pathlib.Path({base_dir!r}), pathlib.Path({cand_dir!r}), pathlib.Path({out_dir!r})\n"
        "for tag in ('base', 'cand'):\n"
        "    (out_dir / f'paired_{tag}.jsonl').write_text('', encoding='utf-8')\n"
        f"for rep in range({reps}):\n"
        "    order = (('base', base_dir), ('cand', cand_dir)) if rep % 2 == 0 else (('cand', cand_dir), ('base', base_dir))\n"
        "    for tag, bdir in order:\n"
        "        rep_p = out_dir / f'{tag}_rep{rep}.jsonl'\n"
        "        subprocess.run([str(bdir / 'bin/fi_suite_runner'), '--manifest', str(bdir / 'workloads.tsv'),\n"
        "                        '--lanes', 'clang,leanqbe', '--rounds', '1', '--reps', '1',\n"
        f"                        '--suites', {suites!r}, '--timeout', {str(timeout_s)!r}, '--out', str(rep_p)], check=True)\n"
        "        with (out_dir / f'paired_{tag}.jsonl').open('a', encoding='utf-8') as fh:\n"
        "            fh.write(rep_p.read_text(encoding='utf-8'))\n"
        "PY"
    )


def wilcoxon_signed_rank_test(log_diffs: list[float]) -> dict[str, Any]:
    """Paired two-sided Wilcoxon signed-rank test on log(cand / base) differences."""
    nonzero = [d for d in log_diffs if abs(d) > 1e-12]
    m = len(nonzero)
    if m == 0:
        return {"n_nonzero": 0, "w_plus": 0.0, "w_minus": 0.0, "w_stat": 0.0, "p_value": 1.0, "method": "none"}

    # Rank |d_i| with average ranks for ties.
    indexed = sorted(enumerate(nonzero), key=lambda x: abs(x[1]))
    ranks = [0.0] * m
    tie_groups: list[int] = []
    i = 0
    while i < m:
        j = i + 1
        while j < m and abs(abs(indexed[j][1]) - abs(indexed[i][1])) <= 1e-12:
            j += 1
        avg_rank = 0.5 * ((i + 1) + j)
        for k in range(i, j):
            ranks[indexed[k][0]] = avg_rank
        if j - i > 1:
            tie_groups.append(j - i)
        i = j

    w_plus = sum(ranks[idx] for idx, val in enumerate(nonzero) if val > 0.0)
    w_minus = sum(ranks[idx] for idx, val in enumerate(nonzero) if val < 0.0)
    w_stat = min(w_plus, w_minus)

    # Exact permutation DP for m <= 20 without ties (or tiny tie-free counts)
    if m <= 20 and not tie_groups:
        max_sum = m * (m + 1) // 2
        dp = [0] * (max_sum + 1)
        dp[0] = 1
        for r in range(1, m + 1):
            for s in range(max_sum, r - 1, -1):
                dp[s] += dp[s - r]
        w_int = int(round(w_stat))
        tail = sum(dp[s] for s in range(0, w_int + 1))
        p_val = min(1.0, 2.0 * tail / (1 << m))
        return {
            "n_nonzero": m,
            "w_plus": w_plus,
            "w_minus": w_minus,
            "w_stat": w_stat,
            "p_value": p_val,
            "method": "exact_dp",
        }

    mean_w = m * (m + 1) / 4.0
    tie_corr = sum(t * (t * t - 1) for t in tie_groups) / 48.0
    var_w = m * (m + 1) * (2 * m + 1) / 24.0 - tie_corr
    if var_w <= 0.0:
        return {"n_nonzero": m, "w_plus": w_plus, "w_minus": w_minus, "w_stat": w_stat, "p_value": 1.0, "method": "degenerate"}
    z = (abs(w_stat - mean_w) - 0.5) / math.sqrt(var_w)
    z = max(0.0, z)
    p_val = min(1.0, math.erfc(z / math.sqrt(2.0)))
    return {
        "n_nonzero": m,
        "w_plus": w_plus,
        "w_minus": w_minus,
        "w_stat": w_stat,
        "p_value": p_val,
        "method": "normal_approx",
    }


def paired_sign_test(ratios: list[float], tie_tol: float = 1e-6) -> dict[str, Any]:
    """Exact two-sided binomial sign test on paired Cand/Base ratios."""
    wins = sum(1 for r in ratios if r < 1.0 - tie_tol)
    losses = sum(1 for r in ratios if r > 1.0 + tie_tol)
    ties = len(ratios) - wins - losses
    m = wins + losses
    if m == 0:
        return {"wins": wins, "ties": ties, "losses": losses, "p_value": 1.0}
    k = min(wins, losses)
    tail = sum(math.comb(m, i) for i in range(k + 1))
    p_val = min(1.0, 2.0 * tail / (1 << m))
    return {"wins": wins, "ties": ties, "losses": losses, "p_value": p_val}


def bootstrap_geomean_ci(
    ratios: list[float],
    rep_ratio_pool: list[float] | None = None,
    iters: int = 2000,
    seed: int = 20261206,
) -> dict[str, Any]:
    """Compute deterministic percentile bootstrap 95% CI on geomean(Cand/Base)."""
    sample_src = ratios if (len(ratios) >= 4 or not rep_ratio_pool) else rep_ratio_pool
    n = len(sample_src)
    if n == 0:
        return {"ci_low": None, "ci_high": None, "iters": 0, "source": "empty"}
    if n == 1:
        val = sample_src[0]
        return {"ci_low": val, "ci_high": val, "iters": 1, "source": "single"}
    rng = random.Random(seed)
    logs = [math.log(max(x, 1e-12)) for x in sample_src]
    boots: list[float] = []
    for _ in range(iters):
        s = sum(logs[rng.randrange(n)] for _ in range(n)) / n
        boots.append(math.exp(s))
    boots.sort()
    lo_idx = max(0, int(0.025 * iters))
    hi_idx = min(iters - 1, int(0.975 * iters))
    return {
        "ci_low": boots[lo_idx],
        "ci_high": boots[hi_idx],
        "iters": iters,
        "source": "workloads" if sample_src is ratios else "paired_reps",
    }


def _extract_workload_metrics(rec: dict[str, Any]) -> dict[str, Any]:
    c_samples = [float(x) for x in rec.get("c_samples_ms", []) if x is not None]
    q_samples = [float(x) for x in rec.get("qbe_samples_ms", []) if x is not None]
    c_med = float(rec["c_median_ms"]) if rec.get("c_median_ms") is not None else (
        statistics.median(c_samples) if c_samples else float(rec.get("c_ms", 0.0))
    )
    if rec.get("qbe_median_ms") is not None:
        q_med: float | None = float(rec["qbe_median_ms"])
    elif q_samples:
        q_med = statistics.median(q_samples)
    elif rec.get("qbe_ms") is not None:
        q_med = float(rec["qbe_ms"])
    else:
        q_med = None
    return {
        "program": rec.get("program", "Unknown"),
        "key": rec["key"],
        "label": rec.get("label", rec["key"]),
        "rc": rec.get("rc"),
        "chk": str(rec.get("chk", "")),
        "c_med_ms": c_med,
        "c_min_ms": float(rec.get("c_ms", min(c_samples) if c_samples else c_med)),
        "qbe_med_ms": q_med,
        "qbe_min_ms": float(rec["qbe_ms"]) if rec.get("qbe_ms") is not None else (min(q_samples) if q_samples else q_med),
        "c_samples_ms": c_samples,
        "qbe_samples_ms": q_samples,
    }


def compute_ab_gate(
    base_doc: dict[str, Any],
    cand_doc: dict[str, Any],
    arch: str = "x86_64",
    alpha: float = 0.05,
    keep_threshold: float = 0.995,
    drop_threshold: float = 1.005,
    bootstrap_iters: int = 2000,
    bootstrap_seed: int = 20261206,
    floor_ms: float = 0.05,
) -> dict[str, Any]:
    """Compare Base vs Cand benchmark JSON docs and emit KEEP / DROP / INCONCLUSIVE gate verdict."""
    base_map = {w["key"]: _extract_workload_metrics(w) for w in base_doc.get("per_workload", [])}
    cand_map = {w["key"]: _extract_workload_metrics(w) for w in cand_doc.get("per_workload", [])}
    ordered_keys = [w["key"] for w in base_doc.get("per_workload", []) if w["key"] in cand_map]
    if not ordered_keys:
        raise GateError("No overlapping workload keys between base and candidate JSON reports")

    parity_failures: list[str] = []
    if not base_doc.get("overall", {}).get("parity_ok", True):
        parity_failures.extend(f"base: {f}" for f in base_doc.get("overall", {}).get("failures", ["parity_ok=False"]))
    if not cand_doc.get("overall", {}).get("parity_ok", True):
        parity_failures.extend(f"cand: {f}" for f in cand_doc.get("overall", {}).get("failures", ["parity_ok=False"]))

    per_workload: list[dict[str, Any]] = []
    rep_ratio_pool: list[float] = []
    for k in ordered_keys:
        bw = base_map[k]
        cw = cand_map[k]
        if bw["rc"] != cw["rc"]:
            parity_failures.append(f"{bw['label']}: rc mismatch base={bw['rc']} vs cand={cw['rc']}")
        if bw["chk"] and cw["chk"] and bw["chk"] != cw["chk"]:
            parity_failures.append(f"{bw['label']}: chk mismatch base={bw['chk']} vs cand={cw['chk']}")

        use_qbe = (bw["qbe_med_ms"] is not None) and (cw["qbe_med_ms"] is not None)
        b_primary = bw["qbe_med_ms"] if use_qbe else bw["c_med_ms"]
        c_primary = cw["qbe_med_ms"] if use_qbe else cw["c_med_ms"]
        assert b_primary is not None and c_primary is not None

        cand_over_base = (c_primary / b_primary) if b_primary > 0.0 else float("nan")
        base_qbe_over_c = (bw["qbe_med_ms"] / bw["c_med_ms"]) if (use_qbe and bw["c_med_ms"] > 0.0) else None
        cand_qbe_over_c = (cw["qbe_med_ms"] / cw["c_med_ms"]) if (use_qbe and cw["c_med_ms"] > 0.0) else None

        b_samp = bw["qbe_samples_ms"] if use_qbe else bw["c_samples_ms"]
        c_samp = cw["qbe_samples_ms"] if use_qbe else cw["c_samples_ms"]
        if b_samp and c_samp:
            for bs, cs in zip(b_samp, c_samp):
                if bs > 0.0 and cs > 0.0 and max(bs, cs) >= floor_ms:
                    rep_ratio_pool.append(cs / bs)

        included = max(b_primary, c_primary) >= floor_ms and b_primary > 0.0 and c_primary > 0.0
        per_workload.append({
            "program": bw["program"],
            "key": k,
            "label": bw["label"],
            "lane": "qbe" if use_qbe else "c",
            "base_med_ms": round(b_primary, 4),
            "cand_med_ms": round(c_primary, 4),
            "base_c_med_ms": round(bw["c_med_ms"], 4),
            "cand_c_med_ms": round(cw["c_med_ms"], 4),
            "cand_over_base": round(cand_over_base, 6) if not math.isnan(cand_over_base) else None,
            "base_qbe_over_c": round(base_qbe_over_c, 6) if base_qbe_over_c is not None else None,
            "cand_qbe_over_c": round(cand_qbe_over_c, 6) if cand_qbe_over_c is not None else None,
            "included": included,
        })

    # Per-suite medians & geomeans
    by_prog: dict[str, list[dict[str, Any]]] = {}
    for w in per_workload:
        by_prog.setdefault(w["program"], []).append(w)

    per_suite: dict[str, dict[str, Any]] = {}
    suite_cand_over_base_gms: list[float] = []
    suite_base_qc_gms: list[float] = []
    suite_cand_qc_gms: list[float] = []

    ordered_progs = [p for _, p in SUITE_ORDER if p in by_prog] + [
        p for p in by_prog if p not in {x for _, x in SUITE_ORDER}
    ]
    for prog in ordered_progs:
        recs = [r for r in by_prog[prog] if r["included"]] or by_prog[prog]
        cb_ratios = [r["cand_over_base"] for r in recs if r["cand_over_base"] is not None]
        b_qc = [r["base_qbe_over_c"] for r in recs if r["base_qbe_over_c"] is not None]
        c_qc = [r["cand_qbe_over_c"] for r in recs if r["cand_qbe_over_c"] is not None]
        gm_cb = geomean(cb_ratios)
        med_cb = statistics.median(cb_ratios) if cb_ratios else float("nan")
        gm_bqc = geomean(b_qc) if b_qc else float("nan")
        gm_cqc = geomean(c_qc) if c_qc else float("nan")
        if not math.isnan(gm_cb):
            suite_cand_over_base_gms.append(gm_cb)
        if not math.isnan(gm_bqc):
            suite_base_qc_gms.append(gm_bqc)
        if not math.isnan(gm_cqc):
            suite_cand_qc_gms.append(gm_cqc)
        per_suite[prog] = {
            "workloads": len(recs),
            "base_total_ms": round(sum(r["base_med_ms"] for r in recs), 4),
            "cand_total_ms": round(sum(r["cand_med_ms"] for r in recs), 4),
            "cand_over_base_geomean": round(gm_cb, 6) if not math.isnan(gm_cb) else None,
            "cand_over_base_median": round(med_cb, 6) if not math.isnan(med_cb) else None,
            "base_qbe_over_c_geomean": round(gm_bqc, 6) if not math.isnan(gm_bqc) else None,
            "cand_qbe_over_c_geomean": round(gm_cqc, 6) if not math.isnan(gm_cqc) else None,
        }

    # Kissat per-CNF summary
    kissat_cnfs = [w for w in per_workload if w["program"] == "Kissat"]
    kissat_ratios = [w["cand_over_base"] for w in kissat_cnfs if w["included"] and w["cand_over_base"] is not None]
    per_cnf = {
        "count": len(kissat_cnfs),
        "geomean_cand_over_base": round(geomean(kissat_ratios), 6) if kissat_ratios else None,
        "median_cand_over_base": round(statistics.median(kissat_ratios), 6) if kissat_ratios else None,
        "rows": kissat_cnfs,
    }

    inc_ratios = [w["cand_over_base"] for w in per_workload if w["included"] and w["cand_over_base"] is not None]
    if not inc_ratios:
        inc_ratios = [w["cand_over_base"] for w in per_workload if w["cand_over_base"] is not None]

    # Use suite-level ratios for cross-suite inference when multiple suites exist, else workload ratios
    stat_ratios = suite_cand_over_base_gms if len(suite_cand_over_base_gms) >= 4 else inc_ratios
    log_diffs = [math.log(r) for r in stat_ratios if r > 0.0]

    wilcoxon = wilcoxon_signed_rank_test(log_diffs)
    sign = paired_sign_test(stat_ratios)
    boot = bootstrap_geomean_ci(
        stat_ratios,
        rep_ratio_pool=rep_ratio_pool,
        iters=bootstrap_iters,
        seed=bootstrap_seed,
    )

    overall_gm = geomean(stat_ratios)
    workload_gm = geomean(inc_ratios)
    base_8suite_qc = geomean(suite_base_qc_gms) if suite_base_qc_gms else None
    cand_8suite_qc = geomean(suite_cand_qc_gms) if suite_cand_qc_gms else None

    if parity_failures:
        verdict = "DROP"
        verdict_reason = f"parity failure ({len(parity_failures)} error(s))"
    elif math.isnan(overall_gm):
        verdict = "INCONCLUSIVE"
        verdict_reason = "no valid timing ratios"
    elif (
        overall_gm <= keep_threshold
        and boot["ci_high"] is not None
        and boot["ci_high"] < 1.0
        and wilcoxon["p_value"] <= alpha
    ):
        verdict = "KEEP"
        verdict_reason = (
            f"geomean={overall_gm:.4f}x <= {keep_threshold:.4f}x, "
            f"95% CI [{boot['ci_low']:.4f}, {boot['ci_high']:.4f}] < 1.0, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} <= {alpha}"
        )
    elif (
        overall_gm >= drop_threshold
        and boot["ci_low"] is not None
        and boot["ci_low"] > 1.0
        and wilcoxon["p_value"] <= alpha
    ):
        verdict = "DROP"
        verdict_reason = (
            f"regression geomean={overall_gm:.4f}x >= {drop_threshold:.4f}x, "
            f"95% CI [{boot['ci_low']:.4f}, {boot['ci_high']:.4f}] > 1.0, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} <= {alpha}"
        )
    else:
        verdict = "INCONCLUSIVE"
        ci_s = (
            f"[{boot['ci_low']:.4f}, {boot['ci_high']:.4f}]"
            if boot["ci_low"] is not None else "[n/a]"
        )
        verdict_reason = (
            f"geomean={overall_gm:.4f}x, 95% CI {ci_s}, "
            f"Wilcoxon p={wilcoxon['p_value']:.4g} (alpha={alpha})"
        )

    return {
        "arch": arch,
        "verdict": verdict,
        "verdict_reason": verdict_reason,
        "parity_ok": len(parity_failures) == 0,
        "parity_failures": parity_failures,
        "summary": {
            "suites_count": len(per_suite),
            "workloads_count": len(per_workload),
            "suite_geomean_cand_over_base": round(overall_gm, 6) if not math.isnan(overall_gm) else None,
            "workload_geomean_cand_over_base": round(workload_gm, 6) if not math.isnan(workload_gm) else None,
            "base_suite_qbe_over_c_geomean": round(base_8suite_qc, 6) if base_8suite_qc and not math.isnan(base_8suite_qc) else None,
            "cand_suite_qbe_over_c_geomean": round(cand_8suite_qc, 6) if cand_8suite_qc and not math.isnan(cand_8suite_qc) else None,
        },
        "stats": {
            "alpha": alpha,
            "keep_threshold": keep_threshold,
            "drop_threshold": drop_threshold,
            "bootstrap_95ci": {
                "ci_low": round(boot["ci_low"], 6) if boot["ci_low"] is not None else None,
                "ci_high": round(boot["ci_high"], 6) if boot["ci_high"] is not None else None,
                "iters": boot["iters"],
                "source": boot["source"],
            },
            "wilcoxon": wilcoxon,
            "sign_test": sign,
        },
        "per_suite": per_suite,
        "per_cnf": per_cnf,
        "per_workload": per_workload,
    }


def combine_arch_verdicts(arch_reports: dict[str, dict[str, Any]]) -> tuple[str, str]:
    """Combine per-arch verdicts into an overall dual-arch gate verdict."""
    verdicts = {a: r["verdict"] for a, r in arch_reports.items()}
    if not verdicts:
        return "INCONCLUSIVE", "no architectures evaluated"
    if any(v == "DROP" for v in verdicts.values()):
        bad = [a for a, v in verdicts.items() if v == "DROP"]
        return "DROP", f"DROP on arch(es): {', '.join(bad)}"
    if all(v == "KEEP" for v in verdicts.values()):
        return "KEEP", f"KEEP on all arch(es): {', '.join(verdicts.keys())}"
    return "INCONCLUSIVE", ", ".join(f"{a}={v}" for a, v in verdicts.items())


def format_markdown(gate_report: dict[str, Any]) -> str:
    meta = gate_report["meta"]
    lines: list[str] = [
        f"## Dual-Arch Bare-Metal DevRez A/B Gate Report — **{gate_report['overall_verdict']}**",
        "",
        f"- **Verdict:** `{gate_report['overall_verdict']}` ({gate_report['overall_reason']})",
        f"- **Timestamp:** `{meta['timestamp_utc']}`",
        f"- **Speculative (`--allow-uncertified`):** `{meta['speculative']}`",
        f"- **Arches:** `{', '.join(meta['arches'])}` | **Reps:** `{meta['reps']}`",
        "",
    ]
    for arch, rep in gate_report.get("archs", {}).items():
        sm = rep["summary"]
        st = rep["stats"]
        ci = st["bootstrap_95ci"]
        wx = st["wilcoxon"]
        sg = st["sign_test"]
        cb_s = f"{sm['suite_geomean_cand_over_base']:.4f}x" if sm["suite_geomean_cand_over_base"] is not None else "-"
        bqc_s = f"{sm['base_suite_qbe_over_c_geomean']:.4f}x" if sm["base_suite_qbe_over_c_geomean"] is not None else "-"
        cqc_s = f"{sm['cand_suite_qbe_over_c_geomean']:.4f}x" if sm["cand_suite_qbe_over_c_geomean"] is not None else "-"
        ci_s = f"[{ci['ci_low']:.4f}x, {ci['ci_high']:.4f}x]" if ci["ci_low"] is not None else "-"
        lines.extend([
            f"### Architecture: `{arch}` — **{rep['verdict']}**",
            "",
            f"- **Reason:** {rep['verdict_reason']}",
            f"- **Parity:** `{'PASS' if rep['parity_ok'] else 'FAIL'}` | **Suite Geomean (Cand/Base):** `{cb_s}` | **Base QBE/C:** `{bqc_s}` | **Cand QBE/C:** `{cqc_s}`",
            f"- **Stats:** 95% Bootstrap CI `{ci_s}` | Wilcoxon `p={wx['p_value']:.4g}` ({wx['method']}) | Sign Test `W={sg['wins']}/T={sg['ties']}/L={sg['losses']}` (`p={sg['p_value']:.4g}`)",
            "",
            "| Suite | Workloads | Base (ms) | Cand (ms) | Base QBE/C | Cand QBE/C | Cand/Base (GM) | Cand/Base (Med) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for prog, ps in rep["per_suite"].items():
            bqc = f"{ps['base_qbe_over_c_geomean']:.3f}x" if ps["base_qbe_over_c_geomean"] is not None else "-"
            cqc = f"{ps['cand_qbe_over_c_geomean']:.3f}x" if ps["cand_qbe_over_c_geomean"] is not None else "-"
            cbg = f"{ps['cand_over_base_geomean']:.4f}x" if ps["cand_over_base_geomean"] is not None else "-"
            cbm = f"{ps['cand_over_base_median']:.4f}x" if ps["cand_over_base_median"] is not None else "-"
            lines.append(
                f"| **{prog}** | {ps['workloads']} | {ps['base_total_ms']:.2f} | {ps['cand_total_ms']:.2f} | "
                f"{bqc} | {cqc} | {cbg} | {cbm} |"
            )
        lines.append("")
    return "\n".join(lines)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Automated Dual-Arch Bare-Metal DevRez A/B Regression Gate.")
    ap.add_argument("--base-dir", default=None, help="Base static bundle directory (or parent of per-arch dirs)")
    ap.add_argument("--cand-dir", default=None, help="Candidate static bundle directory (or parent of per-arch dirs)")
    ap.add_argument("--base-sha", default=None, help="Base git SHA to build static bundle from")
    ap.add_argument("--cand-sha", default=None, help="Candidate git SHA to build static bundle from")
    ap.add_argument("--base-json", default=None, help="Offline Base JSON or fi_suite_runner JSONL report")
    ap.add_argument("--cand-json", default=None, help="Offline Cand JSON or fi_suite_runner JSONL report")
    ap.add_argument("--arch", default="x86_64", help="Target arch: x86_64, aarch64, both, or csv")
    ap.add_argument("--suites", default="all", help="Comma-separated suite filter or 'all'")
    ap.add_argument("--reps", type=int, default=5, help="Paired interleaved reps (default: 5)")
    ap.add_argument("--timeout", type=float, default=120.0, help="Per-invocation timeout (s)")
    ap.add_argument("--floor-ms", type=float, default=0.05, help="Geomean floor ms (default: 0.05)")
    ap.add_argument("--pool", default=DEFAULT_POOL, help="DevRez pool (default: kernel-development)")
    ap.add_argument("--duration", default=DEFAULT_DURATION, help="DevRez lease duration (<= 1h)")
    ap.add_argument("--speculative", action="store_true", help="Pass --allow-uncertified for fast A/B")
    ap.add_argument("--include-kissat-cli", action="store_true", help="Also build/include static kissat_cli_qbe")
    ap.add_argument("--dry-run", action="store_true", help="Print manifest + DevRez/build commands and exit")
    ap.add_argument("--alpha", type=float, default=0.05, help="Significance level (default: 0.05)")
    ap.add_argument("--keep-threshold", type=float, default=0.995)
    ap.add_argument("--drop-threshold", type=float, default=1.005)
    ap.add_argument("--bootstrap-iters", type=int, default=2000)
    ap.add_argument("--bootstrap-seed", type=int, default=20261206)
    ap.add_argument("--out-dir", default="/tmp/devrez_ab_gate", help="Output artifact directory")
    ap.add_argument("--out-json", default=None)
    ap.add_argument("--out-md", default=None)
    ap.add_argument("--format", choices=["both", "md", "json"], default="both")
    return ap


def build_dry_run_manifest(args: argparse.Namespace, arches: list[str]) -> dict[str, Any]:
    out_root = pathlib.Path(args.out_dir)
    plan: dict[str, Any] = {
        "mode": "dry_run",
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arches": arches,
        "speculative": bool(args.speculative),
        "allow_uncertified": bool(args.speculative),
        "reps": args.reps,
        "suites": args.suites,
        "lease_guard": {
            "layers": [
                "L1: gcertstatus + ssh-add -L (id_ecdsa_google) + static ELF check + reservation.par --agent list --json == 0",
                f"L2: reservation.par --agent request -o {args.pool} --duration={args.duration} --cli_poll_timeout=8m --json",
                "L3: node_entities_cli lookup (exclude DIORITE_ACC) + post-SSH lscpu (reject 0xd0c 16-core SmartNIC & wrong ISA)",
                "L4: trap cleanup EXIT INT TERM HUP QUIT + remote rm -rf + release x3 + stubby DeleteReservation fallback + post-audit list == 0",
            ],
            "pool": args.pool,
            "duration": args.duration,
        },
        "per_arch": {},
    }
    for arch in arches:
        bdir = (
            resolve_arch_bundle_dir(pathlib.Path(args.base_dir), arch)
            if args.base_dir
            else out_root / "bundles" / "base" / arch
        )
        cdir = (
            resolve_arch_bundle_dir(pathlib.Path(args.cand_dir), arch)
            if args.cand_dir
            else out_root / "bundles" / "cand" / arch
        )
        build_cmds: dict[str, list[list[str]]] = {}
        if args.base_sha:
            build_cmds["base"] = build_bundle_commands(
                args.base_sha, arch, bdir, out_root / "wt" / f"base_{arch}",
                speculative=args.speculative, include_kissat_cli=args.include_kissat_cli,
            )
        if args.cand_sha:
            build_cmds["cand"] = build_bundle_commands(
                args.cand_sha, arch, cdir, out_root / "wt" / f"cand_{arch}",
                speculative=args.speculative, include_kissat_cli=args.include_kissat_cli,
            )
        script = render_devrez_shell_script(
            arch=arch,
            base_dir=bdir,
            cand_dir=cdir,
            out_dir=out_root / arch,
            reps=args.reps,
            suites=args.suites,
            timeout_s=args.timeout,
            floor_ms=args.floor_ms,
            pool=args.pool,
            duration=args.duration,
        )
        plan["per_arch"][arch] = {
            "base_dir": str(bdir),
            "cand_dir": str(cdir),
            "families": ARCH_FAMILIES[arch],
            "build_commands": build_cmds,
            "devrez_script": script,
        }
    return plan


def run_live_arch(
    arch: str,
    base_dir: pathlib.Path,
    cand_dir: pathlib.Path,
    out_dir: pathlib.Path,
    args: argparse.Namespace,
    runner: CommandRunner = default_command_runner,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run one architecture on bare-metal DevRez under the 4-layer zero-leak lease guard."""
    out_dir.mkdir(parents=True, exist_ok=True)
    guard = DevRezLeaseGuard(
        arch=arch,
        pool=args.pool,
        duration=args.duration,
        purpose="LeanQbe BLD-3 bare-metal A/B gate",
        runner=runner,
    )
    guard.layer1_preflight([base_dir, cand_dir])
    try:
        _, base_host = guard.layer2_acquire_lease()
        ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%d_%H%M%S")
        remote_dir = f"/export/hda3/tmp/leanqbe_ab_{arch}_{ts}_{os.getpid()}"
        fqdn = guard.layer3_smartnic_guard(base_host, remote_dir)

        prep = runner(
            ["ssh", *SSH_OPTS, f"root@{fqdn}", f"mkdir -p {shlex.quote(remote_dir + '/base')} {shlex.quote(remote_dir + '/cand')}"],
            30.0,
        )
        if prep.returncode != 0:
            raise GateError(f"Failed to create remote dirs on {fqdn}: {prep.stderr}")

        for tag, local_dir in (("base", base_dir), ("cand", cand_dir)):
            pipe_cmd = (
                f"tar -C {shlex.quote(str(local_dir))} -cf - . | gzip -1 | "
                f"ssh {' '.join(shlex.quote(x) for x in SSH_OPTS)} root@{shlex.quote(fqdn)} "
                f"{shlex.quote(f'tar -xzf - -C {remote_dir}/{tag}')}"
            )
            res = runner(["bash", "-c", pipe_cmd], 180.0)
            if res.returncode != 0:
                raise GateError(f"Failed to stage {tag} bundle to {fqdn}: {res.stderr}")

        remote_py = render_paired_interleaved_remote_script(
            base_dir=f"{remote_dir}/base",
            cand_dir=f"{remote_dir}/cand",
            out_dir=remote_dir,
            reps=args.reps,
            suites=args.suites,
            timeout_s=args.timeout,
        )
        run_res = runner(["ssh", *SSH_OPTS, f"root@{fqdn}", remote_py], max(600.0, args.timeout * args.reps * 2))
        if run_res.returncode != 0:
            raise GateError(f"Remote interleaved A/B failed on {fqdn}: {run_res.stderr or run_res.stdout}")

        for tag in ("base", "cand"):
            scp_res = runner(
                ["scp", *SSH_OPTS, f"root@{fqdn}:{remote_dir}/paired_{tag}.jsonl", str(out_dir / f"paired_{tag}.jsonl")],
                60.0,
            )
            if scp_res.returncode != 0:
                raise GateError(f"Failed to retrieve paired_{tag}.jsonl: {scp_res.stderr}")
        return load_suite_doc(out_dir / "paired_base.jsonl", arch=arch), load_suite_doc(out_dir / "paired_cand.jsonl", arch=arch)
    finally:
        guard.layer4_cleanup()


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    arches = parse_arch_list(args.arch)
    if parse_duration_seconds(args.duration) > MAX_DURATION_SECONDS:
        raise SystemExit(f"ERROR: --duration '{args.duration}' exceeds strict 1h zero-leak limit")

    if args.dry_run:
        manifest = build_dry_run_manifest(args, arches)
        if args.format == "json":
            print(json.dumps(manifest, indent=2))
        else:
            print("== BLD-3 DevRez A/B Gate (--dry-run) ==")
            print(f"Arches      : {', '.join(arches)}")
            print(f"Speculative : {args.speculative} (--allow-uncertified={args.speculative})")
            print(f"Reps/Suites : reps={args.reps}, suites={args.suites}, duration={args.duration}")
            print("4-Layer Zero-Leak Guard:")
            for layer in manifest["lease_guard"]["layers"]:
                print(f"  - {layer}")
            for arch, info in manifest["per_arch"].items():
                print(f"\n--- Arch: {arch} ---")
                print(f"  base_dir: {info['base_dir']}")
                print(f"  cand_dir: {info['cand_dir']}")
                for tag, cmds in info["build_commands"].items():
                    for c in cmds:
                        print(f"  build[{tag}]: {' '.join(shlex.quote(x) for x in c)}")
                print("  devrez_script:")
                print(info["devrez_script"])
            if args.format == "both":
                print("\n```json")
                print(json.dumps(manifest, indent=2))
                print("```")
        if args.out_json:
            p = pathlib.Path(args.out_json)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        return 0

    def _eval_gate(b_doc: dict[str, Any], c_doc: dict[str, Any], a: str) -> dict[str, Any]:
        return compute_ab_gate(
            b_doc, c_doc, arch=a, alpha=args.alpha,
            keep_threshold=args.keep_threshold, drop_threshold=args.drop_threshold,
            bootstrap_iters=args.bootstrap_iters, bootstrap_seed=args.bootstrap_seed,
            floor_ms=args.floor_ms,
        )

    arch_reports: dict[str, dict[str, Any]] = {}
    if args.base_json and args.cand_json:
        if len(arches) != 1:
            raise SystemExit("ERROR: --base-json / --cand-json offline mode expects a single --arch")
        arch = arches[0]
        arch_reports[arch] = _eval_gate(load_suite_doc(pathlib.Path(args.base_json), arch=arch),
                                        load_suite_doc(pathlib.Path(args.cand_json), arch=arch), arch)
    else:
        if not ((args.base_dir and args.cand_dir) or (args.base_sha and args.cand_sha)):
            ap.error("provide (--base-dir & --cand-dir), (--base-sha & --cand-sha), or (--base-json & --cand-json)")
        out_root = pathlib.Path(args.out_dir)
        with tempfile.TemporaryDirectory(prefix="devrez-ab-wt-") as wt_tmp:
            wt_root = pathlib.Path(wt_tmp)
            for arch in arches:
                if args.base_dir and args.cand_dir:
                    bdir = resolve_arch_bundle_dir(pathlib.Path(args.base_dir), arch)
                    cdir = resolve_arch_bundle_dir(pathlib.Path(args.cand_dir), arch)
                else:
                    bdir, cdir = out_root / "bundles/base" / arch, out_root / "bundles/cand" / arch
                    for sha, dest, tag in ((args.base_sha, bdir, "base"), (args.cand_sha, cdir, "cand")):
                        wt = wt_root / f"{tag}_{arch}"
                        try:
                            for cmd in build_bundle_commands(sha, arch, dest, wt, speculative=args.speculative,
                                                             include_kissat_cli=args.include_kissat_cli):
                                subprocess.run(cmd, check=True)
                        finally:
                            subprocess.run(["git", "-C", str(ROOT), "worktree", "remove", "--force", str(wt)], check=False)
                arch_reports[arch] = _eval_gate(*run_live_arch(arch, bdir, cdir, out_root / arch, args), arch)

    overall_verdict, overall_reason = combine_arch_verdicts(arch_reports)
    gate_report = {
        "meta": {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "arches": arches,
            "reps": args.reps,
            "suites": args.suites,
            "speculative": bool(args.speculative),
            "allow_uncertified": bool(args.speculative),
        },
        "overall_verdict": overall_verdict,
        "overall_reason": overall_reason,
        "archs": arch_reports,
    }
    md_text = format_markdown(gate_report)
    json_text = json.dumps(gate_report, indent=2)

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

    return 1 if overall_verdict == "DROP" else 0


if __name__ == "__main__":
    sys.exit(main())
