#!/usr/bin/env python3
"""3-Tier Kissat Fidelity & Anti-Silent-Degradation CI Gate (KISSAT-FID-CI-1).

Modes:
  --tier1       Fast (<20s) 22-sentinel hermetic golden & optional live C1 / ASan gate.
  --tier2       72-CNF Suite A stratified sentinel (~2m) with auto-lockstep escalation.
  --tier3-gate  Dual-arch (AMD EPYC Zen 5 & Arm Neoverse-V2) survival.csv.xz bucket gate.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import csv
import json
import lzma
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import gen_fidelity_sentinels as gfs  # noqa: E402

DEFAULT_GOLDEN_PATH = HERE / "fidelity_sentinel_golden.json"
DEFAULT_TIER2_MANIFEST = HERE / "suite_a_tier2_manifest.json"
DEFAULT_BUILD_OUT_DIR = Path("/tmp/kissat-c0direct-fid")
DEFAULT_FUEL = 10**15
DEFAULT_GM_FLOOR_MS = 20.0
MAX_GOLDEN_BYTES = 25 * 1024  # strictly < 25 KiB
MAX_MANIFEST_BYTES = 12 * 1024  # strictly < 12 KiB

# All 47 integer telemetry keys (status + 35 legacy FullHdr keys + 11 anti-degradation keys).
FULL_INT_TELEM_KEYS: tuple[str, ...] = (
    "status",
    "conflicts",
    "learned_lits",
    "min_removed",
    "num_irred",
    "num_redundant",
    "num_binary",
    "switched",
    "search_ticks",
    "rephased",
    "reductions",
    "tier1",
    "tier2",
    "restarts",
    "oom",
    "fuel",
    "max_vars",
    "cur_vars",
    "unassigned",
    "otfs",
    "eager_sub",
    "probings",
    "eliminations",
    "elim_bound",
    "hbr",
    "trans",
    "viv",
    "subst",
    "cong",
    "sweep",
    "bve",
    "bce",
    "bva",
    "walks",
    "fwd_sub",
    "fwd_str",
    "work_init_bytes",
    "work_final_bytes",
    "oom_retries",
    "ext_cap",
    "ext_len",
    "scr_cap",
    "wcap",
    "arena_cap",
    "decisions",
    "bigbig",
    "backbone_comps",
)

M2_ALIAS_INT_KEYS: frozenset[str] = frozenset({"last_probe_ticks", "last_elim_ticks"})

# Deterministic algorithmic keys compared for exact equality against fidelity_sentinel_golden.json.
GOLDEN_EXACT_KEYS: tuple[str, ...] = (
    "status",
    "conflicts",
    "search_ticks",
    "decisions",
    "learned_lits",
    "min_removed",
    "num_irred",
    "num_redundant",
    "num_binary",
    "restarts",
    "reductions",
    "switched",
    "rephased",
    "probings",
    "eliminations",
    "otfs",
    "eager_sub",
    "hbr",
    "trans",
    "viv",
    "subst",
    "cong",
    "sweep",
    "bve",
    "bce",
    "bva",
    "walks",
    "backbone_comps",
    "bigbig",
    "oom",
    "oom_retries",
)

# Subset compared between forced-4MiB OOM-retried run and unretried 64MiB run on s21/s22.
UNRETRIED_PARITY_KEYS: tuple[str, ...] = tuple(
    k for k in GOLDEN_EXACT_KEYS if k != "oom_retries"
)

# All 19 directly comparable counters emitted by upstream Kissat 4.0.4 (`kissat -n -s`).
C1_COMPARABLE_KEYS: tuple[str, ...] = (
    "status",
    "conflicts",
    "decisions",
    "search_ticks",
    "restarts",
    "reductions",
    "switched",
    "rephased",
    "probings",
    "eliminations",
    "viv",
    "subst",
    "cong",
    "sweep",
    "bve",
    "bva",
    "walks",
    "num_binary",
    "num_redundant",
)

ASAN_SMOKE_IDS: tuple[str, ...] = (
    "s01", "s03", "s04", "s06", "s07", "s09", "s10", "s12", "s19", "s21",
)

TIER3_BUCKETS: tuple[tuple[str, float, float], ...] = (
    ("<0.5s", 0.0, 500.0),
    ("0.5-2s", 500.0, 2000.0),
    ("2-5s", 2000.0, 5000.0),
    ("5-15s", 5000.0, 15000.0),
    ("15-30s", 15000.0, 30000.0),
)

TIER3_GATES: dict[str, dict[str, Any]] = {
    "x64": {
        "max_c1_only": 10,
        "warn_c1_only": 5,
        "max_w_am": 1.02,
        "max_w_gm": 1.03,
        "max_c4_c0_w_gm": 1.03,
        "buckets": {
            "<0.5s": {"max_c1_only": 0, "max_w_am": 1.08, "max_p90": 1.25},
            "0.5-2s": {"max_c1_only": 1, "max_w_am": 1.06, "max_p90": 1.35},
            "2-5s": {"max_c1_only": 2, "max_w_am": 1.05, "max_p90": 1.35},
            "5-15s": {"max_c1_only": 4, "max_w_am": 1.05, "max_p90": 1.35},
            "15-30s": {"max_c1_only": 3, "max_w_am": 1.05, "max_p90": None},
        },
    },
    "arm64": {
        "max_c1_only": 10,
        "warn_c1_only": 5,
        "max_w_am": 1.02,
        "max_w_gm": 1.00,
        "max_c4_c0_w_gm": 1.08,
        "buckets": {
            "<0.5s": {"max_c1_only": 0, "max_w_am": 1.05, "max_p90": 1.20},
            "0.5-2s": {"max_c1_only": 1, "max_w_am": 1.05, "max_p90": 1.30},
            "2-5s": {"max_c1_only": 2, "max_w_am": 1.05, "max_p90": 1.35},
            "5-15s": {"max_c1_only": 4, "max_w_am": 1.05, "max_p90": 1.35},
            "15-30s": {"max_c1_only": 3, "max_w_am": 1.05, "max_p90": None},
        },
    },
}


def compute_w_gm(
    pairs_ms: list[tuple[float, float]], floor_ms: float = DEFAULT_GM_FLOOR_MS
) -> float | None:
    if not pairs_ms:
        return None
    logs = [
        math.log(max(floor_ms, cand_ms) / max(floor_ms, ref_ms))
        for cand_ms, ref_ms in pairs_ms
    ]
    return math.exp(sum(logs) / len(logs))


def compute_w_am(pairs_ms: list[tuple[float, float]]) -> float | None:
    if not pairs_ms:
        return None
    sum_cand = sum(c for c, _ in pairs_ms)
    sum_ref = sum(r for _, r in pairs_ms)
    if sum_ref <= 0.0:
        return None
    return sum_cand / sum_ref


def compute_percentile(vals: list[float], pct: float) -> float | None:
    if not vals:
        return None
    s = sorted(vals)
    if len(s) == 1:
        return s[0]
    pos = (len(s) - 1) * (pct / 100.0)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return s[lo]
    frac = pos - lo
    return s[lo] * (1.0 - frac) + s[hi] * frac


def parse_bench_main_telemetry(line: str) -> dict[str, Any]:
    """Parse a 47-key `bench_main --full-telemetry` TSV line + derived invariants."""
    parts = line.rstrip("\r\n").split("\t")
    if len(parts) < 4:
        raise ValueError(f"Malformed bench_main telemetry line: {line!r}")
    int_set = frozenset(FULL_INT_TELEM_KEYS) | M2_ALIAS_INT_KEYS
    rec: dict[str, Any] = {
        "path": parts[0],
        "cnf": os.path.basename(parts[0]),
        "status": int(parts[1]),
        "ms": float(parts[2]),
    }
    for tok in parts[3:]:
        if "=" not in tok:
            continue
        k, v = tok.split("=", 1)
        if k in int_set:
            rec[k] = int(v)
        elif k == "k_ms":
            rec[k] = float(v)
        else:
            try:
                rec[k] = int(v)
            except ValueError:
                rec[k] = v

    missing = [
        k for k in FULL_INT_TELEM_KEYS
        if k not in rec and not (k in ("fwd_sub", "fwd_str") and "last_probe_ticks" in rec)
    ]
    if missing:
        raise ValueError(f"Telemetry line missing required keys {missing}: {line!r}")

    status = rec["status"]
    oom = rec["oom"]
    ext_cap = rec["ext_cap"]
    scr_cap = rec["scr_cap"]
    bve = rec["bve"]
    ms = max(rec["ms"], 0.001)
    rec["inproc_aborts"] = int(
        (oom != 0) or (status in (10, 20) and (ext_cap == 0 or scr_cap == 0))
    )
    rec["ms_per_1k_bve"] = (rec["ms"] / (bve / 1000.0)) if bve > 0 else None
    rec["ticks_per_ms"] = (rec["search_ticks"] / ms) if rec["search_ticks"] > 0 else None
    return rec


def parse_c1_stats(stdout: str, returncode: int, wall_ms: float, cnf_name: str) -> dict[str, Any]:
    """Parse upstream Kissat 4.0.4 (`kissat -n -s`) output into normalized comparable keys."""
    status = returncode if returncode in (10, 20, 0) else -1
    raw: dict[str, int] = {}
    for ln in stdout.splitlines():
        if not ln.startswith("c "):
            continue
        m = re.match(r"^c\s+([a-zA-Z0-9_]+)\s*:\s*(-?\d+)\b", ln)
        if m:
            raw[m.group(1)] = int(m.group(2))

    return {
        "cnf": os.path.basename(cnf_name),
        "status": status,
        "ms": wall_ms,
        "conflicts": raw.get("conflicts", 0),
        "decisions": raw.get("decisions", 0),
        "search_ticks": raw.get("search_ticks", 0),
        "restarts": raw.get("restarts", 0),
        "reductions": raw.get("reductions", 0),
        "switched": raw.get("switched", 0),
        "rephased": raw.get("rephased", 0),
        "probings": raw.get("probings", 0),
        "eliminations": raw.get("eliminations", 0),
        "viv": raw.get("vivified", 0),
        "subst": raw.get("substituted", 0),
        "cong": raw.get("congruent", 0),
        "sweep": raw.get("sweep_equivalences", 0) + raw.get("sweep_units", 0),
        "bve": raw.get("eliminated", 0),
        "bva": raw.get("factored", 0),
        "walks": raw.get("walks", 0),
        "backbone_comps": raw.get("backbone_computations", 0),
        "num_binary": raw.get("clauses_binary", 0),
        "num_irred": raw.get("clauses_irredundant", 0),
        "num_redundant": raw.get("clauses_redundant", 0),
        "raw": raw,
    }


def verify_c1_version(c1_bin: str) -> str:
    proc = subprocess.run(
        [c1_bin, "--version"],
        capture_output=True,
        text=True,
        timeout=5.0,
        check=False,
    )
    ver = proc.stdout.strip()
    if proc.returncode != 0 or ver != "4.0.4":
        raise RuntimeError(
            f"Expected upstream Kissat 4.0.4 at {c1_bin}, got rc={proc.returncode} version={ver!r}"
        )
    return ver


def build_c0_direct_binary(
    out_dir: Path = DEFAULT_BUILD_OUT_DIR,
    asan: bool = False,
    jobs: int = 8,
) -> Path:
    cmd = [
        "bash",
        str(ROOT / "bench/kissat/build_c0_direct.sh"),
        "--out-dir",
        str(out_dir),
        "-j",
        str(max(1, jobs)),
    ]
    if asan:
        cmd.append("--asan")
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=180.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"build_c0_direct.sh failed (asan={asan}, rc={proc.returncode}):\n"
            f"{proc.stderr}\n{proc.stdout}"
        )
    suffix = "_asan" if asan else ""
    bin_path = out_dir / f"bench_c0direct_fidelity{suffix}"
    if not bin_path.is_file():
        raise RuntimeError(f"Expected built binary at {bin_path}, not found")
    return bin_path


def _run_cand_once(
    cand_bin: str,
    cnf_path: Path,
    timeout_s: float,
    max_work_bytes: int = 512 * 1024 * 1024,
    force_init_mb: int | None = None,
    fuel: int = DEFAULT_FUEL,
) -> dict[str, Any]:
    cmd = [cand_bin, "--full-telemetry", "--adaptive-work"]
    if force_init_mb is not None:
        cmd.extend(["--force-init-mb", str(force_init_mb)])
    cmd.extend([str(max_work_bytes), str(fuel), str(cnf_path)])
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        return {
            "cnf": cnf_path.name,
            "status": -1,
            "ms": timeout_s * 1000.0,
            "wall_ms": timeout_s * 1000.0,
            "timed_out": True,
        }
    if proc.returncode != 0:
        raise RuntimeError(
            f"Candidate {cand_bin} failed on {cnf_path.name} (rc={proc.returncode}):\n"
            f"{proc.stderr}\n{proc.stdout}"
        )
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise RuntimeError(
            f"Expected 1 telemetry line from {cand_bin} on {cnf_path.name}, got {len(lines)}"
        )
    rec = parse_bench_main_telemetry(lines[0])
    rec["wall_ms"] = wall_ms
    rec["timed_out"] = False
    return rec


def _run_c1_once(c1_bin: str, cnf_path: Path, timeout_s: float) -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(
            [c1_bin, "-n", "-s", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        wall_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
        return {
            "cnf": cnf_path.name,
            "status": -1,
            "ms": timeout_s * 1000.0,
            "timed_out": True,
        }
    if proc.returncode not in (10, 20, 0):
        raise RuntimeError(
            f"Upstream C1 {c1_bin} failed on {cnf_path.name} (rc={proc.returncode}):\n"
            f"{proc.stderr}\n{proc.stdout}"
        )
    rec = parse_c1_stats(proc.stdout, proc.returncode, wall_ms, cnf_path.name)
    rec["timed_out"] = False
    return rec


def resolve_timing_scale(override: float | None = None) -> float:
    """Resolve and validate `KISSAT_FID_TIMING_SCALE` (default `1.0`, must be `>= 1.0`)."""
    if override is None:
        raw = os.environ.get("KISSAT_FID_TIMING_SCALE", "").strip()
        if not raw:
            return 1.0
        try:
            scale = float(raw)
        except ValueError as exc:
            raise ValueError(
                f"Invalid KISSAT_FID_TIMING_SCALE={raw!r}: expected float >= 1.0"
            ) from exc
    else:
        scale = float(override)
    if not math.isfinite(scale) or scale < 1.0:
        raise ValueError(
            f"Invalid KISSAT_FID_TIMING_SCALE={scale!r}: must be finite and >= 1.0"
        )
    return scale


def evaluate_tier1_sentinel_split(
    spec: dict[str, Any],
    telem: dict[str, Any],
    golden_entry: dict[str, Any] | None = None,
    c1_telem: dict[str, Any] | None = None,
    unretried_telem: dict[str, Any] | None = None,
    *,
    timing_scale: float | None = None,
) -> tuple[list[str], list[str]]:
    """Validate Tier-1 invariants, returning `(deterministic_errors, timing_errors)`."""
    sid = spec["id"]
    scale = resolve_timing_scale(timing_scale)
    det_errs: list[str] = []
    time_errs: list[str] = []

    if telem.get("timed_out") or telem["status"] == -1:
        return [f"{sid}: TIMEOUT after {telem.get('ms', 0.0):.1f} ms"], []

    exp_status = spec["expected_status"]
    if telem["status"] != exp_status:
        det_errs.append(f"{sid}: verdict status={telem['status']} != expected {exp_status}")

    if telem["inproc_aborts"] != 0:
        det_errs.append(
            f"{sid}: silent inprocessing abort detected "
            f"(oom={telem['oom']}, ext_cap={telem['ext_cap']}, scr_cap={telem['scr_cap']})"
        )

    w_init = telem["work_init_bytes"]
    w_final = telem["work_final_bytes"]
    if w_final < w_init:
        det_errs.append(f"{sid}: work_final_bytes={w_final} < work_init_bytes={w_init}")
    if w_final >= (16 << 20) and (telem["ext_cap"] <= 0 or telem["scr_cap"] <= 0):
        det_errs.append(
            f"{sid}: zero scratch/extend capacity at {w_final >> 20} MiB "
            f"(ext_cap={telem['ext_cap']}, scr_cap={telem['scr_cap']})"
        )
    if telem["wcap"] <= 0 or telem["arena_cap"] <= 0:
        det_errs.append(
            f"{sid}: zero watch/arena pool (wcap={telem['wcap']}, arena_cap={telem['arena_cap']})"
        )

    req_retries = spec.get("require_oom_retries")
    if req_retries is not None:
        if telem["oom_retries"] < req_retries:
            det_errs.append(
                f"{sid}: expected oom_retries >= {req_retries}, got {telem['oom_retries']} "
                "(silent OOM swallowing)"
            )
        if w_final <= w_init:
            det_errs.append(
                f"{sid}: expected OOM growth work_final_bytes ({w_final}) > work_init_bytes ({w_init})"
            )
    else:
        if telem["oom_retries"] != 0:
            det_errs.append(f"{sid}: unexpected oom_retries={telem['oom_retries']} on normal sizing")

    min_wi_mb = spec.get("min_work_init_mb")
    if min_wi_mb is not None and w_init < (min_wi_mb << 20):
        det_errs.append(
            f"{sid}: work_init_bytes={w_init >> 20} MiB < required {min_wi_mb} MiB "
            "(RC-1 workspace cap regression)"
        )
    max_wi_mb = spec.get("max_work_init_mb")
    if max_wi_mb is not None and w_init > (max_wi_mb << 20):
        det_errs.append(
            f"{sid}: work_init_bytes={w_init >> 20} MiB > max {max_wi_mb} MiB "
            "(small-CNF sizing regression)"
        )
    min_wf_mb = spec.get("min_work_final_mb")
    if min_wf_mb is not None and w_final < (min_wf_mb << 20):
        det_errs.append(f"{sid}: work_final_bytes={w_final >> 20} MiB < required {min_wf_mb} MiB")

    if "min_cnf_bytes" in spec and spec.get("bytes", 0) < spec["min_cnf_bytes"]:
        det_errs.append(f"{sid}: generated CNF size {spec.get('bytes')} < {spec['min_cnf_bytes']} B")
    if "max_cnf_bytes" in spec and spec.get("bytes", 0) > spec["max_cnf_bytes"]:
        det_errs.append(f"{sid}: generated CNF size {spec.get('bytes')} > {spec['max_cnf_bytes']} B")

    req_big = spec.get("require_bigbig")
    if req_big is not None:
        if telem["bigbig"] != req_big:
            det_errs.append(
                f"{sid}: bigbig={telem['bigbig']} != {req_big} "
                "(RC-2 99.0% vs 0.99% C14/UPBUG-1 classify threshold regression)"
            )
    elif spec.get("stats", {}).get("clauses", 0) < 100_000 and telem["bigbig"] != 0:
        det_errs.append(f"{sid}: unexpected bigbig={telem['bigbig']} on <100k-clause sentinel")

    if spec.get("require_compacted"):
        orig_vars = spec.get("stats", {}).get("vars", telem["max_vars"])
        if not (telem["cur_vars"] < telem["max_vars"] and telem["cur_vars"] < orig_vars):
            det_errs.append(
                f"{sid}: expected variable compaction cur_vars={telem['cur_vars']} < "
                f"orig_vars={orig_vars} (max_vars={telem['max_vars']})"
            )

    for k, want in (spec.get("exact_counters") or {}).items():
        if telem.get(k) != want:
            det_errs.append(f"{sid}: counter {k}={telem.get(k)} != required {want}")

    for k, lo in (spec.get("min_counters") or {}).items():
        if telem.get(k, 0) < lo:
            det_errs.append(f"{sid}: counter {k}={telem.get(k, 0)} < required minimum {lo}")

    max_bve_rate = spec.get("max_ms_per_1k_bve")
    if max_bve_rate is not None and telem.get("ms_per_1k_bve") is not None:
        scaled_bve_rate = float(max_bve_rate) * scale
        if telem["ms_per_1k_bve"] > scaled_bve_rate:
            time_errs.append(
                f"{sid}: ms_per_1k_bve={telem['ms_per_1k_bve']:.1f} > ceiling {scaled_bve_rate:.1f} "
                "(RC-4 O(occ) BVE score scan regression)"
            )

    if unretried_telem is not None:
        if unretried_telem.get("timed_out"):
            det_errs.append(f"{sid}: unretried reference run timed out")
        else:
            diffs = [
                f"{k}({telem[k]}!={unretried_telem[k]})"
                for k in UNRETRIED_PARITY_KEYS
                if telem.get(k) != unretried_telem.get(k)
            ]
            if diffs:
                det_errs.append(
                    f"{sid}: forced-OOM retry diverged from unretried run: {', '.join(diffs[:8])}"
                )

    if golden_entry is not None:
        g_telem = golden_entry["telem"]
        g_diffs = [
            f"{k}(got={telem.get(k)},golden={g_telem.get(k)})"
            for k in GOLDEN_EXACT_KEYS
            if k in g_telem and telem.get(k) != g_telem.get(k)
        ]
        if g_diffs:
            det_errs.append(
                f"{sid}: golden telemetry mismatch ({len(g_diffs)} keys): {', '.join(g_diffs[:8])}"
            )
        ref_ms = float(golden_entry.get("ref_ms", 0.0))
        if ref_ms > 0.0 and req_retries is None:
            wall_ceil = max(4.5 * ref_ms, ref_ms + 300.0) * scale
            if telem["ms"] > wall_ceil:
                time_errs.append(
                    f"{sid}: solve time {telem['ms']:.1f} ms exceeded complexity ceiling "
                    f"{wall_ceil:.1f} ms (ref_ms={ref_ms:.1f} ms)"
                )

    if c1_telem is not None:
        if c1_telem.get("timed_out") or c1_telem["status"] == -1:
            det_errs.append(f"{sid}: live upstream C1 timed out")
        else:
            if spec.get("allow_c1_divergence"):
                if telem.get("status") != c1_telem.get("status"):
                    det_errs.append(
                        f"{sid}: live C0 vs C1 status mismatch "
                        f"(c0={telem.get('status')},c1={c1_telem.get('status')})"
                    )
            else:
                c1_diffs = [
                    f"{k}(c0={telem.get(k)},c1={c1_telem.get(k)})"
                    for k in C1_COMPARABLE_KEYS
                    if telem.get(k) != c1_telem.get(k)
                ]
                if c1_diffs:
                    det_errs.append(
                        f"{sid}: live C0 vs C1 parity mismatch ({len(c1_diffs)} keys): "
                        f"{', '.join(c1_diffs[:8])}"
                    )
            if req_retries is None and c1_telem["ms"] >= 50.0:
                ratio = telem["ms"] / c1_telem["ms"]
                max_ratio = 2.5 * scale
                if ratio > max_ratio:
                    time_errs.append(
                        f"{sid}: live C0/C1 wall ratio {ratio:.2f}x > {max_ratio:.2f}x "
                        f"(c0={telem['ms']:.1f}ms, c1={c1_telem['ms']:.1f}ms)"
                    )

    return det_errs, time_errs


def evaluate_tier1_sentinel(
    spec: dict[str, Any],
    telem: dict[str, Any],
    golden_entry: dict[str, Any] | None = None,
    c1_telem: dict[str, Any] | None = None,
    unretried_telem: dict[str, Any] | None = None,
    *,
    timing_scale: float | None = None,
) -> list[str]:
    """Validate all Tier-1 anti-degradation invariants, golden parity, and live C1 parity."""
    det_errs, time_errs = evaluate_tier1_sentinel_split(
        spec,
        telem,
        golden_entry=golden_entry,
        c1_telem=c1_telem,
        unretried_telem=unretried_telem,
        timing_scale=timing_scale,
    )
    return det_errs + time_errs


def format_golden_json(doc: dict[str, Any]) -> str:
    """Format golden JSON compactly (< 25 KiB) with one readable block per sentinel."""
    lines = [
        "{",
        f'  "schema_version": {doc["schema_version"]},',
        f'  "kissat_ref_version": {json.dumps(doc["kissat_ref_version"])},',
        f'  "generator_sha256": {json.dumps(doc["generator_sha256"])},',
        '  "sentinels": {',
    ]
    items = list(doc["sentinels"].items())
    for idx, (sid, entry) in enumerate(items):
        comma = "," if idx + 1 < len(items) else ""
        payload = json.dumps(entry, separators=(",", ":"), sort_keys=True)
        lines.append(f"    {json.dumps(sid)}: {payload}{comma}")
    lines.extend(["  }", "}"])
    text = "\n".join(lines) + "\n"
    size_b = len(text.encode("utf-8"))
    if size_b >= MAX_GOLDEN_BYTES:
        raise ValueError(
            f"Golden JSON size {size_b} B exceeds 25 KiB cap ({MAX_GOLDEN_BYTES} B)"
        )
    return text


def run_tier1(
    cand_bin: str | None,
    c1_bin: str | None,
    hermetic: bool,
    asan_smoke: bool,
    update_golden: bool,
    golden_path: Path,
    jobs: int,
    timeout_s: float,
) -> tuple[int, dict[str, Any], str]:
    t_start = time.perf_counter()
    timing_scale = resolve_timing_scale()
    if update_golden:
        if not c1_bin:
            raise ValueError("--update-golden requires --c1 <kissat-4.0.4-binary>")
        hermetic = False

    if hermetic:
        c1_bin = None
    elif c1_bin is None:
        env_c1 = os.environ.get("KISSAT_REF_BIN") or os.environ.get("KISSAT_BIN")
        if env_c1 and Path(env_c1).is_file() and os.access(env_c1, os.X_OK):
            c1_bin = env_c1

    c1_ver: str | None = None
    if c1_bin is not None:
        c1_ver = verify_c1_version(c1_bin)

    if cand_bin is None:
        cand_bin = str(build_c0_direct_binary(jobs=jobs, asan=False))
    asan_bin: str | None = None
    if asan_smoke:
        asan_bin = str(build_c0_direct_binary(jobs=jobs, asan=True))

    cache_dir = gfs.default_cache_dir()
    manifest = gfs.generate_sentinels(cache_dir, use_cache=True)
    specs = manifest["sentinels"]

    golden_doc: dict[str, Any] | None = None
    if not update_golden:
        if not golden_path.is_file():
            raise FileNotFoundError(f"Missing golden JSON at {golden_path}")
        raw_bytes = golden_path.read_bytes()
        if len(raw_bytes) >= MAX_GOLDEN_BYTES:
            raise ValueError(
                f"Golden JSON {golden_path} ({len(raw_bytes)} B) exceeds 25 KiB limit"
            )
        golden_doc = json.loads(raw_bytes.decode("utf-8"))
        if golden_doc.get("generator_sha256") != manifest["generator_sha256"]:
            raise RuntimeError(
                f"Golden generator_sha256 ({golden_doc.get('generator_sha256')}) != "
                f"gen_fidelity_sentinels.py ({manifest['generator_sha256']}); "
                "run with --c1 <kissat-4.0.4> --update-golden"
            )

    def _exec_one(sp: dict[str, Any]) -> dict[str, Any]:
        cnf_p = cache_dir / sp["file"]
        max_wb = int(sp.get("max_work_mb", 512)) << 20
        f_mb = sp.get("force_init_mb")
        telem = _run_cand_once(
            cand_bin, cnf_p, timeout_s=timeout_s, max_work_bytes=max_wb, force_init_mb=f_mb
        )
        unretried = None
        if sp.get("require_unretried_parity"):
            unretried = _run_cand_once(
                cand_bin, cnf_p, timeout_s=timeout_s, max_work_bytes=max_wb, force_init_mb=None
            )
        c1_res = _run_c1_once(c1_bin, cnf_p, timeout_s=timeout_s) if c1_bin else None
        asan_err = None
        if asan_bin and sp["id"] in ASAN_SMOKE_IDS:
            try:
                a_res = _run_cand_once(
                    asan_bin,
                    cnf_p,
                    timeout_s=max(timeout_s * 3.0, 15.0),
                    max_work_bytes=max_wb,
                    force_init_mb=f_mb,
                )
                if a_res.get("timed_out") or a_res["status"] != sp["expected_status"]:
                    asan_err = f"{sp['id']}: ASan smoke status={a_res.get('status')}"
            except Exception as exc:  # noqa: BLE001
                asan_err = f"{sp['id']}: ASan+UBSan failure: {exc}"
        return {
            "spec": sp,
            "telem": telem,
            "unretried": unretried,
            "c1": c1_res,
            "asan_err": asan_err,
        }

    workers = max(1, min(jobs, len(specs)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        outcomes = list(ex.map(_exec_one, specs))

    all_errors: list[str] = []
    retry_notes: list[str] = []
    per_sentinel: list[dict[str, Any]] = []
    live_pairs_40ms: list[tuple[float, float]] = []

    for idx, item in enumerate(outcomes):
        sp = item["spec"]
        sid = sp["id"]
        telem = item["telem"]
        c1_res = item["c1"]
        g_entry = None if golden_doc is None else golden_doc.get("sentinels", {}).get(sid)
        missing_golden_err = (
            [f"{sid}: missing entry in {golden_path.name}"]
            if (not update_golden and g_entry is None)
            else []
        )
        det_errs, time_errs = evaluate_tier1_sentinel_split(
            sp,
            telem,
            golden_entry=g_entry,
            c1_telem=c1_res,
            unretried_telem=item["unretried"],
            timing_scale=timing_scale,
        )
        det_errs = [*missing_golden_err, *det_errs]
        if item["asan_err"]:
            det_errs.append(item["asan_err"])

        retried = False
        if not det_errs and time_errs:
            # Retry timing-only contention failures once sequentially outside the worker pool.
            retried = True
            first_time_errs = list(time_errs)
            item = _exec_one(sp)
            outcomes[idx] = item
            telem = item["telem"]
            c1_res = item["c1"]
            det_errs, time_errs = evaluate_tier1_sentinel_split(
                sp,
                telem,
                golden_entry=g_entry,
                c1_telem=c1_res,
                unretried_telem=item["unretried"],
                timing_scale=timing_scale,
            )
            det_errs = [*missing_golden_err, *det_errs]
            if item["asan_err"]:
                det_errs.append(item["asan_err"])
            if not det_errs and not time_errs:
                note = (
                    f"[retry-ok] {sid}: passed sequential retry after initial contention "
                    f"({'; '.join(first_time_errs)}; retry_ms={float(telem.get('ms', 0.0)):.1f})"
                )
                retry_notes.append(note)
                print(note, file=sys.stderr)

        errs = [*det_errs, *time_errs]
        all_errors.extend(errs)
        if (
            c1_res is not None
            and not c1_res.get("timed_out")
            and sp.get("require_oom_retries") is None
            and c1_res["ms"] >= 40.0
        ):
            live_pairs_40ms.append((telem["ms"], c1_res["ms"]))
        per_sentinel.append({
            "id": sid,
            "name": sp["name"],
            "ok": len(errs) == 0,
            "retried": retried,
            "status": telem.get("status"),
            "ms": round(float(telem.get("ms", 0.0)), 3),
            "c1_ms": round(float(c1_res["ms"]), 3) if c1_res else None,
            "conflicts": telem.get("conflicts"),
            "search_ticks": telem.get("search_ticks"),
            "decisions": telem.get("decisions"),
            "work_init_mb": telem.get("work_init_bytes", 0) >> 20,
            "work_final_mb": telem.get("work_final_bytes", 0) >> 20,
            "oom_retries": telem.get("oom_retries"),
            "bigbig": telem.get("bigbig"),
            "errors": errs,
        })

    live_w_gm = compute_w_gm(live_pairs_40ms, floor_ms=40.0)
    max_live_w_gm = 1.25 * timing_scale
    if c1_bin is not None and live_w_gm is not None and live_w_gm > max_live_w_gm:
        all_errors.append(
            f"live C0/C1 W-GM ({live_w_gm:.3f}x) exceeded {max_live_w_gm:.3f}x ceiling across >=40ms sentinels"
        )

    if update_golden:
        if all_errors:
            raise RuntimeError(
                "Refusing --update-golden due to live C0/C1 or invariant errors:\n  "
                + "\n  ".join(all_errors)
            )
        assert c1_ver == "4.0.4"
        new_sentinels: dict[str, Any] = {}
        for item in outcomes:
            sp = item["spec"]
            telem = item["telem"]
            c1_res = item["c1"]
            assert c1_res is not None
            new_sentinels[sp["id"]] = {
                "name": sp["name"],
                "ref_ms": round(max(float(telem["ms"]), float(c1_res["ms"])), 2),
                "telem": {k: int(telem[k]) for k in GOLDEN_EXACT_KEYS},
            }
        new_doc = {
            "schema_version": 1,
            "kissat_ref_version": c1_ver,
            "generator_sha256": manifest["generator_sha256"],
            "sentinels": new_sentinels,
        }
        golden_txt = format_golden_json(new_doc)
        golden_path.write_text(golden_txt, encoding="utf-8")

    wall_s = time.perf_counter() - t_start
    passed_n = sum(1 for r in per_sentinel if r["ok"])
    ok = len(all_errors) == 0
    mode_desc = "live-c1+golden" if (c1_bin and not update_golden) else (
        "update-golden(c1=4.0.4)" if update_golden else "hermetic-golden"
    )
    if asan_smoke:
        mode_desc += "+asan-smoke"

    report = {
        "tier": 1,
        "ok": ok,
        "mode": mode_desc,
        "wall_s": round(wall_s, 3),
        "timing_scale": timing_scale,
        "passed": passed_n,
        "total": len(per_sentinel),
        "live_w_gm_40ms": round(live_w_gm, 4) if live_w_gm is not None else None,
        "retry_notes": retry_notes,
        "errors": all_errors,
        "sentinels": per_sentinel,
    }
    md_lines = [
        f"# Kissat Tier-1 Fidelity Gate ({'PASS' if ok else 'FAIL'})",
        "",
        f"- Mode: `{mode_desc}`",
        f"- Sentinels: `{passed_n} / {len(per_sentinel)}` passed in `{wall_s:.2f} s`",
    ]
    if live_w_gm is not None:
        md_lines.append(f"- Live C0/C1 W-GM (`>= 40 ms`): `{live_w_gm:.4f}x`")
    if retry_notes:
        md_lines.extend(["", "## Contention Retries", ""])
        md_lines.extend(f"- {note}" for note in retry_notes)
    if all_errors:
        md_lines.extend(["", "## Failures", ""])
        md_lines.extend(f"- {e}" for e in all_errors)
    md = "\n".join(md_lines)
    return (0 if ok else 1), report, md


def evaluate_tier2_results(
    manifest_cnfs: list[dict[str, Any]],
    cand_by_id: dict[str, dict[str, Any]],
    c1_by_id: dict[str, dict[str, Any]],
    ratio_alert: float = 1.05,
    min_lockstep_rate: float = 0.95,
) -> dict[str, Any]:
    """Evaluate Tier-2 72-CNF hard fails, per-bucket W-GM/W-AM alerts, and lockstep escalation."""
    hard_errors: list[str] = []
    ratio_alerts: list[str] = []
    bucket_Order = ("<0.5s", "0.5-2s", "2-5s", "5-15s")
    bucket_pairs: dict[str, list[tuple[float, float]]] = {b: [] for b in bucket_Order}
    bucket_ratios: dict[str, list[float]] = {b: [] for b in bucket_Order}
    bucket_counts: dict[str, dict[str, int]] = {
        b: {"total": 0, "c1_solved": 0, "c0_solved": 0, "c1_only": 0, "lockstep": 0}
        for b in bucket_Order
    }

    canary_c1_only: list[str] = []
    overall_c1_only: list[str] = []
    common_solved = 0
    exact_lockstep = 0
    diverged_candidates: list[dict[str, Any]] = []

    for item in manifest_cnfs:
        cid = item["id"]
        bkt = item["bucket"]
        exp_st = 10 if item["verdict"] == "sat" else 20
        r0 = cand_by_id[cid]
        r1 = c1_by_id[cid]
        bc = bucket_counts[bkt]
        bc["total"] += 1

        st0 = r0["status"]
        st1 = r1["status"]
        s0_ok = st0 in (10, 20) and not r0.get("timed_out", False)
        s1_ok = st1 in (10, 20) and not r1.get("timed_out", False)

        if s0_ok and st0 != exp_st:
            hard_errors.append(f"{cid}: C0 verdict {st0} != expected {exp_st}")
        if s1_ok and st1 != exp_st:
            hard_errors.append(f"{cid}: C1 verdict {st1} != expected {exp_st}")
        if s0_ok and s1_ok and st0 != st1:
            hard_errors.append(f"{cid}: C0/C1 verdict disagreement ({st0} != {st1})")
        if r0.get("inproc_aborts", 0) != 0:
            hard_errors.append(
                f"{cid}: silent inprocessing abort "
                f"(oom={r0.get('oom')}, ext_cap={r0.get('ext_cap')}, scr_cap={r0.get('scr_cap')})"
            )

        if s1_ok:
            bc["c1_solved"] += 1
        if s0_ok:
            bc["c0_solved"] += 1

        if s1_ok and not s0_ok:
            bc["c1_only"] += 1
            overall_c1_only.append(cid)
            if item.get("is_canary"):
                canary_c1_only.append(cid)
            diverged_candidates.append({
                "id": cid,
                "cnf_path": r0.get("cnf_path"),
                "severity": 1000.0,
                "cfl_delta": 10**9,
                "reason": "C1-only timeout",
            })
        elif s0_ok and s1_ok:
            common_solved += 1
            m0 = float(r0["ms"])
            m1 = float(r1["ms"])
            bucket_pairs[bkt].append((m0, m1))
            ratio = max(DEFAULT_GM_FLOOR_MS, m0) / max(DEFAULT_GM_FLOOR_MS, m1)
            bucket_ratios[bkt].append(ratio)
            is_ls = (
                r0.get("conflicts") == r1.get("conflicts")
                and r0.get("search_ticks") == r1.get("search_ticks")
            )
            if is_ls:
                exact_lockstep += 1
                bc["lockstep"] += 1
            else:
                cfl_d = abs(int(r0.get("conflicts", 0)) - int(r1.get("conflicts", 0)))
                diverged_candidates.append({
                    "id": cid,
                    "cnf_path": r0.get("cnf_path"),
                    "severity": ratio,
                    "cfl_delta": cfl_d,
                    "reason": (
                        f"cfl {r0.get('conflicts')} vs {r1.get('conflicts')}, "
                        f"ratio {ratio:.2f}x"
                    ),
                })

    if canary_c1_only:
        hard_errors.append(
            f"lost {len(canary_c1_only)} historical canary CNF(s) (C1-only > 0): "
            + ", ".join(canary_c1_only)
        )
    if len(overall_c1_only) > 1:
        hard_errors.append(
            f"overall Tier-2 C1-only={len(overall_c1_only)} > 1: " + ", ".join(overall_c1_only)
        )

    bucket_summaries: dict[str, dict[str, Any]] = {}
    for bkt in bucket_Order:
        pairs = bucket_pairs[bkt]
        w_gm = compute_w_gm(pairs)
        w_am = compute_w_am(pairs)
        p90 = compute_percentile(bucket_ratios[bkt], 90.0)
        bc = bucket_counts[bkt]
        bucket_summaries[bkt] = {
            **bc,
            "n_mut": len(pairs),
            "w_gm": round(w_gm, 4) if w_gm is not None else None,
            "w_am": round(w_am, 4) if w_am is not None else None,
            "p90": round(p90, 4) if p90 is not None else None,
        }
        if w_gm is not None and w_gm > ratio_alert:
            ratio_alerts.append(f"bucket {bkt} C0/C1 W-GM={w_gm:.4f}x > {ratio_alert:.2f}x")
        if w_am is not None and w_am > ratio_alert:
            ratio_alerts.append(f"bucket {bkt} C0/C1 W-AM={w_am:.4f}x > {ratio_alert:.2f}x")

    lockstep_rate = (exact_lockstep / common_solved) if common_solved > 0 else 1.0
    if common_solved > 0 and lockstep_rate < min_lockstep_rate:
        ratio_alerts.append(
            f"exact lockstep rate {exact_lockstep}/{common_solved} ({lockstep_rate:.1%}) < "
            f"{min_lockstep_rate:.1%}"
        )

    diverged_candidates.sort(key=lambda d: (d["severity"], d["cfl_delta"]), reverse=True)
    top3 = diverged_candidates[:3]

    return {
        "hard_errors": hard_errors,
        "ratio_alerts": ratio_alerts,
        "common_solved": common_solved,
        "exact_lockstep": exact_lockstep,
        "lockstep_rate": round(lockstep_rate, 4),
        "canary_c1_only": canary_c1_only,
        "overall_c1_only": overall_c1_only,
        "buckets": bucket_summaries,
        "top_diverged": top3,
    }


def _invoke_lockstep_escalation(
    top_diverged: list[dict[str, Any]],
    c1_bin: str | None = None,
) -> list[dict[str, Any]]:
    cnf_paths = [str(d["cnf_path"]) for d in top_diverged if d.get("cnf_path")]
    if not cnf_paths:
        return []
    with tempfile.TemporaryDirectory(prefix="tier2-lockstep-") as td:
        out_json = Path(td) / "lockstep_diag.json"
        cmd = [
            sys.executable,
            "-B",
            str(ROOT / "scripts/perf/kissat_lockstep_diff.py"),
            "--work-bytes",
            str(512 * 1024 * 1024),
            "--max-events",
            "2000000",
            "--timeout",
            "45",
            "--out-json",
            str(out_json),
        ]
        if c1_bin:
            cand_src = Path(c1_bin).resolve().parent.parent / "src"
            if (cand_src / "internal.h").is_file():
                cmd.extend(["--ref-src-dir", str(cand_src)])
        for cp in cnf_paths:
            cmd.extend(["--cnf", cp])
        proc = subprocess.run(
            cmd,
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=240.0,
            check=False,
        )
        if proc.returncode != 0 or not out_json.is_file():
            return [{
                "error": f"kissat_lockstep_diff.py failed (rc={proc.returncode}): {proc.stderr[-400:]}"
            }]
        payload = json.loads(out_json.read_text(encoding="utf-8"))
        summaries: list[dict[str, Any]] = []
        for r in payload.get("results", []):
            summaries.append({
                "cnf": r.get("cnf"),
                "lockstep": r.get("lockstep"),
                "root_cause_class": r.get("root_cause_class"),
                "first_div_seq": r.get("first_div_seq"),
                "ev": r.get("ev"),
                "cfl": r.get("cfl"),
                "ticks": r.get("ticks"),
                "diff_fields": r.get("diff_fields"),
            })
        return summaries


def _resolve_suite_a_cnf(suite_dir: Path, cid: str) -> Path:
    for sub in (suite_dir / "cnfs", suite_dir):
        cand = sub / (cid if cid.endswith(".cnf") else f"{cid}.cnf")
        if cand.is_file():
            return cand
    raise FileNotFoundError(f"Suite A CNF {cid!r} not found under {suite_dir}")


def run_tier2(
    cand_bin: str | None,
    c1_bin: str,
    suite_a_dir: Path,
    manifest_path: Path,
    jobs: int,
    timeout_s: float,
    ratio_alert: float,
    auto_lockstep: bool,
    warn_only: bool,
) -> tuple[int, dict[str, Any], str]:
    t_start = time.perf_counter()
    if cand_bin is None:
        cand_bin = str(build_c0_direct_binary(jobs=jobs, asan=False))

    raw_m = manifest_path.read_bytes()
    if len(raw_m) >= MAX_MANIFEST_BYTES:
        raise ValueError(
            f"Tier-2 manifest {manifest_path} ({len(raw_m)} B) exceeds 12 KiB limit"
        )
    manifest = json.loads(raw_m.decode("utf-8"))
    cnfs = manifest["cnfs"]
    resolved: dict[str, Path] = {item["id"]: _resolve_suite_a_cnf(suite_a_dir, item["id"]) for item in cnfs}

    def _worker(idx_item: tuple[int, dict[str, Any]]) -> tuple[str, dict[str, Any], dict[str, Any]]:
        idx, item = idx_item
        cid = item["id"]
        cpath = resolved[cid]
        max_wb = 2048 * 1024 * 1024
        if idx % 2 == 0:
            r1 = _run_c1_once(c1_bin, cpath, timeout_s=timeout_s)
            r0 = _run_cand_once(cand_bin, cpath, timeout_s=timeout_s, max_work_bytes=max_wb)
        else:
            r0 = _run_cand_once(cand_bin, cpath, timeout_s=timeout_s, max_work_bytes=max_wb)
            r1 = _run_c1_once(c1_bin, cpath, timeout_s=timeout_s)
        r0["cnf_path"] = str(cpath)
        return cid, r0, r1

    workers = max(1, min(jobs, len(cnfs)))
    cand_by_id: dict[str, dict[str, Any]] = {}
    c1_by_id: dict[str, dict[str, Any]] = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for cid, r0, r1 in ex.map(_worker, enumerate(cnfs)):
            cand_by_id[cid] = r0
            c1_by_id[cid] = r1

    eval_res = evaluate_tier2_results(
        cnfs, cand_by_id, c1_by_id, ratio_alert=ratio_alert
    )
    escalations: list[dict[str, Any]] = []
    if auto_lockstep and eval_res["top_diverged"]:
        escalations = _invoke_lockstep_escalation(eval_res["top_diverged"], c1_bin=c1_bin)

    hard_fail = len(eval_res["hard_errors"]) > 0
    alert_fail = (len(eval_res["ratio_alerts"]) > 0) and (not warn_only)
    ok = (not hard_fail) and (not alert_fail)
    wall_s = time.perf_counter() - t_start

    report = {
        "tier": 2,
        "ok": ok,
        "wall_s": round(wall_s, 2),
        "total_cnfs": len(cnfs),
        **eval_res,
        "lockstep_escalations": escalations,
    }
    md_lines = [
        f"# Kissat Tier-2 Suite A Sentinel ({'PASS' if ok else 'FAIL'})",
        "",
        f"- Wall time: `{wall_s:.1f} s` across `{len(cnfs)}` CNFs (`timeout={timeout_s}s`, `-j {workers}`)",
        f"- Exact lockstep: `{eval_res['exact_lockstep']} / {eval_res['common_solved']}` "
        f"(`{eval_res['lockstep_rate']:.1%}`)",
        "",
        "| Bucket | N | C1 Solved | C0 Solved | C1-only | C0/C1 W-GM | C0/C1 W-AM | C0/C1 p90 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for bkt, bs in eval_res["buckets"].items():
        wgm_s = f"{bs['w_gm']:.4f}x" if bs["w_gm"] is not None else "-"
        wam_s = f"{bs['w_am']:.4f}x" if bs["w_am"] is not None else "-"
        p90_s = f"{bs['p90']:.4f}x" if bs["p90"] is not None else "-"
        md_lines.append(
            f"| `{bkt}` | {bs['total']} | {bs['c1_solved']} | {bs['c0_solved']} | "
            f"{bs['c1_only']} | {wgm_s} | {wam_s} | {p90_s} |"
        )
    if eval_res["hard_errors"]:
        md_lines.extend(["", "## Hard Gate Failures", ""])
        md_lines.extend(f"- {e}" for e in eval_res["hard_errors"])
    if eval_res["ratio_alerts"]:
        md_lines.extend(["", "## Ratio & Lockstep Alerts", ""])
        md_lines.extend(f"- {a}" for a in eval_res["ratio_alerts"])
    if escalations:
        md_lines.extend(["", "## Auto-Lockstep First-Divergence Pinpoint", ""])
        for esc in escalations:
            if "error" in esc:
                md_lines.append(f"- {esc['error']}")
            else:
                md_lines.append(
                    f"- `{esc['cnf']}`: `{esc['root_cause_class']}` @ seq=`{esc['first_div_seq']}` "
                    f"(ev=`{esc['ev']}`, cfl=`{esc['cfl']}`, ticks=`{esc['ticks']}`)"
                )
    return (0 if ok else 1), report, "\n".join(md_lines)


def _read_survival_csv(path: Path) -> tuple[dict[str, str], list[dict[str, str]]]:
    raw_bytes = path.read_bytes()
    text = (
        lzma.decompress(raw_bytes).decode("utf-8")
        if path.name.endswith(".xz")
        else raw_bytes.decode("utf-8")
    )
    meta: dict[str, str] = {}
    csv_lines: list[str] = []
    for ln in text.splitlines():
        if ln.startswith("#"):
            m = re.match(r"^#\s*([A-Za-z0-9_]+)\s*:\s*(.*)$", ln)
            if m:
                meta[m.group(1)] = m.group(2).strip()
        elif ln.strip():
            csv_lines.append(ln)
    rows = list(csv.DictReader(csv_lines))
    return meta, rows


def _parse_opt_ms(raw: str | None, timeout_ms: float) -> float | None:
    if raw is None:
        return None
    s = raw.strip()
    if not s:
        return None
    val = float(s)
    if not math.isfinite(val) or val <= 0.0 or val > timeout_ms + 1e-3:
        return None
    return val


def evaluate_tier3_survival(
    survival_path: Path,
    prev_survival_path: Path | None = None,
) -> dict[str, Any]:
    """Evaluate Section 5 dual-arch (Zen 5 & Neoverse-V2) survival.csv.xz release gates."""
    meta, rows = _read_survival_csv(survival_path)
    if not rows:
        raise ValueError(f"Empty survival dataset: {survival_path}")
    timeout_s = float(meta.get("timeout_s", "30"))
    timeout_ms = timeout_s * 1000.0

    prev_by_id: dict[str, dict[str, str]] = {}
    if prev_survival_path is not None:
        _, prev_rows = _read_survival_csv(prev_survival_path)
        prev_by_id = {r["id"]: r for r in prev_rows}

    errors: list[str] = []
    warnings: list[str] = []
    arch_reports: dict[str, Any] = {}

    for row in rows:
        v = (row.get("verdict") or "").strip().lower()
        if v not in ("sat", "unsat", "unknown"):
            errors.append(f"{row.get('id')}: invalid verdict {v!r} in survival dataset")

    for arch, gate_cfg in TIER3_GATES.items():
        c1_col = f"{arch}_c1_ms"
        c0_col = f"{arch}_c0direct_ms"
        c4_col = f"{arch}_c4_ms"
        if c1_col not in rows[0] or c0_col not in rows[0]:
            continue
        has_c4 = c4_col in rows[0]

        all_c0_c1: list[tuple[float, float]] = []
        all_c4_c0: list[tuple[float, float]] = []
        c1_solved = 0
        c0_solved = 0
        c4_solved = 0
        c1_only_ids: list[str] = []
        ratchet_regressions: list[str] = []

        bkt_pairs: dict[str, list[tuple[float, float]]] = {b: [] for b, _, _ in TIER3_BUCKETS}
        bkt_ratios: dict[str, list[float]] = {b: [] for b, _, _ in TIER3_BUCKETS}
        bkt_c1_only: dict[str, int] = {b: 0 for b, _, _ in TIER3_BUCKETS}
        bkt_n: dict[str, int] = {b: 0 for b, _, _ in TIER3_BUCKETS}

        for row in rows:
            rid = row["id"]
            t_c1 = _parse_opt_ms(row.get(c1_col), timeout_ms)
            t_c0 = _parse_opt_ms(row.get(c0_col), timeout_ms)
            t_c4 = _parse_opt_ms(row.get(c4_col), timeout_ms) if has_c4 else None
            v = (row.get("verdict") or "").strip().lower()
            if (t_c1 is not None or t_c0 is not None or t_c4 is not None) and v == "unknown":
                errors.append(f"{arch}:{rid}: solved timestamp present on unknown verdict row")

            if t_c1 is not None:
                c1_solved += 1
            if t_c0 is not None:
                c0_solved += 1
            if t_c4 is not None:
                c4_solved += 1
            if t_c0 is not None and t_c4 is not None:
                all_c4_c0.append((t_c4, t_c0))

            if prev_by_id and rid in prev_by_id:
                prev_c0 = _parse_opt_ms(prev_by_id[rid].get(c0_col), timeout_ms)
                if prev_c0 is not None and prev_c0 < 5000.0 and t_c0 is None:
                    ratchet_regressions.append(f"{rid}({prev_c0:.0f}ms->TO)")

            if t_c1 is None:
                continue

            bkt_name = "15-30s"
            for bn, lo, hi in TIER3_BUCKETS:
                if lo <= t_c1 < hi or (bn == "15-30s" and t_c1 <= timeout_ms + 1e-3):
                    bkt_name = bn
                    break
            bkt_n[bkt_name] += 1

            if t_c0 is None:
                c1_only_ids.append(rid)
                bkt_c1_only[bkt_name] += 1
            else:
                all_c0_c1.append((t_c0, t_c1))
                bkt_pairs[bkt_name].append((t_c0, t_c1))
                bkt_ratios[bkt_name].append(
                    max(DEFAULT_GM_FLOOR_MS, t_c0) / max(DEFAULT_GM_FLOOR_MS, t_c1)
                )

        w_gm = compute_w_gm(all_c0_c1)
        w_am = compute_w_am(all_c0_c1)
        c4_c0_w_gm = compute_w_gm(all_c4_c0) if has_c4 else None

        if len(c1_only_ids) > gate_cfg["max_c1_only"]:
            errors.append(
                f"{arch}: overall C1-only={len(c1_only_ids)} > {gate_cfg['max_c1_only']}"
            )
        elif len(c1_only_ids) > gate_cfg["warn_c1_only"]:
            warnings.append(
                f"{arch}: overall C1-only={len(c1_only_ids)} > target {gate_cfg['warn_c1_only']}"
            )

        if w_am is not None and w_am > gate_cfg["max_w_am"]:
            errors.append(
                f"{arch}: overall C0/C1 W-AM={w_am:.4f}x > {gate_cfg['max_w_am']:.2f}x"
            )
        if w_gm is not None and w_gm > gate_cfg["max_w_gm"]:
            errors.append(
                f"{arch}: overall C0/C1 W-GM={w_gm:.4f}x > {gate_cfg['max_w_gm']:.2f}x"
            )
        if c4_c0_w_gm is not None and c4_c0_w_gm > gate_cfg["max_c4_c0_w_gm"]:
            errors.append(
                f"{arch}: overall C4/C0 W-GM={c4_c0_w_gm:.4f}x > {gate_cfg['max_c4_c0_w_gm']:.2f}x"
            )
        if ratchet_regressions:
            errors.append(
                f"{arch}: {len(ratchet_regressions)} historical <5s->TO regression(s): "
                + ", ".join(ratchet_regressions[:8])
            )

        bkt_out: dict[str, Any] = {}
        for bn, _, _ in TIER3_BUCKETS:
            bg = gate_cfg["buckets"][bn]
            bw_gm = compute_w_gm(bkt_pairs[bn])
            bw_am = compute_w_am(bkt_pairs[bn])
            bp90 = compute_percentile(bkt_ratios[bn], 90.0)
            c1o = bkt_c1_only[bn]
            if c1o > bg["max_c1_only"]:
                errors.append(f"{arch} [{bn}]: C1-only={c1o} > {bg['max_c1_only']}")
            if bw_am is not None and bw_am > bg["max_w_am"]:
                errors.append(f"{arch} [{bn}]: C0/C1 W-AM={bw_am:.4f}x > {bg['max_w_am']:.2f}x")
            if bg["max_p90"] is not None and bp90 is not None and bp90 > bg["max_p90"]:
                errors.append(f"{arch} [{bn}]: C0/C1 p90={bp90:.4f}x > {bg['max_p90']:.2f}x")
            bkt_out[bn] = {
                "n_c1": bkt_n[bn],
                "n_mut": len(bkt_pairs[bn]),
                "c1_only": c1o,
                "w_gm": round(bw_gm, 4) if bw_gm is not None else None,
                "w_am": round(bw_am, 4) if bw_am is not None else None,
                "p90": round(bp90, 4) if bp90 is not None else None,
            }

        arch_reports[arch] = {
            "n_total": len(rows),
            "c1_solved": c1_solved,
            "c0_solved": c0_solved,
            "c4_solved": c4_solved if has_c4 else None,
            "c1_only": len(c1_only_ids),
            "c0_c1_w_gm": round(w_gm, 4) if w_gm is not None else None,
            "c0_c1_w_am": round(w_am, 4) if w_am is not None else None,
            "c4_c0_w_gm": round(c4_c0_w_gm, 4) if c4_c0_w_gm is not None else None,
            "ratchet_regressions": ratchet_regressions,
            "buckets": bkt_out,
        }

    if not arch_reports:
        raise ValueError(f"No x64/arm64 c1+c0direct columns found in {survival_path}")

    ok = len(errors) == 0
    return {
        "tier": 3,
        "ok": ok,
        "run_tag": meta.get("run_tag", ""),
        "commit": meta.get("commit", ""),
        "timeout_s": timeout_s,
        "arches": arch_reports,
        "warnings": warnings,
        "errors": errors,
    }


def run_tier3_gate(
    survival_path: Path, prev_survival_path: Path | None
) -> tuple[int, dict[str, Any], str]:
    report = evaluate_tier3_survival(survival_path, prev_survival_path=prev_survival_path)
    ok = report["ok"]
    md_lines = [
        f"# Kissat Tier-3 Dual-Arch Release Gate ({'PASS' if ok else 'FAIL'})",
        "",
        f"- Dataset: `{survival_path.name}` (run_tag=`{report['run_tag']}`, commit=`{report['commit']}`)",
    ]
    for arch, ar in report["arches"].items():
        cpu_lbl = "AMD EPYC Zen 5" if arch == "x64" else "Arm Neoverse-V2"
        md_lines.extend([
            "",
            f"## {arch} ({cpu_lbl})",
            f"- Solved: C1=`{ar['c1_solved']}`, C0-direct=`{ar['c0_solved']}`, "
            f"C4=`{ar['c4_solved']}`, C1-only=`{ar['c1_only']}`",
            f"- Overall ratios: C0/C1 W-GM=`{ar['c0_c1_w_gm']}x`, "
            f"C0/C1 W-AM=`{ar['c0_c1_w_am']}x`, C4/C0 W-GM=`{ar['c4_c0_w_gm']}x`",
            "",
            "| Bucket | C1 N | C1-only | C0/C1 W-GM | C0/C1 W-AM | C0/C1 p90 |",
            "|---|---:|---:|---:|---:|---:|",
        ])
        for bn, bs in ar["buckets"].items():
            md_lines.append(
                f"| `{bn}` | {bs['n_c1']} | {bs['c1_only']} | "
                f"{bs['w_gm']}x | {bs['w_am']}x | {bs['p90']}x |"
            )
    if report["warnings"]:
        md_lines.extend(["", "## Warnings", ""])
        md_lines.extend(f"- {w}" for w in report["warnings"])
    if report["errors"]:
        md_lines.extend(["", "## Gate Violations", ""])
        md_lines.extend(f"- {e}" for e in report["errors"])
    return (0 if ok else 1), report, "\n".join(md_lines)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="3-Tier Kissat Fidelity & Anti-Degradation CI Runner."
    )
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--tier1", action="store_true", help="Run Tier-1 22-sentinel gate (<20s)")
    mode.add_argument("--tier2", action="store_true", help="Run Tier-2 72-CNF Suite A sentinel")
    mode.add_argument(
        "--tier3-gate",
        metavar="SURVIVAL_CSV_XZ",
        default=None,
        help="Evaluate Tier-3 dual-arch release gate on survival.csv.xz",
    )

    ap.add_argument("--cand", default=None, help="Candidate C0-direct bench_main binary path")
    ap.add_argument("--c1", default=None, help="Upstream Kissat 4.0.4 reference binary path")
    ap.add_argument("--hermetic", action="store_true", help="Tier-1 hermetic golden-only mode")
    ap.add_argument("--asan-smoke", action="store_true", help="Tier-1 ASan+UBSan smoke execution")
    ap.add_argument(
        "--update-golden",
        action="store_true",
        help="Update fidelity_sentinel_golden.json against verified Kissat 4.0.4 (--c1)",
    )
    ap.add_argument("--golden", default=str(DEFAULT_GOLDEN_PATH), help="Tier-1 golden JSON path")

    ap.add_argument(
        "--suite-a-dir",
        default=os.environ.get("SUITE_A_DIR"),
        help="Suite A CNF directory for --tier2",
    )
    ap.add_argument(
        "--manifest",
        default=str(DEFAULT_TIER2_MANIFEST),
        help="Tier-2 72-CNF manifest JSON path",
    )
    ap.add_argument("--ratio-alert", type=float, default=1.05, help="Tier-2 bucket W-GM/W-AM cap")
    ap.add_argument(
        "--auto-lockstep",
        dest="auto_lockstep",
        action="store_true",
        default=True,
        help="Auto-run kissat_lockstep_diff.py on top 3 diverged CNFs in Tier 2 (default)",
    )
    ap.add_argument(
        "--no-auto-lockstep",
        dest="auto_lockstep",
        action="store_false",
        help="Disable auto-lockstep escalation in Tier 2",
    )
    ap.add_argument("--warn-only", action="store_true", help="Do not fail Tier 2 on ratio alerts")
    ap.add_argument(
        "--prev-survival",
        default=None,
        help="Previous survival.csv.xz for Tier-3 <5s->TO historical ratchet",
    )

    ap.add_argument("-j", "--jobs", type=int, default=None, help="Parallel worker count")
    ap.add_argument("--timeout", type=float, default=None, help="Per-CNF timeout in seconds")
    ap.add_argument("--out-json", default=None, help="Write JSON report to path")
    ap.add_argument("--out-md", default=None, help="Write Markdown report to path")
    return ap


def main(argv: list[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    if args.tier1:
        rc, report, md = run_tier1(
            cand_bin=args.cand,
            c1_bin=args.c1,
            hermetic=args.hermetic,
            asan_smoke=args.asan_smoke,
            update_golden=args.update_golden,
            golden_path=Path(args.golden),
            jobs=args.jobs or 8,
            timeout_s=args.timeout or 5.0,
        )
    elif args.tier2:
        c1_bin = args.c1 or os.environ.get("KISSAT_REF_BIN") or os.environ.get("KISSAT_BIN")
        if not c1_bin:
            ap.error("--tier2 requires --c1 <kissat-4.0.4> (or $KISSAT_REF_BIN)")
        if not args.suite_a_dir:
            ap.error("--tier2 requires --suite-a-dir <dir> (or $SUITE_A_DIR)")
        rc, report, md = run_tier2(
            cand_bin=args.cand,
            c1_bin=c1_bin,
            suite_a_dir=Path(args.suite_a_dir),
            manifest_path=Path(args.manifest),
            jobs=args.jobs or 16,
            timeout_s=args.timeout or 20.0,
            ratio_alert=args.ratio_alert,
            auto_lockstep=args.auto_lockstep,
            warn_only=args.warn_only,
        )
    else:
        prev_p = Path(args.prev_survival) if args.prev_survival else None
        rc, report, md = run_tier3_gate(Path(args.tier3_gate), prev_survival_path=prev_p)

    if args.out_json:
        out_j = Path(args.out_json)
        out_j.parent.mkdir(parents=True, exist_ok=True)
        out_j.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.out_md:
        out_m = Path(args.out_md)
        out_m.parent.mkdir(parents=True, exist_ok=True)
        out_m.write_text(md + "\n", encoding="utf-8")

    print(md, file=sys.stdout if rc == 0 else sys.stderr)
    return rc


if __name__ == "__main__":
    sys.exit(main())
