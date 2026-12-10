#!/usr/bin/env bash
# Full-archive (76,239-CNF) pure-Lean `Pack64VM` Kissat runner & DevRez orchestrator.
#
# Supports:
#   --mode A   : Head-to-head flat @15s across all 76,239 CNFs (or --sample N)
#   --mode B1  : All C1-solved CNFs (63,342 on Zen 5) @150s (10x budget)
#   --mode B2  : Full 76,239 CNFs (@150s on C1-solved + @15s on C1-TO)
#   --sample N : Deterministic stratified sample of N tasks
#   --local    : Execute locally without acquiring a DevRez lease
#   --summarize-only <results.jsonl> : Compute bucketed W-GM/W-AM/Median/p90 summary vs C1
#
# Remote DevRez mode enforces the 4-layer zero-leak lease & SmartNIC (`0xd0c`) guard
# from `scripts/perf/bench_util.sh` and streams `.cnf.xz` files via parallel tar+ssh.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
# shellcheck source=scripts/perf/bench_util.sh
source "$ROOT/scripts/perf/bench_util.sh"

HOST_UNAME="$(uname -m)"
case "$HOST_UNAME" in
  x86_64|amd64) ARCH="x86_64" ;;
  aarch64|arm64) ARCH="aarch64" ;;
  *) ARCH="x86_64" ;;
esac

DEFAULT_STAGING="${LEANQBE_ARCHIVE_STAGING:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe/archive_76k/staging}"

MODE="B1"
SAMPLE_N=0
STAGING_DIR="$DEFAULT_STAGING"
TASKS_TSV=""
CNF_DIR=""
C1_RESULTS=""
C4_RESULTS=""
C1_BIN=""
WORKER_BIN=""
P64_PATH=""
VM_IR="fi"
OUT_DIR=""
JOBS=""
MAX_WORK_MB=512
TIMEOUT_A="15.0"
TIMEOUT_SOLVED="150.0"
LOCAL_RUN=0
VERIFY_ONLY=0
SUMMARIZE_ONLY=""
STRICT_SILICON=0
ALLOW_DISAGREE=0
POOL="kernel-development"
LEASE_DURATION=""
TAR_STREAMS=8

usage() {
  cat <<'EOF'
usage: bash bench/kissat/run_fi_76k_devrez.sh [options]
  --mode <A|B1|B2>               Run mode: A (@15s flat), B1 (C1-solved @150s), B2 (150s+15s) (default: B1)
  --arch <x86_64|aarch64>        Target architecture (default: host arch)
  --vm-ir <fi|rb64>              FastInterp frontend IR when building kissat.p64 (default: fi)
  --sample <N>                   Deterministic stratified sample of N tasks (0 = all)
  --staging-dir <dir>            Archive staging dir containing tasks_full_archive_lpt.tsv & cnfs/
  --tasks <tsv>                  Explicit input task TSV override
  --cnf-dir <dir>                Explicit local .cnf.xz directory override
  --c1-results <jsonl|xz|csv>    Paired C1 @15s baseline timings/verdicts for B1/B2 & bucket ratios
  --c4-results <jsonl|xz|csv>    Optional paired C4 @15s baseline timings for Mode A CSV/SVG
  --c1-bin <path>                Optional C1 Kissat binary to measure paired C1 @15s baseline first
  --worker-bin <path>            Prebuilt static kissat_fi_archive_worker ELF (auto-built if omitted)
  --p64 <path>                   Prebuilt kissat.p64 bytecode file (auto-emitted if omitted)
  --out-dir <dir>                Output directory for TSV, results.jsonl, summary.{json,md}, .csv.xz, .svg
  -j, --jobs <N>                 Worker process count (default: local nproc, or 160 x86_64 / 64 aarch64)
  --max-work-mb <MB>             Adaptive workspace ceiling in MiB (default: 512)
  --timeout-a <SEC>              Flat / C1-TO timeout in seconds (default: 15.0)
  --timeout-solved <SEC>         Scaled C1-solved timeout for B1/B2 in seconds (default: 150.0)
  --local                        Execute locally without acquiring a DevRez lease
  --verify-only                  Verify static ELF, check_pack64_vm, and mode TSV without executing
  --summarize-only <jsonl>       Summarize an existing results.jsonl against C1 and exit
  --strict-silicon               Require primary silicon (astoria/turin or athena/maple) without fallback
  --allow-disagree               Pass --allow-disagree to kissat_fi_archive_worker
  --pool <name>                  DevRez pool (default: kernel-development)
  --duration <dur>               DevRez lease duration override (default: 2h)
  --tar-streams <K>              Parallel tar+ssh streams for remote .cnf.xz staging (default: 8)
  -h, --help                     Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --mode) MODE="${2:?missing --mode}"; shift 2 ;;
    --arch) ARCH="${2:?missing --arch}"; shift 2 ;;
    --vm-ir) VM_IR="${2:?missing --vm-ir}"; shift 2 ;;
    --sample) SAMPLE_N="${2:?missing --sample}"; shift 2 ;;
    --staging-dir) STAGING_DIR="${2:?missing --staging-dir}"; shift 2 ;;
    --tasks) TASKS_TSV="${2:?missing --tasks}"; shift 2 ;;
    --cnf-dir) CNF_DIR="${2:?missing --cnf-dir}"; shift 2 ;;
    --c1-results) C1_RESULTS="${2:?missing --c1-results}"; shift 2 ;;
    --c4-results) C4_RESULTS="${2:?missing --c4-results}"; shift 2 ;;
    --c1-bin) C1_BIN="${2:?missing --c1-bin}"; shift 2 ;;
    --worker-bin) WORKER_BIN="${2:?missing --worker-bin}"; shift 2 ;;
    --p64) P64_PATH="${2:?missing --p64}"; shift 2 ;;
    --out-dir) OUT_DIR="${2:?missing --out-dir}"; shift 2 ;;
    -j|--jobs) JOBS="${2:?missing --jobs}"; shift 2 ;;
    --max-work-mb) MAX_WORK_MB="${2:?missing --max-work-mb}"; shift 2 ;;
    --timeout-a) TIMEOUT_A="${2:?missing --timeout-a}"; shift 2 ;;
    --timeout-solved) TIMEOUT_SOLVED="${2:?missing --timeout-solved}"; shift 2 ;;
    --local) LOCAL_RUN=1; shift ;;
    --verify-only) VERIFY_ONLY=1; shift ;;
    --summarize-only) SUMMARIZE_ONLY="${2:?missing --summarize-only}"; shift 2 ;;
    --strict-silicon) STRICT_SILICON=1; shift ;;
    --allow-disagree) ALLOW_DISAGREE=1; shift ;;
    --pool) POOL="${2:?missing --pool}"; shift 2 ;;
    --duration) LEASE_DURATION="${2:?missing --duration}"; shift 2 ;;
    --tar-streams) TAR_STREAMS="${2:?missing --tar-streams}"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

case "$MODE" in
  A|B1|B2) ;;
  *) echo "ERROR: unsupported --mode '$MODE' (expected A, B1, or B2)" >&2; exit 2 ;;
esac

case "$ARCH" in
  x86_64|aarch64) ;;
  *) echo "ERROR: unsupported --arch '$ARCH' (expected x86_64 or aarch64)" >&2; exit 2 ;;
esac

case "$VM_IR" in
  fi|rb64) ;;
  *) echo "ERROR: unsupported --vm-ir '$VM_IR' (expected fi or rb64)" >&2; exit 2 ;;
esac

OUT_DIR="${OUT_DIR:-/tmp/fi_76k_${MODE}_${ARCH}}"
mkdir -p "$OUT_DIR"

summarize_results_py() {
  local results_jsonl="$1" c1_path="$2" staging_dir="$3" arch="$4" mode="$5" timeout_a="$6" out_dir="$7"
  local timeout_solved="${8:-$TIMEOUT_SOLVED}" vm_ir="${9:-$VM_IR}" c4_path="${10:-$C4_RESULTS}"
  python3 -B - "$results_jsonl" "$c1_path" "$staging_dir" "$arch" "$mode" "$timeout_a" "$out_dir" \
    "$timeout_solved" "$vm_ir" "$c4_path" "$SCRIPT_DIR/plot_dual_arch_survival.py" <<'PY'
import csv
import importlib.util
import io
import json
import lzma
import math
import pathlib
import subprocess
import sys

res_path = pathlib.Path(sys.argv[1])
c1_arg = sys.argv[2]
staging_dir = pathlib.Path(sys.argv[3])
arch = sys.argv[4]
mode = sys.argv[5]
timeout_a_s = float(sys.argv[6])
out_dir = pathlib.Path(sys.argv[7])
timeout_solved_s = float(sys.argv[8])
vm_ir = sys.argv[9]
c4_arg = sys.argv[10]
plot_py = pathlib.Path(sys.argv[11])

BUCKETS = [
    ("<50ms", 0.0, 50.0),
    ("50-200ms", 50.0, 200.0),
    ("0.2-0.5s", 200.0, 500.0),
    ("0.5-1.5s", 500.0, 1500.0),
    ("1.5-5s", 1500.0, 5000.0),
    ("5-15s", 5000.0, 15000.0001),
]


def open_text_maybe_xz(path: pathlib.Path):
    if path.suffix.lower() == ".xz":
        return lzma.open(path, "rt", encoding="utf-8")
    return open(path, encoding="utf-8")


def norm_rc(v) -> int:
    if v is None or isinstance(v, bool):
        return 0
    if isinstance(v, int):
        return v if v in (10, 20, 124) else 0
    s = str(v).strip().lower()
    if s in ("10", "sat", "satisfiable"):
        return 10
    if s in ("20", "unsat", "unsatisfiable"):
        return 20
    if s in ("124", "timeout", "to"):
        return 124
    return 0


def pick_verdict_field(rec: dict, *keys: str):
    for k in keys:
        val = rec.get(k)
        if val is not None and str(val).strip() != "":
            return val
    return None


def load_solver_map(
    file_path: pathlib.Path,
    solver_name: str,
    extra_c4_out: dict[str, tuple[int, float | None]] | None = None,
) -> dict[str, tuple[int, float | None]]:
    out: dict[str, tuple[int, float | None]] = {}
    arch_col = f"{'arm64' if arch == 'aarch64' else 'x64'}_{solver_name}_s"
    ms_key = f"{solver_name}_ms"
    rc_key = f"{solver_name}_rc"
    is_csv = file_path.name.endswith((".csv", ".csv.xz"))
    with open_text_maybe_xz(file_path) as f:
        if is_csv:
            for row in csv.DictReader(f):
                key = (row.get("archive_id") or row.get("id") or "").strip()
                if not key:
                    continue
                if ms_key in row and (row[ms_key] or "").strip():
                    ms = float(row[ms_key])
                    rc = norm_rc(pick_verdict_field(row, rc_key, "rc", "verdict"))
                    out[key] = (rc, ms)
                elif arch_col in row:
                    raw_t = (row.get(arch_col) or "").strip()
                    rc = norm_rc(pick_verdict_field(row, "verdict", "rc"))
                    out[key] = (
                        (rc if rc in (10, 20) else 0) if raw_t else 124,
                        float(raw_t) * 1000.0 if raw_t else None,
                    )
        else:
            for ln in f:
                if not ln.strip():
                    continue
                r = json.loads(ln)
                aid = str(r.get("archive_id") or r.get("id") or "").strip()
                nested = r.get(solver_name)
                if isinstance(nested, dict):
                    rc = norm_rc(nested.get("rc"))
                    ms_val = nested.get("wall_ms")
                else:
                    rc = norm_rc(pick_verdict_field(r, rc_key, "rc", "verdict"))
                    ms_val = r.get(ms_key, r.get("wall_ms"))
                tup = (rc, float(ms_val) if ms_val is not None else None)
                if aid:
                    out[aid] = tup
                if "idx" in r:
                    out[f"idx:{r['idx']}"] = tup
                if extra_c4_out is not None and isinstance(r.get("c4"), dict):
                    c4_rc = norm_rc(r["c4"].get("rc"))
                    c4_ms_v = r["c4"].get("wall_ms")
                    c4_tup = (c4_rc, float(c4_ms_v) if c4_ms_v is not None else None)
                    if aid:
                        extra_c4_out[aid] = c4_tup
                    if "idx" in r:
                        extra_c4_out[f"idx:{r['idx']}"] = c4_tup
    return out


def load_c1_and_c4_baselines(
    c1_file_str: str, c4_file_str: str
) -> tuple[dict[str, tuple[int, float | None]], dict[str, tuple[int, float | None]]]:
    """Map archive_id (and idx:<N>) -> (rc, ms) for C1 and optional C4 baselines."""
    c1_map: dict[str, tuple[int, float | None]] = {}
    c4_map: dict[str, tuple[int, float | None]] = {}

    # Load auto-reconciled Suite-A C1 timings from staging_dir if available as base fallback.
    suite_csv = staging_dir.parent / "suite_a_1207_e190f461.csv"
    suite_rec = staging_dir / "suite_a_1207_reconciled.jsonl"
    if suite_csv.is_file() and suite_rec.is_file():
        sa_times = load_solver_map(suite_csv, "c1")
        with open(suite_rec, encoding="utf-8") as f:
            for ln in f:
                if not ln.strip():
                    continue
                rec = json.loads(ln)
                sid = rec.get("suite_a_id", "")
                aid = rec.get("archive_id", "")
                # Only auto-attach historical Suite-A C1 timings to GBD/SATLIB hash-identical eras
                # (smt_hw_sv contains regenerated synthetic / re-bitblasted files).
                if rec.get("matched") and aid and rec.get("era") != "smt_hw_sv" and sid in sa_times:
                    c1_map[aid] = sa_times[sid]

    if c1_file_str:
        p = pathlib.Path(c1_file_str)
        if not p.is_file():
            raise FileNotFoundError(f"C1 baseline file not found: {p}")
        c1_map.update(load_solver_map(p, "c1", extra_c4_out=None if c4_file_str else c4_map))

    if c4_file_str:
        c4_p = pathlib.Path(c4_file_str)
        if not c4_p.is_file():
            raise FileNotFoundError(f"C4 baseline file not found: {c4_p}")
        c4_map = load_solver_map(c4_p, "c4")
    elif not c4_map and c1_file_str and mode in ("A", "B2"):
        arch_tag = "arm64" if arch == "aarch64" else "x64"
        c1_p = pathlib.Path(c1_file_str)
        for cand in (
            c1_p.parent / f"results_{arch_tag}.jsonl",
            c1_p.parent / f"results_{arch_tag}.jsonl.xz",
            c1_p.parent / f"run_{arch_tag}" / f"results_{arch_tag}.jsonl",
        ):
            if cand.is_file():
                c4_map = load_solver_map(cand, "c4")
                break

    return c1_map, c4_map


def geomean(xs: list[float]) -> float | None:
    pos = [x for x in xs if x > 0.0]
    if not pos:
        return None
    return math.exp(sum(math.log(x) for x in pos) / len(pos))


def percentile(xs: list[float], q: float) -> float | None:
    if not xs:
        return None
    s = sorted(xs)
    k = (len(s) - 1) * (q / 100.0)
    lo = math.floor(k)
    hi = math.ceil(k)
    if lo == hi:
        return s[lo]
    return s[lo] * (hi - k) + s[hi] * (k - lo)


c1_map, c4_map = load_c1_and_c4_baselines(c1_arg, c4_arg)
with open_text_maybe_xz(res_path) as f:
    rows = [json.loads(ln) for ln in f if ln.strip()]

bucket_rows: dict[str, list[tuple[dict, int, float | None]]] = {b[0]: [] for b in BUCKETS}
bucket_rows["unpaired/C1-TO"] = []
all_c1_solved_pairs: list[tuple[dict, int, float | None]] = []

total_sat = 0
total_unsat = 0
total_to = 0
total_unk = 0
total_disagree = 0
sat_model_ok = 0
par2_sum_s = 0.0

for r in rows:
    rc = int(r["rc"])
    wall_ms = float(r["wall_ms"])
    dis = int(r.get("disagree", 0))
    aid = str(r["archive_id"])
    c1_hit = c1_map.get(aid) or c1_map.get(f"idx:{r['idx']}")
    c1_rc, c1_ms = c1_hit if c1_hit is not None else (0, None)
    c1_is_solved = c1_rc in (10, 20) and c1_ms is not None

    if (rc == 10 and c1_rc == 20) or (rc == 20 and c1_rc == 10):
        dis = 1
    total_disagree += dis

    if mode == "B1":
        row_budget_s = timeout_solved_s
    elif mode == "B2":
        row_budget_s = timeout_solved_s if c1_is_solved else timeout_a_s
    else:
        row_budget_s = timeout_a_s
    row_penalty_s = 2.0 * row_budget_s

    if rc == 10:
        total_sat += 1
        if int(r.get("model_ok", 0)) == 1:
            sat_model_ok += 1
        par2_sum_s += min(wall_ms / 1000.0, row_penalty_s)
    elif rc == 20:
        total_unsat += 1
        par2_sum_s += min(wall_ms / 1000.0, row_penalty_s)
    elif rc == 124:
        total_to += 1
        par2_sum_s += row_penalty_s
    else:
        total_unk += 1
        par2_sum_s += row_penalty_s

    placed = False
    if c1_is_solved:
        all_c1_solved_pairs.append((r, c1_rc, c1_ms))
        for bname, lo_ms, hi_ms in BUCKETS:
            if lo_ms <= c1_ms < hi_ms:
                bucket_rows[bname].append((r, c1_rc, c1_ms))
                placed = True
                break
    if not placed:
        bucket_rows["unpaired/C1-TO"].append((r, c1_rc, c1_ms))


def summarize_group(name: str, items: list[tuple[dict, int, float | None]]) -> dict:
    n_tasks = len(items)
    c1_solved = sum(1 for _, crc, cms in items if crc in (10, 20) and cms is not None)
    fi_sat = sum(1 for r, _, _ in items if int(r["rc"]) == 10)
    fi_unsat = sum(1 for r, _, _ in items if int(r["rc"]) == 20)
    fi_solved = fi_sat + fi_unsat
    fi_to = sum(1 for r, _, _ in items if int(r["rc"]) == 124)

    w_ratios: list[float] = []
    raw_ratios: list[float] = []
    sum_fi_ms = 0.0
    sum_c1_ms = 0.0
    for r, crc, cms in items:
        frc = int(r["rc"])
        if frc in (10, 20) and crc in (10, 20) and cms is not None and cms > 0.0:
            fms = float(r["wall_ms"])
            w_ratios.append(max(fms, 20.0) / max(cms, 20.0))
            raw_ratios.append(fms / cms)
            sum_fi_ms += fms
            sum_c1_ms += cms

    return {
        "bucket": name,
        "tasks": n_tasks,
        "c1_solved": c1_solved,
        "fi_solved": fi_solved,
        "fi_sat": fi_sat,
        "fi_unsat": fi_unsat,
        "fi_timeout": fi_to,
        "mutual_solved": len(raw_ratios),
        "w_gm": geomean(w_ratios),
        "gm": geomean(raw_ratios),
        "w_am": (sum_fi_ms / sum_c1_ms) if sum_c1_ms > 0.0 else None,
        "median": percentile(raw_ratios, 50.0),
        "p90": percentile(raw_ratios, 90.0),
    }


bucket_summaries = [summarize_group(b[0], bucket_rows[b[0]]) for b in BUCKETS]
if bucket_rows["unpaired/C1-TO"]:
    bucket_summaries.append(summarize_group("unpaired/C1-TO", bucket_rows["unpaired/C1-TO"]))
c1_solved_summary = summarize_group("ALL_C1_SOLVED", all_c1_solved_pairs)

n_total = len(rows)
summary_doc = {
    "arch": arch,
    "mode": mode,
    "vm_ir": vm_ir,
    "total_tasks": n_total,
    "fi_solved": total_sat + total_unsat,
    "fi_sat": total_sat,
    "fi_unsat": total_unsat,
    "fi_timeout": total_to,
    "fi_unknown": total_unk,
    "disagreements": total_disagree,
    "sat_model_ok": sat_model_ok,
    "sat_model_ok_all": (sat_model_ok == total_sat),
    "par2_s": round(par2_sum_s / max(1, n_total), 4),
    "buckets": bucket_summaries,
    "all_c1_solved": c1_solved_summary,
}


def fmt_ms_cell(rc_val: int, ms_val: float | None, budget_s: float, ok: bool = True) -> str:
    if not ok or rc_val not in (10, 20) or ms_val is None:
        return ""
    budget_ms_f = budget_s * 1000.0
    if not math.isfinite(ms_val) or ms_val < 0.0 or ms_val > budget_ms_f + 1e-3:
        return ""
    budget_ms_i = max(1, int(round(budget_ms_f)))
    return str(max(1, min(budget_ms_i, int(round(ms_val)))))


def emit_paired_survival_csv_xz(
    csv_xz_path: pathlib.Path,
    items: list[tuple[dict, int, float | None]],
    budget_s: float,
    include_c4: bool,
    suite_label: str,
    run_tag: str,
) -> pathlib.Path | None:
    if not items:
        return None
    arch_pfx = "arm64" if arch == "aarch64" else "x64"
    cpu_hdr_key = f"{arch_pfx}_cpu"
    cpu_hdr_val = "Arm Neoverse-V2" if arch == "aarch64" else "AMD EPYC Zen 5"
    has_c1 = any(crc in (10, 20) and cms is not None for _, crc, cms in items)
    c4_hits: list[tuple[int, float | None]] = []
    has_c4 = False
    for r, _, _ in items:
        aid = str(r["archive_id"])
        hit = (c4_map.get(aid) or c4_map.get(f"idx:{r['idx']}")) if include_c4 else None
        tup = hit if hit is not None else (0, None)
        c4_hits.append(tup)
        if include_c4 and tup[0] in (10, 20) and tup[1] is not None:
            has_c4 = True

    sols: list[str] = []
    if has_c1:
        sols.append("c1")
    if has_c4:
        sols.append("c4")
    sols.append("fi")

    buf = io.StringIO()
    for hl in (
        "# leanqbe-dual-arch-survival v1",
        f"# run_tag: {run_tag}",
        f"# suite: {suite_label}",
        f"# timeout_s: {budget_s:g}",
        "# metric: wall_ms",
        "# time_unit: ms",
        f"# {cpu_hdr_key}: {cpu_hdr_val}",
        f"# solvers: {','.join(sols)}",
    ):
        buf.write(hl + "\n")

    w = csv.writer(buf, lineterminator="\n")
    w.writerow(["id", "suite", "verdict", *(f"{arch_pfx}_{s}_ms" for s in sols)])
    for (r, crc, cms), (c4_rc, c4_ms) in zip(items, c4_hits):
        aid = str(r["archive_id"])
        frc = int(r["rc"])
        fms = float(r["wall_ms"])
        dis = int(r.get("disagree", 0))
        if (frc == 10 and crc == 20) or (frc == 20 and crc == 10):
            dis = 1
        fi_ok = (dis == 0) and (frc != 10 or int(r.get("model_ok", 0)) == 1)
        exp_raw = str(r.get("expected") or "").strip().lower()
        if frc == 10 or crc == 10:
            verdict = "sat"
        elif frc == 20 or crc == 20:
            verdict = "unsat"
        elif exp_raw in ("sat", "unsat"):
            verdict = exp_raw
        else:
            verdict = "unknown"
        suite_tok = aid.split("_", 1)[0] or "archive_76k"
        row_out = [aid, suite_tok, verdict]
        if has_c1:
            row_out.append(fmt_ms_cell(crc, cms, budget_s))
        if has_c4:
            row_out.append(fmt_ms_cell(c4_rc, c4_ms, budget_s))
        row_out.append(fmt_ms_cell(frc, fms, budget_s, ok=fi_ok))
        w.writerow(row_out)

    xz_bytes = lzma.compress(buf.getvalue().encode("utf-8"), preset=6, check=lzma.CHECK_CRC64)
    csv_xz_path.write_bytes(xz_bytes)
    return csv_xz_path


def maybe_plot_svg(csv_xz_path: pathlib.Path, svg_path: pathlib.Path, suite_label: str) -> bool:
    if not plot_py.is_file():
        return False
    if importlib.util.find_spec("matplotlib") is None:
        sys.stderr.write(
            f"[plot] skipping SVG render for {csv_xz_path.name} (matplotlib not installed)\n"
        )
        return False
    fi_label = "Pack64VM-RB64 (Pure Lean)" if vm_ir == "rb64" else "Pack64VM (Pure Lean)"
    subprocess.run(
        [
            sys.executable,
            "-B",
            str(plot_py),
            "plot",
            "--csv",
            str(csv_xz_path),
            "--solver-label",
            f"fi={fi_label}",
            "--suite",
            suite_label,
            "-o",
            str(svg_path),
        ],
        check=True,
    )
    return True


def fmt_x(v: float | None) -> str:
    return f"{v:.2f}x" if v is not None else "n/a"


all_items: list[tuple[dict, int, float | None]] = []
for r in rows:
    aid = str(r["archive_id"])
    c1_hit = c1_map.get(aid) or c1_map.get(f"idx:{r['idx']}")
    c1_rc, c1_ms = c1_hit if c1_hit is not None else (0, None)
    all_items.append((r, c1_rc, c1_ms))

exported_artifacts: dict[str, str] = {}
if rows and mode in ("A", "B2"):
    a_tag = f"{timeout_a_s:g}"
    a_suite = (
        f"Full {len(all_items):,}-CNF Archive (@{a_tag}s)"
        if len(all_items) >= 70000
        else f"Archive ({len(all_items):,} CNFs, @{a_tag}s)"
    )
    a_csv = emit_paired_survival_csv_xz(
        out_dir / f"survival_mode_A_{a_tag}s.csv.xz",
        all_items,
        timeout_a_s,
        include_c4=True,
        suite_label=a_suite,
        run_tag=f"fi_76k_{vm_ir}_modeA_{arch}",
    )
    if a_csv is not None:
        exported_artifacts["mode_a_csv_xz"] = str(a_csv)
        a_svg = out_dir / "kissat_fi_76k_modeA_survival.svg"
        if maybe_plot_svg(a_csv, a_svg, a_suite):
            exported_artifacts["mode_a_svg"] = str(a_svg)

if rows and mode in ("B1", "B2"):
    b_items = all_c1_solved_pairs if (mode == "B2" and all_c1_solved_pairs) else all_items
    b_tag = f"{timeout_solved_s:g}"
    b_suite = (
        f"C1-Solved {len(b_items):,}-CNF Subset (@{b_tag}s)"
        if len(b_items) >= 1000
        else f"C1-Solved Subset ({len(b_items):,} CNFs, @{b_tag}s)"
    )
    b_csv = emit_paired_survival_csv_xz(
        out_dir / f"survival_mode_B1_{b_tag}s.csv.xz",
        b_items,
        timeout_solved_s,
        include_c4=False,
        suite_label=b_suite,
        run_tag=f"fi_76k_{vm_ir}_modeB1_{arch}",
    )
    if b_csv is not None:
        exported_artifacts["mode_b1_csv_xz"] = str(b_csv)
        b_svg = out_dir / "kissat_fi_76k_modeB1_survival.svg"
        if maybe_plot_svg(b_csv, b_svg, b_suite):
            exported_artifacts["mode_b1_svg"] = str(b_svg)

if exported_artifacts:
    summary_doc["survival_artifacts"] = exported_artifacts

if mode == "B2" and rows:
    a_limit_ms = timeout_a_s * 1000.0
    a_sat = sum(
        1 for r in rows if int(r["rc"]) == 10 and float(r["wall_ms"]) <= a_limit_ms + 1e-3
    )
    a_unsat = sum(
        1 for r in rows if int(r["rc"]) == 20 and float(r["wall_ms"]) <= a_limit_ms + 1e-3
    )
    a_w_ratios: list[float] = []
    a_sum_fi = 0.0
    a_sum_c1 = 0.0
    a_par2 = 0.0
    for r, crc, cms in all_items:
        frc = int(r["rc"])
        fms = float(r["wall_ms"])
        if frc in (10, 20) and fms <= a_limit_ms + 1e-3:
            a_par2 += min(fms / 1000.0, 2.0 * timeout_a_s)
            if crc in (10, 20) and cms is not None and cms > 0.0 and cms <= a_limit_ms + 1e-3:
                a_w_ratios.append(max(fms, 20.0) / max(cms, 20.0))
                a_sum_fi += fms
                a_sum_c1 += cms
        else:
            a_par2 += 2.0 * timeout_a_s
    summary_doc["mode_a_projection"] = {
        "timeout_s": timeout_a_s,
        "fi_solved": a_sat + a_unsat,
        "fi_sat": a_sat,
        "fi_unsat": a_unsat,
        "mutual_solved": len(a_w_ratios),
        "w_gm": geomean(a_w_ratios),
        "w_am": (a_sum_fi / a_sum_c1) if a_sum_c1 > 0.0 else None,
        "par2_s": round(a_par2 / max(1, n_total), 4),
    }

md_lines = [
    f"### Kissat FastInterp Archive Summary (`arch={arch}`, `mode={mode}`, `vm_ir={vm_ir}`, `N={n_total}`)",
    "",
    f"- **Solved:** `{total_sat + total_unsat} / {n_total}` (`SAT={total_sat}`, `UNSAT={total_unsat}`, `TO={total_to}`, `UNK={total_unk}`)",
    f"- **Safety Gates:** `disagreements={total_disagree}`, `sat_model_ok={sat_model_ok}/{total_sat}`, `PAR-2={summary_doc['par2_s']:.3f}s`",
    "",
    "| Native `C1` Bucket | Tasks | `C1` Solved | `FI` Solved | Mutual | `W-GM` (`20ms`) | `W-AM` | `Median` | `p90` |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
]
for b in [*bucket_summaries, c1_solved_summary]:
    if b["tasks"] == 0 and b["bucket"] != "ALL_C1_SOLVED":
        continue
    lbl = f"**{b['bucket']}**" if b["bucket"] == "ALL_C1_SOLVED" else f"`{b['bucket']}`"
    md_lines.append(
        f"| {lbl} | {b['tasks']} | {b['c1_solved']} | {b['fi_solved']} | {b['mutual_solved']} | "
        f"{fmt_x(b['w_gm'])} | {fmt_x(b['w_am'])} | {fmt_x(b['median'])} | {fmt_x(b['p90'])} |"
    )

md_text = "\n".join(md_lines) + "\n"
(out_dir / "summary.json").write_text(json.dumps(summary_doc, indent=2) + "\n", encoding="utf-8")
(out_dir / "summary.md").write_text(md_text, encoding="utf-8")
sys.stdout.write(md_text)

if total_disagree != 0 or sat_model_ok != total_sat:
    sys.exit(1)
PY
}

if [[ -n "$SUMMARIZE_ONLY" ]]; then
  summarize_results_py "$SUMMARIZE_ONLY" "$C1_RESULTS" "$STAGING_DIR" "$ARCH" "$MODE" \
    "$TIMEOUT_A" "$OUT_DIR" "$TIMEOUT_SOLVED" "$VM_IR" "$C4_RESULTS"
  exit 0
fi

TASKS_TSV="${TASKS_TSV:-$STAGING_DIR/tasks_full_archive_lpt.tsv}"
CNF_DIR="${CNF_DIR:-$STAGING_DIR/cnfs}"
[[ -f "$TASKS_TSV" ]] || { echo "ERROR: tasks TSV not found: $TASKS_TSV" >&2; exit 2; }

# Build static worker ELF and/or kissat.p64 if not pre-supplied.
BUILD_ARGS=(--arch "$ARCH" --vm-ir "$VM_IR" --work-dir "${FI_ARCHIVE_BUILD_DIR:-/tmp/fi_archive_worker_build}")
NEED_BUILD=0
if [[ -z "$WORKER_BIN" ]]; then
  WORKER_BIN="$OUT_DIR/kissat_fi_archive_worker_${ARCH}"
  NEED_BUILD=1
elif [[ ! -x "$WORKER_BIN" ]]; then
  NEED_BUILD=1
fi
BUILD_ARGS+=(-o "$WORKER_BIN")

if [[ -z "$P64_PATH" ]]; then
  P64_PATH="$OUT_DIR/kissat.p64"
  BUILD_ARGS+=(--emit-p64 "$P64_PATH")
  NEED_BUILD=1
elif [[ ! -f "$P64_PATH" ]]; then
  BUILD_ARGS+=(--emit-p64 "$P64_PATH")
  NEED_BUILD=1
fi

if [[ "$NEED_BUILD" -eq 1 ]]; then
  bash "$SCRIPT_DIR/build_fi_archive_worker.sh" "${BUILD_ARGS[@]}"
fi

bench_verify_static_elf "$ARCH" "$WORKER_BIN"
READELF_CHECK="${READELF:-$(command -v readelf || command -v llvm-readelf || true)}"
if [[ -n "$READELF_CHECK" ]] && "$READELF_CHECK" -lW "$WORKER_BIN" | grep -qE '^[[:space:]]*DYNAMIC([[:space:]]|$)'; then
  echo "ERROR: binary $WORKER_BIN has PT_DYNAMIC (must be fully static with 0 PT_DYNAMIC)!" >&2
  exit 4
fi
OBJDUMP_FOR_CHECK="$(python3 -B -c 'import os, shutil, sys; sys.path.insert(0, "'"$ROOT"'/scripts/perf"); import asm_census as ac; ha = ac.normalize_arch(os.uname().machine); print("objdump" if ("'"$ARCH"'" == ha and shutil.which("objdump")) else ac.find_objdump("'"$ARCH"'"))')"
python3 -B "$ROOT/scripts/check_pack64_vm.py" --root "$ROOT" --elf "$WORKER_BIN" --objdump "$OBJDUMP_FOR_CHECK"
[[ -f "$P64_PATH" ]] || { echo "ERROR: missing kissat.p64 at $P64_PATH" >&2; exit 2; }

# Optional paired C1 measurement when --c1-bin is supplied without --c1-results (local mode).
if [[ -n "$C1_BIN" && -z "$C1_RESULTS" && "$LOCAL_RUN" -eq 1 && "$VERIFY_ONLY" -eq 0 ]]; then
  [[ -x "$C1_BIN" ]] || { echo "ERROR: --c1-bin '$C1_BIN' is not executable" >&2; exit 2; }
  C1_RESULTS="$OUT_DIR/c1_measured.jsonl"
  python3 -B - "$TASKS_TSV" "$CNF_DIR" "$C1_BIN" "$SAMPLE_N" "$TIMEOUT_A" "${JOBS:-8}" "$C1_RESULTS" <<'PY'
from concurrent.futures import ThreadPoolExecutor
import json
import lzma
import os
import pathlib
import subprocess
import sys
import time

tsv_path = pathlib.Path(sys.argv[1])
cnf_dir = pathlib.Path(sys.argv[2])
c1_bin = sys.argv[3]
sample_n = int(sys.argv[4])
timeout_s = float(sys.argv[5])
jobs = max(1, int(sys.argv[6]))
out_jsonl = pathlib.Path(sys.argv[7])

REMOTE_PFX = "/export/hda3/tmp/leanqbe_76k/cnfs/"
rows = []
for ln in tsv_path.read_text(encoding="utf-8").splitlines():
    s = ln.strip()
    if not s or s.startswith("#"):
        continue
    cols = s.split("\t")
    if len(cols) < 6:
        continue
    p = cols[2]
    if p.startswith(REMOTE_PFX) and cnf_dir.is_dir():
        p = str(cnf_dir / p[len(REMOTE_PFX):])
    rows.append((int(cols[0]), cols[1], p))

if sample_n > 0 and len(rows) > sample_n:
    step = len(rows) / float(sample_n)
    rows = [rows[min(len(rows) - 1, int(i * step))] for i in range(sample_n)]


def trim_satlib_pct(raw: bytes) -> bytes:
    keep = []
    for ln in raw.splitlines(keepends=True):
        s = ln.lstrip(b" \t\r\v\f")
        if not s or s.startswith((b"c", b"p", b"\n")):
            keep.append(ln)
            continue
        pct = ln.find(b"%")
        if pct >= 0:
            keep.append(ln[:pct])
            break
        keep.append(ln)
    return b"".join(keep)


def run_one(item: tuple[int, str, str]) -> dict:
    idx, aid, path = item
    raw = lzma.open(path, "rb").read() if path.endswith(".xz") else pathlib.Path(path).read_bytes()
    if b"%" in raw:
        raw = trim_satlib_pct(raw)
    t0 = time.monotonic()
    try:
        pr = subprocess.run(
            [c1_bin, "-q", "-n"],
            input=raw,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=timeout_s,
            check=False,
        )
        ms = (time.monotonic() - t0) * 1000.0
        rc = pr.returncode if pr.returncode in (10, 20) else 0
    except subprocess.TimeoutExpired:
        ms = (time.monotonic() - t0) * 1000.0
        rc = 124
    return {"idx": idx, "archive_id": aid, "c1_rc": rc, "c1_ms": round(ms, 3)}


with ThreadPoolExecutor(max_workers=jobs) as ex:
    res = list(ex.map(run_one, rows))
out_jsonl.write_text("".join(json.dumps(r) + "\n" for r in res), encoding="utf-8")
print(f"[c1_baseline] measured {len(res)} tasks -> {out_jsonl}")
PY
fi

# Generate mode-specific (A / B1 / B2) & stratified-sampled task TSV + relative CNF list.
SELECTED_LOCAL_TSV="$OUT_DIR/tasks_mode_${MODE}_local.tsv"
SELECTED_REMOTE_TSV="$OUT_DIR/tasks_mode_${MODE}_remote.tsv"
SELECTED_RELPATHS="$OUT_DIR/cnfs_mode_${MODE}_relpaths.txt"

REMOTE_DIR="/export/hda3/tmp/leanqbe_fi_76k_${MODE}_${ARCH}_$(date -u +%Y%m%d_%H%M%S)_$$"

python3 -B - "$TASKS_TSV" "$STAGING_DIR" "$CNF_DIR" "$C1_RESULTS" "$ARCH" "$MODE" \
  "$SAMPLE_N" "$TIMEOUT_A" "$TIMEOUT_SOLVED" "$REMOTE_DIR" \
  "$SELECTED_LOCAL_TSV" "$SELECTED_REMOTE_TSV" "$SELECTED_RELPATHS" <<'PY'
import csv
import json
import pathlib
import sys

tsv_path = pathlib.Path(sys.argv[1])
staging_dir = pathlib.Path(sys.argv[2])
cnf_dir = pathlib.Path(sys.argv[3])
c1_arg = sys.argv[4]
arch = sys.argv[5]
mode = sys.argv[6]
sample_n = int(sys.argv[7])
timeout_a = float(sys.argv[8])
timeout_solved = float(sys.argv[9])
remote_dir = sys.argv[10]
out_local_tsv = pathlib.Path(sys.argv[11])
out_remote_tsv = pathlib.Path(sys.argv[12])
out_relpaths = pathlib.Path(sys.argv[13])

DEFAULT_REMOTE_PFX = "/export/hda3/tmp/leanqbe_76k/cnfs/"


def norm_verdict(v) -> str:
    if v is None:
        return "-"
    s = str(v).strip().lower()
    if s in ("10", "sat", "satisfiable"):
        return "sat"
    if s in ("20", "unsat", "unsatisfiable"):
        return "unsat"
    return "-"


c1_verdicts: dict[str, tuple[str, bool]] = {}
has_explicit_c1 = False

suite_csv = staging_dir.parent / "suite_a_1207_e190f461.csv"
suite_rec = staging_dir / "suite_a_1207_reconciled.jsonl"
if suite_csv.is_file() and suite_rec.is_file():
    col = "arm64_c1_s" if arch == "aarch64" else "x64_c1_s"
    sa: dict[str, tuple[str, bool]] = {}
    with open(suite_csv, encoding="utf-8") as f:
        for r in csv.DictReader(f):
            raw_t = (r.get(col) or "").strip()
            vt = norm_verdict(r.get("verdict"))
            sa[r["id"]] = (vt, bool(raw_t) and vt in ("sat", "unsat"))
    with open(suite_rec, encoding="utf-8") as f:
        for ln in f:
            if not ln.strip():
                continue
            rec = json.loads(ln)
            if (
                rec.get("matched")
                and rec.get("era") != "smt_hw_sv"
                and rec.get("suite_a_id") in sa
            ):
                c1_verdicts[rec["archive_id"]] = sa[rec["suite_a_id"]]

if c1_arg:
    has_explicit_c1 = True
    c1_verdicts.clear()
    cp = pathlib.Path(c1_arg)
    if cp.suffix.lower() == ".csv":
        col = "arm64_c1_s" if arch == "aarch64" else "x64_c1_s"
        with open(cp, encoding="utf-8") as f:
            for r in csv.DictReader(f):
                key = (r.get("archive_id") or r.get("id") or "").strip()
                if not key:
                    continue
                if "c1_rc" in r or "c1_ms" in r:
                    vt = norm_verdict(r.get("c1_rc") or r.get("rc") or r.get("verdict"))
                    solved = vt in ("sat", "unsat") and bool((r.get("c1_ms") or "").strip())
                else:
                    raw_t = (r.get(col) or "").strip()
                    vt = norm_verdict(r.get("verdict") or r.get("rc"))
                    solved = bool(raw_t) and vt in ("sat", "unsat")
                c1_verdicts[key] = (vt, solved)
    else:
        with open(cp, encoding="utf-8") as f:
            for ln in f:
                if not ln.strip():
                    continue
                r = json.loads(ln)
                rc_raw = r.get("c1_rc", r.get("rc", r.get("verdict")))
                vt = norm_verdict(rc_raw)
                solved = vt in ("sat", "unsat") and str(rc_raw) != "124"
                aid = str(r.get("archive_id") or r.get("id") or "").strip()
                if aid:
                    c1_verdicts[aid] = (vt, solved)

eligible = []
for raw_ln in tsv_path.read_text(encoding="utf-8").splitlines():
    s = raw_ln.strip()
    if not s or s.startswith("#"):
        continue
    cols = s.split("\t")
    if len(cols) < 6:
        raise ValueError(f"Malformed TSV row in {tsv_path}: {raw_ln}")
    idx_s, aid, raw_p, exp_s, mem_s, _ = cols[:6]
    exp_tok = norm_verdict(exp_s)
    c1_hit = c1_verdicts.get(aid)
    if c1_hit is not None:
        c1_vt, c1_solved = c1_hit
        if c1_vt in ("sat", "unsat"):
            exp_tok = c1_vt
    else:
        c1_solved = (not has_explicit_c1) and (exp_tok in ("sat", "unsat"))

    if mode == "A":
        to_s = timeout_a
    elif mode == "B1":
        if not c1_solved:
            continue
        to_s = timeout_solved
    else:  # B2
        to_s = timeout_solved if c1_solved else timeout_a

    rel_p = None
    local_p = raw_p
    if raw_p.startswith(DEFAULT_REMOTE_PFX):
        rel_p = raw_p[len(DEFAULT_REMOTE_PFX):]
        local_p = str(cnf_dir / rel_p)
    else:
        try:
            rel_p = str(pathlib.Path(raw_p).resolve().relative_to(cnf_dir.resolve()))
        except ValueError:
            rel_p = pathlib.Path(raw_p).name

    remote_p = f"{remote_dir}/cnfs/{rel_p}"
    eligible.append((idx_s, aid, local_p, remote_p, rel_p, exp_tok, mem_s, to_s))

if sample_n > 0 and len(eligible) > sample_n:
    step = len(eligible) / float(sample_n)
    eligible = [eligible[min(len(eligible) - 1, int(i * step))] for i in range(sample_n)]

out_local_tsv.write_text(
    "".join(
        f"{idx_s}\t{aid}\t{lp}\t{exp_tok}\t{mem_s}\t{to_s:.3f}\n"
        for idx_s, aid, lp, _, _, exp_tok, mem_s, to_s in eligible
    ),
    encoding="utf-8",
)
out_remote_tsv.write_text(
    "".join(
        f"{idx_s}\t{aid}\t{rp}\t{exp_tok}\t{mem_s}\t{to_s:.3f}\n"
        for idx_s, aid, _, rp, _, exp_tok, mem_s, to_s in eligible
    ),
    encoding="utf-8",
)
seen_rel: list[str] = []
seen_set: set[str] = set()
for _, _, _, _, rel_p, _, _, _ in eligible:
    if rel_p not in seen_set:
        seen_set.add(rel_p)
        seen_rel.append(rel_p)
out_relpaths.write_text("".join(r + "\n" for r in seen_rel), encoding="utf-8")
print(f"[prepare_tasks] mode={mode} arch={arch} tasks={len(eligible)} unique_cnfs={len(seen_rel)}")
PY

if [[ "$VERIFY_ONLY" -eq 1 ]]; then
  echo "VERIFY_ONLY: OK (worker=$WORKER_BIN, p64=$P64_PATH, tasks=$SELECTED_LOCAL_TSV)"
  exit 0
fi

RESULTS_JSONL="$OUT_DIR/results.jsonl"

if [[ "$LOCAL_RUN" -eq 1 ]]; then
  if [[ -z "$JOBS" ]]; then
    JOBS="$(nproc 2>/dev/null || echo 8)"
  fi
  LOCAL_CMD=(
    "$WORKER_BIN"
    --p64 "$P64_PATH"
    --tasks "$SELECTED_LOCAL_TSV"
    --out "$RESULTS_JSONL"
    -j "$JOBS"
    --max-work-mb "$MAX_WORK_MB"
  )
  if [[ "$ALLOW_DISAGREE" -eq 1 ]]; then
    LOCAL_CMD+=(--allow-disagree)
  fi
  "${LOCAL_CMD[@]}"
  summarize_results_py "$RESULTS_JSONL" "$C1_RESULTS" "$STAGING_DIR" "$ARCH" "$MODE" \
    "$TIMEOUT_A" "$OUT_DIR" "$TIMEOUT_SOLVED" "$VM_IR" "$C4_RESULTS"
  exit 0
fi

# Remote DevRez Bare-Metal Execution (4-layer zero-leak lease + SmartNIC guard)
if [[ -z "$LEASE_DURATION" ]]; then
  LEASE_DURATION="2h"
fi

if [[ -z "$JOBS" ]]; then
  if [[ "$ARCH" == "aarch64" ]]; then
    JOBS=64
  else
    JOBS=160
  fi
fi

CM_SOCK="/tmp/devrez_fi_cm_${ARCH}_$$.sock"
DEVREZ_SSH_OPTS+=(
  -o ServerAliveInterval=30
  -o ServerAliveCountMax=10
  -o ControlMaster=auto
  -o "ControlPath=${CM_SOCK}"
  -o ControlPersist=4h
)

pick_live_ssh_sock() {
  local s
  for s in "${SSH_AUTH_SOCK:-}" "$HOME"/.ssh/agent/s.*; do
    [[ -S "$s" ]] || continue
    if SSH_AUTH_SOCK="$s" ssh-add -L 2>/dev/null | grep -q 'id_ecdsa_google'; then
      export SSH_AUTH_SOCK="$s"
      return 0
    fi
  done
  return 1
}

pick_live_ssh_sock || true
devrez_ensure_prodssh
PRE_JSON="$(timeout 20 "$DEVREZ_RES_BIN" --agent list --json)"
echo "PRE_AUDIT: $PRE_JSON"

LEASE_ID=""
COMPUTE_FQDN=""

cleanup() {
  local rc=$?
  trap - EXIT INT TERM HUP QUIT
  devrez_release_and_post_audit "$LEASE_ID" "$COMPUTE_FQDN" "$REMOTE_DIR"
  if [[ -n "$COMPUTE_FQDN" ]]; then
    ssh -S "$CM_SOCK" -O exit "root@${COMPUTE_FQDN}" 2>/dev/null || true
  elif [[ -S "$CM_SOCK" ]]; then
    ssh -S "$CM_SOCK" -O exit localhost 2>/dev/null || true
  fi
  rm -f "$CM_SOCK" 2>/dev/null || true
  exit "$rc"
}
trap cleanup EXIT INT TERM HUP QUIT

PURPOSE="LeanQbe Kissat FastInterp 76k mode=${MODE} vm=${VM_IR} (${ARCH})"
if [[ -n "${EXISTING_LEASE_ID:-}" && -n "${EXISTING_BASE_HOST:-}" ]]; then
  LEASE_ID="$EXISTING_LEASE_ID"
  BASE_HOST="$EXISTING_BASE_HOST"
  echo "REUSING_EXISTING: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"
elif [[ "$STRICT_SILICON" -eq 1 ]]; then
  if [[ "$ARCH" == "x86_64" ]]; then
    REQ_OUT="$(devrez_request_one "$POOL" astoria turin "$LEASE_DURATION" "$PURPOSE")"
  else
    REQ_OUT="$(devrez_request_one "$POOL" athena maple "$LEASE_DURATION" "$PURPOSE")"
  fi
  IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
    python3 -B "$BENCH_UTIL_PY" parse-lease-req <<<"$REQ_OUT"
  )
else
  IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
    devrez_acquire_lease "$ARCH" "$PURPOSE" "$POOL" "$LEASE_DURATION"
  )
fi
if [[ -z "$LEASE_ID" || -z "$BASE_HOST" ]]; then
  echo "ERROR: failed to parse LEASE_ID or BASE_HOST" >&2
  exit 5
fi
echo "ACQUIRED: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST DURATION=$LEASE_DURATION"

pick_live_ssh_sock || true
COMPUTE_FQDN="$(devrez_resolve_and_verify_host "$BASE_HOST" "$ARCH" "$OUT_DIR")"
echo "RESOLVED COMPUTE_FQDN=$COMPUTE_FQDN"
head -n 25 "$OUT_DIR/host_meta.txt"

if [[ "$STRICT_SILICON" -eq 1 ]]; then
  if [[ "$ARCH" == "x86_64" ]]; then
    if ! grep -Eq 'Model name:.*9B45|CPU family:[[:space:]]*26\b' "$OUT_DIR/host_meta.txt"; then
      echo "ERROR: --strict-silicon expected AMD EPYC 9B45 / Zen 5 (CPU family 26), got:" >&2
      grep -E 'Model name:|CPU family:' "$OUT_DIR/host_meta.txt" >&2 || true
      exit 6
    fi
  else
    if ! grep -Eq 'Model name:.*Neoverse-V2' "$OUT_DIR/host_meta.txt"; then
      echo "ERROR: --strict-silicon expected Arm Neoverse-V2, got:" >&2
      grep -E 'Model name:' "$OUT_DIR/host_meta.txt" >&2 || true
      exit 6
    fi
  fi
  echo "STRICT_SILICON_OK ($ARCH)"
fi

ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
  "mkdir -p '${REMOTE_DIR}/bin' '${REMOTE_DIR}/cnfs' && \
   (container.py run --memlimit=unlimited -r 400000 --overwrite bench -- ls >/dev/null 2>&1 || true) && \
   echo -n 'BENCH_MEM_LIMIT=' && (cat /dev/cgroup/memory/bench/memory.limit_in_bytes 2>/dev/null || echo n/a)"

scp "${DEVREZ_SSH_OPTS[@]}" "$WORKER_BIN" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/bin/kissat_fi_archive_worker"
scp "${DEVREZ_SSH_OPTS[@]}" "$P64_PATH" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/kissat.p64"
scp "${DEVREZ_SSH_OPTS[@]}" "$SELECTED_REMOTE_TSV" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/tasks.tsv"
ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "chmod +x '${REMOTE_DIR}/bin/kissat_fi_archive_worker'"

# Pre-staging remote SAT/UNSAT smoke check on kissat_fi_archive_worker + kissat.p64.
echo "Running pre-staging remote SAT/UNSAT smoke check..."
ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
  set -euo pipefail
  printf 'p cnf 2 2\n1 2 0\n-1 2 0\n' > '${REMOTE_DIR}/smoke_sat.cnf'
  printf 'p cnf 1 2\n1 0\n-1 0\n' > '${REMOTE_DIR}/smoke_unsat.cnf'
  printf '1\tsmoke_sat\t${REMOTE_DIR}/smoke_sat.cnf\tsat\t64\t10.000\n2\tsmoke_unsat\t${REMOTE_DIR}/smoke_unsat.cnf\tunsat\t64\t10.000\n' > '${REMOTE_DIR}/smoke_tasks.tsv'
  SMOKE_CMD=('${REMOTE_DIR}/bin/kissat_fi_archive_worker'
             --p64 '${REMOTE_DIR}/kissat.p64'
             --tasks '${REMOTE_DIR}/smoke_tasks.tsv'
             --out '${REMOTE_DIR}/smoke_results.jsonl'
             -j 2
             --max-work-mb 64)
  if command -v gcontain >/dev/null 2>&1 && gcontain run /bench -- /bin/true >/dev/null 2>&1; then
    gcontain run /bench -- \"\${SMOKE_CMD[@]}\"
  else
    \"\${SMOKE_CMD[@]}\"
  fi
  grep -q '\"archive_id\":\"smoke_sat\",\"rc\":10' '${REMOTE_DIR}/smoke_results.jsonl'
  grep -q '\"archive_id\":\"smoke_unsat\",\"rc\":20' '${REMOTE_DIR}/smoke_results.jsonl'
  rm -f '${REMOTE_DIR}/smoke_sat.cnf' '${REMOTE_DIR}/smoke_unsat.cnf' '${REMOTE_DIR}/smoke_tasks.tsv' '${REMOTE_DIR}/smoke_results.jsonl'
  echo 'REMOTE_SMOKE_OK (${ARCH}): kissat_fi_archive_worker + kissat.p64 SAT=10(model_ok=1) UNSAT=20'
"

# Stage selected .cnf.xz files using K parallel tar+ssh streams (zero uncompressed disk footprint).
TOTAL_REL="$(wc -l < "$SELECTED_RELPATHS")"
if [[ "$TOTAL_REL" -gt 0 ]]; then
  python3 -B - "$SELECTED_RELPATHS" "$TAR_STREAMS" "$OUT_DIR" <<'PY'
import pathlib
import sys

rels = [ln for ln in pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines() if ln.strip()]
k = max(1, min(int(sys.argv[2]), len(rels)))
out_dir = pathlib.Path(sys.argv[3])
for idx in range(k):
    shard = rels[idx::k]
    (out_dir / f"tar_shard_{idx}.lst").write_text("".join(s + "\n" for s in shard), encoding="utf-8")
print(f"[stage_cnfs] split {len(rels)} .cnf.xz files across {k} parallel tar+ssh stream(s)")
PY
  STAGE_PIDS=()
  for shard_f in "$OUT_DIR"/tar_shard_*.lst; do
    [[ -s "$shard_f" ]] || continue
    (
      tar -C "$CNF_DIR" -cf - -T "$shard_f" | \
        ssh -o ControlMaster=no -o ControlPath=none -o Compression=no \
          "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xf - -C '${REMOTE_DIR}/cnfs'"
    ) &
    STAGE_PIDS+=($!)
  done
  for spid in "${STAGE_PIDS[@]}"; do
    wait "$spid"
  done
  rm -f "$OUT_DIR"/tar_shard_*.lst
  REMOTE_CNT="$(ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "find '${REMOTE_DIR}/cnfs' -type f | wc -l")"
  echo "Staged ${REMOTE_CNT}/${TOTAL_REL} CNF files on ${COMPUTE_FQDN}"
  if [[ "$REMOTE_CNT" -ne "$TOTAL_REL" ]]; then
    echo "ERROR: expected ${TOTAL_REL} staged CNF files, found ${REMOTE_CNT}" >&2
    exit 7
  fi
fi

# Single-session live gzip stdout streaming of results.jsonl (immune to mid-run SSH_AUTH_SOCK rotation,
# keeps stdout active throughout the sweep, and preserves streamed rows even on disconnect).
RESULTS_GZ="${RESULTS_JSONL}.gz"
BENCH_RC=0
ssh -o LogLevel=VERBOSE "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
  set -uo pipefail
  R_NPROC=\$(nproc 2>/dev/null || echo ${JOBS})
  EFF_JOBS=${JOBS}
  if [[ \"\$EFF_JOBS\" -gt \"\$R_NPROC\" ]]; then EFF_JOBS=\"\$R_NPROC\"; fi
  MEM_LIM=\$(cat /dev/cgroup/memory/bench/memory.limit_in_bytes 2>/dev/null || echo unknown)
  echo \"[remote] jobs=\$EFF_JOBS (nproc=\$R_NPROC) bench_mem_limit=\$MEM_LIM\" >&2
  CMD=('${REMOTE_DIR}/bin/kissat_fi_archive_worker'
       --p64 '${REMOTE_DIR}/kissat.p64'
       --tasks '${REMOTE_DIR}/tasks.tsv'
       --out -
       -j \"\$EFF_JOBS\"
       --max-work-mb '${MAX_WORK_MB}')
  if [[ '${ALLOW_DISAGREE}' -eq 1 ]]; then
    CMD+=(--allow-disagree)
  fi
  WORK_RC=0
  if command -v gcontain >/dev/null 2>&1 && gcontain run /bench -- /bin/true >/dev/null 2>&1; then
    gcontain run /bench -- \"\${CMD[@]}\" | gzip -1 -c || WORK_RC=\${PIPESTATUS[0]}
  else
    \"\${CMD[@]}\" | gzip -1 -c || WORK_RC=\${PIPESTATUS[0]}
  fi
  echo -n '[remote] POST_BENCH_MEM_FAILCNT=' >&2
  cat /dev/cgroup/memory/bench/memory.failcnt >&2 2>/dev/null || echo n/a >&2
  echo \"[remote] Live gzip stream complete (WORK_RC=\$WORK_RC)!\" >&2
  exit \"\$WORK_RC\"
" > "$RESULTS_GZ" 2> >(tee "$OUT_DIR/bench_stdout.log" >&2) || BENCH_RC=$?

if [[ -s "$RESULTS_GZ" ]]; then
  gzip -dc "$RESULTS_GZ" > "$RESULTS_JSONL" 2>/dev/null || true
  if [[ -s "$RESULTS_JSONL" ]]; then
    if [[ "$BENCH_RC" -eq 0 ]]; then rm -f "$RESULTS_GZ"; fi
    echo "RETRIEVED: $RESULTS_JSONL ($(wc -l < "$RESULTS_JSONL") rows)"
  elif [[ "$BENCH_RC" -eq 0 ]]; then
    echo "ERROR: empty decompressed results at $RESULTS_JSONL" >&2
    exit 7
  fi
elif [[ "$BENCH_RC" -eq 0 ]]; then
  echo "ERROR: empty gzipped results stream at $RESULTS_GZ" >&2
  exit 7
fi
if [[ "$BENCH_RC" -ne 0 ]]; then
  echo "ERROR: remote kissat_fi_archive_worker exited with rc=$BENCH_RC" >&2
  exit "$BENCH_RC"
fi

summarize_results_py "$RESULTS_JSONL" "$C1_RESULTS" "$STAGING_DIR" "$ARCH" "$MODE" \
  "$TIMEOUT_A" "$OUT_DIR" "$TIMEOUT_SOLVED" "$VM_IR" "$C4_RESULTS"
