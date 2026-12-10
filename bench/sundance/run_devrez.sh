#!/usr/bin/env bash
# Leak-proof bare-metal dual-arch DevRez benchmark harness for Sundance (SUN-DEVREZ-2).
# Sources `scripts/perf/bench_util.sh` for static ELF64 verification (`0` `PT_INTERP`)
# and 4-layer DevRez lease / SmartNIC (`DIORITE_ACC` / `0xd0c`) guards.
# Supports both staged bundles (`dev|micro|smoke|heldout`) and 73,581-instance
# streaming `.smt2.xz` LPT sweeps (`strat10k|full73k` / `--tasks-tsv`) with
# `-r 400000` (400 GiB) cgroup RAM, `/dev/shm >= 32 GiB` preflight, 4-stream parallel
# `tar+ssh` staging, and `work_mb >= 1024` heavy-slot concurrency cap (`<= 32`).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
# shellcheck source=scripts/perf/bench_util.sh
source "$ROOT/scripts/perf/bench_util.sh"
DEVREZ_RES_BIN="${SUNDANCE_DEVREZ_RES_BIN:-$DEVREZ_RES_BIN}"
DEVREZ_NE_BIN="${SUNDANCE_DEVREZ_NE_BIN:-$DEVREZ_NE_BIN}"

DEFAULT_ARCHIVE_DIR="${LEANQBE_SUNDANCE_ARCHIVE_STAGING:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe/sundance_archive/staging}"
DEFAULT_REF_SOLVERS_DIR="${LEANQBE_SUNDANCE_REF_SOLVERS:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe/sundance_archive/ref_solvers}"
DEFAULT_STAGE_PREFIX="${SUNDANCE_DEVREZ_STAGE_PREFIX:-/tmp/sundance_stage}"
STAGE_STATIC_PY="${SUNDANCE_DEVREZ_STAGE_SCRIPT:-$ROOT/scripts/perf/stage_sundance_static.py}"

usage() {
  cat <<EOF
usage:
  $0 --verify-bins-only <x86_64|aarch64> <bins_dir>
  $0 [--tier dev|micro|smoke|heldout|strat10k|full73k] [--arch x86_64|aarch64|both | --dual-arch]
     [--bundle-dir <dir>] [--restage] [--external-dir <dir>] [--archive-dir <dir>] [--tasks-tsv <tsv>] [--lanes-tsv <tsv>]
     [--out-dir <dir>] [--jobs <N>] [--reps <R>] [--limit <N>]
     [--timeout <sec>] [--mem-mb <MB>] [--work-mb <MB>] [--max-heavy-slots <N>]
     [--tar-streams <K>] [--shm-min-mb <MB>] [--dual-check] [--fast-certified|--full-4stage]
     [--no-check-cert] [--strict-silicon] [--pool <pool>] [--duration <dur<=1h>] [--local-only]
  $0 <x86_64|aarch64> <bundle_dir> <out_dir>
EOF
}

if [[ "${1:-}" == "-h" || "${1:-}" == "--help" ]]; then
  usage
  exit 0
fi

if [[ "${1:-}" == "--verify-bins-only" ]]; then
  shift
  ARCH="${1:?usage: $0 --verify-bins-only <x86_64|aarch64> <bins_dir>}"
  BINS_DIR="${2:?missing bins_dir}"
  case "$ARCH" in
    x86_64|aarch64) ;;
    *) echo "ERROR: unsupported ARCH='$ARCH' (expected x86_64 or aarch64)" >&2; exit 2 ;;
  esac
  bench_verify_static_elf_dir "$ARCH" "$BINS_DIR"
  if [[ "$(basename "$BINS_DIR")" == "bin" && -d "$(dirname "$BINS_DIR")/ref" ]]; then
    bench_verify_ref_dir "$ARCH" "$(dirname "$BINS_DIR")/ref"
  fi
  exit 0
fi

TIER="${TIER:-dev}"
ARCH_SPEC=""
BUNDLE_DIR=""
EXTERNAL_DIR="${SUNDANCE_DEVREZ_EXTERNAL_DIR:-}"
ARCHIVE_DIR=""
TASKS_TSV=""
LANES_TSV=""
OUT_DIR=""
JOBS="${JOBS:-}"
REPS="${REPS:-1}"
LIMIT_INST="${LIMIT_INST:-0}"
TIMEOUT_S="${TIMEOUT_S:-}"
MEM_MB="${MEM_MB:-4096}"
WORK_MB="${WORK_MB:-64}"
MAX_HEAVY_SLOTS="${MAX_HEAVY_SLOTS:-32}"
TAR_STREAMS="${TAR_STREAMS:-4}"
SHM_MIN_MB="${SHM_MIN_MB:-32768}"
POOL="${POOL:-kernel-development}"
DURATION="${DURATION:-1h}"
LOCAL_ONLY=0
DUAL_CHECK=0
CHECK_CERT=1
FAST_CERTIFIED=""
RESTAGE=0
STRICT_SILICON=0

if [[ $# -ge 3 && "${1:-}" != -* ]]; then
  ARCH_SPEC="$1"
  BUNDLE_DIR="$2"
  OUT_DIR="$3"
  shift 3
fi

while [[ $# -gt 0 ]]; do
  case "$1" in
    --tier) TIER="${2:?missing --tier value}"; shift 2 ;;
    --arch) ARCH_SPEC="${2:?missing --arch value}"; shift 2 ;;
    --dual-arch) ARCH_SPEC="both"; shift ;;
    --bundle-dir) BUNDLE_DIR="${2:?missing --bundle-dir value}"; shift 2 ;;
    --restage) RESTAGE=1; shift ;;
    --external-dir) EXTERNAL_DIR="${2:?missing --external-dir value}"; shift 2 ;;
    --archive-dir|--staging-dir) ARCHIVE_DIR="${2:?missing --archive-dir value}"; shift 2 ;;
    --tasks-tsv|--instances) TASKS_TSV="${2:?missing --tasks-tsv value}"; shift 2 ;;
    --lanes-tsv) LANES_TSV="${2:?missing --lanes-tsv value}"; shift 2 ;;
    --out-dir) OUT_DIR="${2:?missing --out-dir value}"; shift 2 ;;
    --jobs|-j) JOBS="${2:?missing --jobs value}"; shift 2 ;;
    --reps) REPS="${2:?missing --reps value}"; shift 2 ;;
    --limit) LIMIT_INST="${2:?missing --limit value}"; shift 2 ;;
    --timeout) TIMEOUT_S="${2:?missing --timeout value}"; shift 2 ;;
    --mem-mb) MEM_MB="${2:?missing --mem-mb value}"; shift 2 ;;
    --work-mb) WORK_MB="${2:?missing --work-mb value}"; shift 2 ;;
    --max-heavy-slots) MAX_HEAVY_SLOTS="${2:?missing --max-heavy-slots value}"; shift 2 ;;
    --tar-streams) TAR_STREAMS="${2:?missing --tar-streams value}"; shift 2 ;;
    --shm-min-mb) SHM_MIN_MB="${2:?missing --shm-min-mb value}"; shift 2 ;;
    --pool) POOL="${2:?missing --pool value}"; shift 2 ;;
    --duration) DURATION="${2:?missing --duration value}"; shift 2 ;;
    --local-only) LOCAL_ONLY=1; shift ;;
    --dual-check) DUAL_CHECK=1; shift ;;
    --fast-certified) FAST_CERTIFIED=1; shift ;;
    --full-4stage) FAST_CERTIFIED=0; shift ;;
    --no-check-cert) CHECK_CERT=0; shift ;;
    --strict-silicon) STRICT_SILICON=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) echo "ERROR: unknown argument '$1'" >&2; usage >&2; exit 2 ;;
  esac
done

[[ -n "$ARCH_SPEC" ]] || ARCH_SPEC="x86_64"
case "$TIER" in
  dev|micro|smoke) [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="5" ;;
  heldout) [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="30" ;;
  strat10k|10k|stratified_10k)
    TIER="strat10k"
    [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="10"
    ;;
  full73k|73k|archive73k|full_archive)
    TIER="full73k"
    [[ -n "$TIMEOUT_S" ]] || TIMEOUT_S="10"
    [[ -n "$FAST_CERTIFIED" ]] || FAST_CERTIFIED=1
    ;;
  *) echo "ERROR: unsupported --tier '$TIER' (expected dev|micro|smoke|heldout|strat10k|full73k)" >&2; exit 2 ;;
esac
[[ -n "$FAST_CERTIFIED" ]] || FAST_CERTIFIED=0

if [[ -z "$ARCHIVE_DIR" ]]; then
  ARCHIVE_DIR="$DEFAULT_ARCHIVE_DIR"
fi
if [[ -z "$TASKS_TSV" ]]; then
  if [[ "$TIER" == "strat10k" ]]; then
    TASKS_TSV="$ARCHIVE_DIR/tasks_stratified_10k_lpt.tsv"
  elif [[ "$TIER" == "full73k" ]]; then
    TASKS_TSV="$ARCHIVE_DIR/tasks_full_archive_lpt.tsv"
  fi
fi
if [[ -n "$TASKS_TSV" ]]; then
  [[ -f "$TASKS_TSV" ]] || { echo "ERROR: tasks TSV not found: $TASKS_TSV" >&2; exit 2; }
  [[ -d "$ARCHIVE_DIR" ]] || { echo "ERROR: archive staging dir not found: $ARCHIVE_DIR" >&2; exit 2; }
fi

python3 -B - "$ROOT/scripts/perf" "$DURATION" <<'PY'
import sys
sys.path.insert(0, sys.argv[1])
from bench_util import MAX_DURATION_SECONDS, parse_duration_seconds
secs = parse_duration_seconds(sys.argv[2])
if secs <= 0 or secs > MAX_DURATION_SECONDS:
    raise SystemExit(f"ERROR: refusing DevRez --duration '{sys.argv[2]}' ({secs}s > {MAX_DURATION_SECONDS}s 1h cap)")
PY

case "$ARCH_SPEC" in
  x86_64|x64|amd64) ARCHES=("x86_64") ;;
  aarch64|arm64) ARCHES=("aarch64") ;;
  both|all) ARCHES=("x86_64" "aarch64") ;;
  *) echo "ERROR: unsupported --arch '$ARCH_SPEC' (expected x86_64|aarch64|both)" >&2; exit 2 ;;
esac

STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
GIT_SHA="$(git -C "$ROOT" rev-parse --short=9 HEAD 2>/dev/null || echo unknown)"
if [[ -z "$OUT_DIR" ]]; then
  OUT_DIR="/tmp/sundance_devrez_${TIER}_${STAMP}"
fi
mkdir -p "$OUT_DIR"

check_local_shm_mb() {
  local min_mb="$1"
  if [[ "$min_mb" -le 0 ]]; then
    return 0
  fi
  local avail_mb
  avail_mb="$(df -Pm /dev/shm 2>/dev/null | awk 'NR==2 {print $4}')"
  if [[ -z "$avail_mb" || ! "$avail_mb" =~ ^[0-9]+$ || "$avail_mb" -lt "$min_mb" ]]; then
    echo "ERROR: /dev/shm free space ${avail_mb:-unknown} MiB < ${min_mb} MiB required" >&2
    exit 4
  fi
  echo "PRE_FLIGHT: /dev/shm free space ${avail_mb} MiB >= ${min_mb} MiB."
}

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

resolve_eff_external_dir() {
  local arch="$1"
  local eff="$EXTERNAL_DIR"
  if [[ -z "$eff" && -d "$DEFAULT_REF_SOLVERS_DIR/$arch" && -d "$DEFAULT_REF_SOLVERS_DIR/ref_libs/$arch" ]]; then
    eff="$DEFAULT_REF_SOLVERS_DIR"
  fi
  printf '%s\n' "$eff"
}

stage_arch_bundle_dir() {
  local arch="$1" stage_tier="$2" dest_dir="$3" reason="$4"
  local eff_ext_dir stage_ext_args=()
  eff_ext_dir="$(resolve_eff_external_dir "$arch")"
  [[ -n "$eff_ext_dir" ]] && stage_ext_args+=(--external-dir "$eff_ext_dir")
  echo "== Staging static ELF64 Sundance bundle for $arch ($stage_tier) -> $dest_dir (${reason}) ==" >&2
  rm -rf "$dest_dir"
  python3 -B "$STAGE_STATIC_PY" \
    --arch "$arch" --tier "$stage_tier" --out-dir "$dest_dir" "${stage_ext_args[@]}" >&2
}

check_default_bundle_stale() {
  local bundle_dir="$1" arch="$2" stage_tier="$3" eff_ext_dir="$4"
  if [[ "$RESTAGE" -eq 1 ]]; then
    printf '%s\n' "--restage requested"
    return 0
  fi
  if [[ ! -x "$bundle_dir/bin/remote_sundance_runner" ]]; then
    printf '%s\n' "missing bin/remote_sundance_runner"
    return 0
  fi
  if [[ -z "$TASKS_TSV" && ! -f "$bundle_dir/instances.tsv" ]]; then
    printf '%s\n' "missing instances.tsv"
    return 0
  fi
  if [[ ! -f "$bundle_dir/manifest.json" ]]; then
    printf '%s\n' "missing manifest.json"
    return 0
  fi
  if [[ ! -f "$bundle_dir/lanes.tsv" ]]; then
    printf '%s\n' "missing lanes.tsv"
    return 0
  fi
  python3 -B - "$bundle_dir" "$arch" "$GIT_SHA" "$stage_tier" "$TASKS_TSV" "$eff_ext_dir" <<'PY'
import json
import os
import pathlib
import sys

bdir = pathlib.Path(sys.argv[1])
arch = sys.argv[2]
git_sha = sys.argv[3]
stage_tier = sys.argv[4]
tasks_tsv = sys.argv[5]
eff_ext = sys.argv[6]

try:
    manifest = json.loads((bdir / "manifest.json").read_text(encoding="utf-8"))
except Exception as exc:
    print(f"invalid manifest.json ({exc})")
    raise SystemExit(0)

if not isinstance(manifest, dict):
    print("manifest.json is not a JSON object")
    raise SystemExit(0)

cached_rev = str(manifest.get("git_rev") or "").strip()
if not cached_rev or cached_rev == "unknown" or git_sha == "unknown" or cached_rev != git_sha:
    print(f"stale git_rev={cached_rev or 'missing'} != HEAD={git_sha}")
    raise SystemExit(0)

if manifest.get("arch") != arch:
    print(f"arch mismatch ({manifest.get('arch')} != {arch})")
    raise SystemExit(0)

if not tasks_tsv and manifest.get("tier") != stage_tier:
    print(f"tier mismatch ({manifest.get('tier')} != {stage_tier})")
    raise SystemExit(0)

lanes_lines = [
    ln.strip()
    for ln in (bdir / "lanes.tsv").read_text(encoding="utf-8", errors="replace").splitlines()
    if ln.strip() and not ln.strip().startswith("#")
]
if not lanes_lines:
    print("empty lanes.tsv")
    raise SystemExit(0)
for ln in lanes_lines:
    cols = ln.split("\t")
    for rel_bin in cols[2:5]:
        if rel_bin and rel_bin != "-":
            bp = bdir / rel_bin
            if not (bp.is_file() and os.access(bp, os.X_OK)):
                print(f"missing lane binary {rel_bin}")
                raise SystemExit(0)

if "ref_runtime" in manifest and not (bdir / "ref/bin").is_dir():
    print("missing ref/bin")
    raise SystemExit(0)

if eff_ext:
    ext_root = pathlib.Path(eff_ext)
    ext_sub = ext_root / arch if (ext_root / arch).is_dir() else ext_root
    for ext in ("z3", "cvc5", "bitwuzla", "sundance_upstream"):
        cand = ext_sub / ext
        if cand.is_file() and os.access(cand, os.X_OK):
            staged_bin = bdir / "bin" / ext
            if not (staged_bin.is_file() and os.access(staged_bin, os.X_OK)):
                print(f"missing external solver bin/{ext}")
                raise SystemExit(0)
PY
}

resolve_arch_bundle() {
  local arch="$1"
  local short="x64"
  [[ "$arch" == "aarch64" ]] && short="arm64"
  local stage_tier="$TIER"
  [[ -n "$TASKS_TSV" ]] && stage_tier="smoke"
  if [[ -n "$BUNDLE_DIR" ]]; then
    local explicit_dir=""
    if [[ -d "$BUNDLE_DIR/bin" && "${#ARCHES[@]}" -eq 1 ]]; then
      explicit_dir="$BUNDLE_DIR"
    elif [[ -d "$BUNDLE_DIR/$arch/bin" ]]; then
      explicit_dir="$BUNDLE_DIR/$arch"
    elif [[ -d "$BUNDLE_DIR/$short/bin" ]]; then
      explicit_dir="$BUNDLE_DIR/$short"
    elif [[ "$RESTAGE" -eq 1 ]]; then
      if [[ "${#ARCHES[@]}" -eq 1 ]]; then
        explicit_dir="$BUNDLE_DIR"
      else
        explicit_dir="$BUNDLE_DIR/$arch"
      fi
    else
      echo "ERROR: --bundle-dir '$BUNDLE_DIR' does not contain bin/ (or $arch/bin/) for $arch" >&2
      exit 2
    fi
    if [[ "$RESTAGE" -eq 1 ]]; then
      stage_arch_bundle_dir "$arch" "$stage_tier" "$explicit_dir" "--restage requested"
    fi
    printf '%s\n' "$explicit_dir"
    return 0
  fi

  local default_dir="${DEFAULT_STAGE_PREFIX}_${short}"
  local eff_ext_dir stale_reason
  eff_ext_dir="$(resolve_eff_external_dir "$arch")"
  stale_reason="$(check_default_bundle_stale "$default_dir" "$arch" "$stage_tier" "$eff_ext_dir")"
  if [[ -n "$stale_reason" ]]; then
    stage_arch_bundle_dir "$arch" "$stage_tier" "$default_dir" "$stale_reason"
  fi
  printf '%s\n' "$default_dir"
}

resolve_default_lanes() {
  local arch_bundle="$1" out_lanes="$2"
  local base_lanes="$arch_bundle/lanes.tsv"
  [[ -f "$base_lanes" ]] || {
    echo "ERROR: missing lanes.tsv at $base_lanes" >&2
    return 4
  }
  python3 -B - "$arch_bundle" "$base_lanes" "$out_lanes" <<'PY'
import os
import pathlib
import sys

bundle = pathlib.Path(sys.argv[1])
base_p = pathlib.Path(sys.argv[2])
out_p = pathlib.Path(sys.argv[3])

raw = base_p.read_text(encoding="utf-8")
seen_ids: set[str] = set()
seen_bins: set[str] = set()
for ln in raw.splitlines():
    s = ln.strip()
    if not s or s.startswith("#"):
        continue
    cols = s.split("\t")
    if len(cols) >= 3:
        seen_ids.add(cols[0])
        seen_bins.add(cols[2])

extra_rows: list[str] = []
for ext in ("z3", "cvc5", "bitwuzla", "sundance_upstream"):
    cand = bundle / "bin" / ext
    rel = f"bin/{ext}"
    if cand.is_file() and os.access(cand, os.X_OK) and ext not in seen_ids and rel not in seen_bins:
        extra_rows.append(f"{ext}\texternal_smt2\t{rel}\t-\t-\n")

if not extra_rows:
    print(str(base_p))
else:
    prefix = raw if (not raw or raw.endswith("\n")) else (raw + "\n")
    out_p.write_text(prefix + "".join(extra_rows), encoding="utf-8")
    print(str(out_p))
PY
}

prepare_streaming_shards() {
  local tasks_tsv="$1" archive_dir="$2" limit_n="$3" tar_streams="$4" out_dir="$5"
  python3 -B - "$tasks_tsv" "$archive_dir" "$limit_n" "$tar_streams" "$out_dir" <<'PY'
import pathlib
import sys

tasks_p = pathlib.Path(sys.argv[1])
arch_dir = pathlib.Path(sys.argv[2]).resolve()
limit_n = int(sys.argv[3])
tar_streams = max(1, int(sys.argv[4]))
out_dir = pathlib.Path(sys.argv[5])

out_rows = []
seen_rel = set()
unique_rels = []

for raw_ln in tasks_p.read_text(encoding="utf-8").splitlines():
    s = raw_ln.strip()
    if not s or s.startswith("#"):
        continue
    cols = s.split("\t")
    if len(cols) < 6:
        raise SystemExit(f"ERROR: malformed task row in {tasks_p}: {raw_ln}")
    is_lpt = (
        len(cols) >= 7
        and cols[2] not in ("smt2", "smt2_xz", "cpc1_chk")
        and cols[0].isdigit()
        and cols[4].isdigit()
    )
    path_col_idx = 2 if is_lpt else 3
    raw_path = cols[path_col_idx].replace("\\", "/")
    if "/smt2/" in raw_path:
        rel_p = "smt2/" + raw_path.split("/smt2/", 1)[1]
    elif raw_path.startswith("/"):
        rp = pathlib.Path(raw_path).resolve()
        try:
            rel_p = str(rp.relative_to(arch_dir))
        except ValueError:
            rel_p = rp.name
    else:
        rel_p = raw_path.lstrip("./")
    src = arch_dir / rel_p
    if not src.is_file():
        raise SystemExit(f"ERROR: missing archive file {src} (from {raw_path})")
    cols[path_col_idx] = rel_p
    out_rows.append("\t".join(cols) + "\n")
    if rel_p not in seen_rel:
        seen_rel.add(rel_p)
        unique_rels.append(rel_p)
    if limit_n > 0 and len(out_rows) >= limit_n:
        break

if not out_rows:
    raise SystemExit(f"ERROR: no task rows found in {tasks_p}")

(out_dir / "tasks_remote.tsv").write_text("".join(out_rows), encoding="utf-8")
k = max(1, min(tar_streams, len(unique_rels)))
for idx in range(k):
    shard = unique_rels[idx::k]
    (out_dir / f"tar_shard_{idx}.lst").write_text("".join(r + "\n" for r in shard), encoding="utf-8")
print(f"STAGED_STREAM_MANIFEST: tasks={len(out_rows)} unique_files={len(unique_rels)} tar_streams={k}")
PY
}

run_one_arch() {
  local arch="$1"
  local arch_bundle arch_out arch_jobs run_id eff_lanes eff_tasks
  arch_bundle="$(resolve_arch_bundle "$arch")"
  arch_out="$OUT_DIR/$arch"
  mkdir -p "$arch_out"
  run_id="${STAMP}_${GIT_SHA}_${arch}"

  if [[ -n "$JOBS" ]]; then
    arch_jobs="$JOBS"
  elif [[ "$TIER" == "strat10k" || "$TIER" == "full73k" ]]; then
    if [[ "$arch" == "aarch64" ]]; then arch_jobs=64; else arch_jobs=96; fi
  elif [[ "$TIER" == "heldout" ]]; then
    if [[ "$arch" == "aarch64" ]]; then arch_jobs=48; else arch_jobs=64; fi
  else
    arch_jobs=1
  fi

  # Layer 1a: Verify every staged binary in bundle/bin is static ELF64 with 0 PT_INTERP.
  bench_verify_static_elf_dir "$arch" "$arch_bundle/bin"
  if [[ -d "$arch_bundle/ref" ]]; then
    bench_verify_ref_dir "$arch" "$arch_bundle/ref"
  fi
  [[ -x "$arch_bundle/bin/remote_sundance_runner" ]] || {
    echo "ERROR: missing static $arch_bundle/bin/remote_sundance_runner" >&2
    exit 4
  }
  if [[ -n "$LANES_TSV" ]]; then
    eff_lanes="$LANES_TSV"
    [[ -f "$eff_lanes" ]] || {
      echo "ERROR: missing lanes.tsv at $eff_lanes" >&2
      exit 4
    }
  else
    eff_lanes="$(resolve_default_lanes "$arch_bundle" "$arch_out/lanes.tsv")" || exit $?
  fi
  if [[ -n "$TASKS_TSV" ]]; then
    eff_tasks="$TASKS_TSV"
  else
    eff_tasks="$arch_bundle/instances.tsv"
    [[ -f "$eff_tasks" ]] || {
      echo "ERROR: missing instances.tsv in $arch_bundle" >&2
      exit 4
    }
  fi

  local extra_flags=(--max-heavy-slots "$MAX_HEAVY_SLOTS")
  [[ "$DUAL_CHECK" -eq 1 ]] && extra_flags+=(--dual-check)
  [[ "$FAST_CERTIFIED" -eq 1 ]] && extra_flags+=(--fast-certified)
  [[ "$CHECK_CERT" -eq 1 ]] && extra_flags+=(--check-cert) || extra_flags+=(--no-check-cert)
  [[ "$LIMIT_INST" -gt 0 ]] && extra_flags+=(--limit "$LIMIT_INST")

  if [[ "$LOCAL_ONLY" -eq 1 ]]; then
    if [[ "$arch" != "$(uname -m)" ]]; then
      echo "ERROR: --local-only cannot execute $arch binaries on $(uname -m) host" >&2
      exit 2
    fi
    check_local_shm_mb "$SHM_MIN_MB"
    [[ -n "$TASKS_TSV" ]] && extra_flags+=(--archive-dir "$ARCHIVE_DIR")
    "$arch_bundle/bin/remote_sundance_runner" \
      --bundle-dir "$arch_bundle" \
      --instances "$eff_tasks" \
      --lanes "$eff_lanes" \
      --out "$arch_out/results.jsonl" \
      --run-id "$run_id" --git-sha "$GIT_SHA" --arch "$arch" --suite-tier "$TIER" \
      --jobs "$arch_jobs" --reps "$REPS" --timeout "$TIMEOUT_S" \
      --mem-mb "$MEM_MB" --work-mb "$WORK_MB" "${extra_flags[@]}" \
      2>&1 | tee "$arch_out/bench_stdout.log"
    echo "LOCAL_OK: $arch_out/results.jsonl ($(wc -l < "$arch_out/results.jsonl") rows)"
    return 0
  fi

  # Run DevRez lifecycle in an isolated subshell so `trap cleanup EXIT` releases the lease
  # immediately after this architecture finishes (never holding two leases across --dual-arch).
  (
    set -euo pipefail
    CM_SOCK="/tmp/devrez_sun_cm_${arch}_$$.sock"
    DEVREZ_SSH_OPTS+=(
      -o ServerAliveInterval=30
      -o ServerAliveCountMax=10
      -o ControlMaster=auto
      -o "ControlPath=${CM_SOCK}"
      -o ControlPersist=2h
    )
    pick_live_ssh_sock || true
    devrez_ensure_prodssh

    PRE_JSON="$(timeout 20 "$DEVREZ_RES_BIN" --agent list --json)"
    echo "PRE_AUDIT: $PRE_JSON"
    if [[ -z "${EXISTING_LEASE_ID:-}" ]]; then
      python3 -B "$BENCH_UTIL_PY" assert-zero-leases --stage PRE_AUDIT <<<"$PRE_JSON"
    fi

    LEASE_ID=""
    COMPUTE_FQDN=""
    REMOTE_DIR="/export/hda3/tmp/leanqbe_sundance_${arch}_${STAMP}_$$"

    cleanup() {
      local rc=$?
      trap - EXIT INT TERM HUP QUIT
      if [[ -n "$COMPUTE_FQDN" && -n "$REMOTE_DIR" ]]; then
        pick_live_ssh_sock || true
        timeout 25 ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "rm -rf '${REMOTE_DIR}'" 2>/dev/null || true
      fi
      if [[ -n "$COMPUTE_FQDN" ]]; then
        timeout 10 ssh -S "$CM_SOCK" -O exit "root@${COMPUTE_FQDN}" 2>/dev/null || true
      elif [[ -S "$CM_SOCK" ]]; then
        timeout 10 ssh -S "$CM_SOCK" -O exit localhost 2>/dev/null || true
      fi
      rm -f "$CM_SOCK" 2>/dev/null || true
      local audit_out post_json
      audit_out="$(devrez_release_and_post_audit "$LEASE_ID")"
      printf '%s\n' "$audit_out"
      post_json="$(sed -n 's/^POST_AUDIT: //p' <<<"$audit_out" | tail -n 1)"
      if [[ -z "${EXISTING_LEASE_ID:-}" && -n "$post_json" ]]; then
        python3 -B "$BENCH_UTIL_PY" assert-zero-leases --stage POST_AUDIT <<<"$post_json" || rc=7
      fi
      exit "$rc"
    }
    trap cleanup EXIT INT TERM HUP QUIT

    # Layer 2 & 3: Bounded <= 1h lease + SmartNIC (`DIORITE_ACC` / `0xd0c`) guard.
    local purpose="LeanQbe Sundance ${TIER} ${arch} bare-metal benchmark"
    if [[ -n "${EXISTING_LEASE_ID:-}" && -n "${EXISTING_BASE_HOST:-}" ]]; then
      LEASE_ID="$EXISTING_LEASE_ID"
      BASE_HOST="$EXISTING_BASE_HOST"
      echo "REUSING_EXISTING: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"
    elif [[ "$STRICT_SILICON" -eq 1 ]]; then
      local req_out
      if [[ "$arch" == "x86_64" ]]; then
        req_out="$(devrez_request_one "$POOL" astoria turin "$DURATION" "$purpose")"
      else
        req_out="$(devrez_request_one "$POOL" athena maple "$DURATION" "$purpose")"
      fi
      IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
        python3 -B "$BENCH_UTIL_PY" parse-lease-req <<<"$req_out"
      )
    else
      IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
        devrez_acquire_lease "$arch" "$purpose" "$POOL" "$DURATION"
      )
    fi
    if [[ -z "$LEASE_ID" || -z "$BASE_HOST" ]]; then
      echo "ERROR: failed to parse LEASE_ID or BASE_HOST" >&2
      exit 5
    fi
    echo "ACQUIRED: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"

    pick_live_ssh_sock || true
    COMPUTE_FQDN="$(devrez_resolve_and_verify_host "$BASE_HOST" "$arch" "$arch_out")"
    echo "RESOLVED COMPUTE_FQDN=$COMPUTE_FQDN"
    head -n 25 "$arch_out/host_meta.txt" || true

    if [[ "$STRICT_SILICON" -eq 1 ]]; then
      if [[ "$arch" == "x86_64" ]]; then
        if ! grep -Eq 'Model name:.*9B45|CPU family:[[:space:]]*26\b' "$arch_out/host_meta.txt"; then
          echo "ERROR: --strict-silicon expected AMD EPYC 9B45 / Zen 5 (CPU family 26), got:" >&2
          grep -E 'Model name:|CPU family:' "$arch_out/host_meta.txt" >&2 || true
          exit 6
        fi
      else
        if ! grep -Eq 'Model name:.*Neoverse-V2' "$arch_out/host_meta.txt"; then
          echo "ERROR: --strict-silicon expected Arm Neoverse-V2, got:" >&2
          grep -E 'Model name:' "$arch_out/host_meta.txt" >&2 || true
          exit 6
        fi
      fi
      echo "STRICT_SILICON_OK ($arch)"
    fi

    ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
      "mkdir -p '${REMOTE_DIR}/bin' && \
       (container.py run --memlimit=unlimited -r 400000 --overwrite bench -- ls >/dev/null 2>&1 || true)"

    if [[ -n "$TASKS_TSV" ]]; then
      rm -f "$arch_out"/tar_shard_*.lst "$arch_out/tasks_remote.tsv"
      prepare_streaming_shards "$TASKS_TSV" "$ARCHIVE_DIR" "$LIMIT_INST" "$TAR_STREAMS" "$arch_out"

      local copy_items=(bin)
      [[ -d "$arch_bundle/ref" ]] && copy_items+=(ref)
      tar -C "$arch_bundle" -cf - "${copy_items[@]}" | gzip -1 | \
        ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}'"
      scp "${DEVREZ_SSH_OPTS[@]}" "$eff_lanes" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/lanes.tsv"
      scp "${DEVREZ_SSH_OPTS[@]}" "$arch_out/tasks_remote.tsv" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/tasks.tsv"
      ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "chmod +x '${REMOTE_DIR}/bin'/* && { [[ ! -d '${REMOTE_DIR}/ref/bin' ]] || chmod +x '${REMOTE_DIR}/ref/bin'/* '${REMOTE_DIR}/ref/lib'/*; }"

      local stage_pids=() shard_f
      for shard_f in "$arch_out"/tar_shard_*.lst; do
        [[ -s "$shard_f" ]] || continue
        (
          tar -C "$ARCHIVE_DIR" -cf - -T "$shard_f" | \
            ssh -o ControlMaster=no -o ControlPath=none -o Compression=no \
              "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xf - -C '${REMOTE_DIR}'"
        ) &
        stage_pids+=($!)
      done
      for spid in "${stage_pids[@]}"; do
        wait "$spid"
      done
      rm -f "$arch_out"/tar_shard_*.lst "$arch_out/tasks_remote.tsv"
      REMOTE_INSTANCES="${REMOTE_DIR}/tasks.tsv"
      REMOTE_LIMIT_ARG=""
    else
      tar -C "$arch_bundle" -cf - . | gzip -1 | \
        ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}'"
      if [[ "$eff_lanes" != "$arch_bundle/lanes.tsv" ]]; then
        scp "${DEVREZ_SSH_OPTS[@]}" "$eff_lanes" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/lanes.tsv"
      fi
      ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "chmod +x '${REMOTE_DIR}/bin'/* && { [[ ! -d '${REMOTE_DIR}/ref/bin' ]] || chmod +x '${REMOTE_DIR}/ref/bin'/* '${REMOTE_DIR}/ref/lib'/*; }"
      REMOTE_INSTANCES="${REMOTE_DIR}/instances.tsv"
      REMOTE_LIMIT_ARG=""
      [[ "$LIMIT_INST" -gt 0 ]] && REMOTE_LIMIT_ARG="--limit ${LIMIT_INST}"
    fi

    local dual_arg="" fast_arg="" chk_arg="--check-cert"
    [[ "$DUAL_CHECK" -eq 1 ]] && dual_arg="--dual-check"
    [[ "$FAST_CERTIFIED" -eq 1 ]] && fast_arg="--fast-certified"
    [[ "$CHECK_CERT" -eq 0 ]] && chk_arg="--no-check-cert"

    local results_jsonl="$arch_out/results.jsonl"
    local results_gz="${results_jsonl}.gz"
    local bench_rc=0 got_stream=0
    ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
      set -euo pipefail
      USE_GCONTAIN=0
      if command -v gcontain >/dev/null 2>&1 && gcontain run /bench -- /bin/true >/dev/null 2>&1; then
        USE_GCONTAIN=1
      fi
      run_in_bench() {
        if [[ \"\$USE_GCONTAIN\" -eq 1 ]]; then
          gcontain run /bench -- \"\$@\"
        else
          \"\$@\"
        fi
      }
      RUNNER_TMP_DIR='/dev/shm'
      SHM_AVAIL_MB=\"\$(run_in_bench df -Pm /dev/shm 2>/dev/null | awk 'NR==2 {print \$4}')\"
      if [[ -z \"\$SHM_AVAIL_MB\" || ! \"\$SHM_AVAIL_MB\" =~ ^[0-9]+$ || \"\$SHM_AVAIL_MB\" -lt ${SHM_MIN_MB} ]]; then
        run_in_bench mount -o remount,size=64G /dev/shm 2>/dev/null || true
        SHM_AVAIL_MB=\"\$(run_in_bench df -Pm /dev/shm 2>/dev/null | awk 'NR==2 {print \$4}')\"
      fi
      if [[ -z \"\$SHM_AVAIL_MB\" || ! \"\$SHM_AVAIL_MB\" =~ ^[0-9]+$ || \"\$SHM_AVAIL_MB\" -lt ${SHM_MIN_MB} ]]; then
        RUNNER_TMP_DIR='${REMOTE_DIR}/tmp_work'
        mkdir -p \"\$RUNNER_TMP_DIR\"
        TMP_AVAIL_MB=\"\$(run_in_bench df -Pm \"\$RUNNER_TMP_DIR\" 2>/dev/null | awk 'NR==2 {print \$4}')\"
        if [[ -z \"\$TMP_AVAIL_MB\" || ! \"\$TMP_AVAIL_MB\" =~ ^[0-9]+$ || \"\$TMP_AVAIL_MB\" -lt ${SHM_MIN_MB} ]]; then
          echo \"ERROR: remote /dev/shm (\${SHM_AVAIL_MB:-unknown} MiB) and \${RUNNER_TMP_DIR} (\${TMP_AVAIL_MB:-unknown} MiB) both < ${SHM_MIN_MB} MiB required\" >&2
          exit 4
        fi
        echo \"[remote] /dev/shm is \${SHM_AVAIL_MB:-0} MiB; using --tmp-dir \${RUNNER_TMP_DIR} (\${TMP_AVAIL_MB} MiB free)\" >&2
      fi
      R_NPROC=\"\$(nproc 2>/dev/null || echo ${arch_jobs})\"
      EFF_JOBS=\"${arch_jobs}\"
      if [[ \"\$EFF_JOBS\" -gt \"\$R_NPROC\" ]]; then EFF_JOBS=\"\$R_NPROC\"; fi
      RUNNER_CMD=(
        '${REMOTE_DIR}/bin/remote_sundance_runner'
        --bundle-dir '${REMOTE_DIR}'
        --archive-dir '${REMOTE_DIR}'
        --tmp-dir \"\$RUNNER_TMP_DIR\"
        --instances '${REMOTE_INSTANCES}'
        --lanes '${REMOTE_DIR}/lanes.tsv'
        --out '${REMOTE_DIR}/results.jsonl'
        --run-id '${run_id}'
        --git-sha '${GIT_SHA}'
        --arch '${arch}'
        --suite-tier '${TIER}'
        --jobs \"\$EFF_JOBS\"
        --reps '${REPS}'
        --timeout '${TIMEOUT_S}'
        --mem-mb '${MEM_MB}'
        --work-mb '${WORK_MB}'
        --max-heavy-slots '${MAX_HEAVY_SLOTS}'
        ${chk_arg} ${dual_arg} ${fast_arg} ${REMOTE_LIMIT_ARG}
      )
      WORK_RC=0
      run_in_bench \"\${RUNNER_CMD[@]}\" >&2 || WORK_RC=\$?
      if [[ -f '${REMOTE_DIR}/results.jsonl' ]]; then
        echo \"[remote] Streaming gzipped results.jsonl over stdout (WORK_RC=\$WORK_RC)...\" >&2
        gzip -1 -c '${REMOTE_DIR}/results.jsonl'
        echo \"[remote] Stream complete!\" >&2
      else
        echo \"[remote] ERROR: missing ${REMOTE_DIR}/results.jsonl (WORK_RC=\$WORK_RC)\" >&2
      fi
      exit \"\$WORK_RC\"
    " > "$results_gz" 2> >(tee "$arch_out/bench_stdout.log" >&2) || bench_rc=$?

    if [[ -s "$results_gz" ]]; then
      if gzip -dc "$results_gz" > "$results_jsonl"; then
        got_stream=1
        rm -f "$results_gz"
      else
        echo "WARN: gzip -dc failed on $results_gz; removing corrupt stream" >&2
        rm -f "$results_jsonl" "$results_gz"
      fi
    else
      rm -f "$results_gz"
    fi
    if [[ "$got_stream" -eq 0 && ! -s "$results_jsonl" ]]; then
      pick_live_ssh_sock || true
      scp "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/results.jsonl" "$results_jsonl" 2>/dev/null || true
    fi
    if [[ -f "$results_jsonl" && ( "$got_stream" -eq 1 || -s "$results_jsonl" ) ]]; then
      echo "RETRIEVED: $results_jsonl ($(wc -l < "$results_jsonl") rows, $(wc -c < "$results_jsonl") bytes)"
    elif [[ "$bench_rc" -eq 0 ]]; then
      echo "ERROR: empty or missing results.jsonl after gzip stream and fallback scp" >&2
      exit 7
    fi
    if [[ "$bench_rc" -ne 0 ]]; then
      echo "ERROR: remote remote_sundance_runner exited with rc=$bench_rc" >&2
      exit "$bench_rc"
    fi
  )
}

for a in "${ARCHES[@]}"; do
  run_one_arch "$a"
done
