#!/usr/bin/env bash
# Leak-proof DevRez bare-metal Kissat benchmark runner (x86_64 or aarch64).
# Uses shared `scripts/perf/bench_util.sh` for static ELF64 verification and
# 4-layer DevRez lease / SmartNIC (`DIORITE_ACC` / `0xd0c`) guards.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
# shellcheck source=scripts/perf/bench_util.sh
source "$ROOT/scripts/perf/bench_util.sh"

VERIFY_ONLY=0
if [[ "${1:-}" == "--verify-bins-only" ]]; then
  VERIFY_ONLY=1
  shift
fi

if [[ "$VERIFY_ONLY" -eq 1 ]]; then
  ARCH="${1:?usage: $0 --verify-bins-only <x86_64|aarch64> <bins_dir>}"
  BINS_DIR="${2:?missing bins_dir}"
else
  ARCH="${1:?usage: $0 [--verify-bins-only] <x86_64|aarch64> <bins_dir> <suite_dir> <out_dir>}"
  BINS_DIR="${2:?missing bins_dir}"
  SUITE_DIR="${3:?missing suite_dir}"
  OUT_DIR="${4:?missing out_dir}"
fi

case "$ARCH" in
  x86_64|aarch64) ;;
  *) echo "ERROR: unsupported ARCH='$ARCH' (expected x86_64 or aarch64)" >&2; exit 2 ;;
esac

bench_verify_static_elf_dir "$ARCH" "$BINS_DIR"
if [[ "$VERIFY_ONLY" -eq 1 ]]; then
  exit 0
fi

JOBS="${JOBS:-16}"
REPS="${REPS:-3}"
TIMEOUT_S="${TIMEOUT_S:-30}"
mkdir -p "$OUT_DIR"

# Layer 1: ProdSSH cert + static runner binary + pre-audit BEFORE reserving
devrez_ensure_prodssh
if [[ -z "${RUNNER_BIN:-}" ]]; then
  if [[ "$ARCH" == "aarch64" ]]; then
    RUNNER_BIN="$SCRIPT_DIR/remote_bench_arm64"
  else
    RUNNER_BIN="$SCRIPT_DIR/remote_bench_x64"
  fi
fi
[[ -x "$RUNNER_BIN" ]] || { echo "ERROR: missing static runner $RUNNER_BIN" >&2; exit 4; }
bench_verify_static_elf "$ARCH" "$RUNNER_BIN"

PRE_JSON="$(timeout 20 "$DEVREZ_RES_BIN" --agent list --json)"
echo "PRE_AUDIT: $PRE_JSON"

LEASE_ID=""
COMPUTE_FQDN=""
REMOTE_DIR="/export/hda3/tmp/leanqbe_bench_${ARCH}_$(date -u +%Y%m%d_%H%M%S)_$$"

cleanup() {
  local rc=$?
  trap - EXIT INT TERM HUP QUIT
  devrez_release_and_post_audit "$LEASE_ID" "$COMPUTE_FQDN" "$REMOTE_DIR"
  exit "$rc"
}
trap cleanup EXIT INT TERM HUP QUIT

# Layer 2 & 3: Acquire bounded 1h lease + SmartNIC / post-SSH lscpu guard
if [[ -n "${EXISTING_LEASE_ID:-}" && -n "${EXISTING_BASE_HOST:-}" ]]; then
  LEASE_ID="$EXISTING_LEASE_ID"
  BASE_HOST="$EXISTING_BASE_HOST"
  echo "REUSING_EXISTING: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"
else
  IFS=$'\t' read -r LEASE_ID BASE_HOST < <(
    devrez_acquire_lease "$ARCH" "LeanQbe Kissat ${ARCH} bare-metal benchmark"
  )
fi
if [[ -z "$LEASE_ID" || -z "$BASE_HOST" ]]; then
  echo "ERROR: failed to parse LEASE_ID or BASE_HOST" >&2
  exit 5
fi
echo "ACQUIRED: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"

COMPUTE_FQDN="$(devrez_resolve_and_verify_host "$BASE_HOST" "$ARCH" "$OUT_DIR")"
echo "RESOLVED COMPUTE_FQDN=$COMPUTE_FQDN"
head -n 25 "$OUT_DIR/host_meta.txt"

# Stage binaries + static C runner + suite onto remote host
python3 -B - "$BINS_DIR" "$SUITE_DIR" "$REMOTE_DIR" \
  "$OUT_DIR/solvers_remote.tsv" "$OUT_DIR/cnfs_remote.tsv" <<'PY'
import json, os, sys
bdir, sdir, rdir, sout, cout = sys.argv[1:6]
spec = [
    ("C1_kissat404", "c1", "c1"),
    ("C0direct_cli", "c0direct_cli", "cli"),
    ("C4_obj_cli", "c4_obj_cli", "cli"),
    ("C0direct_bm", "c0direct_bm", "bench_main"),
    ("C4_obj_bm", "c4_obj_bm", "bench_main"),
]
lines = [
    f"{name}\t{rdir}/bins/{fname}\t{kind}\n"
    for name, fname, kind in spec if os.path.isfile(os.path.join(bdir, fname))
]
assert lines, f"No known binaries found in {bdir}"
with open(sout, "w") as f:
    f.writelines(lines)
with open(os.path.join(sdir, "manifest.json")) as mf:
    m = json.load(mf)
cnfs = m["cnfs"] if isinstance(m, dict) else m
with open(cout, "w") as f:
    for c in cnfs:
        f.write(f"{c}\t{rdir}/suite/cnfs/{c}\n")
print(f"STAGED_CONFIG: solvers={len(lines)} cnfs={len(cnfs)}")
PY

ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
  "mkdir -p '${REMOTE_DIR}/bins' '${REMOTE_DIR}/suite' && \
   (container.py run --memlimit=unlimited -r 1000 --overwrite bench -- ls >/dev/null 2>&1 || true)"

tar -C "$BINS_DIR" -cf - . | gzip -1 | \
  ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}/bins'"
tar -C "$SUITE_DIR" -cf - . | gzip -1 | \
  ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}/suite'"
scp "${DEVREZ_SSH_OPTS[@]}" "$RUNNER_BIN" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/remote_bench_static"
scp "${DEVREZ_SSH_OPTS[@]}" "$OUT_DIR/solvers_remote.tsv" "$OUT_DIR/cnfs_remote.tsv" \
  "root@${COMPUTE_FQDN}:${REMOTE_DIR}/"
ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
  "chmod +x '${REMOTE_DIR}/remote_bench_static' '${REMOTE_DIR}/bins'/*"

ssh "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
  set -euo pipefail
  if command -v gcontain >/dev/null 2>&1 && gcontain run /bench -- /bin/true >/dev/null 2>&1; then
    gcontain run /bench -- '${REMOTE_DIR}/remote_bench_static' \
      --solvers '${REMOTE_DIR}/solvers_remote.tsv' \
      --cnfs '${REMOTE_DIR}/cnfs_remote.tsv' \
      --out '${REMOTE_DIR}/results.jsonl' \
      --jobs '${JOBS}' --reps '${REPS}' --timeout '${TIMEOUT_S}'
  else
    '${REMOTE_DIR}/remote_bench_static' \
      --solvers '${REMOTE_DIR}/solvers_remote.tsv' \
      --cnfs '${REMOTE_DIR}/cnfs_remote.tsv' \
      --out '${REMOTE_DIR}/results.jsonl' \
      --jobs '${JOBS}' --reps '${REPS}' --timeout '${TIMEOUT_S}'
  fi
" 2>&1 | tee "$OUT_DIR/bench_stdout.log"

scp "${DEVREZ_SSH_OPTS[@]}" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/results.jsonl" "$OUT_DIR/results.jsonl"
echo "RETRIEVED: $OUT_DIR/results.jsonl ($(wc -l < "$OUT_DIR/results.jsonl") rows, \
$(wc -c < "$OUT_DIR/results.jsonl") bytes)"
