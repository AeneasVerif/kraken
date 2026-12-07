#!/usr/bin/env bash
# Leak-proof DevRez bare-metal Kissat benchmark runner (x86_64 or aarch64).
# Pre-flight validates ELF64 e_machine + absence of PT_INTERP via `readelf -lW`
# (avoiding fragile `file` output on static-PIE/musl/clang static binaries and
# cross-arch `ldd` false passes on aarch64 ELFs).
set -euo pipefail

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

READELF_BIN="${READELF:-$(command -v readelf || command -v llvm-readelf || true)}"
[[ -n "$READELF_BIN" ]] || { echo "ERROR: readelf / llvm-readelf not found in PATH" >&2; exit 2; }

verify_static_elf() {
  local b="$1"
  local hdr phdrs
  hdr="$("$READELF_BIN" -h "$b" 2>&1)" || {
    echo "ERROR: binary $b is not a readable ELF file" >&2
    exit 3
  }
  grep -qE 'Class:[[:space:]]+ELF64' <<<"$hdr" || {
    echo "ERROR: binary $b is not ELF64" >&2
    exit 3
  }
  if [[ "$ARCH" == "x86_64" ]]; then
    grep -qE 'Machine:[[:space:]]+Advanced Micro Devices X86-64' <<<"$hdr" || {
      echo "ERROR: binary $b is not x86-64 ELF64" >&2
      exit 3
    }
  else
    grep -qE 'Machine:[[:space:]]+AArch64' <<<"$hdr" || {
      echo "ERROR: binary $b is not AArch64 ELF64" >&2
      exit 3
    }
  fi
  phdrs="$("$READELF_BIN" -lW "$b" 2>&1)" || {
    echo "ERROR: failed to inspect ELF program headers of $b" >&2
    exit 4
  }
  if grep -qE '^[[:space:]]*INTERP([[:space:]]|$)' <<<"$phdrs"; then
    echo "ERROR: binary $b has PT_INTERP (dynamically linked); must be static!" >&2
    grep -E '^[[:space:]]*INTERP([[:space:]]|$)|Requesting program interpreter' <<<"$phdrs" >&2 || true
    exit 4
  fi
}

checked_bins=0
for b in "$BINS_DIR"/*; do
  [[ -x "$b" && -f "$b" ]] || continue
  verify_static_elf "$b"
  checked_bins=$((checked_bins + 1))
done
if [[ "$checked_bins" -eq 0 ]]; then
  echo "ERROR: no executable binaries found in $BINS_DIR" >&2
  exit 3
fi
echo "PRE_FLIGHT: $checked_bins binaries verified static ELF64 with 0 PT_INTERP ($ARCH)."

if [[ "$VERIFY_ONLY" -eq 1 ]]; then
  exit 0
fi

JOBS="${JOBS:-16}"
REPS="${REPS:-3}"
TIMEOUT_S="${TIMEOUT_S:-30}"

RES=/google/bin/releases/corp-volcano-devrez-cli/reservation.par
NE=/google/bin/releases/msv-eng/clis/ne/node_entities_cli
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [[ -z "${SSH_AUTH_SOCK:-}" ]]; then
  SSH_AUTH_SOCK="$(ls "${HOME}"/.ssh/agent/s.* 2>/dev/null | head -n 1 || true)"
  export SSH_AUTH_SOCK
fi
mkdir -p "$OUT_DIR"

# 0. Pre-flight: verify ProdSSH cert + static runner binary BEFORE reserving!
gcertstatus >/dev/null
ssh-add -L | grep -q 'id_ecdsa_google' || {
  echo "ERROR: no ProdSSH cert in SSH_AUTH_SOCK=${SSH_AUTH_SOCK:-}" >&2
  exit 2
}

if [[ -z "${RUNNER_BIN:-}" ]]; then
  if [[ "$ARCH" == "aarch64" ]]; then
    RUNNER_BIN="$SCRIPT_DIR/remote_bench_arm64"
  else
    RUNNER_BIN="$SCRIPT_DIR/remote_bench_x64"
  fi
fi
[[ -x "$RUNNER_BIN" ]] || { echo "ERROR: missing static runner $RUNNER_BIN" >&2; exit 4; }
verify_static_elf "$RUNNER_BIN"

PRE_JSON="$(timeout 20 "$RES" --agent list --json)"
echo "PRE_AUDIT: $PRE_JSON"

LEASE_ID=""
COMPUTE_FQDN=""
REMOTE_DIR="/export/hda3/tmp/leanqbe_bench_${ARCH}_$(date -u +%Y%m%d_%H%M%S)_$$"
SSH_OPTS=(
  -o BatchMode=yes
  -o StrictHostKeyChecking=no
  -o UserKnownHostsFile=/dev/null
  -o ConnectTimeout=15
)

cleanup() {
  local rc=$?
  trap - EXIT INT TERM HUP QUIT
  if [[ -n "$COMPUTE_FQDN" ]]; then
    timeout 25 ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "rm -rf '${REMOTE_DIR}'" \
      2>/dev/null || true
  fi
  if [[ -n "$LEASE_ID" ]]; then
    for attempt in 1 2 3; do
      if timeout 25 "$RES" release "$LEASE_ID" 2>&1; then break; fi
      sleep 2
    done
    if timeout 20 "$RES" --agent list --json | grep -q "$LEASE_ID"; then
      timeout 25 stubby call blade:ti-devrez-devrez DevRezService.DeleteReservation \
        "reservation_id: '${LEASE_ID}'" || true
    fi
  fi
  POST_JSON="$(timeout 20 "$RES" --agent list --json || true)"
  echo "POST_AUDIT: $POST_JSON"
  exit "$rc"
}
trap cleanup EXIT INT TERM HUP QUIT

# 1. Acquire short 1h lease via DPQ on kernel-development (with family fallback for ARM64)
acquire_lease() {
  local fam="$1" gen="$2"
  echo "Requesting DevRez lease: pool=kernel-development family=$fam genus=$gen duration=1h..." >&2
  timeout 600 "$RES" --agent request \
    -o kernel-development -f "$fam" -g "$gen" --setup_name='*' \
    --duration=1h --cli_poll_timeout=8m \
    --purpose="LeanQbe Kissat ${ARCH} bare-metal benchmark" --json
}

if [[ -n "${EXISTING_LEASE_ID:-}" && -n "${EXISTING_BASE_HOST:-}" ]]; then
  LEASE_ID="$EXISTING_LEASE_ID"
  BASE_HOST="$EXISTING_BASE_HOST"
  echo "REUSING_EXISTING: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"
else
  REQ_OUT=""
  if [[ "$ARCH" == "x86_64" ]]; then
    REQ_OUT="$(
      acquire_lease astoria turin || acquire_lease astoria genoa || acquire_lease arcadia milan
    )"
  else
    REQ_OUT="$(acquire_lease athena maple || acquire_lease conan altra)"
  fi
  echo "REQ_OUT: $REQ_OUT"
  LEASE_ID="$(python3 -c '
import json, sys
lines = [l for l in sys.stdin if l.strip().startswith("{")]
d = json.loads(lines[-1])
print(d.get("reservation_id") or d.get("id") or "")
' <<< "$REQ_OUT")"
  BASE_HOST="$(python3 -c '
import json, sys
lines = [l for l in sys.stdin if l.strip().startswith("{")]
d = json.loads(lines[-1])
h = d.get("hostnames") or d.get("hosts") or []
print(h[0] if h else "")
' <<< "$REQ_OUT")"
fi
if [[ -z "$LEASE_ID" || -z "$BASE_HOST" ]]; then
  echo "ERROR: failed to parse LEASE_ID or BASE_HOST" >&2
  exit 5
fi
echo "ACQUIRED: LEASE_ID=$LEASE_ID BASE_HOST=$BASE_HOST"

# 2. SmartNIC vs Compute-Node guard via node_entities_cli
NE_OUT="$("$NE" lookup "$BASE_HOST" 2>&1 || true)"
echo "$NE_OUT" > "$OUT_DIR/node_entities.txt"
COMPUTE_HOST="$(python3 - "$BASE_HOST" "$ARCH" "$NE_OUT" <<'PY'
import re, sys
base, arch, txt = sys.argv[1], sys.argv[2], sys.argv[3]
target_arch = "X86_64" if arch == "x86_64" else "ARM64"
blocks = re.split(r"(?m)^(?=\s*Entity\s+)", txt)
cands = []
for b in blocks:
    if "DIORITE_ACC" in b:
        continue
    if target_arch in b:
        m = re.search(r"(?i)(?:hostname|fqdn|machine_name|name)\s*[:=]\s*([a-z0-9_-]+)", b)
        if m:
            h = m.group(1).split(".")[0]
            if h.startswith(base):
                cands.append((0 if "-n1" in h else 1, h))
if cands:
    if arch == "aarch64":
        cands.sort(key=lambda x: x[0])
    else:
        cands.sort(key=lambda x: -x[0])
    print(cands[0][1])
else:
    print(base)
PY
)"
COMPUTE_FQDN="${COMPUTE_HOST}.prod.google.com"
echo "RESOLVED COMPUTE_FQDN=$COMPUTE_FQDN"

# 3. Post-SSH lscpu guard (abort if wrong arch or 16C SmartNIC!)
LSCPU_OUT="$(ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "uname -a; lscpu")"
echo "$LSCPU_OUT" > "$OUT_DIR/host_meta.txt"
echo "$LSCPU_OUT" | head -n 25
if [[ "$ARCH" == "x86_64" ]]; then
  echo "$LSCPU_OUT" | grep -q "x86_64" || { echo "ERROR: remote host is not x86_64!" >&2; exit 6; }
else
  echo "$LSCPU_OUT" | grep -q "aarch64" || { echo "ERROR: remote host is not aarch64!" >&2; exit 6; }
  if echo "$LSCPU_OUT" | grep -Eq "0xd0c|Neoverse-N1" && \
     echo "$LSCPU_OUT" | grep -Eq "^CPU\(s\):\s*16\b"; then
    echo "ERROR: landed on 16-core Diorite SmartNIC! Aborting." >&2
    exit 6
  fi
fi

# 4. Provision /bench container and stage binaries + static C runner + suite
python3 - "$BINS_DIR" "$SUITE_DIR" "$REMOTE_DIR" \
  "$OUT_DIR/solvers_remote.tsv" "$OUT_DIR/cnfs_remote.tsv" <<'PY'
import json, os, sys
bdir, sdir, rdir, sout, cout = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
spec = [
    ("C1_kissat404", "c1", "c1"),
    ("C0direct_cli", "c0direct_cli", "cli"),
    ("C4_obj_cli", "c4_obj_cli", "cli"),
    ("C0direct_bm", "c0direct_bm", "bench_main"),
    ("C4_obj_bm", "c4_obj_bm", "bench_main"),
]
lines = []
for name, fname, kind in spec:
    if os.path.isfile(os.path.join(bdir, fname)):
        lines.append(f"{name}\t{rdir}/bins/{fname}\t{kind}\n")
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

ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
  "mkdir -p '${REMOTE_DIR}/bins' '${REMOTE_DIR}/suite' && \
   (container.py run --memlimit=unlimited -r 1000 --overwrite bench -- ls >/dev/null 2>&1 || true)"

tar -C "$BINS_DIR" -cf - . | gzip -1 | \
  ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}/bins'"
tar -C "$SUITE_DIR" -cf - . | gzip -1 | \
  ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "tar -xzf - -C '${REMOTE_DIR}/suite'"
scp "${SSH_OPTS[@]}" "$RUNNER_BIN" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/remote_bench_static"
scp "${SSH_OPTS[@]}" "$OUT_DIR/solvers_remote.tsv" "$OUT_DIR/cnfs_remote.tsv" \
  "root@${COMPUTE_FQDN}:${REMOTE_DIR}/"
ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" \
  "chmod +x '${REMOTE_DIR}/remote_bench_static' '${REMOTE_DIR}/bins'/*"

# 5. Execute static C runner inside unlimited /bench container (zero prod OS deps!)
ssh "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}" "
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

# 6. Retrieve results JSONL
scp "${SSH_OPTS[@]}" "root@${COMPUTE_FQDN}:${REMOTE_DIR}/results.jsonl" "$OUT_DIR/results.jsonl"
echo "RETRIEVED: $OUT_DIR/results.jsonl ($(wc -l < "$OUT_DIR/results.jsonl") rows, \
$(wc -c < "$OUT_DIR/results.jsonl") bytes)"
