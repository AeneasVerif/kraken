#!/usr/bin/env bash
# Reproducible benchmark & adversarial test suite for Wasm-SFI LZ4 block codec:
# 1. Emits SysV x86-64 assembly from `lz4ClosedMod` (`Module.optInline` + `OptConfig.o3`).
# 2. Compiles native `clang -O3` baseline vs LeanQbe Wasm-SFI x86-64 (`bench_driver.c`).
# 3. Verifies differential byte-for-byte parity & all adversarial OOB/wraparound/OOF traps.
# 4. Runs multi-round pinned interleaved A/B benchmark (`bench/fastinterp/ab_robust.py`).
# 5. Builds & runs standalone verified `FastInterp Pack64` 64 KiB benchmark (`lz4_pack64_bench`).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
ROUNDS="${LZ4_BENCH_ROUNDS:-8}"
ITERS="${LZ4_BENCH_ITERS:-500}"
PACK64_ITERS="${LZ4_PACK64_ITERS:-5}"
CPU_SPEC="${LZ4_BENCH_CPU:-auto}"
SKIP_PACK64="${LZ4_SKIP_PACK64:-0}"

while [ $# -gt 0 ]; do
  case "$1" in
    --rounds) ROUNDS="$2"; shift 2 ;;
    --iters) ITERS="$2"; shift 2 ;;
    --pack64-iters) PACK64_ITERS="$2"; shift 2 ;;
    --cpu) CPU_SPEC="$2"; shift 2 ;;
    --skip-pack64) SKIP_PACK64=1; shift ;;
    -h|--help)
      echo "usage: $0 [--rounds N] [--iters N] [--pack64-iters N] [--cpu id|auto] [--skip-pack64]"
      exit 0
      ;;
    *) echo "Unknown arg: $1" >&2; exit 2 ;;
  esac
done

WORK_DIR="$(mktemp -d "${TMPDIR:-/tmp}/wasm_sfi_lz4_bench.XXXXXX")"
trap 'rm -rf "$WORK_DIR"' EXIT

pick_cc() {
  local probe_c="$WORK_DIR/probe.c"
  local probe_x="$WORK_DIR/probe"
  cat >"$probe_c" <<'EOF'
#include <stdint.h>
int main(void) { return 0; }
EOF
  try_cmd() {
    if "$@" -O3 "$probe_c" -o "$probe_x" >/dev/null 2>&1 && "$probe_x" >/dev/null 2>&1; then
      printf '%s\n' "$*"
      return 0
    fi
    return 1
  }
  if [ -n "${CC:-}" ] && try_cmd "$CC"; then return 0; fi
  if command -v clang >/dev/null 2>&1 && try_cmd clang; then return 0; fi
  local elan_clang
  for elan_clang in "$HOME"/.elan/toolchains/*/bin/clang; do
    if [ -x "$elan_clang" ]; then
      if try_cmd "$elan_clang" -isystem /usr/lib/gcc/x86_64-linux-gnu/15/include; then return 0; fi
      if try_cmd "$elan_clang"; then return 0; fi
    fi
  done
  if command -v gcc >/dev/null 2>&1 && try_cmd gcc; then return 0; fi
  if command -v cc >/dev/null 2>&1 && try_cmd cc; then return 0; fi
  echo "ERROR: no working native C compiler found" >&2
  return 1
}

CC_CMD="$(pick_cc)"
echo "CC: $CC_CMD"
$CC_CMD --version | head -n 2

echo "== 1. Emit LeanQbe Wasm-SFI x86-64 assembly (lz4ClosedMod, OptConfig.o3) =="
(cd "$ROOT" && lake env lean --run "$SCRIPT_DIR/emit_x64.lean" "$WORK_DIR/lz4_sfi_x64.s")
wc -l -c "$WORK_DIR/lz4_sfi_x64.s"

echo "== 2. Compile Native C (-O3) vs LeanQbe Wasm-SFI x86-64 binaries =="
$CC_CMD -std=c11 -O3 -Wall -Wextra -Werror -DLZ4_BENCH_MODE=0 \
  -I"$SCRIPT_DIR" "$SCRIPT_DIR/bench_driver.c" -o "$WORK_DIR/bench_native"
$CC_CMD -std=c11 -O3 -Wall -Wextra -Werror -DLZ4_BENCH_MODE=1 \
  -I"$SCRIPT_DIR" "$SCRIPT_DIR/bench_driver.c" "$WORK_DIR/lz4_sfi_x64.s" -o "$WORK_DIR/bench_sfi"

echo "== 3. Parity + Adversarial SFI Trap Verification =="
"$WORK_DIR/bench_sfi" --verify

echo "== 4. Multi-round Pinned Interleaved A/B Benchmark (rounds=$ROUNDS, iters=$ITERS) =="
python3 -B "$ROOT/bench/fastinterp/ab_robust.py" \
  --rounds "$ROUNDS" --tol 0.06 --cpu "$CPU_SPEC" \
  --stat median \
  --labels "native_O3,leanqbe_wasm_sfi_x64" \
  --emit-logs "$WORK_DIR/nat.log,$WORK_DIR/sfi.log" \
  --json "$WORK_DIR/ab_summary.json" \
  "$WORK_DIR/bench_native" "$WORK_DIR/bench_sfi" -- --iters "$ITERS"

echo "== Per-Operation Median Overhead Summary =="
python3 -B - "$WORK_DIR/nat.log" "$WORK_DIR/sfi.log" "$ITERS" <<'PY'
import re, sys

def load(path):
    out = {}
    for line in open(path):
        kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
        if "case" in kv:
            out[kv["case"]] = (int(kv["rc"]), kv.get("chk", ""), float(kv["ms"]))
    return out

nat = load(sys.argv[1])
sfi = load(sys.argv[2])
iters = int(sys.argv[3])
tot_nat = 0.0
tot_sfi = 0.0
print(f"{'case':22s} {'native_us':>10s} {'sfi_us':>10s} {'overhead':>9s} {'rc':>8s} {'chk':>10s}")
for k, (nrc, nchk, nms) in nat.items():
    src, schk, sms = sfi[k]
    assert nrc == src and nchk == schk, f"parity mismatch on {k}"
    nus = nms * 1000.0 / iters
    sus = sms * 1000.0 / iters
    tot_nat += nus
    tot_sfi += sus
    print(f"{k:22s} {nus:10.3f} {sus:10.3f} {sms/nms:8.3f}x {nrc:8d} {nchk:>10s}")
print(f"{'TOTAL_64K_SUITE':22s} {tot_nat:10.3f} {tot_sfi:10.3f} {tot_sfi/tot_nat:8.3f}x")
PY

if [ "$SKIP_PACK64" -eq 0 ]; then
  echo "== 5. Build & Run Verified FastInterp Pack64 64 KiB Benchmark =="
  (cd "$SCRIPT_DIR" && LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" \
    timeout 300 lake build --wfail lz4_pack64_bench)
  PIN_ARG=()
  if command -v taskset >/dev/null 2>&1; then
    if [ "$CPU_SPEC" = "auto" ]; then
      IDLE_CPU="$(python3 -c '
import sys; sys.path.insert(0, sys.argv[1])
from ab_robust import pick_idle_cpu
print(pick_idle_cpu(0.1))
' "$ROOT/bench/fastinterp")"
      PIN_ARG=(taskset -c "$IDLE_CPU")
    else
      PIN_ARG=(taskset -c "$CPU_SPEC")
    fi
  fi
  "${PIN_ARG[@]}" "$SCRIPT_DIR/.lake/build/bin/lz4_pack64_bench" "$PACK64_ITERS"
fi
