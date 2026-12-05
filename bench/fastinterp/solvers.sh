#!/usr/bin/env bash
# Verified pure-Lean FastInterp real-solver benchmark harness vs native C (-O3).
#
# Runs `fastinterp_bench self-test`, micro/checker suites (Collatz, LRAT, Arisca,
# 486-fn Bitblast), and 18 real 422-fn Kissat SAT/UNSAT + canary CNFs under
# `timeout` + `systemd-run --user --scope --slice=leanqbe-builds.slice`,
# asserting exact return-code agreement with native C (`clang -O3`) and printing
# a clean comparison table split into `compile_ms`, `initMem_ms`, `runSafe_ms`,
# `run_ms`, native C `ms`, and `runSafe / C` ratio.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

BIN="$ROOT/.lake/build/bin/fastinterp_bench"
MEM_MAX="${FI_BENCH_MEM:-16G}"
WORK_MIB="${FI_BENCH_WORK_MIB:-4}"
WORK_BYTES="$((WORK_MIB * 1024 * 1024))"
FUEL="${FI_BENCH_FUEL:-1000000000}"

MODE_FLAGS=()
while [ "$#" -gt 0 ]; do
  case "$1" in
    --no-prepass|--prepass|--no-fuse|--fuse)
      MODE_FLAGS+=("$1")
      shift
      ;;
    -h|--help)
      echo "usage: $0 [--no-prepass | --prepass] [--no-fuse | --fuse]"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument '$1'" >&2
      exit 2
      ;;
  esac
done

if [ "${SKIP_BUILD:-0}" != "1" ] || [ ! -x "$BIN" ]; then
  echo "== 0. Building fastinterp_bench (bounded) =="
  env -u LAKE_CACHE_DIR bash "$ROOT/scripts/build_bounded.sh" \
    -j 6 -m 32G -t 1500 --wfail fastinterp_bench
fi

USE_SYSTEMD=0
if command -v systemd-run >/dev/null 2>&1 \
    && systemd-run --user --scope --quiet --slice=leanqbe-builds.slice true >/dev/null 2>&1; then
  USE_SYSTEMD=1
fi

run_bounded() {
  local tsec="$1"
  shift
  if [ "$USE_SYSTEMD" -eq 1 ]; then
    timeout "$tsec" systemd-run --user --scope --quiet --slice=leanqbe-builds.slice \
      -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill "$@"
  else
    timeout "$tsec" "$@"
  fi
}

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-fi-bench.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

echo "== 1. Running fastinterp_bench self-test (${MODE_FLAGS[*]:-default prepass+fuse}) =="
run_bounded 120 "$BIN" "${MODE_FLAGS[@]}" self-test

echo ""
echo "== 2. Building native C (-O3) baselines in $TMP =="
cat >"$TMP/collatz_c.c" <<'EOF'
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

__attribute__((noinline))
static uint64_t collatz_check(uint64_t x, uint64_t f) {
  for (;;) {
    if (x == 1ULL) return 1ULL;
    if (x == 0ULL) return 0ULL;
    if (f == 0ULL) return 0ULL;
    f -= 1ULL;
    if (x & 1ULL) {
      if (x > 6148914691236517204ULL) return 0ULL;
      x = x * 3ULL + 1ULL;
    } else {
      x >>= 1ULL;
    }
  }
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  uint64_t n = strtoull(argv[1], NULL, 10);
  uint64_t fuel = strtoull(argv[2], NULL, 10);
  uint64_t iters = strtoull(argv[3], NULL, 10);
  volatile uint64_t vn = n, vfuel = fuel;
  uint64_t rc = 0;
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  for (uint64_t i = 0; i < iters; i++) {
    rc = collatz_check(vn, vfuel);
  }
  clock_gettime(CLOCK_MONOTONIC, &t1);
  double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 +
              (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
  printf("rc=%llu ms=%.3f\n", (unsigned long long)rc, ms);
  return 0;
}
EOF
CC="${CC:-clang}"
timeout 30 "$CC" -std=c99 -O3 -Wall -Wextra -Werror "$TMP/collatz_c.c" -o "$TMP/collatz_c"
timeout 120 bash "$ROOT/bench/kissat/build_c0_direct.sh" \
  --out-dir "$TMP/c0" --out "$TMP/kissat_c"

echo ""
echo "== 3. Generating deterministic SAT/UNSAT & canary CNFs =="
mkdir -p "$TMP/cnfs" "$TMP/canaries"
timeout 30 python3 -B "$ROOT/bench/kissat/gen_canary_cnfs.py" "$TMP/canaries" >/dev/null
timeout 30 python3 -B - "$ROOT" "$TMP/cnfs" <<'PY'
import sys
root, out_dir = sys.argv[1], sys.argv[2]
sys.path.insert(0, f"{root}/bench/kissat")
from cnf_families import gen_php, gen_rand3sat, write_cnf

for p in (4, 5, 6, 7):
    nv, cls = gen_php(p, p - 1)
    write_cnf(f"{out_dir}/php_{p}_{p-1}.cnf", nv, cls)

for n, m, seed, tag in [
    (50, 200, 1, "r3sat_50_200_sat"),
    (75, 320, 3, "r3sat_75_320_sat"),
    (50, 230, 2, "r3sat_50_230_unsat"),
    (100, 426, 7, "r3sat_100_426_unsat"),
]:
    nv, cls = gen_rand3sat(n, m, seed)
    write_cnf(f"{out_dir}/{tag}.cnf", nv, cls)
PY

KISSAT_CNFS=(
  "$TMP/cnfs/php_4_3.cnf"
  "$TMP/cnfs/php_5_4.cnf"
  "$TMP/cnfs/php_6_5.cnf"
  "$TMP/cnfs/php_7_6.cnf"
  "$TMP/cnfs/r3sat_50_200_sat.cnf"
  "$TMP/cnfs/r3sat_75_320_sat.cnf"
  "$TMP/cnfs/r3sat_50_230_unsat.cnf"
  "$TMP/cnfs/r3sat_100_426_unsat.cnf"
  "$TMP/canaries/c01_bva_prod6_8x32.cnf"
  "$TMP/canaries/c02_miter_add16.cnf"
  "$TMP/canaries/c03_sweep_cone230.cnf"
  "$TMP/canaries/c04_xor3_sys_n60.cnf"
  "$TMP/canaries/c04_urquhart_u4.cnf"
  "$TMP/canaries/c06_deep_chrono_180.cnf"
  "$TMP/canaries/c08_pebbling_h8.cnf"
  "$TMP/canaries/c08_schur_3_14.cnf"
  "$TMP/canaries/c08_mycielski5_4col.cnf"
  "$TMP/canaries/c09_big_backbone_500.cnf"
)

echo ""
echo "== 4. Running FastInterp vs native C (-O3) measurements =="
FI_LOG="$TMP/fi.log"
C_LOG="$TMP/c.log"
: >"$FI_LOG"
: >"$C_LOG"

# Collatz (pure-register loop throughput)
run_bounded 60 "$BIN" "${MODE_FLAGS[@]}" collatz --n 27 --fuel 200 --iters 10000 >>"$FI_LOG"
printf 'collatz_27_200x10000\t%s\n' "$(run_bounded 30 "$TMP/collatz_c" 27 200 10000)" >>"$C_LOG"
run_bounded 60 "$BIN" "${MODE_FLAGS[@]}" collatz --n 837799 --fuel 1000 --iters 2000 >>"$FI_LOG"
printf 'collatz_837799_1000x2000\t%s\n' \
  "$(run_bounded 30 "$TMP/collatz_c" 837799 1000 2000)" >>"$C_LOG"

# Non-Kissat verified solvers/checkers (LRAT, Arisca, 486-fn Bitblast)
run_bounded 60 "$BIN" "${MODE_FLAGS[@]}" lrat --work-bytes 512 --iters 1000 >>"$FI_LOG"
run_bounded 60 "$BIN" "${MODE_FLAGS[@]}" arisca --work-bytes 16384 --iters 50 >>"$FI_LOG"
run_bounded 60 "$BIN" "${MODE_FLAGS[@]}" bv --fuel 16 --work-bytes 4096 --iters 200 >>"$FI_LOG"

# 422-fn Kissat real SAT/UNSAT + canary CNFs (compiled once per batch)
run_bounded 180 "$BIN" "${MODE_FLAGS[@]}" kissat --work-mib "$WORK_MIB" --fuel "$FUEL" \
  --check-model "${KISSAT_CNFS[@]}" >>"$FI_LOG"
run_bounded 60 "$TMP/kissat_c" "$WORK_BYTES" "$FUEL" "${KISSAT_CNFS[@]}" >>"$C_LOG"

echo ""
timeout 30 python3 -B - "$FI_LOG" "$C_LOG" <<'PY'
import math, os, re, sys

fi_path, c_path = sys.argv[1], sys.argv[2]

def parse_kv(line: str) -> dict[str, str]:
    return dict(re.findall(r"(\w+)=([^\s]+)", line))

c_rows: dict[str, tuple[int, float]] = {}
for ln in open(c_path, encoding="utf-8"):
    ln = ln.strip()
    if not ln:
        continue
    parts = ln.split("\t")
    if parts[0].startswith("collatz_"):
        kv = parse_kv(parts[1])
        c_rows[parts[0]] = (int(kv["rc"]), float(kv["ms"]))
    else:
        name = os.path.basename(parts[0])
        c_rows[name] = (int(parts[1]), float(parts[2]))

print("| Workload | rc | compile (ms) | initMem (ms) | runSafe (ms) | run (ms) | Native C -O3 (ms) | runSafe / C |")
print("|---|---:|---:|---:|---:|---:|---:|---:|")

ratios_kissat: list[float] = []
failures: list[str] = []

for ln in open(fi_path, encoding="utf-8"):
    ln = ln.strip()
    if not ln:
        continue
    kv = parse_kv(ln)
    bench = kv["bench"]
    rc = int(kv["rc"])
    comp = float(kv["compile_ms"])
    imem = float(kv["initMem_ms"])
    rsafe = float(kv["runSafe_ms"])
    rtot = float(kv["run_ms"])
    iters = int(kv["iters"])

    if bench == "collatz":
        key = f"collatz_{kv['n']}_{kv['fuel']}x{iters}"
        label = f"collatz({kv['n']},{kv['fuel']}) x{iters}"
    elif bench == "lrat":
        key = ""
        label = f"lrat(nvAccept) x{iters}"
    elif bench == "arisca":
        key = ""
        label = f"arisca(mul2) x{iters}"
    elif bench == "bv":
        key = ""
        label = f"bv(BCONST false, 486-fn) x{iters}"
    elif bench == "kissat":
        key = os.path.basename(kv["file"])
        mdl = " [model ok]" if kv.get("model") == "ok" else ""
        label = f"kissat:{key}{mdl}"
    else:
        continue

    if key and key in c_rows:
        c_rc, c_ms = c_rows[key]
        if c_rc != rc:
            failures.append(f"{label}: rc mismatch (FastInterp={rc} vs C={c_rc})")
        ratio = rsafe / c_ms if c_ms > 0.0 else float("inf")
        if bench == "kissat" and c_ms >= 0.05:
            ratios_kissat.append(ratio)
        c_str = f"{c_ms:.3f}"
        r_str = f"{ratio:.1f}x"
    else:
        c_str = "-"
        r_str = "-"

    print(
        f"| {label} | {rc} | {comp:.3f} | {imem:.3f} | {rsafe:.3f} | "
        f"{rtot:.3f} | {c_str} | {r_str} |"
    )

if ratios_kissat:
    ratios_sorted = sorted(ratios_kissat)
    gmean = math.exp(sum(math.log(r) for r in ratios_kissat) / len(ratios_kissat))
    med = ratios_sorted[len(ratios_sorted) // 2]
    print("")
    print(
        f"Kissat 422-fn ({len(ratios_kissat)} CNFs): "
        f"geomean={gmean:.1f}x native C -O3, median={med:.1f}x, "
        f"range=[{ratios_sorted[0]:.1f}x .. {ratios_sorted[-1]:.1f}x]"
    )

if failures:
    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    sys.exit(1)
PY
echo "== FastInterp real-solver benchmark suite: ALL PASSED =="
