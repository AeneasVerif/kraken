#!/usr/bin/env bash
# Verified pure-Lean FastInterp multi-C0 benchmark harness vs native C (-O3).
#
# Runs `fastinterp_bench self-test`, all non-Kissat C0/QBE suites (Collatz incl.
# long-loop `collatz_sweep`, UnionFind `call`+`inline`, LRAT `nvAccept`+`chain2000`,
# `81`-fn BigNum 4 kernels, `46`-fn Arisca `mul2`+`u_array_16`, `519`-fn Bitblast
# `BCONST false`+`mul_dist5`, `557`-fn CEC `nvProb`+`mul5_fraig`), and 18 real
# `455`-fn Kissat (`454`-fn core) SAT/UNSAT + canary CNFs on a pinned single CPU core
# (`taskset`) with best-of-R (`--reps`) timing under `timeout` + `systemd-run --user --scope`,
# asserting exact return-code & checksum agreement with native C (`clang -O3`).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"

BIN="$ROOT/.lake/build/bin/fastinterp_bench"
MEM_MAX="${FI_BENCH_MEM:-16G}"
WORK_MIB="${FI_BENCH_WORK_MIB:-4}"
WORK_BYTES="$((WORK_MIB * 1024 * 1024))"
FUEL="${FI_BENCH_FUEL:-1000000000}"
REPS="${FI_BENCH_REPS:-3}"
CPU_SPEC="${FI_BENCH_CPU:-auto}"
PIN_ENABLE=1

MODE_FLAGS=()
HAS_PAR_FLAG=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --serial|--parallel)
      HAS_PAR_FLAG=1
      MODE_FLAGS+=("$1")
      shift
      ;;
    --no-prepass|--prepass|--no-slot-alloc|--slot-alloc|--no-fuse|--fuse|--no-pack64|--pack64|--inl-tuned|--inl-def40|--inl-b5|--inl-none)
      MODE_FLAGS+=("$1")
      shift
      ;;
    --reps)
      [ "$#" -ge 2 ] || { echo "ERROR: --reps requires an integer" >&2; exit 2; }
      REPS="$2"
      shift 2
      ;;
    --cpu)
      [ "$#" -ge 2 ] || { echo "ERROR: --cpu requires <id|auto>" >&2; exit 2; }
      CPU_SPEC="$2"
      PIN_ENABLE=1
      shift 2
      ;;
    --no-pin)
      PIN_ENABLE=0
      shift
      ;;
    -h|--help)
      echo "usage: $0 [--reps <R>] [--cpu <id|auto> | --no-pin] [--no-prepass | --prepass] [--no-fuse | --fuse]"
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
  bash "$ROOT/scripts/beam_bounded.sh" stop >/dev/null 2>&1 || true
  env -u C_INCLUDE_PATH -u CPATH bash "$ROOT/scripts/build_bounded.sh" \
    -j "${FI_BUILD_JOBS:-2}" -m "${FI_BUILD_MEM:-18G}" -t 1200 --wfail fastinterp_bench
fi

pick_idle_cpu() {
  python3 -B - <<'PY'
import os, pathlib, time

allowed = sorted(os.sched_getaffinity(0))
def read_stat():
    out = {}
    for ln in pathlib.Path("/proc/stat").read_text().splitlines():
        if ln.startswith("cpu") and ln[3:4].isdigit():
            ps = ln.split()
            cid = int(ps[0][3:])
            vals = [int(x) for x in ps[1:9]]
            idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
            out[cid] = (idle, sum(vals))
    return out

s0 = read_stat()
time.sleep(0.10)
s1 = read_stat()
idle_frac = {
    c: ((s1[c][0] - s0[c][0]) / (s1[c][1] - s0[c][1]) if (s1[c][1] - s0[c][1]) > 0 else 1.0)
    for c in allowed if c in s0 and c in s1
}
best_cpu, best_score = allowed[0], (-1.0, -1.0)
for c in allowed:
    sib_p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
    sibs = [c]
    if sib_p.is_file():
        sibs = []
        for part in sib_p.read_text().strip().split(","):
            if "-" in part:
                a, b = part.split("-", 1)
                sibs.extend(range(int(a), int(b) + 1))
            else:
                sibs.append(int(part))
    sc = (min(idle_frac.get(x, 0.5) for x in sibs), idle_frac.get(c, 0.5))
    if sc > best_score:
        best_score, best_cpu = sc, c
print(f"{best_cpu} {idle_frac.get(best_cpu, 1.0) * 100.0:.1f}")
PY
}

PIN_PREFIX=()
refresh_pin() {
  if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
    if [ "$CPU_SPEC" = "auto" ]; then
      local info cpu pct
      info="$(pick_idle_cpu)"
      read -r cpu pct <<<"$info"
      PIN_PREFIX=(taskset -c "$cpu")
    else
      PIN_PREFIX=(taskset -c "$CPU_SPEC")
    fi
  else
    PIN_PREFIX=()
  fi
}

if [ "$PIN_ENABLE" -eq 1 ] && command -v taskset >/dev/null 2>&1; then
  if [ "$HAS_PAR_FLAG" -eq 0 ]; then
    MODE_FLAGS=(--serial "${MODE_FLAGS[@]}")
  fi
  refresh_pin
  echo "== Pinning benchmark processes via taskset (${PIN_PREFIX[*]}, cpu=${CPU_SPEC}, best-of-${REPS}) =="
else
  echo "== Running unpinned (best-of-${REPS}) =="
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
      -p "MemoryMax=$MEM_MAX" -p MemorySwapMax=0 -p OOMPolicy=kill "${PIN_PREFIX[@]}" "$@"
  else
    timeout "$tsec" "${PIN_PREFIX[@]}" "$@"
  fi
}

TMP="$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-fi-bench.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT

echo "== 1. Running fastinterp_bench self-test (${MODE_FLAGS[*]:-default prepass+slot_alloc+fuse+pack64}) =="
run_bounded 180 "$BIN" "${MODE_FLAGS[@]}" self-test

echo ""
echo "== 2. Building native C (-O3) baselines across all 8 C0 programs in $TMP =="
CC="${CC:-clang}"
export CC
timeout 120 bash "$ROOT/bench/kissat/build_c0_direct.sh" \
  --out-dir "$TMP/c0" --out "$TMP/kissat_c"
timeout 30 python3 -B "$ROOT/bench/fastinterp/extract_c0_prog.py" \
  --root "$ROOT" --out-dir "$TMP/c0_ext" --target all

C0_CFLAGS=(-std=c99 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror
  -Wno-unused-variable -Wno-unused-parameter "-I$ROOT/LeanQbe/T/Frontend/C0")
DRV_CFLAGS=(-std=c99 -O3 -Wall -Wextra -Werror)
DRV="$ROOT/bench/fastinterp/c0_bench_driver.c"

for src in arisca_c0.c bignum_r0.c bignum_r1.c bitblast_c0.c cec_c0.c; do
  timeout 60 "$CC" "${C0_CFLAGS[@]}" -c "$TMP/c0_ext/$src" -o "$TMP/c0_ext/${src%.c}.o"
done
timeout 30 "$CC" "${C0_CFLAGS[@]}" -c "$ROOT/bench/fastinterp/lrat_bytes_c.c" \
  -o "$TMP/c0_ext/lrat_bytes_c.o"

timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_COLLATZ -DCOLLATZ_IN_C "$DRV" -o "$TMP/collatz_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_UF -DUF_IN_C "$DRV" -o "$TMP/uf_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_LRAT "$DRV" "$TMP/c0_ext/lrat_bytes_c.o" -o "$TMP/lrat_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BIGNUM "$DRV" \
  "$TMP/c0_ext/bignum_r0.o" "$TMP/c0_ext/bignum_r1.o" -o "$TMP/bignum_c"
timeout 30 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_ARISCA "$DRV" "$TMP/c0_ext/arisca_c0.o" -o "$TMP/arisca_c"
timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_BV "$DRV" \
  "$TMP/c0_ext/bitblast_c0.o" "$TMP/c0/obj_fidelity"/src_*.o -o "$TMP/bv_c"
timeout 60 "$CC" "${DRV_CFLAGS[@]}" -DBENCH_CEC "$DRV" \
  "$TMP/c0_ext/cec_c0.o" "$TMP/c0_ext/bitblast_c0.o" "$TMP/c0/obj_fidelity"/src_*.o -o "$TMP/cec_c"

echo ""
echo "== 3. Generating deterministic C0 workloads & 18 SAT/UNSAT + canary CNFs =="
mkdir -p "$TMP/wk" "$TMP/cnfs" "$TMP/canaries"
timeout 60 python3 -B "$ROOT/bench/fastinterp/gen_c0_workloads.py" \
  --root "$ROOT" --out-dir "$TMP/wk"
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
echo "== 4. Running FastInterp vs native C (-O3) measurements (best-of-${REPS}) =="
FI_LOG="$TMP/fi.log"
C_LOG="$TMP/c.log"
: >"$FI_LOG"
: >"$C_LOG"

FI_CMD=("$BIN" "${MODE_FLAGS[@]}" --reps "$REPS")

# 1. Collatz (short entry-bound rows + long-loop `collatz_sweep(200000,1000)` throughput row)
refresh_pin
run_bounded 60 "${FI_CMD[@]}" collatz --n 27 --fuel 200 --iters 10000 >>"$FI_LOG"
printf 'collatz_27_200x10000\t%s\n' \
  "$(run_bounded 30 "$TMP/collatz_c" --reps "$REPS" 27 200 10000)" >>"$C_LOG"
run_bounded 60 "${FI_CMD[@]}" collatz --n 837799 --fuel 1000 --iters 2000 >>"$FI_LOG"
printf 'collatz_837799_1000x2000\t%s\n' \
  "$(run_bounded 30 "$TMP/collatz_c" --reps "$REPS" 837799 1000 2000)" >>"$C_LOG"
run_bounded 120 "${FI_CMD[@]}" collatz --sweep --n 200000 --fuel 1000 --iters 1 >>"$FI_LOG"
printf 'collatz_sweep_200000_1000x1\t%s\n' \
  "$(run_bounded 60 "$TMP/collatz_c" --reps "$REPS" --sweep 200000 1000 1)" >>"$C_LOG"

# 2. Union-Find (`call` vs `inline`, N=65536, rounds=40)
refresh_pin
run_bounded 180 "${FI_CMD[@]}" uf --mode call --n 65536 --rounds 40 --iters 1 >>"$FI_LOG"
printf 'uf_call_65536_40x1\t%s\n' \
  "$(run_bounded 60 "$TMP/uf_c" --reps "$REPS" call 65536 40)" >>"$C_LOG"
run_bounded 180 "${FI_CMD[@]}" uf --mode inline --n 65536 --rounds 40 --iters 1 >>"$FI_LOG"
printf 'uf_inline_65536_40x1\t%s\n' \
  "$(run_bounded 60 "$TMP/uf_c" --reps "$REPS" inline 65536 40)" >>"$C_LOG"

# 3. LRAT (`nvAccept` + 2000-step RUP/del `lrat_chain`)
refresh_pin
run_bounded 60 "${FI_CMD[@]}" lrat --work-bytes 512 --iters 1000 >>"$FI_LOG"
printf 'lrat_nv_1000\t%s\n' \
  "$(run_bounded 30 "$TMP/lrat_c" --reps "$REPS" --builtin-nv --work-bytes 512 --iters 1000)" >>"$C_LOG"
run_bounded 180 "${FI_CMD[@]}" lrat \
  --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
  --work-bytes 2097152 --iters 50 >>"$FI_LOG"
printf 'lrat_chain_50\t%s\n' \
  "$(run_bounded 60 "$TMP/lrat_c" --reps "$REPS" \
    --cnf "$TMP/wk/lrat_chain.cnf" --lrat "$TMP/wk/lrat_chain.lrat" \
    --work-bytes 2097152 --iters 50)" >>"$C_LOG"

# 4. BigNum (`81`-fn `LcnfC0BigNum`: `bn_mul_16`, `bn_mul_64`, `bn_add_64`, `bn_divmod_64_32`)
refresh_pin
run_bounded 180 "${FI_CMD[@]}" bignum >>"$FI_LOG"
while IFS= read -r bn_ln; do
  [ -n "$bn_ln" ] && printf 'bignum\t%s\n' "$bn_ln" >>"$C_LOG"
done < <(run_bounded 60 "$TMP/bignum_c" --reps "$REPS")

# 5. Arisca (`46`-fn `ariscaFiMod`: `mul2` + `16x16` `u_array_16`)
refresh_pin
run_bounded 60 "${FI_CMD[@]}" arisca --work-bytes 16384 --iters 50 >>"$FI_LOG"
printf 'arisca_mul2_50\t%s\n' \
  "$(run_bounded 30 "$TMP/arisca_c" --reps "$REPS" --builtin-mul2 --work-bytes 16384 --iters 50)" >>"$C_LOG"
run_bounded 180 "${FI_CMD[@]}" arisca \
  --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
  --work-bytes 4194304 --iters 20 >>"$FI_LOG"
printf 'arisca_u16_20\t%s\n' \
  "$(run_bounded 60 "$TMP/arisca_c" --reps "$REPS" \
    --aig "$TMP/wk/u_array_16.aig" --art "$TMP/wk/u_array_16.art" \
    --work-bytes 4194304 --iters 20)" >>"$C_LOG"

# 6. Bitblast (`519`-fn `bvFiMod`: `BCONST false` + 5-bit `a*(b+c)!=a*b+a*c`)
refresh_pin
run_bounded 60 "${FI_CMD[@]}" bv --fuel 16 --work-bytes 4096 --iters 200 >>"$FI_LOG"
printf 'bv_triv_200\t%s\n' \
  "$(run_bounded 30 "$TMP/bv_c" --reps "$REPS" --builtin-triv --fuel 16 --work-bytes 4096 --iters 200)" >>"$C_LOG"
run_bounded 180 "${FI_CMD[@]}" bv \
  --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1 >>"$FI_LOG"
printf 'bv_dist5_1\t%s\n' \
  "$(run_bounded 60 "$TMP/bv_c" --reps "$REPS" \
    --prog "$TMP/wk/bv_mul_dist5.bvp" --fuel 100000000 --work-bytes 4194304 --iters 1)" >>"$C_LOG"

# 7. CEC v2 (`557`-fn `cecFiMod`: `nvProb` + `mul5_fraig` Wallace-vs-array)
refresh_pin
run_bounded 60 "${FI_CMD[@]}" cec --work-bytes 4096 --iters 200 >>"$FI_LOG"
printf 'cec_nv_200\t%s\n' \
  "$(run_bounded 30 "$TMP/cec_c" --reps "$REPS" --builtin-nv --work-bytes 4096 --iters 200)" >>"$C_LOG"
run_bounded 180 "${FI_CMD[@]}" cec \
  --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
  --work-bytes 4194304 --iters 5 >>"$FI_LOG"
printf 'cec_mul5_5\t%s\n' \
  "$(run_bounded 60 "$TMP/cec_c" --reps "$REPS" \
    --prob "$TMP/wk/cec_mul5_fraig.prob" --hints "$TMP/wk/cec_mul5_fraig.hints" \
    --work-bytes 4194304 --iters 5)" >>"$C_LOG"

# 8. 455-fn Kissat (454-fn core) real SAT/UNSAT + canary CNFs (compiled once per batch; C run REPS times for best-of-R)
refresh_pin
run_bounded 300 "${FI_CMD[@]}" kissat --work-mib "$WORK_MIB" --fuel "$FUEL" \
  --check-model "${KISSAT_CNFS[@]}" >>"$FI_LOG"
for ((rep = 1; rep <= REPS; rep++)); do
  run_bounded 60 "$TMP/kissat_c" "$WORK_BYTES" "$FUEL" "${KISSAT_CNFS[@]}" >>"$C_LOG"
done

echo ""
timeout 30 python3 -B - "$FI_LOG" "$C_LOG" <<'PY'
import math, os, re, sys

fi_path, c_path = sys.argv[1], sys.argv[2]

def parse_kv(line: str) -> dict[str, str]:
    return dict(re.findall(r"(\w+)=([^\s]+)", line))

c_rows: dict[str, tuple[int, float, str]] = {}
for ln in open(c_path, encoding="utf-8"):
    ln = ln.strip()
    if not ln:
        continue
    parts = ln.split("\t")
    tag = parts[0]
    if len(parts) == 2:
        kv = parse_kv(parts[1])
        key = f"bignum_{kv['case']}" if tag == "bignum" else tag
        rc = int(kv["rc"])
        ms = float(kv["ms"])
        chk = kv.get("chk", "")
    else:
        key = os.path.basename(parts[0])
        rc = int(parts[1])
        ms = float(parts[2])
        chk = ""
    if key in c_rows:
        prev_rc, prev_ms, prev_chk = c_rows[key]
        if prev_rc != rc:
            print(f"FAIL: C non-deterministic rc on {key}: {prev_rc} vs {rc}", file=sys.stderr)
            sys.exit(1)
        c_rows[key] = (rc, min(prev_ms, ms), chk or prev_chk)
    else:
        c_rows[key] = (rc, ms, chk)

print("| Workload | rc | compile (ms) | initMem (ms) | runSafe (ms) | run (ms) | Native C -O3 (ms) | runSafe / C |")
print("|---|---:|---:|---:|---:|---:|---:|---:|")

ratios_kissat: list[float] = []
ratios_bignum: list[float] = []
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
    fi_chk = kv.get("got_chk") or kv.get("chk", "")

    if bench == "collatz":
        if kv.get("mode") == "sweep":
            key = f"collatz_sweep_{kv['n']}_{kv['fuel']}x{iters}"
            label = f"collatz_sweep(1..{kv['n']},{kv['fuel']}) x{iters}"
        else:
            key = f"collatz_{kv['n']}_{kv['fuel']}x{iters}"
            label = f"collatz({kv['n']},{kv['fuel']}) x{iters}"
    elif bench == "uf":
        m = kv["mode"]
        key = f"uf_{m}_{kv['n']}_{kv['rounds']}x{iters}"
        label = f"uf({m},N={kv['n']},R={kv['rounds']}) [{fi_chk}]"
    elif bench == "lrat":
        if int(kv["cnf_bytes"]) < 100:
            key = f"lrat_nv_{iters}"
            label = f"lrat(nvAccept) x{iters}"
        else:
            key = f"lrat_chain_{iters}"
            label = f"lrat(chain2000) x{iters}"
    elif bench == "bignum":
        cnm = kv["case"]
        key = f"bignum_{cnm}"
        label = f"bignum:{cnm} x{iters} [{fi_chk}]"
    elif bench == "arisca":
        if int(kv["aig_bytes"]) < 100:
            key = f"arisca_mul2_{iters}"
            label = f"arisca(mul2) x{iters}"
        else:
            key = f"arisca_u16_{iters}"
            label = f"arisca(u_array_16) x{iters}"
    elif bench == "bv":
        if int(kv["prog_bytes"]) < 100:
            key = f"bv_triv_{iters}"
            label = f"bv(BCONST false, 519-fn) x{iters}"
        else:
            key = f"bv_dist5_{iters}"
            label = f"bv(mul_dist5, 519-fn) x{iters}"
    elif bench == "cec":
        if int(kv["prob_bytes"]) < 100:
            key = f"cec_nv_{iters}"
            label = f"cec(nvProb, 557-fn) x{iters}"
        else:
            key = f"cec_mul5_{iters}"
            label = f"cec(mul5_fraig, 557-fn) x{iters}"
    elif bench == "kissat":
        key = os.path.basename(kv["file"])
        mdl = " [model ok]" if kv.get("model") == "ok" else ""
        label = f"kissat:{key}{mdl}"
    else:
        continue

    if key in c_rows:
        c_rc, c_ms, c_chk = c_rows[key]
        if c_rc != rc:
            failures.append(f"{label}: rc mismatch (FastInterp={rc} vs C={c_rc})")
        if c_chk and fi_chk and c_chk.lower() != fi_chk.lower():
            failures.append(f"{label}: checksum mismatch (FastInterp={fi_chk} vs C={c_chk})")
        ratio = rsafe / c_ms if c_ms > 0.0 else float("inf")
        if bench == "kissat" and c_ms >= 0.05:
            ratios_kissat.append(ratio)
        if bench == "bignum" and c_ms > 0.0:
            ratios_bignum.append(ratio)
        c_str = f"{c_ms:.3f}"
        r_str = f"{ratio:.1f}x" if c_ms > 0.0 else "-"
    else:
        failures.append(f"{label}: missing C baseline key '{key}'")
        c_str = "-"
        r_str = "-"

    print(
        f"| {label} | {rc} | {comp:.3f} | {imem:.3f} | {rsafe:.3f} | "
        f"{rtot:.3f} | {c_str} | {r_str} |"
    )

def fmt_summary(title: str, xs: list[float]) -> str:
    xs_s = sorted(xs)
    gm = math.exp(sum(math.log(r) for r in xs) / len(xs))
    med = xs_s[len(xs_s) // 2]
    return f"{title}: geomean={gm:.2f}x native C -O3, median={med:.2f}x, range=[{xs_s[0]:.2f}x .. {xs_s[-1]:.2f}x]"

print("")
if ratios_bignum:
    print(fmt_summary(f"BigNum 81-fn ({len(ratios_bignum)} kernels)", ratios_bignum))
if ratios_kissat:
    print(fmt_summary(f"Kissat 455-fn / 454-fn core ({len(ratios_kissat)} CNFs)", ratios_kissat))

if failures:
    for f in failures:
        print(f"FAIL: {f}", file=sys.stderr)
    sys.exit(1)
PY
echo "== FastInterp real-solver benchmark suite: ALL PASSED =="
