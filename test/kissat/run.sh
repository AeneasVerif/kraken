#!/usr/bin/env bash
# Differential verification suite for LeanQbe.T.Examples.Kissat:
# Compares across:
#   1. Pure-Lean cdclSolve reference model (verified during artifact generation)
#   2. PrintCpp + g++ -std=c++20 -O2 -DTQBE_CATCH_UB (aligned + unaligned work_ptr)
#   3. PrintCpp + clang++ -std=c++20 -O2 -fsanitize=undefined,address -DTQBE_CATCH_UB
#   4. Native x64 assembly (x64Target) + mmap guard pages + DIMACS model verifier
#   5. Native Arm64 assembly (armTarget) via qemu-aarch64 + mmap guard pages + model verifier
#   6. Stock QBE (amd64_sysv + arm64 via qemu-aarch64) when stock QBE source/binary exists
#   7. Reference kissat CLI (--basic --lucky=0) when kissat exists in PATH or scratch/
#   8. Adaptive work-sizing unit tests (bench/kissat/test_work_sizing.c)
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$ROOT"
# shellcheck source=test/common/clang_probe.sh
source "$ROOT/test/common/clang_probe.sh"

OUT_USER="${OUT+set}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-kissat.XXXXXX")}"
cleanup() {
  if [ -z "$OUT_USER" ]; then
    rm -rf "$OUT"
  fi
}
trap cleanup EXIT
mkdir -p "$OUT/logs"
echo "outputs in $OUT"

job_work_sizing() {
  local cc_bin="${CC:-}"
  local -a san_flags=()
  local cand
  if [ -n "$cc_bin" ]; then
    if echo 'int main(void){return 0;}' | "$cc_bin" -x c - -fsanitize=address,undefined \
        -fno-sanitize-recover=all -o "$OUT/probe_ws_san" >/dev/null 2>&1; then
      rm -f "$OUT/probe_ws_san"
      san_flags=(-fsanitize=address,undefined -fno-sanitize-recover=all)
    fi
  else
    for cand in gcc cc clang; do
      command -v "$cand" >/dev/null 2>&1 || continue
      if echo 'int main(void){return 0;}' | "$cand" -x c - -fsanitize=address,undefined \
          -fno-sanitize-recover=all -o "$OUT/probe_ws_san" >/dev/null 2>&1; then
        rm -f "$OUT/probe_ws_san"
        cc_bin="$cand"
        san_flags=(-fsanitize=address,undefined -fno-sanitize-recover=all)
        break
      fi
      [ -z "$cc_bin" ] && cc_bin="$cand"
    done
  fi
  [ -n "$cc_bin" ] || { echo "ERROR: no C compiler found for test_work_sizing.c" >&2; return 1; }
  timeout 60 "$cc_bin" -O2 -Wall -Wextra -Werror "${san_flags[@]}" \
    "$ROOT/bench/kissat/test_work_sizing.c" -o "$OUT/test_work_sizing"
  timeout 60 "$OUT/test_work_sizing"
}

if [ "${1:-}" = "--work-sizing-only" ]; then
  job_work_sizing
  exit 0
fi

run_lean() {
  local secs="$1"; shift
  if [ -n "${STAGE_LEAN_PATH:-}" ]; then
    LEAN_PATH="$STAGE_LEAN_PATH:$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" \
      timeout "$secs" lean "$@"
  else
    timeout "$secs" lake env lean "$@"
  fi
}

echo "== 1. build Kissat Test and generate C++20 / QBE / corpus artifacts =="
if [ -z "${STAGE_LEAN_PATH:-}" ] && [ "${SKIP_BUILD:-0}" != "1" ]; then
  timeout 600 lake build --wfail LeanQbe.T.Driver \
    LeanQbe.T.Amd64.Isa LeanQbe.T.Amd64.PrintATTAlign LeanQbe.T.Arm64.Isa \
    LeanQbe.T.Arm64.PrintAlign LeanQbeTest.T.KissatC0Test
fi
run_lean 120 --run LeanQbeTest/T/KissatC0Test.lean "$OUT"

RT_INC="$ROOT/LeanQbe/T/Runtime"
KTEST_INC="$ROOT/test/kissat"
COMMON_CXX="-std=c++20 -O2 -Wall -Wextra -Werror -I$RT_INC -I$KTEST_INC -I$OUT"
COMMON_C="-O1 -Wall -Wextra -Werror -I$KTEST_INC -I$OUT"

if [ -z "${QBE:-}" ]; then
  qbe_rc=0
  QBE="$("$ROOT/scripts/ensure_qbe.sh")" || qbe_rc=$?
  if [ "$qbe_rc" -ne 0 ] && [ "$qbe_rc" -ne 2 ]; then
    exit "$qbe_rc"
  fi
  if [ "$qbe_rc" -eq 2 ]; then
    QBE=""
  fi
fi

KISSAT_BIN="${KISSAT_BIN:-$(command -v kissat || true)}"
if [ -z "$KISSAT_BIN" ] && [ -x "$ROOT/scratch/kissat" ]; then
  KISSAT_BIN="$ROOT/scratch/kissat"
fi

ASAN_CXX="${CXX_ASAN:-$(command -v clang++ || command -v g++ || true)}"
ASAN_EXTRA_FLAGS=()
case "${ASAN_CXX##*/}" in
  clang++*)
    while IFS= read -r _cxxf; do
      [ -n "$_cxxf" ] && ASAN_EXTRA_FLAGS+=("$_cxxf")
    done < <(leanqbe_clangxx_extra_flags "$ASAN_CXX")
    ;;
esac
leanqbe_probe_arm64

echo "== 2-8. parallel PrintCpp (g++/clang++ ASan), native x64 + Arm64, QBE, kissat, and work_sizing checks =="
leanqbe_jobs_init

job_gpp() {
  timeout 60 g++ $COMMON_CXX -DTQBE_CATCH_UB "$OUT/kissat_driver.cpp" -o "$OUT/kissat_gpp"
  timeout 60 "$OUT/kissat_gpp"
}

job_asan() {
  if [ -z "$ASAN_CXX" ]; then
    echo "NOTE: neither clang++ nor g++ found; skipping step 3 (ASan/UBSan)."
    return 0
  fi
  timeout 60 "$ASAN_CXX" "${ASAN_EXTRA_FLAGS[@]}" $COMMON_CXX -fsanitize=undefined,address \
    -DTQBE_CATCH_UB "$OUT/kissat_driver.cpp" -o "$OUT/kissat_asan"
  ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}" timeout 60 "$OUT/kissat_asan"
}

job_native_both() {
  timeout "${KISSAT_EMIT_TIMEOUT:-360}" python3 -B test/common/emit.py --both-arches \
    --suite kissat --x64-arg "$OUT/kissat_x64.s" --arm64-arg "$OUT/kissat_arm64.s"
  (
    timeout 60 gcc $COMMON_C -no-pie test/kissat/kissat_main.c "$OUT/kissat_x64.s" \
      -o "$OUT/kissat_x64"
    timeout 60 "$OUT/kissat_x64" > "$OUT/x64.out"
  ) &
  local px=$!
  local pa=""
  if [ "$HAS_ARM64_RUN" -eq 1 ]; then
    (
      leanqbe_cc_arm64 timeout 60 "$CC_AARCH64" $COMMON_C test/kissat/kissat_main.c "$OUT/kissat_arm64.s" \
        -o "$OUT/kissat_arm64"
      timeout 60 $QEMU_ARM64 "$OUT/kissat_arm64" > "$OUT/arm64.out"
    ) &
    pa=$!
  fi
  wait "$px"
  if [ -n "$pa" ]; then
    wait "$pa"
  fi
}

job_qbe_both() {
  (
    timeout 60 "$QBE" -t amd64_sysv -o "$OUT/kissat_qbe_x64.s" "$OUT/kissat.ssa"
    timeout 60 gcc $COMMON_C -no-pie test/kissat/kissat_main.c "$OUT/kissat_qbe_x64.s" \
      -o "$OUT/kissat_qbe_x64"
    timeout 60 "$OUT/kissat_qbe_x64" > "$OUT/qbe_x64.out"
  ) &
  local pqx=$!
  local pqa=""
  if [ "$HAS_ARM64_RUN" -eq 1 ]; then
    (
      timeout 60 "$QBE" -t arm64 -o "$OUT/kissat_qbe_arm64.s" "$OUT/kissat.ssa"
      leanqbe_cc_arm64 timeout 60 "$CC_AARCH64" $COMMON_C test/kissat/kissat_main.c \
        "$OUT/kissat_qbe_arm64.s" -o "$OUT/kissat_qbe_arm64"
      timeout 60 $QEMU_ARM64 "$OUT/kissat_qbe_arm64" \
        > "$OUT/qbe_arm64.out"
    ) &
    pqa=$!
  fi
  wait "$pqx"
  if [ -n "$pqa" ]; then
    wait "$pqa"
  fi
}

job_ref_kissat() {
  leanqbe_kissat_cases_tsv "$OUT/kissat_cases.h" > "$OUT/kissat_cases.tsv"
  timeout 120 python3 -B - "$KISSAT_BIN" "$OUT/kissat_cases.tsv" "$OUT" <<'PY'
import pathlib, subprocess, sys
kbin, tsv_p, out = sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
for ln in tsv_p.read_text(encoding="utf-8").splitlines():
    nm, _, _, _, exp_s, cnf_hex = ln.split("\t")
    exp = int(exp_s)
    if exp not in (10, 20) or nm.startswith(("fuel_", "tiny_", "bad_")):
        continue
    p = out / f"{nm}.cnf"
    p.write_bytes(bytes.fromhex(cnf_hex))
    r = subprocess.run(["timeout", "30", kbin, "--basic", "--lucky=0", "-q", str(p)], capture_output=True)
    if r.returncode != exp:
        raise SystemExit(f"kissat mismatch on {nm}: got {r.returncode}, exp {exp}")
print("PASS: reference kissat cross-check")
PY
}

leanqbe_launch_job gpp job_gpp
leanqbe_launch_job asan job_asan
leanqbe_launch_job native job_native_both
leanqbe_launch_job work_sizing job_work_sizing
if [ -n "${QBE:-}" ]; then
  leanqbe_launch_job qbe job_qbe_both
fi
if [ -n "${KISSAT_BIN:-}" ]; then
  leanqbe_launch_job ref_kissat job_ref_kissat
fi
leanqbe_wait_jobs "Solver step"

for name in "${LEANQBE_JOB_NAMES[@]}"; do
  [ -s "$OUT/logs/$name.log" ] && cat "$OUT/logs/$name.log"
done
tail -n 1 "$OUT/x64.out"
if [ "$HAS_ARM64_RUN" -eq 1 ]; then
  diff -u "$OUT/x64.out" "$OUT/arm64.out"
else
  echo "NOTE: aarch64-linux-gnu-gcc / qemu-aarch64 / /usr/aarch64-linux-gnu not found; emitted kissat_arm64.s and skipped Arm64 execution."
fi
if [ -n "${QBE:-}" ]; then
  diff -u "$OUT/x64.out" "$OUT/qbe_x64.out"
  if [ "$HAS_ARM64_RUN" -eq 1 ]; then
    diff -u "$OUT/x64.out" "$OUT/qbe_arm64.out"
  fi
else
  echo "NOTE: stock QBE not found (set QBE, QBE_SRC, or place checkout at $ROOT/qbe); skipping step 6."
fi

echo "== test/kissat/run.sh: ALL DIFFERENTIAL CHECKS PASSED =="
