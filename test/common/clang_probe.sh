#!/usr/bin/env bash
# Shared toolchain/compiler probes & runner helpers for `test/*`:
#   - Dynamic `lean-toolchain` `clang` discovery (via `scripts/common.sh`), `<stddef.h>`
#     wrapper, and UBSan/ASan/libFuzzer/llvm-cov capability probing
#   - AArch64 cross-compiler + QEMU discovery & SFrame-filtered compilation
#   - Unified dual-arch native assembly test suite runner (`t_bignum`, `t_chacha`)
#   - Shared `kissat_cases.h` corpus parser

_TEST_COMMON_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="${ROOT:-$(cd "$_TEST_COMMON_DIR/../.." && pwd)}"
if ! declare -F leanqbe_write_clang_wrapper >/dev/null 2>&1; then
  # shellcheck source=scripts/common.sh
  source "$ROOT/scripts/common.sh"
fi

leanqbe_probe_clang() {
  local out_dir="$1"
  shift || true
  local wrap_path=0 probe_fuzz=0
  while [ "$#" -gt 0 ]; do
    case "$1" in
      --wrap-path) wrap_path=1; shift ;;
      --probe-fuzz) probe_fuzz=1; shift ;;
      *) echo "leanqbe_probe_clang: unknown flag '$1'" >&2; return 2 ;;
    esac
  done

  RAW_CLANG="$(leanqbe_resolve_clang "$ROOT" 2>/dev/null || true)"

  GCC_INC_DIR="$(gcc -print-file-name=include 2>/dev/null || true)"
  HAS_CLANG=0
  CLANG_BIN=""
  CLANG_STDDEF_FLAGS=()
  CLANG_EXTRA_FLAGS=()
  CLANG_HAS_FULL_SAN=0
  CLANG_HAS_TRAP_SAN=0
  CLANG_STRICT_SAN_FLAGS=""
  HAS_CLANGXX_SAN=0
  HAS_LIBFUZZER=0
  HAS_LLVM_COV=0

  if [ -n "$RAW_CLANG" ]; then
    HAS_CLANG=1
    CLANG_BIN="$RAW_CLANG"
    leanqbe_clang_extra_flags_array CLANG_STDDEF_FLAGS "$RAW_CLANG" "$ROOT"
    if ! echo '#include <stddef.h>' | "$RAW_CLANG" ${CLANG_STDDEF_FLAGS[@]+"${CLANG_STDDEF_FLAGS[@]}"} -x c - -fsyntax-only >/dev/null 2>&1 \
        && [ -n "$GCC_INC_DIR" ] && [ -d "$GCC_INC_DIR" ]; then
      CLANG_STDDEF_FLAGS+=(-isystem "$GCC_INC_DIR")
    fi
    if [ "$wrap_path" -eq 1 ]; then
      mkdir -p "$out_dir/bin"
      if [ "${#CLANG_STDDEF_FLAGS[@]}" -gt 0 ]; then
        leanqbe_write_clang_wrapper "$out_dir/bin/clang" "$RAW_CLANG" "${CLANG_STDDEF_FLAGS[@]}"
        export PATH="$out_dir/bin:$PATH"
        CLANG_BIN="$out_dir/bin/clang"
      elif ! command -v clang >/dev/null 2>&1; then
        ln -sf "$RAW_CLANG" "$out_dir/bin/clang"
        export PATH="$out_dir/bin:$PATH"
        CLANG_BIN="$out_dir/bin/clang"
      fi
    else
      CLANG_EXTRA_FLAGS=("${CLANG_STDDEF_FLAGS[@]}")
    fi

    local -a probe_inc=()
    [ "$wrap_path" -eq 0 ] && probe_inc=("${CLANG_STDDEF_FLAGS[@]}")
    if echo 'int main(void){return 0;}' | "$CLANG_BIN" "${probe_inc[@]}" -x c - \
        -fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all \
        -o "$out_dir/probe_clang_san" >/dev/null 2>&1; then
      CLANG_HAS_FULL_SAN=1
      CLANG_STRICT_SAN_FLAGS="-fsanitize=undefined,address,signed-integer-overflow,shift -fno-sanitize-recover=all"
      rm -f "$out_dir/probe_clang_san"
    fi
    if echo 'int main(void){return 0;}' | "$CLANG_BIN" "${probe_inc[@]}" \
        -fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all \
        -x c - -c -o "$out_dir/probe_clang_trap.o" >/dev/null 2>&1; then
      CLANG_HAS_TRAP_SAN=1
      CLANG_EXTRA_FLAGS+=(-fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all)
      if [ "$CLANG_HAS_FULL_SAN" -eq 0 ]; then
        CLANG_STRICT_SAN_FLAGS="-fsanitize=undefined,signed-integer-overflow,shift -fsanitize-trap=all"
      fi
      rm -f "$out_dir/probe_clang_trap.o"
    fi

    if [ "$probe_fuzz" -eq 1 ]; then
      if printf '#include <stddef.h>\n#include <stdint.h>\nint LLVMFuzzerTestOneInput(const uint8_t *d,size_t n){(void)d;(void)n;return 0;}\n' \
          | "$CLANG_BIN" "${probe_inc[@]}" -x c - \
            -fsanitize=fuzzer,undefined,address,signed-integer-overflow,shift \
            -fno-sanitize-recover=all -o "$out_dir/probe_libfuzzer" >/dev/null 2>&1; then
        HAS_LIBFUZZER=1
        rm -f "$out_dir/probe_libfuzzer"
      fi
      if command -v llvm-profdata >/dev/null 2>&1 && command -v llvm-cov >/dev/null 2>&1; then
        if echo 'int main(void){return 0;}' | "$CLANG_BIN" "${probe_inc[@]}" -x c - \
            -fprofile-instr-generate -fcoverage-mapping -o "$out_dir/probe_llvm_cov" >/dev/null 2>&1; then
          HAS_LLVM_COV=1
          rm -f "$out_dir/probe_llvm_cov"
        fi
      fi
    fi
  fi

  CLANGXX_EXTRA_FLAGS=()
  if command -v clang++ >/dev/null 2>&1; then
    local _raw_cxx _cxxf=""
    _raw_cxx="$(command -v clang++)"
    while IFS= read -r _cxxf; do
      [ -n "$_cxxf" ] && CLANGXX_EXTRA_FLAGS+=("$_cxxf")
    done < <(leanqbe_clangxx_extra_flags "$_raw_cxx")
    if [ "$wrap_path" -eq 1 ] && [ "${#CLANGXX_EXTRA_FLAGS[@]}" -gt 0 ]; then
      mkdir -p "$out_dir/bin"
      leanqbe_write_clang_wrapper "$out_dir/bin/clang++" "$_raw_cxx" "${CLANGXX_EXTRA_FLAGS[@]}"
      case ":$PATH:" in
        *":$out_dir/bin:"*) ;;
        *) export PATH="$out_dir/bin:$PATH" ;;
      esac
    fi
    if printf '#include <array>\nint main(){return 0;}\n' | clang++ ${CLANGXX_EXTRA_FLAGS[@]+"${CLANGXX_EXTRA_FLAGS[@]}"} -std=c++20 -x c++ - -fsanitize=undefined,address \
        -o "$out_dir/probe_clangxx" >/dev/null 2>&1; then
      HAS_CLANGXX_SAN=1
      rm -f "$out_dir/probe_clangxx"
    fi
  fi

  ASAN_CXX="${CXX_ASAN:-$(command -v clang++ || command -v g++ || true)}"
  ASAN_FLAGS="-O2 -fsanitize=address,undefined"
  case "${ASAN_CXX##*/}" in
    clang++*) [ "${#CLANGXX_EXTRA_FLAGS[@]}" -gt 0 ] && ASAN_FLAGS="${CLANGXX_EXTRA_FLAGS[*]} $ASAN_FLAGS" ;;
    g++*) ASAN_FLAGS="-O1 -fsanitize=undefined" ;;
  esac
}

leanqbe_probe_arm64() {
  CC_AARCH64="${CC_AARCH64:-aarch64-linux-gnu-gcc}"
  NM_AARCH64="${NM_AARCH64:-aarch64-linux-gnu-nm}"
  QEMU_ARM64="${QEMU_ARM64:-qemu-aarch64 -L /usr/aarch64-linux-gnu}"
  HAS_ARM64_CC=0
  HAS_ARM64_RUN=0
  if command -v "$CC_AARCH64" >/dev/null 2>&1; then
    HAS_ARM64_CC=1
    if command -v "${QEMU_ARM64%% *}" >/dev/null 2>&1 && [ -d /usr/aarch64-linux-gnu ]; then
      HAS_ARM64_RUN=1
    fi
  fi
}

leanqbe_cc_arm64() {
  local tmp_err
  tmp_err="$(mktemp "${TMPDIR:-/tmp}/leanqbe_arm64_cc.XXXXXX")"
  if ! "$@" 2>"$tmp_err"; then
    cat "$tmp_err" >&2
    rm -f "$tmp_err"
    return 1
  fi
  grep -v -e 'SFrame' "$tmp_err" >&2 || true
  rm -f "$tmp_err"
}

leanqbe_run_err() {
  local err="$1"
  shift
  "$@" 2>"$err" || {
    local rc=$?
    tail -n 60 "$err" >&2 || true
    exit "$rc"
  }
}

leanqbe_jobs_init() {
  LEANQBE_JOB_NAMES=()
  LEANQBE_JOB_PIDS=()
}

leanqbe_launch_job() {
  local name="$1"; shift
  "$@" >"$OUT/logs/$name.log" 2>&1 &
  LEANQBE_JOB_NAMES+=("$name")
  LEANQBE_JOB_PIDS+=($!)
}

leanqbe_wait_jobs() {
  local label="${1:-parallel job}" fail=0 i
  for i in "${!LEANQBE_JOB_PIDS[@]}"; do
    if ! wait "${LEANQBE_JOB_PIDS[$i]}"; then
      echo "FAIL: ${label} '${LEANQBE_JOB_NAMES[$i]}' failed:" >&2
      cat "$OUT/logs/${LEANQBE_JOB_NAMES[$i]}.log" >&2 || true
      fail=1
    fi
  done
  [ "$fail" -eq 0 ] || exit 1
}

leanqbe_build_lcnf_ref() {
  local ns="$1" marker="$2" src_lean="$3" driver_lean="$4" stem="$5" out_dir="$6"
  { echo "namespace $ns"
    sed -n "/^-- BEGIN ${marker}$/,/^-- END ${marker}$/p" "$src_lean"
    echo "end $ns"
    cat "$driver_lean"; } > "$out_dir/${stem}_full.lean"
  (cd "$out_dir" && timeout 120 lean -c "${stem}.c" "${stem}_full.lean")
  timeout 120 leanc -O2 "$out_dir/${stem}.c" -o "$out_dir/${stem}"
}

leanqbe_check_lcnf_run() {
  local name="$1" out="$2" err="$3" expected="$4"
  diff -u "$expected" "$out" || { tail -n 60 "$err" >&2 || true; return 1; }
  if ! grep -q '^LEAKCHECK ok' "$err"; then
    tail -n 60 "$err" >&2 || true
    return 1
  fi
  echo "$name: $(wc -l < "$out") lines bit-identical to oracle;" \
    "$(grep -E '^(FBIP|FBIP_ARR)' "$err" || echo 'FBIP n/a'); $(grep '^STAT ' "$err")"
}

leanqbe_kissat_cases_tsv() {
  local hdr_path="$1"
  python3 -B - "$hdr_path" <<'PY'
import pathlib, re, sys
src = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
pat = r'\{"([^"]+)",\s*"((?:[^"\\]|\\.)*)",\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL,\s*(\d+)ULL\}'
for m in re.finditer(pat, src):
    nm, cnf_esc, wb, fl, exp_v2, exp_ref = m.groups()
    cnf = bytes(cnf_esc, "utf-8").decode("unicode_escape").encode("latin1")
    print(f"{nm}\t{wb}\t{fl}\t{exp_v2}\t{exp_ref}\t{cnf.hex()}")
PY
}

leanqbe_run_dual_arch_asm_suite() {
  local label="$1" suite="$2" targets_str="$3" main_c="$4" stems_str="$5"
  cd "$ROOT"
  OUT_USER="${OUT+set}"
  OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/leanqbe-t${suite}.XXXXXX")}"
  cleanup() { if [ -z "$OUT_USER" ]; then rm -rf "$OUT"; fi; }
  trap cleanup EXIT
  echo "outputs in $OUT"

  local -a targets=() stems=() x64_s=() arm64_s=()
  read -r -a targets <<<"$targets_str"
  read -r -a stems <<<"$stems_str"
  local st
  for st in "${stems[@]}"; do
    x64_s+=("$OUT/${st}_x64.s")
    arm64_s+=("$OUT/${st}_arm64.s")
  done

  echo "== 1. build ${suite} modules =="
  leanqbe_export_lake_cache "$ROOT"
  if [ "${SKIP_BUILD:-0}" != "1" ]; then
    timeout 900 lake build --wfail "${targets[@]}"
  else
    echo "SKIP_BUILD=1: skipping lake build ${targets[*]}"
  fi

  echo "== 2. emit native assembly (x64 + Arm64 in parallel) =="
  timeout 120 python3 -B test/common/emit.py --both-arches --suite "$suite" "$OUT"
  for st in "${arm64_s[@]}"; do
    [ -s "$st" ] || { echo "FAIL: missing or empty emitted Arm64 asm $st" >&2; exit 1; }
  done

  echo "== 3. assemble, link, and run native x64 =="
  local cc_x64="${CC:-cc}"
  timeout 60 "$cc_x64" -O2 -Wall -Wextra -Werror -Wl,-z,noexecstack \
    -o "$OUT/${suite}_x64" "$main_c" "${x64_s[@]}"
  if grep -qE '\b(vprord|vpternlogd|vmovdqu32|vmovdqa32)\b|%zmm' "${x64_s[@]}" \
      && ! grep -qw 'avx512vl' /proc/cpuinfo 2>/dev/null \
      && [ "${REQUIRE_AVX512:-0}" != "1" ]; then
    echo "NOTE: emitted x64 .s uses AVX-512 and host CPU lacks avx512vl; verified x64 assemble+link and skipped native x64 run."
  else
    timeout 60 "$OUT/${suite}_x64"
  fi

  echo "== 4. assemble, link, and run AArch64 under qemu-aarch64 =="
  leanqbe_probe_arm64
  if [ "$HAS_ARM64_RUN" -eq 1 ] || [ "${REQUIRE_ARM64:-0}" = "1" ]; then
    rm -f "$OUT/${suite}_arm64"
    leanqbe_cc_arm64 timeout 120 "$CC_AARCH64" -O2 -Wall -Wextra -Werror -Wl,-z,noexecstack \
      -o "$OUT/${suite}_arm64" "$main_c" "${arm64_s[@]}"
    timeout 60 $QEMU_ARM64 "$OUT/${suite}_arm64"
  else
    echo "NOTE: aarch64-linux-gnu-gcc / qemu-aarch64 not found; verified emitted Arm64 .s and skipped Arm64 execution."
  fi

  echo "== ${label}: ALL PASSED =="
}
