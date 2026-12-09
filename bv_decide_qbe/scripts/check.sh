#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
cd "$ROOT"
# shellcheck source=../../scripts/common.sh
source "$REPO_ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$REPO_ROOT"

BVDQ_THREADS="${LEAN_NUM_THREADS:-$(leanqbe_adaptive_jobs 8)}"
BVDQ_MEM="${CHECK_MEM_MAX:-$(leanqbe_adaptive_mem_gib "$BVDQ_THREADS" 18 32)G}"
RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE "$BVDQ_MEM" "" leanqbe-builds.slice -- \
  env LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=$BVDQ_THREADS"

TOTAL_STEPS=8
if [ "${BVDQ_SO_AUDIT:-0}" = "1" ]; then
  TOTAL_STEPS=9
fi

echo "== [1/${TOTAL_STEPS}] scan bv_decide_qbe/*.lean for forbidden tokens (0 axiom/sorry/native_decide) =="
timeout 60 python3 -B "$REPO_ROOT/scripts/lean_imports.py" \
  scan-forbidden --dir bv_decide_qbe "$REPO_ROOT"

echo "== [2/${TOTAL_STEPS}] lake build (Syntax/Arisca/Cec/Native/Plugin/AriscaRunExec/Test/smoke) =="
timeout 3600 "${RUN_SCOPE[@]}" lake build \
  BvDecideQbeSyntax BvDecideQbeArisca BvDecideQbeCec \
  BvDecideQbeNative BvDecideQbePlugin BvDecideQbe \
  BvDecideQbeAriscaRunExec BvDecideQbeTest bvdq_smoke

echo "== [3/${TOTAL_STEPS}] check zero .c shims + ELF .o / .a / .so .text parity =="
C_SHIMS="$(find c -name '*.c' -print)"
if [ -n "$C_SHIMS" ]; then
  echo "ERROR: unexpected C shim file(s) under bv_decide_qbe/c/:" >&2
  echo "$C_SHIMS" >&2
  exit 1
fi
OBJ_PATH=".lake/build/c/kissat_solver.o"
AR_PATH=".lake/build/lib/libkissat_qbe.a"
SO_PATH=".lake/build/lib/libkissat_qbe.so"
AR_HOST_OBJ=".lake/build/c/arisca_host.o"
AR_GUEST_OBJ=".lake/build/c/arisca_guest.o"
AR_LIB_A=".lake/build/lib/libarisca_qbe.a"
AR_LIB_SO=".lake/build/lib/libarisca_qbe.so"
CEC_OBJ=".lake/build/c/cec_solver.o"
CEC_LIB_A=".lake/build/lib/libcec_qbe.a"
CEC_LIB_SO=".lake/build/lib/libcec_qbe.so"
test -f "$OBJ_PATH"
test -f "$AR_PATH"
test -f "$SO_PATH"
test -f "$AR_HOST_OBJ"
test -f "$AR_GUEST_OBJ"
test -f "$AR_LIB_A"
test -f "$AR_LIB_SO"
test -f "$CEC_OBJ"
test -f "$CEC_LIB_A"
test -f "$CEC_LIB_SO"
if [ -f ".lake/build/c/kissat_solver.s" ]; then
  echo "ERROR: unexpected .lake/build/c/kissat_solver.s artifact (GNU as path must be gone)" >&2
  exit 1
fi
HOST_ARCH="x64"
case "$(uname -m)" in
  aarch64|arm64) HOST_ARCH="arm64" ;;
esac
timeout 60 python3 -B "$ROOT/scripts/check_obj_text_parity.py" \
  --arch "$HOST_ARCH" \
  --obj "$OBJ_PATH" \
  --export bv_solve_bytes \
  --ar "$AR_PATH" --ar-member kissat_solver.o \
  --so "$SO_PATH" \
  --so-export bv_solve_bytes
if nm -D --defined-only "$SO_PATH" | grep -qE '\bleanqbe_(alloc_work_buf|solve_bv_bytes)\b'; then
  echo "ERROR: legacy C shim symbol still exported from $SO_PATH" >&2
  exit 1
fi
timeout 60 python3 -B "$ROOT/scripts/check_obj_text_parity.py" \
  --arch "$HOST_ARCH" \
  --obj "$AR_HOST_OBJ" \
  --allow-extern-reloc arisca_wasm_solve_aig \
  --export bv_solve_bytes_arisca --export arisca_full_solve_and_check_aig \
  --export arisca_full_solve_and_check_bytes --export arisca_check_bytes \
  --ar "$AR_LIB_A" --ar-member arisca_host.o \
  --so "$AR_LIB_SO" \
  --so-export bv_solve_bytes_arisca --so-export arisca_full_solve_and_check_aig \
  --so-export arisca_full_solve_and_check_bytes --so-export arisca_check_bytes
timeout 60 python3 -B "$ROOT/scripts/check_obj_text_parity.py" \
  --arch "$HOST_ARCH" \
  --obj "$AR_GUEST_OBJ" \
  --export arisca_wasm_solve_aig \
  --ar "$AR_LIB_A" --ar-member arisca_guest.o \
  --so "$AR_LIB_SO" \
  --so-export arisca_wasm_solve_aig
if nm -D --defined-only "$AR_LIB_SO" | grep -qE '\b(bv_solve_bytes_art|bv_bitblast_to_amit|arisca_check_amit_bytes)\b'; then
  echo "ERROR: retired legacy .art/AMIT symbol still exported from $AR_LIB_SO" >&2
  exit 1
fi
if objdump -d "$AR_LIB_SO" | grep -qE '<(wasm_fn_|arisca_wasm_|arisca_full_|arisca_check_|bv_|ar_).*@plt>'; then
  echo "ERROR: internal @plt call found in $AR_LIB_SO" >&2
  exit 1
fi
timeout 60 python3 -B "$ROOT/scripts/check_obj_text_parity.py" \
  --arch "$HOST_ARCH" \
  --obj "$CEC_OBJ" \
  --export cec_init_ctx --export cec_run_ctx --export cec_check_bytes \
  --export cec_eval_orig_cex --export cec_compute_layout \
  --ar "$CEC_LIB_A" --ar-member cec_solver.o \
  --so "$CEC_LIB_SO" \
  --so-export cec_init_ctx --so-export cec_run_ctx --so-export cec_check_bytes \
  --so-export cec_eval_orig_cex --so-export cec_compute_layout

echo "== [4/${TOTAL_STEPS}] readelf -d TEXTREL == 0 & GNU_STACK RW check =="
SO_FILES=()
while IFS= read -r -d '' so; do
  SO_FILES+=("$so")
done < <(find .lake/build/lib -name '*.so' -print0)
if [ "${#SO_FILES[@]}" -eq 0 ]; then
  echo "ERROR: no built .so files found under .lake/build/lib" >&2
  exit 1
fi
for so in "${SO_FILES[@]}"; do
  if readelf -d "$so" | grep -q TEXTREL; then
    echo "ERROR: TEXTREL found in $so" >&2
    readelf -d "$so" | grep TEXTREL >&2
    exit 1
  fi
  if readelf -lW "$so" | grep 'GNU_STACK' | grep -q 'RWE'; then
    echo "ERROR: executable GNU_STACK found in $so" >&2
    readelf -lW "$so" | grep 'GNU_STACK' >&2
    exit 1
  fi
  echo "TEXTREL=0 & GNU_STACK=RW: $so"
done

echo "== [5/${TOTAL_STEPS}] clang -fsanitize=address,undefined c_det_test.c (standalone C-ABI 4-mmap + guarded_buf.h) =="
TMP_BIN="$(mktemp "${TMPDIR:-/tmp}/c_det_test.XXXXXX")"
trap 'rm -f "$TMP_BIN"' EXIT
ASAN_CC="clang"
if ! printf 'int main(void){return 0;}\n' \
    | clang -x c -fsanitize=address,undefined - -o "$TMP_BIN" >/dev/null 2>&1; then
  ASAN_CC="gcc"
fi
timeout 120 "$ASAN_CC" -std=c99 -O1 -g -fsanitize=address,undefined \
  -Wall -Wextra -Werror \
  BvDecideQbeTest/c_det_test.c "$OBJ_PATH" \
  -o "$TMP_BIN"
timeout 120 "$TMP_BIN"

echo "== [6/${TOTAL_STEPS}] live in-process Lean FfiTest (#eval) + compiled lake exe bvdq_smoke =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/FfiTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake exe bvdq_smoke

echo "== [7/${TOTAL_STEPS}] live in-process Lean EncodeCexTest (round-trip + sizing + CEX evalEfficient) =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/EncodeCexTest.lean

echo "== [8/${TOTAL_STEPS}] live in-process Lean UnitTest + CutTest + AriscaTest + CecTest =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/UnitTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CutTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/AriscaTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/AriscaRunExecTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecProvenanceX64Test.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecProvenanceArm64Test.lean
if ! AUDIT_BIN="$(python3 -B "$REPO_ROOT/scripts/_common.py" find-audit-axioms "$REPO_ROOT" 2>/dev/null)" \
    || [ -z "$AUDIT_BIN" ]; then
  echo "== [8/${TOTAL_STEPS}] building audit_axioms in repo root =="
  (cd "$REPO_ROOT" && timeout 900 "${RUN_SCOPE[@]}" lake build --wfail audit_axioms)
  AUDIT_BIN="$REPO_ROOT/.lake/build/bin/audit_axioms"
  if [ ! -x "$AUDIT_BIN" ]; then
    echo "ERROR: audit_axioms build did not produce executable: $AUDIT_BIN" >&2
    exit 1
  fi
  AUDIT_KEY="$(cat "$REPO_ROOT/lean-toolchain" "$REPO_ROOT/scripts/AuditAxioms.lean" | sha256sum | cut -c1-16)"
  printf '%s\n' "$AUDIT_KEY" >"$REPO_ROOT/.lake/build/bin/audit_axioms.key" 2>/dev/null || true
  CACHE_DIR="${AUDIT_AXIOMS_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/lean-qbe}"
  if mkdir -p "$CACHE_DIR" 2>/dev/null; then
    cp -f "$AUDIT_BIN" "$CACHE_DIR/audit_axioms-${AUDIT_KEY}.tmp.$$" 2>/dev/null \
      && chmod +x "$CACHE_DIR/audit_axioms-${AUDIT_KEY}.tmp.$$" 2>/dev/null \
      && mv -f "$CACHE_DIR/audit_axioms-${AUDIT_KEY}.tmp.$$" "$CACHE_DIR/audit_axioms-${AUDIT_KEY}" 2>/dev/null \
      || rm -f "$CACHE_DIR/audit_axioms-${AUDIT_KEY}.tmp.$$" 2>/dev/null || true
  fi
fi
if [ -z "$AUDIT_BIN" ] || [ ! -x "$AUDIT_BIN" ]; then
  echo "ERROR: audit_axioms binary missing or not executable: ${AUDIT_BIN:-<empty>}" >&2
  exit 1
fi
timeout 300 lake env "$AUDIT_BIN" --allow-attest-obs \
  "$REPO_ROOT/scripts/headlines.d/tier1/bv_decide_qbe.txt"

if [ "${BVDQ_SO_AUDIT:-0}" = "1" ]; then
  echo "== [9/9] live-.so binary_layout + mnemonic parity audit (BVDQ_SO_AUDIT=1) =="
  timeout 3600 bash "$ROOT/scripts/so_layout_audit.sh"
fi

echo "== bv_decide_qbe/scripts/check.sh: ALL PASSED =="
