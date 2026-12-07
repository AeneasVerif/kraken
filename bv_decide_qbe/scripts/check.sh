#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
cd "$ROOT"
# shellcheck source=../../scripts/common.sh
source "$REPO_ROOT/scripts/common.sh"

RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE 18G "" leanqbe-builds.slice -- \
  env LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=1

TOTAL_STEPS=8
if [ "${BVDQ_SO_AUDIT:-0}" = "1" ]; then
  TOTAL_STEPS=9
fi

echo "== [1/${TOTAL_STEPS}] scan bv_decide_qbe/*.lean for forbidden tokens (0 axiom/sorry/native_decide) =="
timeout 60 python3 -B - <<'PY'
import pathlib, re, sys

files = sorted(pathlib.Path(".").rglob("*.lean"))
files = [f for f in files if ".lake" not in f.parts]

def strip_lean(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1; i += 2; continue
            if ch == "-" and nxt == "/":
                depth -= 1; i += 2; continue
            if ch == "\n":
                out.append("\n")
            i += 1; continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if src[i + 1] == "\n": out.append("\n")
                i += 2; continue
            if ch == '"':
                in_str = False; i += 1; continue
            if ch == "\n": out.append("\n")
            i += 1; continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1; i += 2; continue
        if ch == '"':
            in_str = True; out.append('""'); i += 1; continue
        out.append(ch)
        i += 1
    return "".join(out)

tok_re = re.compile(
    r"\b(?:sorry|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|decide\s+\+native"
)
axiom_re = re.compile(
    r"(?:^|;)\s*(?:(?:public|private|protected|unsafe|noncomputable|local|scoped)\s+)*axiom\b"
)
imp_by_re = re.compile(r"@\[[^\]]*\bimplemented_by\b")

hits = []
for f in files:
    cleaned = strip_lean(f.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if tok_re.search(line) or axiom_re.search(line) or imp_by_re.search(line):
            hits.append(f"{f}:{lineno}: {line.strip()}")

if hits:
    print("\n".join(hits), file=sys.stderr)
    sys.exit(1)
print(f"token scan: OK ({len(files)} .lean files, 0 axiom / 0 sorry / 0 native_decide)")
PY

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
timeout 120 clang -std=c99 -O1 -g -fsanitize=address,undefined \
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

if [ "${BVDQ_SO_AUDIT:-0}" = "1" ]; then
  echo "== [9/9] live-.so binary_layout + mnemonic parity audit (BVDQ_SO_AUDIT=1) =="
  timeout 3600 bash "$ROOT/scripts/so_layout_audit.sh"
fi

echo "== bv_decide_qbe/scripts/check.sh: ALL PASSED =="
