#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
cd "$ROOT"
# shellcheck source=../../scripts/common.sh
source "$REPO_ROOT/scripts/common.sh"
leanqbe_export_lake_cache "$REPO_ROOT"

BVDQ_THREADS="${LEAN_NUM_THREADS:-${LEANQBE_BUILD_JOBS:-$(leanqbe_adaptive_jobs 8)}}"
BVDQ_MEM="${CHECK_MEM_MAX:-$(leanqbe_adaptive_mem_gib "$BVDQ_THREADS" 18 32)G}"
RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE "$BVDQ_MEM" "" leanqbe-builds.slice -- \
  env LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true "LEAN_NUM_THREADS=$BVDQ_THREADS"

TOTAL_STEPS=7

echo "== [1/${TOTAL_STEPS}] scan bv_decide_qbe/*.lean for forbidden tokens (0 axiom/sorry/native_decide) =="
timeout 60 python3 -B "$REPO_ROOT/scripts/lean_imports.py" \
  scan-forbidden --dir bv_decide_qbe "$REPO_ROOT"

echo "== [2/${TOTAL_STEPS}] lake build (Syntax/BvSolveHost/Host/Interp/Native/Plugin/BvDecideQbe/AriscaRunExec/Test/smoke) =="
timeout 3600 "${RUN_SCOPE[@]}" lake build \
  BvDecideQbeSyntax BvDecideQbeBvSolveHost BvDecideQbeHost \
  BvDecideQbeInterp BvDecideQbeInterpShards \
  BvDecideQbeNative BvDecideQbePlugin BvDecideQbe \
  BvDecideQbeAriscaRunExec BvDecideQbeTest bvdq_smoke

echo "== [3/${TOTAL_STEPS}] check zero .c shims & zero legacy libkissat_qbe artifacts =="
C_SHIMS="$(find c -name '*.c' -print)"
if [ -n "$C_SHIMS" ]; then
  echo "ERROR: unexpected C shim file(s) under bv_decide_qbe/c/:" >&2
  echo "$C_SHIMS" >&2
  exit 1
fi
for legacy in \
    ".lake/build/c/kissat_solver.s" \
    ".lake/build/c/kissat_solver.o" \
    ".lake/build/lib/libkissat_qbe.a" \
    ".lake/build/lib/libkissat_qbe.so"; do
  if [ -f "$legacy" ]; then
    rm -f "$legacy" "${legacy}.hash" "${legacy}.trace" "${legacy}.rsp"
  fi
done
if find .lake/build/lib -name 'libkissat_qbe*' -print | grep -q .; then
  echo "ERROR: legacy libkissat_qbe artifact still present under .lake/build/lib" >&2
  exit 1
fi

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

echo "== [5/${TOTAL_STEPS}] live in-process Lean FfiTest (#eval) + compiled lake exe bvdq_smoke =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/FfiTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake exe bvdq_smoke

echo "== [6/${TOTAL_STEPS}] live in-process Lean EncodeCexTest (round-trip + sizing + CEX evalEfficient) =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/EncodeCexTest.lean

echo "== [7/${TOTAL_STEPS}] live in-process Lean UnitTest + CutTest + AriscaTest + CecTest + audit_axioms =="
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/UnitTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CutTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/AriscaTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/AriscaRunExecTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecTest.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecProvenanceX64Test.lean
timeout 600 "${RUN_SCOPE[@]}" lake lean BvDecideQbeTest/CecProvenanceArm64Test.lean
if ! AUDIT_BIN="$(python3 -B "$REPO_ROOT/scripts/_common.py" find-audit-axioms "$REPO_ROOT" 2>/dev/null)" \
    || [ -z "$AUDIT_BIN" ]; then
  echo "== [7/${TOTAL_STEPS}] building audit_axioms in repo root =="
  (cd "$REPO_ROOT" && timeout 900 "${RUN_SCOPE[@]}" lake build --wfail audit_axioms)
  AUDIT_BIN="$REPO_ROOT/.lake/build/bin/audit_axioms"
  if [ ! -x "$AUDIT_BIN" ]; then
    echo "ERROR: audit_axioms build did not produce executable: $AUDIT_BIN" >&2
    exit 1
  fi
  if ! AUDIT_KEY="$(python3 -B "$REPO_ROOT/scripts/_common.py" audit-axioms-key "$REPO_ROOT" 2>/dev/null)" \
      || [ -z "$AUDIT_KEY" ]; then
    AUDIT_KEY_FILES=("$REPO_ROOT/lean-toolchain" "$REPO_ROOT/scripts/AuditAxioms.lean")
    for f in "$REPO_ROOT/scripts/AuditAxiomsIR.lean" "$REPO_ROOT/LeanQbe/T/Native/Std3GuardElab.lean"; do
      [ -f "$f" ] && AUDIT_KEY_FILES+=("$f")
    done
    AUDIT_KEY="$(cat "${AUDIT_KEY_FILES[@]}" | sha256sum | cut -c1-16)"
  fi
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
AUDIT_PRELOAD="$(timeout 120 "${RUN_SCOPE[@]}" python3 -B - <<'PY'
import json
import subprocess

raw = subprocess.check_output(
    ["lake", "setup-file", "BvDecideQbeTest/AriscaRunExecTest.lean"],
    text=True,
)
cfg = json.loads(raw)
seen = []
for item in cfg.get("dynlibs", []) + cfg.get("plugins", []):
    p = item["path"] if isinstance(item, dict) else item
    if p and p not in seen:
        seen.append(p)
print(":".join(seen))
PY
)"
if [ "$(uname -s)" = "Darwin" ]; then
  DYLD_INSERT_LIBRARIES="${AUDIT_PRELOAD}${DYLD_INSERT_LIBRARIES:+:$DYLD_INSERT_LIBRARIES}" \
    timeout 300 "${RUN_SCOPE[@]}" lake env "$AUDIT_BIN" --allow-attest-obs \
    "$REPO_ROOT/scripts/headlines.d/tier1/bv_decide_qbe.txt"
else
  LD_PRELOAD="${AUDIT_PRELOAD}${LD_PRELOAD:+:$LD_PRELOAD}" \
    timeout 300 "${RUN_SCOPE[@]}" lake env "$AUDIT_BIN" --allow-attest-obs \
    "$REPO_ROOT/scripts/headlines.d/tier1/bv_decide_qbe.txt"
fi

echo "== bv_decide_qbe/scripts/check.sh: ALL PASSED =="
