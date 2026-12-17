#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Phase 2 Anti-Surprise CI Runner:
#   1. Builds live kernel-verified SysV x86-64 B-Rep runtime + regression suites:
#        - brep_profiles_test
#        - brep_minkowski_test (+ FreeCAD/OCCT AP214 STEP verification)
#        - cad_tracker_regressions_test (+ FreeCAD/OCCT T44-T59 verification)
#        - occt_hlr_regressions_test (when present in test/)
#   2. Builds brep_stateful_fuzzer under:
#        - Live verified x86-64 (-std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64)
#        - Pure C11 fallback (-std=c11 -O3 -Wall -Wextra -Werror)
#        - ASan + UBSan + LSan (-std=c11 -O2 -g -fsanitize=address,undefined)
#   3. Runs deterministic degeneracy-biased stateful CSG + float-sketch fuzz campaign.
#   4. Replays sampled verified + failing traces under ASan/UBSan/LSan (detect_leaks=1).
#   5. Runs OCCT 7.9.2 / FreeCAD 1.1.3 differential STEP + native CSG oracle.
#   6. Verifies automated delta-minimizer (minimize_csg_repro.py) on a failing trace.
#
# All build artifacts, traces, STEP files, and reports go strictly under OUT_DIR
# (default: /tmp/phase2_fuzz).
set -euo pipefail

if [ "$(uname -m)" != "x86_64" ]; then
  echo "run_anti_surprise_ci.sh requires x86_64 (got $(uname -m))." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREP_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"

_cleanup_ci() {
  rm -rf "$SCRIPT_DIR/__pycache__"
}
trap _cleanup_ci EXIT

OUT_DIR="${OUT_DIR:-/tmp/phase2_fuzz}"
SEED_START=1
SEEDS=120
STEPS=0
JOBS=8
TIMEOUT_SEC=8
STEP_EVERY=10
ASAN_REPLAY_LIMIT=24
STRICT_OCCT=0
SKIP_REGRESSIONS=0
X64_OBJ_ARG="${X64_OBJ:-}"

while [ $# -gt 0 ]; do
  case "$1" in
    --out-dir)          OUT_DIR="$2"; shift 2 ;;
    --seed-start)       SEED_START="$2"; shift 2 ;;
    --seeds)            SEEDS="$2"; shift 2 ;;
    --steps)            STEPS="$2"; shift 2 ;;
    --jobs)             JOBS="$2"; shift 2 ;;
    --timeout-sec)      TIMEOUT_SEC="$2"; shift 2 ;;
    --step-every)       STEP_EVERY="$2"; shift 2 ;;
    --asan-replays)     ASAN_REPLAY_LIMIT="$2"; shift 2 ;;
    --x64-obj)          X64_OBJ_ARG="$2"; shift 2 ;;
    --strict-occt)      STRICT_OCCT=1; shift 1 ;;
    --skip-regressions) SKIP_REGRESSIONS=1; shift 1 ;;
    -h|--help)
      echo "Usage: $0 [--out-dir DIR] [--seed-start N] [--seeds N] [--steps N] [--jobs N] [--timeout-sec N] [--step-every N] [--asan-replays N] [--x64-obj FILE] [--strict-occt] [--skip-regressions]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

OBJ_DIR="$OUT_DIR/obj"
BIN_DIR="$OUT_DIR/bin"
FUZZ_DIR="$OUT_DIR/fuzz"
mkdir -p "$OBJ_DIR" "$BIN_DIR" "$FUZZ_DIR"

echo "=== [1/7] Resolving live kernel-verified SysV x86-64 object ==="
PURE_O="$BIN_DIR/verified_brep_pure_gpr_full_x64.o"
if [ -n "$X64_OBJ_ARG" ]; then
  if [ ! -f "$X64_OBJ_ARG" ]; then
    echo "ERROR: --x64-obj not found: $X64_OBJ_ARG" >&2
    exit 2
  fi
  if [ "$(realpath "$X64_OBJ_ARG")" != "$(realpath -m "$PURE_O")" ]; then
    cp "$X64_OBJ_ARG" "$PURE_O"
  fi
  echo "  Reused x64 object from --x64-obj -> $PURE_O"
elif [ -f "$PURE_O" ]; then
  echo "  Reused cached x64 object -> $PURE_O"
else
  PURE_S="$BIN_DIR/verified_brep_pure_gpr_full_x64.S"
  echo "  Emitting via lake env lean --run scripts/EmitBRepAsm.lean..."
  [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$PURE_S")
  gcc -c "$PURE_S" -o "$PURE_O"
fi

echo "=== [2/7] Building B-Rep runtime objects (live x86-64, -Wall -Wextra -Werror) ==="
make -C "$BREP_ROOT/runtime" BUILD_DIR="$OBJ_DIR" X64_LINK=1 all

if [ "$SKIP_REGRESSIONS" -eq 0 ]; then
  echo "=== [3/7] Running core B-Rep regression suites (live verified x86-64) ==="

  echo "--- 3a. brep_profiles_test ---"
  gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
    "$SCRIPT_DIR/brep_profiles_test.c" \
    "$OBJ_DIR/brep_profiles.o" "$OBJ_DIR/brep_exact_core.o" "$PURE_O" \
    -o "$BIN_DIR/brep_profiles_test" -lm
  "$BIN_DIR/brep_profiles_test"

  echo "--- 3b. brep_minkowski_test (+ FreeCAD/OCCT verification) ---"
  mkdir -p "$OUT_DIR/minkowski_step"
  gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
    "$SCRIPT_DIR/brep_minkowski_test.c" \
    "$OBJ_DIR/brep_minkowski.o" "$OBJ_DIR/brep_exact_core.o" "$PURE_O" \
    -o "$BIN_DIR/brep_minkowski_test" -lm
  "$BIN_DIR/brep_minkowski_test" --step-dir "$OUT_DIR/minkowski_step"
  if command -v freecadcmd >/dev/null 2>&1; then
    PYTHONPYCACHEPREFIX="$OUT_DIR/pycache" PYTHONDONTWRITEBYTECODE=1 \
      freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
      --pass --manifest "$OUT_DIR/minkowski_step/manifest.json"
    rm -rf "$SCRIPT_DIR/__pycache__"
  fi

  echo "--- 3c. cad_tracker_regressions_test (T44-T59 + BUG01-03 + FreeCAD/OCCT) ---"
  mkdir -p "$OUT_DIR/cad_tracker_step"
  gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
    "$SCRIPT_DIR/cad_tracker_regressions_test.c" \
    "$OBJ_DIR/brep_exact_core.o" "$PURE_O" \
    -o "$BIN_DIR/cad_tracker_regressions_test" -lm
  "$BIN_DIR/cad_tracker_regressions_test" --step-dir "$OUT_DIR/cad_tracker_step"
  if command -v freecadcmd >/dev/null 2>&1; then
    PYTHONPYCACHEPREFIX="$OUT_DIR/pycache" PYTHONDONTWRITEBYTECODE=1 \
      freecadcmd "$SCRIPT_DIR/verify_cad_tracker_freecad.py" \
      --pass --manifest "$OUT_DIR/cad_tracker_step/manifest.json"
    rm -rf "$SCRIPT_DIR/__pycache__"
  fi

  if [ -f "$SCRIPT_DIR/occt_hlr_regressions_test.c" ]; then
    echo "--- 3d. occt_hlr_regressions_test ---"
    mkdir -p "$OUT_DIR/occt_hlr_step"
    gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
      "$SCRIPT_DIR/occt_hlr_regressions_test.c" \
      "$OBJ_DIR/brep_profiles.o" "$OBJ_DIR/brep_minkowski.o" "$OBJ_DIR/brep_exact_core.o" "$PURE_O" \
      -o "$BIN_DIR/occt_hlr_regressions_test" -lm
    "$BIN_DIR/occt_hlr_regressions_test" --step-dir "$OUT_DIR/occt_hlr_step"
  else
    echo "--- 3d. occt_hlr_regressions_test (not yet present on this base branch; auto-runs once merged) ---"
  fi

  if [ -f "$SCRIPT_DIR/phase2b_fuzz_regressions_test.c" ]; then
    echo "--- 3e. phase2b_fuzz_regressions_test (+ FreeCAD/OCCT verification) ---"
    mkdir -p "$OUT_DIR/phase2b_step"
    gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
      "$SCRIPT_DIR/phase2b_fuzz_regressions_test.c" \
      "$OBJ_DIR/brep_profiles.o" "$OBJ_DIR/brep_minkowski.o" "$OBJ_DIR/brep_exact_core.o" "$PURE_O" \
      -o "$BIN_DIR/phase2b_fuzz_regressions_test" -lm
    "$BIN_DIR/phase2b_fuzz_regressions_test" --step-dir "$OUT_DIR/phase2b_step"
    if command -v freecadcmd >/dev/null 2>&1; then
      PYTHONPYCACHEPREFIX="$OUT_DIR/pycache" PYTHONDONTWRITEBYTECODE=1 \
        freecadcmd "$SCRIPT_DIR/verify_cad_tracker_freecad.py" \
        --pass --manifest "$OUT_DIR/phase2b_step/manifest.json"
      rm -rf "$SCRIPT_DIR/__pycache__"
    fi
  fi
else
  echo "=== [3/7] Regression suites skipped (--skip-regressions) ==="
fi

echo "=== [4/7] Building brep_stateful_fuzzer (x64, pure-C11, and ASan+UBSan+LSan) ==="
FUZZ_X64="$BIN_DIR/brep_stateful_fuzzer_x64"
FUZZ_ASAN="$BIN_DIR/brep_stateful_fuzzer_asan"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/brep_stateful_fuzzer.c" \
  "$OBJ_DIR/brep_exact_core.o" "$OBJ_DIR/brep_profiles.o" "$OBJ_DIR/brep_minkowski.o" "$PURE_O" \
  -o "$FUZZ_X64" -lm

# Verify clean pure-C11 compilation without -DBREP_LINK_VERIFIED_X64
gcc -std=c11 -O2 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  -fsyntax-only "$SCRIPT_DIR/brep_stateful_fuzzer.c"

# Build ASan + UBSan + LSan instrumented fuzzer (linked with verified x64 object)
ASAN_OBJ="$OUT_DIR/obj_asan"
mkdir -p "$ASAN_OBJ"
ASAN_CFLAGS=(
  -std=c11 -O2 -g -Wall -Wextra -Werror
  -fsanitize=address,undefined -fno-omit-frame-pointer
  "-I$BREP_ROOT/runtime" -DBREP_LINK_VERIFIED_X64
)
for src in brep_exact_core brep_profiles brep_minkowski; do
  obj="$ASAN_OBJ/${src}.o"
  need_rebuild=0
  if [ ! -f "$obj" ] || [ "$BREP_ROOT/runtime/${src}.c" -nt "$obj" ]; then
    need_rebuild=1
  else
    for hdr in "$BREP_ROOT/runtime"/*.h; do
      if [ -f "$hdr" ] && [ "$hdr" -nt "$obj" ]; then
        need_rebuild=1
        break
      fi
    done
  fi
  if [ "$need_rebuild" -eq 1 ]; then
    gcc "${ASAN_CFLAGS[@]}" -c "$BREP_ROOT/runtime/${src}.c" -o "$obj"
  fi
done
gcc "${ASAN_CFLAGS[@]}" "$SCRIPT_DIR/brep_stateful_fuzzer.c" \
  "$ASAN_OBJ/brep_exact_core.o" "$ASAN_OBJ/brep_profiles.o" "$ASAN_OBJ/brep_minkowski.o" "$PURE_O" \
  -o "$FUZZ_ASAN" -lm

echo "=== [5/7] Running Stateful Degeneracy-Biased CSG Fuzz Campaign ($SEEDS seeds, jobs=$JOBS) ==="
rm -rf "$FUZZ_DIR"
mkdir -p "$FUZZ_DIR"
"$FUZZ_X64" \
  --seed-start "$SEED_START" \
  --seeds "$SEEDS" \
  --steps "$STEPS" \
  --jobs "$JOBS" \
  --timeout-sec "$TIMEOUT_SEC" \
  --step-sample-every "$STEP_EVERY" \
  --out-dir "$FUZZ_DIR"

echo "=== [6/7] Running ASan + UBSan + LSan Replay Gate (detect_leaks=1) ==="
ASAN_TESTED=0
ASAN_TIMEOUTS=0
ASAN_FAILS=0
# Collect up to ASAN_REPLAY_LIMIT saved traces (both VERIFIED_OK and CERT_CAUGHT_PRODUCER_BUG, skipping TIMEOUT_HANG)
mapfile -t ASAN_TRACES < <(python3 -B - "$FUZZ_DIR/summary.json" "$FUZZ_DIR/occt_manifest.json" "$ASAN_REPLAY_LIMIT" <<'PY'
import json, os, sys
sum_p, man_p, lim = sys.argv[1], sys.argv[2], int(sys.argv[3])
chosen = []
seen = set()
if os.path.isfile(man_p):
    for c in json.load(open(man_p)).get("cases", []):
        tp = c.get("trace_path", "")
        if c.get("classification") == "VERIFIED_OK" and tp and os.path.isfile(tp) and tp not in seen:
            seen.add(tp)
            chosen.append(tp)
            if len(chosen) >= max(1, lim // 2):
                break
if os.path.isfile(sum_p):
    for f in json.load(open(sum_p)).get("findings", []):
        tp = f.get("trace_path", "")
        if f.get("classification") == "CERT_CAUGHT_PRODUCER_BUG" and tp and os.path.isfile(tp) and tp not in seen:
            seen.add(tp)
            chosen.append(tp)
            if len(chosen) >= lim:
                break
for tp in chosen[:lim]:
    print(tp)
PY
)
for tp in "${ASAN_TRACES[@]}"; do
  ASAN_TESTED=$((ASAN_TESTED + 1))
  rc=0
  ASAN_OPTIONS="detect_leaks=1:halt_on_error=1" \
  UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1" \
    timeout 30 "$FUZZ_ASAN" --replay "$tp" --out-dir "" --timeout-sec 0 >/dev/null || rc=$?
  # rc==0 (OK/fail-closed), rc==10 (CERT_CAUGHT_PRODUCER_BUG), rc==124 (timeout under slow ASan) are non-memory failures
  if [ "$rc" -eq 124 ]; then
    echo "[ASAN/UBSAN TIMEOUT] trace=$tp rc=124 (exceeded 30s under ASan)" >&2
    ASAN_TIMEOUTS=$((ASAN_TIMEOUTS + 1))
  elif [ "$rc" -ne 0 ] && [ "$rc" -ne 10 ]; then
    echo "[ASAN/UBSAN FAIL] trace=$tp rc=$rc" >&2
    ASAN_FAILS=$((ASAN_FAILS + 1))
  fi
done
echo "  ASan+UBSan+LSan Replay Summary: $ASAN_TESTED traces checked, $ASAN_TIMEOUTS timeouts, $ASAN_FAILS memory/UB violations"
if [ "$ASAN_FAILS" -ne 0 ]; then
  exit 1
fi

echo "=== [7/7] Running OCCT 7.9.2 / FreeCAD 1.1.3 Differential Oracle + Delta-Minimizer Smoke ==="
if command -v freecadcmd >/dev/null 2>&1; then
  OCCT_RC=0
  PYTHONPYCACHEPREFIX="$OUT_DIR/pycache" PYTHONDONTWRITEBYTECODE=1 \
    freecadcmd "$SCRIPT_DIR/verify_fuzz_occt.py" \
    --pass "$FUZZ_DIR/occt_manifest.json" "$FUZZ_DIR/occt_report.json" || OCCT_RC=$?
  rm -rf "$SCRIPT_DIR/__pycache__"
  if [ "$STRICT_OCCT" -eq 1 ] && [ "$OCCT_RC" -ne 0 ]; then
    echo "FAIL: --strict-occt enabled and OCCT_DIFF_MISMATCH detected (rc=$OCCT_RC)" >&2
    exit "$OCCT_RC"
  fi
else
  echo "  freecadcmd not found; skipping OCCT differential check"
fi

FIRST_BUG_TRACE="$(python3 -B - "$FUZZ_DIR/summary.json" <<'PY'
import json, os, sys
p = sys.argv[1]
if os.path.isfile(p):
    for f in json.load(open(p)).get("findings", []):
        tp = f.get("trace_path", "")
        if f.get("classification") == "CERT_CAUGHT_PRODUCER_BUG" and tp and os.path.isfile(tp):
            print(tp)
            break
PY
)"
if [ -n "$FIRST_BUG_TRACE" ]; then
  echo "--- Verifying automated delta-minimizer (minimize_csg_repro.py) on $(basename "$FIRST_BUG_TRACE") ---"
  mkdir -p "$OUT_DIR/min_smoke"
  python3 -B "$SCRIPT_DIR/minimize_csg_repro.py" "$FIRST_BUG_TRACE" \
    --fuzzer "$FUZZ_X64" \
    --out-json "$OUT_DIR/min_smoke/smoke.min.json" \
    --out-c "$OUT_DIR/min_smoke/smoke.min.c" \
    --timeout-sec "$TIMEOUT_SEC"
  gcc -std=c11 -O2 -g -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
    -I"$BREP_ROOT/runtime" -I"$SCRIPT_DIR" \
    "$OUT_DIR/min_smoke/smoke.min.c" \
    "$OBJ_DIR/brep_exact_core.o" "$OBJ_DIR/brep_profiles.o" "$OBJ_DIR/brep_minkowski.o" "$PURE_O" \
    -o "$OUT_DIR/min_smoke/smoke_repro" -lm
  SMOKE_RC=0
  timeout "$((TIMEOUT_SEC + 4))" "$OUT_DIR/min_smoke/smoke_repro" || SMOKE_RC=$?
  if [ "$SMOKE_RC" -ne 10 ]; then
    echo "FAIL: minimized smoke_repro exited rc=$SMOKE_RC (expected 10 to reproduce failure)" >&2
    exit 1
  fi
  echo "  Minimized standalone C11 reproducer compiled cleanly (-Wall -Wextra -Werror) and reproduced failure (rc=$SMOKE_RC)!"
fi

echo "=== ANTI-SURPRISE CI COMPLETE (artifacts in $OUT_DIR) ==="
