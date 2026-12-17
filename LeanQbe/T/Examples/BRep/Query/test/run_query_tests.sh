#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Standalone 4-Tier Verification Runner for LeanQbe/T/Examples/BRep/Query/:
#   Tier 1: Optional Lean build (`--build-lean`) + direct C11 demo emission
#           via `scripts/EmitBRepQueryC.lean`.
#   Tier 2: Exact 2D constraint solver & 1D #validRange (`test_constraints_tier2.c`),
#           dynamic Q(sqrt d)/BIQUAD/PRIMITIVE B-Rep core (`test_query_core.c`,
#           `test_nf_primitive.c`) linked live against verified x86-64
#           `verified_brep_pure_gpr_full_x64.o`, plus 0-D GB/RUR solver
#           (`test_flint_solve.c`) when `--flint-vr` is enabled.
#   Tier 3: All 4 v0.1 emitted PHOAS C11 demos (`demo_bracket`, `demo_flange`,
#           `demo_kissing_pipes`, `demo_tight_clearance`), plus all 4 flagship v0.2
#           demos (`demo_truss_3radical`, `demo_apollonius_pocket`,
#           `demo_pentagon_flange`, `demo_tripod_boss`) when `--flint-vr` is enabled,
#           with live verified x86-64 `brep_cert_check`, RUR cert checks, &
#           `brep_x64_verify_mesh_out_watertight`.
#   Tier 4: Independent STEP AP214 watertightness verification
#           (`brep_verify_step_watertight`) + real FreeCAD 1.1.3 / OpenCASCADE 7.9.2
#           `verify_step_freecad.py` round-trip check when `freecadcmd` is available.
set -euo pipefail

if [ "$(uname -m)" != "x86_64" ]; then
  echo "run_query_tests.sh links SysV x86-64 machine code from EmitBRepAsm.lean and requires x86_64 (got $(uname -m))." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
QUERY_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
BREP_ROOT="$(cd "$QUERY_ROOT/.." && pwd)"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"
BREP_RUNTIME="$BREP_ROOT/runtime"
QUERY_RUNTIME="$QUERY_ROOT/runtime"

BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_brep_query_build}"
X64_OBJ_DIR="${X64_OBJ_DIR:-}"
FREECADCMD="${FREECADCMD:-$(command -v freecadcmd || echo /usr/bin/freecadcmd)}"

BUILD_LEAN=0
USE_ASAN=0
USE_FLINT_VR=0
SKIP_FREECAD=0

usage() {
  cat <<'EOF'
Usage: run_query_tests.sh [options]

Options:
  --build-lean     Build Lean Tier-1 modules (Query/Ref/* + Query/Proofs/QueryExamples) first
  --asan           Compile & run Tiers 2 & 3 with -fsanitize=address,undefined (detect_leaks=1)
  --flint-vr       Build verified FLINT QqbarCert/Groebner archive (libflint_valid_range.a)
                   and compile with -DBREP_QUERY_USE_FLINT_VR
  --skip-freecad   Skip Tier-4 FreeCAD STEP verification even if freecadcmd is installed
  -h, --help       Show this help message

Environment variables:
  BUILD_DIR        Output directory outside the git tree (default: /tmp/leanqbe_brep_query_build)
  X64_OBJ_DIR      Optional directory containing pre-emitted verified_brep_pure_gpr_full_x64.o
  FREECADCMD       Path to freecadcmd binary (default: freecadcmd on PATH or /usr/bin/freecadcmd)
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --build-lean)
      BUILD_LEAN=1
      shift 1
      ;;
    --asan)
      USE_ASAN=1
      shift 1
      ;;
    --flint-vr)
      USE_FLINT_VR=1
      shift 1
      ;;
    --skip-freecad)
      SKIP_FREECAD=1
      shift 1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1 (try --help)" >&2
      exit 2
      ;;
  esac
done

mkdir -p "$BUILD_DIR"
BUILD_DIR="$(cd "$BUILD_DIR" && pwd)"
case "$BUILD_DIR" in
  "$REPO_ROOT"|"$REPO_ROOT"/*)
    echo "Refusing BUILD_DIR inside repository tree ($BUILD_DIR); set BUILD_DIR under /tmp/." >&2
    exit 2
    ;;
esac

TAG="rel"
if [ "$USE_ASAN" -eq 1 ]; then
  TAG="${TAG}_asan"
fi
if [ "$USE_FLINT_VR" -eq 1 ]; then
  TAG="${TAG}_flintvr"
fi

OBJ_DIR="$BUILD_DIR/obj_${TAG}"
BIN_DIR="$BUILD_DIR/bin_${TAG}"
EMIT_DIR="$BUILD_DIR/emitted"
STEP_DIR="$BUILD_DIR/step_${TAG}"
LOG_DIR="$BUILD_DIR/logs_${TAG}"
mkdir -p "$OBJ_DIR" "$BIN_DIR" "$EMIT_DIR" "$STEP_DIR" "$LOG_DIR"

COMMON_CFLAGS=(-std=c11 -Wall -Wextra -Werror)
LINK_FLAGS=()
if [ "$USE_ASAN" -eq 1 ]; then
  COMMON_CFLAGS+=(-O2 -g -fsanitize=address,undefined -fno-omit-frame-pointer)
  LINK_FLAGS+=(-fsanitize=address,undefined)
  export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=1}"
  export UBSAN_OPTIONS="${UBSAN_OPTIONS:-print_stacktrace=1:halt_on_error=1}"
else
  COMMON_CFLAGS+=(-O3)
fi

EXTRA_VR_CFLAGS=()
EXTRA_VR_LIBS=()
if [ "$USE_FLINT_VR" -eq 1 ]; then
  FLINT_VR_LIB="$BUILD_DIR/libflint_valid_range.a"
  echo "=== 0. Building LeanQbe-verified FLINT #validRange archive -> $FLINT_VR_LIB ==="
  python3 -B "$QUERY_RUNTIME/build_flint_vr.py" \
    --out-archive "$FLINT_VR_LIB" \
    --opt-level 3
  EXTRA_VR_CFLAGS+=(-DBREP_QUERY_USE_FLINT_VR -DBREP_QUERY_USE_FLINT_SOLVE)
  EXTRA_VR_LIBS+=("$FLINT_VR_LIB")
fi

echo "=== 1. Resolving kernel-verified SysV x86-64 object (NativeBRepPureGprFull) ==="
if [ -n "$X64_OBJ_DIR" ] && [ -f "$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.o" ]; then
  PURE_O="$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.o"
  echo "Reusing pre-emitted verified x86-64 object: $PURE_O"
else
  PURE_S="$BUILD_DIR/verified_brep_pure_gpr_full_x64.S"
  PURE_O="$BUILD_DIR/verified_brep_pure_gpr_full_x64.o"
  [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$PURE_S")
  gcc -c "$PURE_S" -o "$PURE_O"
fi

echo "=== 2. Tier 1: Lean Build (optional) & Direct C11 Demo Emission ==="
if [ "$BUILD_LEAN" -eq 1 ]; then
  (cd "$REPO_ROOT" && lake build \
    LeanQbe.T.Examples.BRep.Query.Ref.Syntax \
    LeanQbe.T.Examples.BRep.Query.Ref.Semantics \
    LeanQbe.T.Examples.BRep.Query.Ref.EmitC \
    LeanQbe.T.Examples.BRep.Query.Ref.Demos \
    LeanQbe.T.Examples.BRep.Query.Ref.DemosV02 \
    LeanQbe.T.Examples.BRep.Query.Proofs.QueryExamples \
    LeanQbe.T.Examples.BRep.Query.Proofs.QueryExamplesV02)
fi

(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepQueryC.lean --out-dir "$EMIT_DIR")

V01_DEMOS=(demo_bracket demo_flange demo_kissing_pipes demo_tight_clearance)
V02_DEMOS=(demo_truss_3radical demo_apollonius_pocket demo_pentagon_flange demo_tripod_boss)
if [ "$USE_FLINT_VR" -eq 1 ]; then
  DEMOS=("${V01_DEMOS[@]}" "${V02_DEMOS[@]}")
else
  DEMOS=("${V01_DEMOS[@]}")
fi
for demo in "${DEMOS[@]}"; do
  if [ ! -f "$EMIT_DIR/${demo}.c" ]; then
    echo "Missing emitted demo source: $EMIT_DIR/${demo}.c" >&2
    exit 1
  fi
done

echo "=== 3. Compiling Shared Runtime Objects ($TAG) ==="
gcc "${COMMON_CFLAGS[@]}" "${EXTRA_VR_CFLAGS[@]}" \
  -I"$QUERY_RUNTIME" \
  -c "$QUERY_RUNTIME/constraints_solve.c" \
  -o "$OBJ_DIR/constraints_solve.o"

gcc "${COMMON_CFLAGS[@]}" -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_RUNTIME" \
  -c "$BREP_RUNTIME/brep_exact_core.c" \
  -o "$OBJ_DIR/brep_exact_core.o"

echo "=== 4. Tier 2: Running Constraint Solver & Exact B-Rep Query Core Unit Tests ==="
gcc "${COMMON_CFLAGS[@]}" "${EXTRA_VR_CFLAGS[@]}" \
  -I"$QUERY_RUNTIME" \
  "$SCRIPT_DIR/test_constraints_tier2.c" \
  "$OBJ_DIR/constraints_solve.o" \
  "${EXTRA_VR_LIBS[@]}" "${LINK_FLAGS[@]}" -lm \
  -o "$BIN_DIR/test_constraints_tier2"
"$BIN_DIR/test_constraints_tier2"

gcc "${COMMON_CFLAGS[@]}" -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_RUNTIME" -I"$QUERY_RUNTIME" \
  "$SCRIPT_DIR/test_query_core.c" \
  "$OBJ_DIR/brep_exact_core.o" \
  "$PURE_O" \
  "${LINK_FLAGS[@]}" -lpthread -lm \
  -o "$BIN_DIR/test_query_core"
"$BIN_DIR/test_query_core"

gcc "${COMMON_CFLAGS[@]}" -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_RUNTIME" -I"$QUERY_RUNTIME" \
  "$SCRIPT_DIR/test_nf_primitive.c" \
  "$OBJ_DIR/brep_exact_core.o" \
  "$PURE_O" \
  "${LINK_FLAGS[@]}" -lpthread -lm \
  -o "$BIN_DIR/test_nf_primitive"
"$BIN_DIR/test_nf_primitive"

if [ "$USE_FLINT_VR" -eq 1 ]; then
  gcc "${COMMON_CFLAGS[@]}" "${EXTRA_VR_CFLAGS[@]}" \
    -I"$QUERY_RUNTIME" \
    "$SCRIPT_DIR/test_flint_solve.c" \
    "${EXTRA_VR_LIBS[@]}" "${LINK_FLAGS[@]}" -lm \
    -o "$BIN_DIR/test_flint_solve"
  "$BIN_DIR/test_flint_solve"
fi

echo "=== 5. Tier 3: Compiling & Running All ${#DEMOS[@]} Emitted PHOAS C11 Demos (Live Verified x86-64) ==="
for demo in "${DEMOS[@]}"; do
  STEP_OUT="$STEP_DIR/${demo}.step"
  LOG_OUT="$LOG_DIR/${demo}.log"
  rm -f "$STEP_OUT" "$LOG_OUT"
  gcc "${COMMON_CFLAGS[@]}" "${EXTRA_VR_CFLAGS[@]}" -DBREP_LINK_VERIFIED_X64 \
    -I"$BREP_RUNTIME" -I"$QUERY_RUNTIME" \
    "$EMIT_DIR/${demo}.c" \
    "$OBJ_DIR/brep_exact_core.o" \
    "$OBJ_DIR/constraints_solve.o" \
    "$PURE_O" \
    "${EXTRA_VR_LIBS[@]}" "${LINK_FLAGS[@]}" -lpthread -lm \
    -o "$BIN_DIR/${demo}"
  echo "--- Running ${demo} -> ${STEP_OUT} ---"
  BQ_STEP_OUT="$STEP_OUT" "$BIN_DIR/${demo}" "$STEP_OUT" | tee "$LOG_OUT"
  if [ ! -s "$STEP_OUT" ]; then
    echo "Tier-3 demo '${demo}' did not produce non-empty STEP file at ${STEP_OUT}" >&2
    exit 1
  fi
done

echo "=== 6. Tier 4: Independent STEP AP214 Watertightness & FreeCAD 1.1.3 Round-Trip ==="
STEP_CHECK_SRC="$BUILD_DIR/tier4_step_check.c"
STEP_CHECK_BIN="$BIN_DIR/tier4_step_check"
cat > "$STEP_CHECK_SRC" <<'EOF'
#include "brep_exact_core.h"
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: tier4_step_check <file.step> [...]\n");
        return 2;
    }
    int fail = 0;
    for (int i = 1; i < argc; i++) {
        BrepStepVerifyReport rep;
        u64 rc = brep_verify_step_watertight(argv[i], NULL, &rep);
        if (rc != BREP_OK || !rep.ok) {
            fprintf(stderr, "[FAIL] STEP watertight %s: %s (naked=%u broken=%u deg=%u)\n",
                    argv[i], rep.fail_reason, rep.n_naked_edges,
                    rep.n_broken_loops, rep.n_degenerate_edges);
            fail = 1;
        } else {
            printf("[PASS] STEP watertight %-28s | faces=%u shells=%u verts=%u edges=%u naked=0 broken=0\n",
                   argv[i], rep.n_advanced_faces, rep.n_closed_shells,
                   rep.n_vertex_points, rep.n_edge_curves);
        }
    }
    return fail;
}
EOF
gcc "${COMMON_CFLAGS[@]}" -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_RUNTIME" \
  "$STEP_CHECK_SRC" \
  "$OBJ_DIR/brep_exact_core.o" \
  "$PURE_O" \
  "${LINK_FLAGS[@]}" -lpthread -lm \
  -o "$STEP_CHECK_BIN"

STEP_FILES=()
for demo in "${DEMOS[@]}"; do
  STEP_FILES+=("$STEP_DIR/${demo}.step")
done
"$STEP_CHECK_BIN" "${STEP_FILES[@]}"

MANIFEST_JSON="$STEP_DIR/freecad_manifest.json"
python3 -B - "$STEP_DIR" "$LOG_DIR" "$MANIFEST_JSON" "${DEMOS[@]}" <<'PYEOF'
import json
import os
import re
import sys

step_dir, log_dir, out_json = sys.argv[1], sys.argv[2], sys.argv[3]
demos = sys.argv[4:]
cases = []
for demo in demos:
    step_path = os.path.join(step_dir, f"{demo}.step")
    log_path = os.path.join(log_dir, f"{demo}.log")
    txt = open(log_path, "r", encoding="utf-8", errors="replace").read()
    m_vol = re.search(r"(?:exact_vol|vol)\s*=\s*([0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)", txt)
    m_sh = re.search(r"sheets\s*=\s*([0-9]+)", txt)
    exp_shells = int(m_sh.group(1)) if m_sh else 1
    if m_vol:
        v = float(m_vol.group(1))
        min_v = v * 0.96
        max_v = v * 1.04
    else:
        min_v = 1e-6
        max_v = 1e15
    cases.append({
        "name": demo,
        "step_path": step_path,
        "expected_shells": max(1, exp_shells),
        "min_vol": min_v,
        "max_vol": max_v,
    })

with open(out_json, "w", encoding="utf-8") as fh:
    json.dump({"cases": cases}, fh, indent=2)
PYEOF

if [ "$SKIP_FREECAD" -eq 0 ] && [ -x "$FREECADCMD" ]; then
  mkdir -p "$BUILD_DIR/fc_xdg/data" "$BUILD_DIR/fc_xdg/cfg" "$BUILD_DIR/fc_xdg/cache"
  cp -f "$SCRIPT_DIR/verify_step_freecad.py" "$BUILD_DIR/verify_step_freecad.py"
  PYTHONDONTWRITEBYTECODE=1 \
  XDG_DATA_HOME="$BUILD_DIR/fc_xdg/data" \
  XDG_CONFIG_HOME="$BUILD_DIR/fc_xdg/cfg" \
  XDG_CACHE_HOME="$BUILD_DIR/fc_xdg/cache" \
    "$FREECADCMD" "$BUILD_DIR/verify_step_freecad.py" --pass --manifest "$MANIFEST_JSON"
else
  echo "=== Tier-4 FreeCAD STEP check skipped (freecadcmd not executable or --skip-freecad set) ==="
fi

echo "=== ALL BREP QUERY TIER 1-4 TESTS PASSED ($TAG) ==="
