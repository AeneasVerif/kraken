#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Build, test, and optionally install the FreeCAD 1.1.3 VerifiedBRep Workbench
# (`libverified_brep_fc.so`) and real OpenCASCADE 7.9.2 (`libTKBO`) head-to-head
# A/B benchmark (`occt_ab_visual_bench`), linked live against kernel-verified
# LeanQbe SysV x86-64 machine code (PureGprFull + ExactRat).
set -euo pipefail

if [ "$(uname -m)" != "x86_64" ]; then
  echo "build_freecad.sh links SysV x86-64 machine code from EmitBRepAsm.lean and requires x86_64 (got $(uname -m))." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREP_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
RUNTIME_DIR="$BREP_ROOT/runtime"
TEST_DIR="$BREP_ROOT/test"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"

BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_brep_freecad_build}"
mkdir -p "$BUILD_DIR"
BUILD_DIR="$(cd "$BUILD_DIR" && pwd)"
X64_OBJ_DIR="${X64_OBJ_DIR:-}"
OCCT_INC_DIR="${OCCT_INC_DIR:-}"
FREECADCMD="${FREECADCMD:-$(command -v freecadcmd || echo /usr/bin/freecadcmd)}"
FREECAD_BIN="${FREECAD_BIN:-$(command -v freecad || echo /usr/bin/freecad)}"
FREECAD_USER_MOD_DIR="${FREECAD_USER_MOD_DIR:-$HOME/.local/share/FreeCAD/Mod}"

RUN_TEST=0
RUN_GUI_SMOKE=0
RENDER_ENABLED=0
RENDER_OUT=""
INSTALL_USER=0

usage() {
  cat <<'EOF'
Usage: build_freecad.sh [options]

Options:
  --test              Run live freecadcmd parametric/TNP/.FCStd suite + OCCT A/B benchmark
  --gui-smoke         Run headless Qt/Coin3D FreeCAD GUI workbench smoke test under xvfb-run
  --render [out_dir]  Capture OCCT vs. Verified B-Rep meshes and render visual report (implies OCCT bench)
  --install-user      Install Mod/VerifiedBRep + libverified_brep_fc.so into ~/.local/share/FreeCAD/Mod/VerifiedBRep
  -h, --help          Show this help message

Environment variables:
  BUILD_DIR             Output directory (default: /tmp/leanqbe_brep_freecad_build)
  X64_OBJ_DIR           Optional directory holding pre-emitted verified_brep_{pure_gpr_full,exact_rat}_x64.o
  OCCT_INC_DIR          Optional OpenCASCADE header directory (auto-detected: /usr/include/opencascade)
  FREECADCMD            Path to freecadcmd binary (default: freecadcmd on PATH or /usr/bin/freecadcmd)
  FREECAD_BIN           Path to freecad GUI binary (default: freecad on PATH or /usr/bin/freecad)
  FREECAD_USER_MOD_DIR  User FreeCAD Mod directory for --install-user (default: ~/.local/share/FreeCAD/Mod)
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --test)
      RUN_TEST=1
      shift 1
      ;;
    --gui-smoke)
      RUN_GUI_SMOKE=1
      shift 1
      ;;
    --render)
      RENDER_ENABLED=1
      if [ $# -ge 2 ] && [[ "$2" != --* ]]; then
        RENDER_OUT="$2"
        shift 2
      else
        shift 1
      fi
      ;;
    --install-user)
      INSTALL_USER=1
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

if [ -z "$OCCT_INC_DIR" ]; then
  for cand in /usr/include/opencascade /usr/include/occt /usr/local/include/opencascade; do
    if [ -f "$cand/TopoDS_Shape.hxx" ]; then
      OCCT_INC_DIR="$cand"
      break
    fi
  done
fi
if [ -z "$OCCT_INC_DIR" ] || [ ! -f "$OCCT_INC_DIR/TopoDS_Shape.hxx" ]; then
  echo "OpenCASCADE headers (TopoDS_Shape.hxx) not found." >&2
  echo "Install on Debian/Ubuntu: sudo apt-get install -y libocct-foundation-dev libocct-modeling-data-dev libocct-modeling-algorithms-dev libocct-data-exchange-dev" >&2
  exit 1
fi

OBJ_DIR="$BUILD_DIR/obj"
mkdir -p "$BUILD_DIR" "$OBJ_DIR"

echo "=== 1. Resolving kernel-verified SysV x86-64 objects ==="
if [ -n "$X64_OBJ_DIR" ] && \
   [ -f "$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.o" ] && \
   [ -f "$X64_OBJ_DIR/verified_brep_exact_rat_x64.o" ] && \
   [ -f "$X64_OBJ_DIR/verified_brep_step_export_x64.o" ] && \
   [ -f "$X64_OBJ_DIR/verified_brep_step_verify_x64.o" ]; then
  PURE_O="$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.o"
  RAT_O="$X64_OBJ_DIR/verified_brep_exact_rat_x64.o"
  STEP_EXP_O="$X64_OBJ_DIR/verified_brep_step_export_x64.o"
  STEP_VER_O="$X64_OBJ_DIR/verified_brep_step_verify_x64.o"
  echo "Reusing pre-emitted verified x86-64 objects from X64_OBJ_DIR=$X64_OBJ_DIR"
else
  PURE_S="$BUILD_DIR/verified_brep_pure_gpr_full_x64.S"
  PURE_O="$BUILD_DIR/verified_brep_pure_gpr_full_x64.o"
  RAT_S="$BUILD_DIR/verified_brep_exact_rat_x64.S"
  RAT_O="$BUILD_DIR/verified_brep_exact_rat_x64.o"
  STEP_EXP_S="$BUILD_DIR/verified_brep_step_export_x64.S"
  STEP_EXP_O="$BUILD_DIR/verified_brep_step_export_x64.o"
  STEP_VER_S="$BUILD_DIR/verified_brep_step_verify_x64.S"
  STEP_VER_O="$BUILD_DIR/verified_brep_step_verify_x64.o"
  [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$PURE_S")
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target exact_rat --out "$RAT_S")
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$STEP_EXP_S")
  (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$STEP_VER_S")
  gcc -c "$PURE_S" -o "$PURE_O"
  gcc -c "$RAT_S" -o "$RAT_O"
  gcc -c "$STEP_EXP_S" -o "$STEP_EXP_O"
  gcc -c "$STEP_VER_S" -o "$STEP_VER_O"
fi

OCCT_LIBS=(
  -lTKBRep -lTKBO -lTKPrim -lTKTopAlgo -lTKGeomBase
  -lTKG3d -lTKG2d -lTKMath -lTKernel -lTKMesh -lTKShHealing -lTKBool
)

echo "=== 2. Building libverified_brep_fc.so -> $BUILD_DIR/libverified_brep_fc.so ==="
gcc -std=c11 -O3 -fPIC -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -I"$RUNTIME_DIR" -c "$RUNTIME_DIR/brep_exact_core.c" -o "$OBJ_DIR/brep_exact_core_pic.o"
g++ -std=c++17 -O3 -fPIC -Wall -Wextra -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -I"$RUNTIME_DIR" -I"$SCRIPT_DIR" \
  -c "$SCRIPT_DIR/freecad_verified_brep.cpp" -o "$OBJ_DIR/freecad_verified_brep_pic.o"
g++ -std=c++17 -O3 -fPIC -Wall -Wextra -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -I"$RUNTIME_DIR" -I"$SCRIPT_DIR" -I"$OCCT_INC_DIR" \
  -c "$SCRIPT_DIR/fc_c_api.cpp" -o "$OBJ_DIR/fc_c_api_pic.o"
g++ -shared -o "$BUILD_DIR/libverified_brep_fc.so" \
  "$OBJ_DIR/brep_exact_core_pic.o" \
  "$OBJ_DIR/freecad_verified_brep_pic.o" \
  "$OBJ_DIR/fc_c_api_pic.o" \
  "$PURE_O" "$RAT_O" "$STEP_EXP_O" "$STEP_VER_O" \
  "${OCCT_LIBS[@]}" -lm -lpthread

echo "=== 3. Building occt_ab_visual_bench -> $BUILD_DIR/occt_ab_visual_bench ==="
g++ -std=c++17 -O3 -Wall -Wextra -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -I"$RUNTIME_DIR" -I"$TEST_DIR" -I"$SCRIPT_DIR" -I"$OCCT_INC_DIR" \
  "$SCRIPT_DIR/occt_ab_visual_bench.cpp" \
  "$OBJ_DIR/brep_exact_core_pic.o" \
  "$PURE_O" "$RAT_O" "$STEP_EXP_O" "$STEP_VER_O" \
  "${OCCT_LIBS[@]}" -lm -lpthread \
  -o "$BUILD_DIR/occt_ab_visual_bench"

echo "Built artifacts:"
echo "  $BUILD_DIR/libverified_brep_fc.so"
echo "  $BUILD_DIR/occt_ab_visual_bench"

if [ "$INSTALL_USER" -eq 1 ]; then
  TARGET_MOD="$FREECAD_USER_MOD_DIR/VerifiedBRep"
  echo "=== Installing VerifiedBRep Workbench -> $TARGET_MOD ==="
  mkdir -p "$TARGET_MOD"
  cp -f "$SCRIPT_DIR"/Mod/VerifiedBRep/*.py "$TARGET_MOD/"
  cp -f "$BUILD_DIR/libverified_brep_fc.so" "$TARGET_MOD/libverified_brep_fc.so"
  echo "Installed. Launch FreeCAD and switch to the 'Verified B-Rep' workbench."
fi

if [ "$RUN_TEST" -eq 1 ]; then
  echo "=== 4. Running live FreeCAD freecadcmd parametric/TNP/.FCStd suite ==="
  if [ ! -x "$FREECADCMD" ]; then
    echo "freecadcmd not found at '$FREECADCMD'. Install FreeCAD or set FREECADCMD=..." >&2
    exit 1
  fi
  mkdir -p "$BUILD_DIR/fc_xdg/data" "$BUILD_DIR/fc_xdg/cfg" "$BUILD_DIR/fc_xdg/cache"
  PYTHONDONTWRITEBYTECODE=1 \
  XDG_DATA_HOME="$BUILD_DIR/fc_xdg/data" \
  XDG_CONFIG_HOME="$BUILD_DIR/fc_xdg/cfg" \
  XDG_CACHE_HOME="$BUILD_DIR/fc_xdg/cache" \
  VERIFIED_BREP_FC_LIB="$BUILD_DIR/libverified_brep_fc.so" \
  VERIFIED_BREP_FCSTD_OUT="$BUILD_DIR/verified_live_demo.FCStd" \
    "$FREECADCMD" -M "$SCRIPT_DIR/Mod" "$SCRIPT_DIR/test_freecad_live.py"
fi

if [ "$RUN_TEST" -eq 1 ] || [ "$RENDER_ENABLED" -eq 1 ]; then
  echo "=== 5. Running real OpenCASCADE vs. Verified Exact B-Rep A/B suite ==="
  if [ "$RENDER_ENABLED" -eq 1 ]; then
    RENDER_OUT="${RENDER_OUT:-$BUILD_DIR/visual_report}"
    mkdir -p "$RENDER_OUT/json"
    BREP_RENDER_DIR="$RENDER_OUT/json" "$BUILD_DIR/occt_ab_visual_bench" "$BUILD_DIR"
    echo "=== 6. Rendering OCCT vs. Verified B-Rep visual report -> $RENDER_OUT ==="
    python3 -B "$SCRIPT_DIR/render_occt_visual_report.py" "$RENDER_OUT/json" "$RENDER_OUT"
  else
    "$BUILD_DIR/occt_ab_visual_bench" "$BUILD_DIR"
  fi
fi

if [ "$RUN_GUI_SMOKE" -eq 1 ]; then
  echo "=== Running headless Qt/Coin3D FreeCAD GUI workbench smoke test ==="
  if [ ! -x "$FREECAD_BIN" ]; then
    echo "freecad GUI binary not found at '$FREECAD_BIN'." >&2
    exit 1
  fi
  GUI_XDG="$BUILD_DIR/fc_xdg_gui"
  mkdir -p "$GUI_XDG/data/FreeCAD/Mod" "$GUI_XDG/cfg" "$GUI_XDG/cache"
  ln -sfn "$SCRIPT_DIR/Mod/VerifiedBRep" "$GUI_XDG/data/FreeCAD/Mod/VerifiedBRep"
  PYTHONDONTWRITEBYTECODE=1 \
  XDG_DATA_HOME="$GUI_XDG/data" \
  XDG_CONFIG_HOME="$GUI_XDG/cfg" \
  XDG_CACHE_HOME="$GUI_XDG/cache" \
  VERIFIED_BREP_FC_LIB="$BUILD_DIR/libverified_brep_fc.so" \
  LIBGL_ALWAYS_SOFTWARE=1 \
  QT_QPA_PLATFORM=xcb \
    xvfb-run -a "$FREECAD_BIN" "$SCRIPT_DIR/test_freecad_gui_smoke.py"
fi

echo "=== FreeCAD / OCCT build_freecad.sh DONE ==="
