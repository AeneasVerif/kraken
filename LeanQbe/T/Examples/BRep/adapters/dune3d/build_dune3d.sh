#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license (see adapters/dune3d/LICENSE).
# Combined binaries linked with upstream Dune 3D are GPL-3.0-or-later.
#
# Reproducible zero-OpenCASCADE builder for full interactive Dune 3D (`dune3d`)
# and the real-Document verification suite (`dune3d_verified_doc_test`) backed
# exclusively by LeanQbe's exact B-Rep kernel (`brep_exact_core`, `brep_profiles`,
# `brep_minkowski`, `brep_hlr`, `brep_freeform`) and live kernel-verified
# SysV x86-64 machine-code objects.
set -euo pipefail

DUNE3D_PINNED_SHA="8f740a5e87e36f5bf8fe68d38216506c0feec7f1"
DUNE3D_UPSTREAM_URL="${DUNE3D_UPSTREAM_URL:-https://github.com/dune3d/dune3d.git}"

usage() {
  cat <<'EOF'
Usage:
  [ENV_VARS...] bash build_dune3d.sh [--clean]

Environment variables (all optional):
  DUNE3D_DIR=/path/to/dune3d   Existing upstream Dune 3D checkout (copied into
                               $BUILD_DIR/dune3d_src so the original stays clean).
                               If unset, clones pinned upstream SHA
                               8f740a5e87e36f5bf8fe68d38216506c0feec7f1.
  BUILD_DIR=/tmp/leanqbe_dune3d_build
                               Staging and Meson/Ninja build root.
  X64_OBJ_DIR=/path/to/objs    Directory containing pre-emitted
                               verified_brep_pure_gpr_full_x64.o,
                               verified_brep_exact_rat_x64.o,
                               verified_brep_bezier_cert_x64.o, and
                               verified_slvs2_krawczyk_x64.o.
                               If unset, emits all four via scripts/EmitBRepAsm.lean
                               and scripts/EmitSlvs2Asm.lean.
  MESON_CMD="meson"            Meson command (e.g. "meson",
                               "$HOME/.local/share/meson-venv/bin/meson", or
                               "python3 /path/to/meson/meson.py"). Auto-detected
                               when unset.
  JOBS=4                       Parallel Ninja build jobs (default: 4).
  BUILD_TYPE=debugoptimized    Meson buildtype (default: debugoptimized).

Options:
  --clean                      Remove $BUILD_DIR/dune3d_src before staging.
  -h, --help                   Show this help message.
EOF
}

CLEAN=0
while [ $# -gt 0 ]; do
  case "$1" in
    --clean)
      CLEAN=1
      shift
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

if [ "$(uname -m)" != "x86_64" ]; then
  echo "build_dune3d.sh links kernel-verified SysV x86-64 objects and requires x86_64 (got $(uname -m))." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREP_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"
BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_dune3d_build}"
mkdir -p "$BUILD_DIR"
BUILD_DIR="$(cd "$BUILD_DIR" && pwd)"
STAGE_DIR="$BUILD_DIR/dune3d_src"
PATCH_FILE="$SCRIPT_DIR/dune3d_verified_brep.patch"
JOBS="${JOBS:-4}"
BUILD_TYPE="${BUILD_TYPE:-debugoptimized}"

# --- 1. Detect Meson (>= 1.3.0) and Ninja ---
if ! command -v ninja >/dev/null 2>&1; then
  echo "Error: 'ninja' not found in PATH (install ninja-build)." >&2
  exit 1
fi

declare -a MESON_ARR
if [ -n "${MESON_CMD:-}" ]; then
  read -r -a MESON_ARR <<< "$MESON_CMD"
elif [ -x "$HOME/.local/share/meson-venv/bin/meson" ]; then
  MESON_ARR=("$HOME/.local/share/meson-venv/bin/meson")
elif command -v meson >/dev/null 2>&1; then
  MESON_ARR=(meson)
elif [ -f "$BUILD_DIR/meson_tool/meson.py" ]; then
  MESON_ARR=(python3 "$BUILD_DIR/meson_tool/meson.py")
else
  cat >&2 <<EOF
Error: Meson (>= 1.3.0) not found.
On Debian/rodete where distro meson may be absent or < 1.3.0, install via either:

  Option 1 (isolated Python venv):
    python3 -m venv ~/.local/share/meson-venv
    ~/.local/share/meson-venv/bin/pip install 'meson>=1.3.0'

  Option 2 (pure-Python upstream clone, no pip required):
    git clone --depth 1 --branch 1.7.2 https://github.com/mesonbuild/meson.git "$BUILD_DIR/meson_tool"
    MESON_CMD="python3 $BUILD_DIR/meson_tool/meson.py" bash "$0"
EOF
  exit 1
fi

echo "=== Using Meson: ${MESON_ARR[*]} ($("${MESON_ARR[@]}" --version)) ==="

# --- 2. Obtain or emit kernel-verified SysV x86-64 object files ---
if [ -n "${X64_OBJ_DIR:-}" ]; then
  PURE_O="$X64_OBJ_DIR/verified_brep_pure_gpr_full_x64.o"
  RAT_O="$X64_OBJ_DIR/verified_brep_exact_rat_x64.o"
  BEZ_O="$X64_OBJ_DIR/verified_brep_bezier_cert_x64.o"
  SLVS2_O="$X64_OBJ_DIR/verified_slvs2_krawczyk_x64.o"
  STEP_EXP_O="$X64_OBJ_DIR/verified_brep_step_export_x64.o"
  STEP_VER_O="$X64_OBJ_DIR/verified_brep_step_verify_x64.o"
  if [ ! -f "$PURE_O" ] || [ ! -f "$RAT_O" ] || [ ! -f "$BEZ_O" ] || [ ! -f "$SLVS2_O" ] || [ ! -f "$STEP_EXP_O" ] || [ ! -f "$STEP_VER_O" ]; then
    echo "Error: X64_OBJ_DIR=$X64_OBJ_DIR must contain verified_brep_{pure_gpr_full,exact_rat,bezier_cert,step_export,step_verify}_x64.o and verified_slvs2_krawczyk_x64.o" >&2
    exit 1
  fi
  echo "=== Using pre-emitted verified x86-64 objects from $X64_OBJ_DIR ==="
else
  OBJ_OUT="$BUILD_DIR/verified_x64_obj"
  mkdir -p "$OBJ_OUT"
  PURE_S="$OBJ_OUT/verified_brep_pure_gpr_full_x64.S"
  PURE_O="$OBJ_OUT/verified_brep_pure_gpr_full_x64.o"
  RAT_S="$OBJ_OUT/verified_brep_exact_rat_x64.S"
  RAT_O="$OBJ_OUT/verified_brep_exact_rat_x64.o"
  BEZ_S="$OBJ_OUT/verified_brep_bezier_cert_x64.S"
  BEZ_O="$OBJ_OUT/verified_brep_bezier_cert_x64.o"
  SLVS2_S="$OBJ_OUT/verified_slvs2_krawczyk_x64.S"
  SLVS2_O="$OBJ_OUT/verified_slvs2_krawczyk_x64.o"
  STEP_EXP_S="$OBJ_OUT/verified_brep_step_export_x64.S"
  STEP_EXP_O="$OBJ_OUT/verified_brep_step_export_x64.o"
  STEP_VER_S="$OBJ_OUT/verified_brep_step_verify_x64.S"
  STEP_VER_O="$OBJ_OUT/verified_brep_step_verify_x64.o"
  if [ ! -f "$PURE_O" ] || [ ! -f "$RAT_O" ] || [ ! -f "$BEZ_O" ] || [ ! -f "$STEP_EXP_O" ] || [ ! -f "$STEP_VER_O" ] || [ ! -f "$SLVS2_O" ]; then
    [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
  fi
  if [ ! -f "$PURE_O" ] || [ ! -f "$RAT_O" ] || [ ! -f "$BEZ_O" ]; then
    echo "=== Emitting kernel-verified SysV x86-64 B-Rep objects via scripts/EmitBRepAsm.lean ==="
    (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean \
      --targets pure_gpr_full,exact_rat,bezier_cert --out-dir "$OBJ_OUT")
    gcc -c "$PURE_S" -o "$PURE_O"
    gcc -c "$RAT_S" -o "$RAT_O"
    gcc -c "$BEZ_S" -o "$BEZ_O"
  fi
  if [ ! -f "$STEP_EXP_O" ] || [ ! -f "$STEP_VER_O" ]; then
    echo "=== Emitting kernel-verified SysV x86-64 STEP v2 objects via scripts/EmitStepVerifyAsm.lean ==="
    (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$STEP_EXP_S")
    (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$STEP_VER_S")
    gcc -c "$STEP_EXP_S" -o "$STEP_EXP_O"
    gcc -c "$STEP_VER_S" -o "$STEP_VER_O"
  fi
  if [ ! -f "$SLVS2_O" ]; then
    echo "=== Emitting kernel-verified SysV x86-64 SLVS2 object via scripts/EmitSlvs2Asm.lean ==="
    (cd "$REPO_ROOT" && lake env lean --run scripts/EmitSlvs2Asm.lean --out "$SLVS2_S")
    gcc -c "$SLVS2_S" -o "$SLVS2_O"
  fi
  echo "=== Verified x86-64 objects ready in $OBJ_OUT ==="
fi

# --- 3. Stage clean upstream Dune 3D source tree ---
if [ "$CLEAN" -eq 1 ] && [ -d "$STAGE_DIR" ]; then
  rm -rf "$STAGE_DIR"
fi

if [ ! -d "$STAGE_DIR" ]; then
  if [ -n "${DUNE3D_DIR:-}" ]; then
    if [ ! -f "$DUNE3D_DIR/meson.build" ]; then
      echo "Error: DUNE3D_DIR=$DUNE3D_DIR does not contain meson.build" >&2
      exit 1
    fi
    if [ -d "$DUNE3D_DIR/.git" ] || [ -f "$DUNE3D_DIR/.git" ]; then
      ACTUAL_SHA="$(git -C "$DUNE3D_DIR" rev-parse HEAD 2>/dev/null || true)"
      if [ -n "$ACTUAL_SHA" ] && [ "$ACTUAL_SHA" != "$DUNE3D_PINNED_SHA" ]; then
        echo "Warning: DUNE3D_DIR HEAD is $ACTUAL_SHA (expected pinned $DUNE3D_PINNED_SHA)" >&2
      fi
    fi
    echo "=== Staging Dune 3D from DUNE3D_DIR=$DUNE3D_DIR -> $STAGE_DIR ==="
    mkdir -p "$STAGE_DIR"
    tar -C "$DUNE3D_DIR" --exclude='./build' -cf - . | tar -C "$STAGE_DIR" -xf -
  else
    echo "=== Cloning upstream Dune 3D at pinned SHA $DUNE3D_PINNED_SHA -> $STAGE_DIR ==="
    mkdir -p "$STAGE_DIR"
    git init -q "$STAGE_DIR"
    git -C "$STAGE_DIR" remote add origin "$DUNE3D_UPSTREAM_URL"
    git -C "$STAGE_DIR" fetch --depth 1 origin "$DUNE3D_PINNED_SHA"
    git -C "$STAGE_DIR" checkout -q --detach FETCH_HEAD
  fi
fi

# --- 4. Apply pinned upstream integration patch (idempotently) ---
echo "=== Applying dune3d_verified_brep.patch ==="
if [ -d "$STAGE_DIR/.git" ] || [ -f "$STAGE_DIR/.git" ]; then
  if git -C "$STAGE_DIR" apply --check "$PATCH_FILE" 2>/dev/null; then
    git -C "$STAGE_DIR" apply "$PATCH_FILE"
  elif git -C "$STAGE_DIR" apply --reverse --check "$PATCH_FILE" 2>/dev/null; then
    echo "  (patch already applied in $STAGE_DIR)"
  else
    echo "Error: dune3d_verified_brep.patch does not apply cleanly to $STAGE_DIR (expected upstream SHA $DUNE3D_PINNED_SHA)." >&2
    exit 1
  fi
else
  if patch -d "$STAGE_DIR" -p1 --dry-run -s < "$PATCH_FILE" 2>/dev/null; then
    patch -d "$STAGE_DIR" -p1 < "$PATCH_FILE"
  elif patch -d "$STAGE_DIR" -p1 -R --dry-run -s < "$PATCH_FILE" 2>/dev/null; then
    echo "  (patch already applied in $STAGE_DIR)"
  else
    echo "Error: dune3d_verified_brep.patch does not apply cleanly to $STAGE_DIR." >&2
    exit 1
  fi
fi

# --- 5. Copy clean-room runtime, verified_brep bridge, and verified x86-64 objects ---
echo "=== Staging zero-OCCT runtime + verified_brep adapter + verified x86-64 objects ==="
DEST_VB="$STAGE_DIR/src/document/solid_model/verified_brep"
mkdir -p "$DEST_VB"
cp "$BREP_ROOT/runtime/brep_exact_core.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_exact_core.c" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_tier0_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_bsp3d_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_bsp3d_fastpath.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_poly_bool_total_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_poly_bool_total_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_analytic_total_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_analytic_total_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_quadric_csg_prod_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_quadric_csg_prod_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_step_v2_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_step_v2_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_bridge.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_alg.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_alg_cross.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_uv.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_bvh.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_cert_live_rays.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_superpowers_certs_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles.c" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles_extrude.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles_revolve.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles_xform.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profiles_polar.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_xform_prod_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_xform_prod_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profile_prod_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_profile_prod_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski.c" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_poly.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_round.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_prod_proto.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_prod_live.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_ops.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_minkowski_step.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_hlr.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_hlr.c" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_hlr_geom.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_hlr_silh.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_hlr_vis.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform.h" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform.c" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_core.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_step.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_local.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_r01.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_pipe.inc" "$DEST_VB/"
cp "$BREP_ROOT/runtime/brep_freeform_loft_bez.inc" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/brep_adapter_common.hpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified.hpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified_internal.hpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified.cpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified_profiles.cpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified_freeform.cpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/solid_model_verified_topo.cpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/dune3d_verified_doc_test.cpp" "$DEST_VB/"
cp "$SCRIPT_DIR/verified_brep/dune3d_verified_doc_test_freeform.inc" "$DEST_VB/"
cp "$PURE_O" "$DEST_VB/verified_brep_pure_gpr_full_x64.o"
cp "$RAT_O" "$DEST_VB/verified_brep_exact_rat_x64.o"
cp "$BEZ_O" "$DEST_VB/verified_brep_bezier_cert_x64.o"
cp "$STEP_EXP_O" "$DEST_VB/verified_brep_step_export_x64.o"
cp "$STEP_VER_O" "$DEST_VB/verified_brep_step_verify_x64.o"
cp "$SLVS2_O" "$DEST_VB/verified_slvs2_krawczyk_x64.o"

DEST_SLVS2="$STAGE_DIR/3rd_party/solvespace/src/verified_slvs2"
mkdir -p "$DEST_SLVS2"
cp "$REPO_ROOT/LeanQbe/T/Examples/NumOpt/Slvs/runtime/slvs1_krawczyk_abi.h" "$DEST_SLVS2/"
cp "$REPO_ROOT/LeanQbe/T/Examples/NumOpt/Slvs/runtime/slvs2_trig_abi.h" "$DEST_SLVS2/"
cp "$BREP_ROOT/adapters/solvespace/slvs2_solve_cert.hpp" "$DEST_SLVS2/"
cp "$BREP_ROOT/adapters/solvespace/slvs2_solve_cert.cpp" "$DEST_SLVS2/"

# --- 6. Configure and build dune3d + dune3d_verified_doc_test ---
echo "=== Configuring Meson build ($STAGE_DIR/build, buildtype=$BUILD_TYPE) ==="
if [ -f "$STAGE_DIR/build/build.ninja" ]; then
  "${MESON_ARR[@]}" setup --reconfigure "$STAGE_DIR/build" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE"
else
  "${MESON_ARR[@]}" setup "$STAGE_DIR/build" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE"
fi

echo "=== Building zero-OCCT dune3d and dune3d_verified_doc_test (-j $JOBS) ==="
ninja -C "$STAGE_DIR/build" -j "$JOBS" dune3d dune3d_verified_doc_test

echo ""
echo "=== ZERO-OCCT BUILD COMPLETE ==="
echo "  Interactive GUI:  $STAGE_DIR/build/dune3d"
echo "  Real .d3ddoc E2E: $STAGE_DIR/build/dune3d_verified_doc_test"
