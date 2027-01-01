#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license (see adapters/dune3d/LICENSE).
# Combined binaries linked with upstream Dune 3D are GPL-3.0-or-later.
#
# Reproducible zero-OpenCASCADE builder for full interactive Dune 3D (`dune3d`)
# and the real-Document verification suite (`dune3d_verified_doc_test` or Stage V1b
# `-DBREP_STRICT_VERIFIED_ONLY` `dune3d_strict_verified_doc_test`).
set -euo pipefail

DUNE3D_PINNED_SHA="8f740a5e87e36f5bf8fe68d38216506c0feec7f1"
DUNE3D_UPSTREAM_URL="${DUNE3D_UPSTREAM_URL:-https://github.com/dune3d/dune3d.git}"

usage() {
  cat <<'EOF'
Usage:
  [ENV_VARS...] bash build_dune3d.sh [--strict-verified-only] [--clean]

Environment variables (all optional):
  DUNE3D_DIR=/path/to/dune3d   Existing upstream Dune 3D checkout (copied into
                               $BUILD_DIR/dune3d_src so the original stays clean).
                               If unset, clones pinned upstream SHA
                               8f740a5e87e36f5bf8fe68d38216506c0feec7f1.
  BUILD_DIR=/tmp/leanqbe_dune3d_build
                               Staging and Meson/Ninja build root.
  VERIFIED_X64_OBJ_DIR=/path/to/objs
                               Directory containing pre-emitted Stage V5d/G5/Tracks A-G/Ext 1-3 verified x86-64
                               objects (`libvbrep.a` [27 B-Rep] + `verified_slvs2_krawczyk_x64.o`, or
                               all 28 `.o` images). Preferred over X64_OBJ_DIR when set.
  X64_OBJ_DIR=/path/to/objs    Directory containing pre-emitted verified x86-64 `.o`
                               images. If unset, emits them on demand via scripts/Emit*.lean.
  MESON_CMD="meson"            Meson command (auto-detected when unset).
  JOBS=4                       Parallel Ninja build jobs (default: 4).
  BUILD_TYPE=debugoptimized    Meson buildtype (default: debugoptimized).

Options:
  --strict-verified-only       Stage V5d/G5/Tracks A-G/Ext 1-3 `-DBREP_STRICT_VERIFIED_ONLY` build:
                               0 OpenCASCADE libs AND 0 unverified C11 B-Rep producer
                               files compiled/linked (28 verified x86-64 `.o`s via
                               `libvbrep.a` [27 B-Rep] + `verified_slvs2_krawczyk_x64.o`, 335 syms);
                               runs check_strict_verified_only.sh --expect-v5d on both
                               `dune3d` and `dune3d_strict_verified_doc_test`.
  --clean                      Remove $BUILD_DIR/dune3d_src before staging.
  -h, --help                   Show this help message.
EOF
}

CLEAN=0
STRICT_VERIFIED_ONLY=0
while [ $# -gt 0 ]; do
  case "$1" in
    --strict-verified-only)
      STRICT_VERIFIED_ONLY=1
      shift
      ;;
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
if [ "$STRICT_VERIFIED_ONLY" -eq 1 ]; then
  STRICT_BREP_OBJ_NAMES=(
    verified_brep_profile_prod_x64.o
    verified_brep_xform_prod_x64.o
    verified_brep_minkowski_prod_x64.o
    verified_brep_bsp3d_x64.o
    verified_brep_poly_bool_total_x64.o
    verified_brep_dcel2d_x64.o
    verified_brep_vkernel_poly_x64.o
    verified_brep_vkernel_alg_x64.o
    verified_brep_vkernel_curved_ssi_x64.o
    verified_brep_quadric_csg_prod_x64.o
    verified_brep_analytic_total_x64.o
    verified_brep_vkernel_analytic_bool_x64.o
    verified_brep_vkernel_analytic_xform_x64.o
    verified_brep_vkernel_curved_bool_x64.o
    verified_brep_vkernel_curved_eval_x64.o
    verified_brep_vkernel_ssi_trace_x64.o
    verified_brep_vkernel_cad3d_x64.o
    verified_brep_vkernel_hlr_x64.o
    verified_brep_vkernel_fillet_x64.o
    verified_brep_step_export_x64.o
    verified_brep_step_export_v3_x64.o
    verified_brep_step_verify_x64.o
    verified_brep_step_import_x64.o
    verified_brep_nurbs_ssi_x64.o
    verified_brep_freeform_prod_x64.o
    verified_brep_helix_sweep_x64.o
    verified_brep_shell_offset_x64.o
  )
  STRICT_SLVS2_OBJ="verified_slvs2_krawczyk_x64.o"
  PRE_OBJ_DIR="${VERIFIED_X64_OBJ_DIR:-${X64_OBJ_DIR:-}}"
  if [ -n "$PRE_OBJ_DIR" ]; then
    OBJ_SRC="$PRE_OBJ_DIR"
    if [ ! -f "$OBJ_SRC/$STRICT_SLVS2_OBJ" ]; then
      echo "Error: --strict-verified-only requires $OBJ_SRC/$STRICT_SLVS2_OBJ" >&2
      exit 1
    fi
    if [ -f "$OBJ_SRC/libvbrep.a" ]; then
      echo "=== Using pre-built Stage V5d/Tracks A-G/Ext 1-3 libvbrep.a + $STRICT_SLVS2_OBJ (28 verified objects) from $OBJ_SRC ==="
    else
      for f in "${STRICT_BREP_OBJ_NAMES[@]}"; do
        if [ ! -f "$OBJ_SRC/$f" ]; then
          echo "Error: --strict-verified-only requires $OBJ_SRC/$f (or $OBJ_SRC/libvbrep.a)" >&2
          exit 1
        fi
      done
      echo "=== Using all 28 pre-emitted Stage V5d/Tracks A-G/Ext 1-3 strict verified x86-64 objects from $OBJ_SRC ==="
    fi
  else
    OBJ_SRC="$BUILD_DIR/verified_x64_obj_strict"
    mkdir -p "$OBJ_SRC"
    echo "=== Emitting all 28 Stage V5d/Tracks A-G/Ext 1-3 strict verified SysV x86-64 objects (libvbrep.a + SLVS2) ==="
    BUILD_DIR="$OBJ_SRC" X64_OBJ_DIR="$OBJ_SRC" make -C "$BREP_ROOT/runtime" libvbrep.a
    if [ ! -f "$OBJ_SRC/$STRICT_SLVS2_OBJ" ]; then
      [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
      (cd "$REPO_ROOT" && lake env lean --run scripts/EmitSlvs2Asm.lean --out "$OBJ_SRC/verified_slvs2_krawczyk_x64.S")
      gcc -c "$OBJ_SRC/verified_slvs2_krawczyk_x64.S" -o "$OBJ_SRC/$STRICT_SLVS2_OBJ"
    fi
    echo "=== All 28 strict verified x86-64 objects (libvbrep.a + SLVS2) ready in $OBJ_SRC ==="
  fi
else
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
    PURE_S="$OBJ_OUT/verified_brep_pure_gpr_full_x64.S"; PURE_O="$OBJ_OUT/verified_brep_pure_gpr_full_x64.o"
    RAT_S="$OBJ_OUT/verified_brep_exact_rat_x64.S";      RAT_O="$OBJ_OUT/verified_brep_exact_rat_x64.o"
    BEZ_S="$OBJ_OUT/verified_brep_bezier_cert_x64.S";    BEZ_O="$OBJ_OUT/verified_brep_bezier_cert_x64.o"
    SLVS2_S="$OBJ_OUT/verified_slvs2_krawczyk_x64.S";    SLVS2_O="$OBJ_OUT/verified_slvs2_krawczyk_x64.o"
    STEP_EXP_S="$OBJ_OUT/verified_brep_step_export_x64.S"; STEP_EXP_O="$OBJ_OUT/verified_brep_step_export_x64.o"
    STEP_VER_S="$OBJ_OUT/verified_brep_step_verify_x64.S"; STEP_VER_O="$OBJ_OUT/verified_brep_step_verify_x64.o"
    if [ ! -f "$PURE_O" ] || [ ! -f "$RAT_O" ] || [ ! -f "$BEZ_O" ] || [ ! -f "$STEP_EXP_O" ] || [ ! -f "$STEP_VER_O" ] || [ ! -f "$SLVS2_O" ]; then
      [ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
    fi
    if [ ! -f "$PURE_O" ] || [ ! -f "$RAT_O" ] || [ ! -f "$BEZ_O" ]; then
      echo "=== Emitting kernel-verified SysV x86-64 B-Rep objects via scripts/EmitBRepAsm.lean ==="
      (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --targets pure_gpr_full,exact_rat,bezier_cert --out-dir "$OBJ_OUT")
      gcc -c "$PURE_S" -o "$PURE_O"; gcc -c "$RAT_S" -o "$RAT_O"; gcc -c "$BEZ_S" -o "$BEZ_O"
    fi
    if [ ! -f "$STEP_EXP_O" ] || [ ! -f "$STEP_VER_O" ]; then
      echo "=== Emitting kernel-verified SysV x86-64 STEP v2 objects via scripts/EmitStepVerifyAsm.lean ==="
      (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$STEP_EXP_S")
      (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$STEP_VER_S")
      gcc -c "$STEP_EXP_S" -o "$STEP_EXP_O"; gcc -c "$STEP_VER_S" -o "$STEP_VER_O"
    fi
    if [ ! -f "$SLVS2_O" ]; then
      echo "=== Emitting kernel-verified SysV x86-64 SLVS2 object via scripts/EmitSlvs2Asm.lean ==="
      (cd "$REPO_ROOT" && lake env lean --run scripts/EmitSlvs2Asm.lean --out "$SLVS2_S")
      gcc -c "$SLVS2_S" -o "$SLVS2_O"
    fi
    echo "=== Verified x86-64 objects ready in $OBJ_OUT ==="
  fi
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
    tar -C "$DUNE3D_DIR" --exclude='./build' --exclude='./build_strict' -cf - . | tar -C "$STAGE_DIR" -xf -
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

# --- 5. Stage verified_brep bridge and verified x86-64 objects ---
DEST_VB="$STAGE_DIR/src/document/solid_model/verified_brep"
if [ "$STRICT_VERIFIED_ONLY" -eq 1 ]; then
  echo "=== Staging Stage V5d/Tracks A-G/Ext 1-3 STRICT-VERIFIED-ONLY headers + adapter + libvbrep.a + SLVS2 (28 verified objects, 0 unverified C11!) ==="
  rm -rf "$DEST_VB"
  mkdir -p "$DEST_VB"
  cp "$BREP_ROOT/runtime/brep_vkernel_poly_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_alg_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_curved_ssi_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_quadric_csg_prod_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_analytic_total_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_analytic_bool_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_analytic_xform_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_curved_bool_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_curved_eval_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_ssi_trace_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_cad3d_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_step_export_v3_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_step_import_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_nurbs_ssi_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_freeform_prod_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_helix_sweep_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_shell_offset_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_hlr_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_vkernel_fillet_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_profile_prod_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_xform_prod_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_minkowski_prod_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_bsp3d_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_poly_bool_total_proto.h" "$DEST_VB/"
  cp "$BREP_ROOT/runtime/brep_step_v2_proto.h" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_pbt_nesting.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5c_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_geom_checks.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_analytic_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_gc_geom.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_gc_ssi.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_gc_arrange.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_curved_eval_bridge.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_xform_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_bool_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_curved_ops.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_general_curved.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_step_import_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_step_roundtrip_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_fillet_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_freeform_hlr_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_shell_helix_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_nurbs_bool_ssi.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/vkernel_strict_v5d_nurbs_bool_host.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/solid_model_vkernel_strict.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/solid_model_vkernel_strict.cpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/solid_model_vkernel_strict_v5d.hpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/solid_model_vkernel_strict_v5d.cpp" "$DEST_VB/"
  cp "$SCRIPT_DIR/verified_brep/dune3d_strict_verified_doc_test.cpp" "$DEST_VB/"
  if [ -f "$OBJ_SRC/libvbrep.a" ]; then
    cp "$OBJ_SRC/libvbrep.a" "$DEST_VB/libvbrep.a"
  else
    STRICT_ARCHIVE_INPUTS=()
    for f in "${STRICT_BREP_OBJ_NAMES[@]}"; do
      STRICT_ARCHIVE_INPUTS+=("$OBJ_SRC/$f")
    done
    ar rcs "$DEST_VB/libvbrep.a" "${STRICT_ARCHIVE_INPUTS[@]}"
  fi
  cp "$OBJ_SRC/$STRICT_SLVS2_OBJ" "$DEST_VB/$STRICT_SLVS2_OBJ"
else
  echo "=== Staging zero-OCCT runtime + verified_brep adapter + verified x86-64 objects ==="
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
fi

DEST_SLVS2="$STAGE_DIR/3rd_party/solvespace/src/verified_slvs2"
mkdir -p "$DEST_SLVS2"
cp "$REPO_ROOT/LeanQbe/T/Examples/NumOpt/Slvs/runtime/slvs1_krawczyk_abi.h" "$DEST_SLVS2/"
cp "$REPO_ROOT/LeanQbe/T/Examples/NumOpt/Slvs/runtime/slvs2_trig_abi.h" "$DEST_SLVS2/"
cp "$BREP_ROOT/adapters/solvespace/slvs2_solve_cert.hpp" "$DEST_SLVS2/"
cp "$BREP_ROOT/adapters/solvespace/slvs2_solve_cert.cpp" "$DEST_SLVS2/"

# Auto-detect distro gtk-4.24 vs gtkmm-4.22 GdkCursorClass typedef conflict and stage
# a local build-dir-only header shim when needed (zero effect on matching gtk4/gtkmm4).
if command -v pkg-config >/dev/null 2>&1 && [ -f /usr/include/gtkmm-4.0/gdkmm/cursor.h ]; then
  if ! printf '#include <gdkmm/cursor.h>\n' | g++ -std=c++20 -x c++ -fsyntax-only $(pkg-config --cflags gtkmm-4.0) - >/dev/null 2>&1; then
    echo "=== Staging local gtk4/gtkmm4 GdkCursorClass compat shim in $DEST_VB/gdkmm/cursor.h ==="
    mkdir -p "$DEST_VB/gdkmm"
    sed 's/^using GdkCursorClass = struct _GdkCursorClass;/\/\/ compat: GdkCursorClass declared by gtk-4.24 G_DECLARE_FINAL_TYPE/' \
      /usr/include/gtkmm-4.0/gdkmm/cursor.h > "$DEST_VB/gdkmm/cursor.h"
  fi
fi

# --- 6. Configure, build, and (for strict mode) audit binaries ---
if [ "$STRICT_VERIFIED_ONLY" -eq 1 ]; then
  MESON_BUILD="$STAGE_DIR/build_strict"
  echo "=== Configuring STRICT-VERIFIED-ONLY Meson build ($MESON_BUILD, buildtype=$BUILD_TYPE) ==="
  if [ -f "$MESON_BUILD/build.ninja" ]; then
    "${MESON_ARR[@]}" setup --reconfigure "$MESON_BUILD" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE" -Dstrict_verified_only=true
  else
    "${MESON_ARR[@]}" setup "$MESON_BUILD" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE" -Dstrict_verified_only=true
  fi
  echo "=== Building strict verified-only dune3d and dune3d_strict_verified_doc_test (-j $JOBS) ==="
  ninja -C "$MESON_BUILD" -j "$JOBS" dune3d dune3d_strict_verified_doc_test

  echo "=== Auditing strict binaries via scripts/check_strict_verified_only.sh --expect-v5d ==="
  bash "$BREP_ROOT/scripts/check_strict_verified_only.sh" --expect-v5d "$MESON_BUILD/dune3d"
  bash "$BREP_ROOT/scripts/check_strict_verified_only.sh" --expect-v5d "$MESON_BUILD/dune3d_strict_verified_doc_test"

  echo ""
  echo "=== STAGE V5d STRICT VERIFIED-ONLY BUILD & AUDIT COMPLETE ==="
  echo "  Interactive GUI:         $MESON_BUILD/dune3d"
  echo "  Strict .d3ddoc E2E test: $MESON_BUILD/dune3d_strict_verified_doc_test"
else
  MESON_BUILD="$STAGE_DIR/build"
  echo "=== Configuring Meson build ($MESON_BUILD, buildtype=$BUILD_TYPE) ==="
  if [ -f "$MESON_BUILD/build.ninja" ]; then
    "${MESON_ARR[@]}" setup --reconfigure "$MESON_BUILD" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE" -Dstrict_verified_only=false
  else
    "${MESON_ARR[@]}" setup "$MESON_BUILD" "$STAGE_DIR" -Dbuildtype="$BUILD_TYPE" -Dstrict_verified_only=false
  fi
  echo "=== Building zero-OCCT dune3d and dune3d_verified_doc_test (-j $JOBS) ==="
  ninja -C "$MESON_BUILD" -j "$JOBS" dune3d dune3d_verified_doc_test

  echo ""
  echo "=== ZERO-OCCT BUILD COMPLETE ==="
  echo "  Interactive GUI:  $MESON_BUILD/dune3d"
  echo "  Real .d3ddoc E2E: $MESON_BUILD/dune3d_verified_doc_test"
fi
