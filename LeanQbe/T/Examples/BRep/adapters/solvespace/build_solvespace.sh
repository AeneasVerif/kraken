#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Licensed under the Apache License, Version 2.0 (see ./LICENSE).
# Note: Applying solvespace_verified_brep.patch and linking against upstream
# SolveSpace produces GPL-3.0-or-later binaries.
#
# One-command build of SolveSpace linked live against LeanQbe's kernel-verified
# x86-64 exact B-Rep kernel + Track 2 analytic sketch builders + WebGL Studio.
#
# Environment variables (all optional):
#   SOLVESPACE_DIR  Path to an existing clean upstream SolveSpace git checkout
#                   (if unset, clones pinned SHA 01c8e8832613d4ab7574dd0628e64bd4512e4d55)
#   BUILD_DIR       Output workspace (default: /tmp/leanqbe_solvespace_build)
#   X64_OBJ_DIR     Directory containing pre-emitted verified_brep_pure_gpr_full_x64.o,
#                   verified_brep_exact_rat_x64.o, and verified_slvs2_krawczyk_x64.o
#                   (if unset, emitted via EmitBRepAsm.lean & EmitSlvs2Asm.lean)
#   JOBS            Parallel Ninja jobs (default: 4)
#   BUILD_TYPE      CMake build type (default: Release)
#   ENABLE_GUI      ON (default) or OFF for headless-only builds
#   ENABLE_OPENMP   ON (default) or OFF
#   CC              C compiler used to assemble verified .S -> .o (default: gcc)

set -euo pipefail

if [ "$(uname -m)" != "x86_64" ]; then
    echo "ERROR: build_solvespace.sh links SysV x86-64 verified B-Rep objects and requires x86_64 (got $(uname -m))." >&2
    exit 2
fi

PINNED_SHA="01c8e8832613d4ab7574dd0628e64bd4512e4d55"
UPSTREAM_URL="https://github.com/solvespace/solvespace.git"

ADAPTER_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREP_ROOT="$(cd "$ADAPTER_DIR/../.." && pwd)"
RUNTIME_DIR="$BREP_ROOT/runtime"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"
SLVS_RT_DIR="$REPO_ROOT/LeanQbe/T/Examples/NumOpt/Slvs/runtime"

BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_solvespace_build}"
mkdir -p "$BUILD_DIR"
BUILD_DIR="$(cd "$BUILD_DIR" && pwd)"
JOBS="${JOBS:-4}"
BUILD_TYPE="${BUILD_TYPE:-Release}"
ENABLE_GUI="${ENABLE_GUI:-ON}"
ENABLE_OPENMP="${ENABLE_OPENMP:-ON}"
CC="${CC:-gcc}"

SRC_DIR="$BUILD_DIR/solvespace_src"
CMAKE_BUILD_DIR="$SRC_DIR/build"

mkdir -p "$BUILD_DIR"

echo "=== [1/5] Preparing verified x86-64 object files ==="
if [[ -n "${X64_OBJ_DIR:-}" ]]; then
    OBJ_DIR="$(cd "$X64_OBJ_DIR" && pwd)"
    echo "Reusing X64_OBJ_DIR=$OBJ_DIR"
else
    OBJ_DIR="$BUILD_DIR/verified_x64_obj"
    mkdir -p "$OBJ_DIR"
    PURE_S="$OBJ_DIR/verified_brep_pure_gpr_full_x64.S"
    PURE_O="$OBJ_DIR/verified_brep_pure_gpr_full_x64.o"
    RAT_S="$OBJ_DIR/verified_brep_exact_rat_x64.S"
    RAT_O="$OBJ_DIR/verified_brep_exact_rat_x64.o"
    SLVS2_S="$OBJ_DIR/verified_slvs2_krawczyk_x64.S"
    SLVS2_O="$OBJ_DIR/verified_slvs2_krawczyk_x64.o"
    STEP_EXP_S="$OBJ_DIR/verified_brep_step_export_x64.S"
    STEP_EXP_O="$OBJ_DIR/verified_brep_step_export_x64.o"
    STEP_VER_S="$OBJ_DIR/verified_brep_step_verify_x64.S"
    STEP_VER_O="$OBJ_DIR/verified_brep_step_verify_x64.o"

    if [[ ! -f "$PURE_O" ]] || [[ ! -f "$RAT_O" ]] || [[ ! -f "$SLVS2_O" ]] || [[ ! -f "$STEP_EXP_O" ]] || [[ ! -f "$STEP_VER_O" ]]; then
        [[ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ]] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
    fi
    if [[ ! -f "$PURE_O" ]]; then
        echo "Emitting verified_brep_pure_gpr_full_x64.S via scripts/EmitBRepAsm.lean..."
        (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$PURE_S")
        "$CC" -c "$PURE_S" -o "$PURE_O"
    fi
    if [[ ! -f "$RAT_O" ]]; then
        echo "Emitting verified_brep_exact_rat_x64.S via scripts/EmitBRepAsm.lean..."
        (cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target exact_rat --out "$RAT_S")
        "$CC" -c "$RAT_S" -o "$RAT_O"
    fi
    if [[ ! -f "$SLVS2_O" ]]; then
        echo "Emitting verified_slvs2_krawczyk_x64.S via scripts/EmitSlvs2Asm.lean..."
        (cd "$REPO_ROOT" && lake env lean --run scripts/EmitSlvs2Asm.lean --out "$SLVS2_S")
        "$CC" -c "$SLVS2_S" -o "$SLVS2_O"
    fi
    if [[ ! -f "$STEP_EXP_O" ]]; then
        echo "Emitting verified_brep_step_export_x64.S via scripts/EmitStepVerifyAsm.lean..."
        (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$STEP_EXP_S")
        "$CC" -c "$STEP_EXP_S" -o "$STEP_EXP_O"
    fi
    if [[ ! -f "$STEP_VER_O" ]]; then
        echo "Emitting verified_brep_step_verify_x64.S via scripts/EmitStepVerifyAsm.lean..."
        (cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$STEP_VER_S")
        "$CC" -c "$STEP_VER_S" -o "$STEP_VER_O"
    fi
fi

PURE_OBJ="$OBJ_DIR/verified_brep_pure_gpr_full_x64.o"
RAT_OBJ="$OBJ_DIR/verified_brep_exact_rat_x64.o"
SLVS2_OBJ="$OBJ_DIR/verified_slvs2_krawczyk_x64.o"
if [[ ! -f "$PURE_OBJ" || ! -f "$RAT_OBJ" || ! -f "$SLVS2_OBJ" ]]; then
    echo "ERROR: Expected all three verified x86-64 objects in $OBJ_DIR:" >&2
    echo "  - $PURE_OBJ" >&2
    echo "  - $RAT_OBJ" >&2
    echo "  - $SLVS2_OBJ" >&2
    exit 1
fi

echo "=== [2/5] Preparing upstream SolveSpace checkout (pinned SHA $PINNED_SHA) ==="
if [[ ! -d "$SRC_DIR/.git" ]]; then
    if [[ -n "${SOLVESPACE_DIR:-}" ]]; then
        if [[ ! -d "$SOLVESPACE_DIR/src" ]]; then
            echo "ERROR: SOLVESPACE_DIR=$SOLVESPACE_DIR does not contain src/" >&2
            exit 1
        fi
        echo "Copying local checkout from SOLVESPACE_DIR=$SOLVESPACE_DIR -> $SRC_DIR"
        mkdir -p "$SRC_DIR"
        if command -v rsync >/dev/null 2>&1; then
            rsync -a --exclude '/build' "$SOLVESPACE_DIR/" "$SRC_DIR/"
        else
            cp -a "$SOLVESPACE_DIR/." "$SRC_DIR/"
            rm -rf "$SRC_DIR/build"
        fi
    else
        echo "Cloning upstream SolveSpace ($UPSTREAM_URL) at $PINNED_SHA..."
        git init "$SRC_DIR"
        git -C "$SRC_DIR" remote add origin "$UPSTREAM_URL"
        git -C "$SRC_DIR" fetch --depth 1 origin "$PINNED_SHA"
        git -C "$SRC_DIR" checkout --detach FETCH_HEAD
    fi
fi

if [[ -d "$SRC_DIR/.git" ]]; then
    CUR_SHA="$(git -C "$SRC_DIR" rev-parse HEAD 2>/dev/null || echo unknown)"
    if [[ "$CUR_SHA" != "$PINNED_SHA" ]]; then
        echo "WARNING: SolveSpace HEAD is $CUR_SHA (pinned SHA is $PINNED_SHA)" >&2
    fi
    if [[ ! -f "$SRC_DIR/extlib/libdxfrw/CMakeLists.txt" || ! -f "$SRC_DIR/extlib/mimalloc/CMakeLists.txt" ]]; then
        echo "Initializing required submodules (extlib/libdxfrw, extlib/mimalloc)..."
        git -C "$SRC_DIR" submodule update --init --depth 1 extlib/libdxfrw extlib/mimalloc
    fi
fi

echo "=== [3/5] Applying solvespace_verified_brep.patch and staging runtime + adapter files ==="
PATCH_FILE="$ADAPTER_DIR/solvespace_verified_brep.patch"
if git -C "$SRC_DIR" apply --reverse --check "$PATCH_FILE" >/dev/null 2>&1; then
    echo "Patch already applied in $SRC_DIR; skipping git apply."
else
    git -C "$SRC_DIR" apply "$PATCH_FILE"
fi

mkdir -p "$SRC_DIR/src/verified_brep" "$SRC_DIR/studio" "$SRC_DIR/studio/demos" "$SRC_DIR/studio/fixtures"
for f in brep_exact_core.h brep_exact_core.c brep_tier0_proto.h \
         brep_bsp3d_proto.h brep_bsp3d_fastpath.inc \
         brep_poly_bool_total_proto.h brep_poly_bool_total_live.inc \
         brep_analytic_total_proto.h brep_analytic_total_live.inc \
         brep_quadric_csg_prod_proto.h brep_quadric_csg_prod_live.inc \
         brep_step_v2_proto.h brep_step_v2_live.inc \
         brep_cert_live_bridge.inc brep_cert_live_alg.inc \
         brep_cert_live_alg_cross.inc brep_cert_live_uv.inc \
         brep_cert_live_bvh.inc brep_cert_live_rays.inc \
         brep_superpowers_certs_proto.h; do
    cp "$RUNTIME_DIR/$f" "$SRC_DIR/src/verified_brep/$f"
done
for f in slvs1_krawczyk_abi.h slvs2_trig_abi.h; do
    cp "$SLVS_RT_DIR/$f" "$SRC_DIR/src/verified_brep/$f"
done
for f in cag_bridge.h cag_bridge.cpp \
         cag_rat_patch.h \
         cag_sketch_builders.h cag_sketch_builders.cpp \
         cag_sketch_internal.h cag_sketch_extrude.inc \
         cag_sketch_lathe.inc cag_sketch_transforms.inc \
         cag_sketch_gear_twist.h cag_sketch_gear_twist.cpp \
         cag_sketch_r06_r08.h cag_sketch_r06_r08.cpp \
         cag_sketch_r06_lathe.inc cag_sketch_r07_arrange.inc \
         cag_sketch_r08_coinc_hourglass.inc \
         slvs2_solve_cert.hpp slvs2_solve_cert.cpp; do
    cp "$ADAPTER_DIR/$f" "$SRC_DIR/src/verified_brep/$f"
done
cp "$ADAPTER_DIR/studio/slvs_studio_worker.cpp" "$SRC_DIR/studio/slvs_studio_worker.cpp"
cp "$ADAPTER_DIR/studio/slvs_web_studio.py" "$SRC_DIR/studio/slvs_web_studio.py"
chmod +x "$SRC_DIR/studio/slvs_web_studio.py"
if [[ -d "$ADAPTER_DIR/studio/fixtures" ]]; then
    shopt -s nullglob
    FIXTURE_TXT=("$ADAPTER_DIR/studio/fixtures/"*.slvs.txt)
    shopt -u nullglob
    if [[ ${#FIXTURE_TXT[@]} -eq 0 ]]; then
        echo "ERROR: No .slvs.txt fixtures found in $ADAPTER_DIR/studio/fixtures" >&2
        exit 1
    fi
    for src_txt in "${FIXTURE_TXT[@]}"; do
        base="$(basename "$src_txt" .txt)"
        { printf '\xb1\xb2\xb3'; cat "$src_txt"; } > "$SRC_DIR/studio/fixtures/$base"
    done
fi
cp "$ADAPTER_DIR/verified_interactive_test.cpp" "$SRC_DIR/test/verified_interactive_test.cpp"
cp "$ADAPTER_DIR/test_slvs2_solve_hook.cpp" "$SRC_DIR/test/test_slvs2_solve_hook.cpp"

echo "=== [4/5] Configuring SolveSpace with CMake + Ninja (-DENABLE_VERIFIED_BREP=ON) ==="
cmake -S "$SRC_DIR" -B "$CMAKE_BUILD_DIR" -G Ninja \
    -DCMAKE_BUILD_TYPE="$BUILD_TYPE" \
    -DENABLE_VERIFIED_BREP=ON \
    -DENABLE_GUI="$ENABLE_GUI" \
    -DENABLE_CLI=ON \
    -DENABLE_TESTS=ON \
    -DENABLE_OPENMP="$ENABLE_OPENMP" \
    -DVERIFIED_BREP_X64_OBJ_DIR="$OBJ_DIR" \
    -DVERIFIED_BREP_X64_PURE_OBJ="$PURE_OBJ" \
    -DVERIFIED_BREP_X64_RAT_OBJ="$RAT_OBJ" \
    -DVERIFIED_SLVS2_X64_OBJ="$SLVS2_OBJ"

echo "=== [5/5] Building targets with ninja -j $JOBS ==="
TARGETS=(solvespace-cli verified_interactive_test test_slvs2_solve_hook slvs_studio_worker)
if [[ "$ENABLE_GUI" == "ON" ]]; then
    TARGETS=(solvespace "${TARGETS[@]}")
fi
ninja -C "$CMAKE_BUILD_DIR" -j "$JOBS" "${TARGETS[@]}"

echo ""
echo "Build complete! Binaries in $CMAKE_BUILD_DIR/bin/:"
for t in "${TARGETS[@]}"; do
    echo "  $CMAKE_BUILD_DIR/bin/$t"
done
echo ""
echo "Next steps:"
echo "  1. Run headless interactive verification & generate demo .slvs files:"
echo "       $CMAKE_BUILD_DIR/bin/verified_interactive_test $SRC_DIR"
if [[ "$ENABLE_GUI" == "ON" ]]; then
echo "  2. Launch GTK3 SolveSpace GUI (verified kernel enabled by default):"
echo "       SOLVESPACE_VERIFIED_BREP=1 $CMAKE_BUILD_DIR/bin/solvespace"
fi
echo "  3. Launch localhost Interactive WebGL Studio:"
echo "       python3 $SRC_DIR/studio/slvs_web_studio.py --port 8765"
