#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Standalone B-Rep verified silicon + CAD adapter test runner.
# Runs verified x86-64 silicon unit tests, FreeCAD adapter + TNP tests, and T25 8-thread stress
# out of the box. Automatically compiles & runs SolveSpace and Dune 3D benchmarks when
# SOLVESPACE_DIR and/or DUNE3D_DIR are set in the environment.
set -euo pipefail

if [ "$(uname -m)" != "x86_64" ]; then
  echo "run_tests.sh links SysV x86-64 machine code from EmitBRepAsm.lean and requires x86_64 (got $(uname -m))." >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BREP_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$BREP_ROOT/../../../.." && pwd)"
BUILD_DIR="${BUILD_DIR:-/tmp/leanqbe_brep_build}"
RENDER_ENABLED=0
RENDER_OUT=""
while [ $# -gt 0 ]; do
  case "$1" in
    --render)
      RENDER_ENABLED=1
      if [ $# -ge 2 ] && [[ "$2" != --* ]]; then
        RENDER_OUT="$2"
        shift 2
      else
        shift 1
      fi
      ;;
    *)
      echo "Unknown option: $1 (supported: --render [out_dir])" >&2
      exit 2
      ;;
  esac
done
mkdir -p "$BUILD_DIR"
if [ "$RENDER_ENABLED" -eq 1 ]; then
  RENDER_OUT="${RENDER_OUT:-$BUILD_DIR/visual_report}"
  export BREP_RENDER_DIR="$RENDER_OUT/json"
  mkdir -p "$BREP_RENDER_DIR"
fi

echo "=== 1. Emitting kernel-verified SysV x86-64 machine code on demand ==="
PURE_S="$BUILD_DIR/verified_brep_pure_gpr_full_x64.S"
PURE_O="$BUILD_DIR/verified_brep_pure_gpr_full_x64.o"
RAT_S="$BUILD_DIR/verified_brep_exact_rat_x64.S"
RAT_O="$BUILD_DIR/verified_brep_exact_rat_x64.o"

[ -f "$REPO_ROOT/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$REPO_ROOT" && lake build EmitAsmCommon)
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target pure_gpr_full --out "$PURE_S")
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepAsm.lean --target exact_rat --out "$RAT_S")
gcc -c "$PURE_S" -o "$PURE_O"
gcc -c "$RAT_S" -o "$RAT_O"

echo "=== 2. Running kernel-verified x86-64 silicon unit tests (PureGprFull + ExactRat) ==="
gcc -std=c11 -O3 -Wall -Wextra -Werror "$SCRIPT_DIR/verified_pure_gpr_full_test.c" "$PURE_O" \
  -o "$BUILD_DIR/verified_pure_gpr_full_test" -lm
"$BUILD_DIR/verified_pure_gpr_full_test"

gcc -std=c11 -O3 -Wall -Wextra -Werror "$SCRIPT_DIR/verified_exact_rat_test.c" "$RAT_O" \
  -o "$BUILD_DIR/verified_exact_rat_test" -lm
"$BUILD_DIR/verified_exact_rat_test"

echo "=== 2b. Emitting & running Phase-2 Superpowers verified x86-64 cert suite (19 symbols) ==="
MINK_S="$BUILD_DIR/verified_brep_minkowski_cert_x64.S"
MINK_O="$BUILD_DIR/verified_brep_minkowski_cert_x64.o"
PROF_S="$BUILD_DIR/verified_brep_profiles_cert_x64.S"
PROF_O="$BUILD_DIR/verified_brep_profiles_cert_x64.o"
BEZ_S="$BUILD_DIR/verified_brep_bezier_cert_x64.S"
BEZ_O="$BUILD_DIR/verified_brep_bezier_cert_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepCertsAsm.lean --target minkowski_cert --out "$MINK_S")
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepCertsAsm.lean --target profiles_cert --out "$PROF_S")
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepCertsAsm.lean --target bezier_cert --out "$BEZ_S")
gcc -c "$MINK_S" -o "$MINK_O"
gcc -c "$PROF_S" -o "$PROF_O"
gcc -c "$BEZ_S" -o "$BEZ_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_superpowers_certs_test.c" "$MINK_O" "$PROF_O" "$BEZ_O" \
  -o "$BUILD_DIR/verified_superpowers_certs_test"
"$BUILD_DIR/verified_superpowers_certs_test"

echo "=== 2c. Emitting & running Phase-3b 2D Line+Conic DCEL verified x86-64 suite (11 symbols) ==="
DCEL_S="$BUILD_DIR/verified_brep_dcel2d_x64.S"
DCEL_O="$BUILD_DIR/verified_brep_dcel2d_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepCertsAsm.lean --target dcel2d_cert --out "$DCEL_S")
gcc -c "$DCEL_S" -o "$DCEL_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  "$SCRIPT_DIR/verified_dcel2d_test.c" "$DCEL_O" \
  -o "$BUILD_DIR/verified_dcel2d_test"
"$BUILD_DIR/verified_dcel2d_test"

echo "=== 2d. Emitting & running Phase-5a 3D Polyhedral BSP/Nef Boolean verified x86-64 suite (10 exports / 12 verified fns) ==="
BSP3D_S="$BUILD_DIR/verified_brep_bsp3d_x64.S"
BSP3D_O="$BUILD_DIR/verified_brep_bsp3d_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitBRepCertsAsm.lean --target bsp3d --out "$BSP3D_S")
gcc -c "$BSP3D_S" -o "$BSP3D_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  "$SCRIPT_DIR/verified_bsp3d_test.c" "$BSP3D_O" \
  -o "$BUILD_DIR/verified_bsp3d_test"
"$BUILD_DIR/verified_bsp3d_test"

echo "=== 2e. Emitting & running Track S1 + Phase 6 P6-3 verified STEP v2 x86-64 images (13 export + 8 verify symbols) ==="
STEP_EXP_S="$BUILD_DIR/verified_brep_step_export_x64.S"
STEP_EXP_O="$BUILD_DIR/verified_brep_step_export_x64.o"
STEP_VER_S="$BUILD_DIR/verified_brep_step_verify_x64.S"
STEP_VER_O="$BUILD_DIR/verified_brep_step_verify_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_export --out "$STEP_EXP_S")
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepVerifyAsm.lean --target step_verify --out "$STEP_VER_S")
gcc -c "$STEP_EXP_S" -o "$STEP_EXP_O"
gcc -c "$STEP_VER_S" -o "$STEP_VER_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  "$SCRIPT_DIR/test_verified_step_export.c" "$STEP_EXP_O" \
  -o "$BUILD_DIR/test_verified_step_export"
"$BUILD_DIR/test_verified_step_export"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  "$SCRIPT_DIR/verified_step_verify_test.c" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_step_verify_test"
"$BUILD_DIR/verified_step_verify_test"

echo "=== 2f. Emitting Phase-6 P6-1 Exact Xform/Mirror/Array verified x86-64 image (11 exports / 17 verified fns) ==="
XFORM_S="$BUILD_DIR/verified_brep_xform_prod_x64.S"
XFORM_O="$BUILD_DIR/verified_brep_xform_prod_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitXformProdAsm.lean --out "$XFORM_S")
gcc -c "$XFORM_S" -o "$XFORM_O"

echo "=== 2g. Emitting & running Phase 6 Wave P6-4 NativeBRepMinkowskiProd x86-64 suite (14 exports / 17 verified fns) ==="
MINKP_S="$BUILD_DIR/verified_brep_minkowski_prod_x64.S"
MINKP_O="$BUILD_DIR/verified_brep_minkowski_prod_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitMinkowskiProdAsm.lean --stats --out "$MINKP_S")
gcc -c "$MINKP_S" -o "$MINKP_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_minkowski_prod_test.c" "$MINKP_O" "$BSP3D_O" \
  -o "$BUILD_DIR/verified_minkowski_prod_test"
"$BUILD_DIR/verified_minkowski_prod_test"

echo "=== 2h. Emitting & running Track T1 Arbitrary-Precision Total Polyhedral Boolean x86-64 suite (15 exports / 22 verified fns) ==="
PBT_S="$BUILD_DIR/verified_brep_poly_bool_total_x64.S"
PBT_O="$BUILD_DIR/verified_brep_poly_bool_total_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitPolyBoolTotalAsm.lean --out "$PBT_S")
gcc -c "$PBT_S" -o "$PBT_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_poly_bool_total_test.c" "$PBT_O" \
  -o "$BUILD_DIR/verified_poly_bool_total_test" -lm
"$BUILD_DIR/verified_poly_bool_total_test"

echo "=== 2i. Emitting Phase 6 P6-2 verified NativeBRepProfileProd x86-64 image (14 exports / 21 fns) ==="
PPROD_S="$BUILD_DIR/verified_brep_profile_prod_x64.S"
PPROD_O="$BUILD_DIR/verified_brep_profile_prod_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitProfileProdAsm.lean --out "$PPROD_S" --stats)
gcc -c "$PPROD_S" -o "$PPROD_O"

echo "=== 2j. Emitting Track T2b verified NativeBRepAnalyticTotal x86-64 image (16 exports / 17 fns) ==="
ATOTAL_S="$BUILD_DIR/verified_brep_analytic_total_x64.S"
ATOTAL_O="$BUILD_DIR/verified_brep_analytic_total_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitAnalyticTotalAsm.lean --out "$ATOTAL_S" --stats)
gcc -c "$ATOTAL_S" -o "$ATOTAL_O"

echo "=== 2k. Emitting Track T2a verified NativeBRepQuadricCsgProd x86-64 image (13 exports / 24 fns) ==="
QCSG_S="$BUILD_DIR/verified_brep_quadric_csg_prod_x64.S"
QCSG_O="$BUILD_DIR/verified_brep_quadric_csg_prod_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitQuadricCsgProdAsm.lean --out "$QCSG_S" --stats)
gcc -c "$QCSG_S" -o "$QCSG_O"

echo "=== 2l. Emitting & running Stage V1a Zero-Unverified-C11 NativeBRepVKernelPoly E2E suite (20 exports / 48 fns) ==="
VKPOLY_S="$BUILD_DIR/verified_brep_vkernel_poly_x64.S"
VKPOLY_O="$BUILD_DIR/verified_brep_vkernel_poly_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelPolyAsm.lean --out "$VKPOLY_S" --stats)
gcc -c "$VKPOLY_S" -o "$VKPOLY_O"
mkdir -p "$BUILD_DIR/v1a_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_poly_e2e_test.c" \
  "$PPROD_O" "$XFORM_O" "$MINKP_O" "$BSP3D_O" "$PBT_O" "$VKPOLY_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_vkernel_poly_e2e_test"
"$BUILD_DIR/verified_vkernel_poly_e2e_test" --step-dir "$BUILD_DIR/v1a_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/v1a_step/manifest.json"
fi

echo "=== 2m. Emitting & running Stage V2 verified NativeBRepVKernelAlg x86-64 suite (24 exports / 51 fns, zero brep_exact_core.c) ==="
VKALG_S="$BUILD_DIR/verified_brep_vkernel_alg_x64.S"
VKALG_O="$BUILD_DIR/verified_brep_vkernel_alg_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelAlgAsm.lean --out "$VKALG_S" --stats)
gcc -c "$VKALG_S" -o "$VKALG_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_alg_e2e_test.c" "$VKALG_O" \
  -o "$BUILD_DIR/verified_vkernel_alg_e2e_test" -lm
"$BUILD_DIR/verified_vkernel_alg_e2e_test"

echo "=== 2n. Emitting & running Stage V5a verified NativeBRepVKernelHlr x86-64 suite (17 exports / 17 fns, zero brep_exact_core.c) ==="
VKHLR_S="$BUILD_DIR/verified_brep_vkernel_hlr_x64.S"
VKHLR_O="$BUILD_DIR/verified_brep_vkernel_hlr_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelHlrAsm.lean --out "$VKHLR_S" --stats)
gcc -c "$VKHLR_S" -o "$VKHLR_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_hlr_e2e_test.c" "$VKHLR_O" \
  -o "$BUILD_DIR/verified_vkernel_hlr_e2e_test"
"$BUILD_DIR/verified_vkernel_hlr_e2e_test"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_EXPECT_WEAK_UNLINKED \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_hlr_e2e_test.c" \
  -o "$BUILD_DIR/verified_vkernel_hlr_weaklink_test"
"$BUILD_DIR/verified_vkernel_hlr_weaklink_test"

echo "=== 2p. Emitting & running Stage V5b verified NativeBRepVKernelFillet x86-64 E2E + AP214 STEP suite (12 exports / 24 fns, 0 unverified C11) ==="
VKF_S="$BUILD_DIR/verified_brep_vkernel_fillet_x64.S"
VKF_O="$BUILD_DIR/verified_brep_vkernel_fillet_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelFilletAsm.lean --out "$VKF_S" --stats)
gcc -c "$VKF_S" -o "$VKF_O"
mkdir -p "$BUILD_DIR/v5b_fillet_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_fillet_e2e_test.c" "$VKF_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_vkernel_fillet_e2e_test" -lm
"$BUILD_DIR/verified_vkernel_fillet_e2e_test" --step-dir "$BUILD_DIR/v5b_fillet_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/v5b_fillet_step/manifest.json"
fi

echo "=== 2q. Building Stage V5c Optional Certified Freeform NURBS Plugin Archive (libbrep_freeform_certified.a) ==="
make -C "$BREP_ROOT/runtime" BUILD_DIR="$BUILD_DIR" VERIFIED_X64_OBJ_DIR="$BUILD_DIR" X64_OBJ_DIR="$BUILD_DIR" libbrep_freeform_certified.a
ar t "$BUILD_DIR/libbrep_freeform_certified.a"

echo "=== 2r. Emitting & running Stage V3 verified NativeBRepVKernelCurvedSsi x86-64 suite (8 exports / 30 fns, zero brep_exact_core.c) ==="
VKSSI_S="$BUILD_DIR/verified_brep_vkssi_x64.S"
VKSSI_O="$BUILD_DIR/verified_brep_vkssi_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelCurvedSsiAsm.lean --out "$VKSSI_S" --stats)
gcc -c "$VKSSI_S" -o "$VKSSI_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_DCEL2D -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_curved_ssi_e2e_test.c" "$VKSSI_O" "$DCEL_O" \
  -o "$BUILD_DIR/verified_vkernel_curved_ssi_e2e_test"
"$BUILD_DIR/verified_vkernel_curved_ssi_e2e_test"

echo "=== 2s. Emitting & running Stage V4b verified NativeBRepStepExportV3 x86-64 E2E + FreeCAD suite (15 exports / 33 fns) ==="
STEPV3_S="$BUILD_DIR/verified_brep_step_export_v3_x64.S"
STEPV3_O="$BUILD_DIR/verified_brep_step_export_v3_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepExportV3Asm.lean --out "$STEPV3_S" --stats)
gcc -c "$STEPV3_S" -o "$STEPV3_O"
mkdir -p "$BUILD_DIR/v4b_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_STEP_V3_X64 \
  -DBREP_LINK_VERIFIED_STEP_VERIFY_X64 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_step_export_v3_e2e_test.c" "$STEPV3_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_step_export_v3_e2e_test" -lm
"$BUILD_DIR/verified_step_export_v3_e2e_test" --step-dir "$BUILD_DIR/v4b_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/v4b_step/manifest.json"
fi
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_EXPECT_WEAK_UNLINKED \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_step_export_v3_e2e_test.c" \
  -o "$BUILD_DIR/verified_step_export_v3_weaklink_test"
"$BUILD_DIR/verified_step_export_v3_weaklink_test"

echo "=== 2t. Emitting & running Stage V4a verified NativeBRepVKernelAnalyticBool x86-64 E2E + FreeCAD suite (18 exports / 26 fns, zero brep_exact_core.c) ==="
VKAB_S="$BUILD_DIR/verified_brep_vkernel_analytic_bool_x64.S"
VKAB_O="$BUILD_DIR/verified_brep_vkernel_analytic_bool_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelAnalyticBoolAsm.lean --out "$VKAB_S" --stats)
gcc -c "$VKAB_S" -o "$VKAB_O"
mkdir -p "$BUILD_DIR/v4a_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_VKAB_X64 \
  -DBREP_LINK_VERIFIED_STEP_V3_X64 -DBREP_LINK_VERIFIED_STEP_VERIFY_X64 \
  -DBREP_LINK_VERIFIED_X64_VKERNEL_CURVED_SSI -DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD \
  -DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_analytic_bool_e2e_test.c" \
  "$VKALG_O" "$VKSSI_O" "$QCSG_O" "$ATOTAL_O" "$VKAB_O" "$STEPV3_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_vkernel_analytic_bool_e2e_test" -lm
"$BUILD_DIR/verified_vkernel_analytic_bool_e2e_test" --step-dir "$BUILD_DIR/v4a_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/v4a_step/manifest.json"
fi
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_EXPECT_WEAK_UNLINKED \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_analytic_bool_e2e_test.c" \
  -o "$BUILD_DIR/verified_vkernel_analytic_bool_weaklink_test"
"$BUILD_DIR/verified_vkernel_analytic_bool_weaklink_test"

echo "=== 2t2. Emitting & running Wave G4 / Stage P4 verified NativeBRepVKernelCad3D v2 x86-64 E2E + Autonomous + Guard-Page suites (22 exports / 37 fns, zero brep_exact_core.c) ==="
VKCAD3D_S="$BUILD_DIR/verified_brep_vkernel_cad3d_x64.S"
VKCAD3D_O="$BUILD_DIR/verified_brep_vkernel_cad3d_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelCad3DAsm.lean --out "$VKCAD3D_S" --stats)
gcc -c "$VKCAD3D_S" -o "$VKCAD3D_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_VKCAD3D_X64 \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_cad3d_e2e_test.c" "$VKCAD3D_O" \
  -o "$BUILD_DIR/verified_vkernel_cad3d_e2e_test"
"$BUILD_DIR/verified_vkernel_cad3d_e2e_test"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_EXPECT_WEAK_UNLINKED \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_cad3d_e2e_test.c" \
  -o "$BUILD_DIR/verified_vkernel_cad3d_weaklink_test"
"$BUILD_DIR/verified_vkernel_cad3d_weaklink_test"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_VKCAD3D_X64 \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_cad3d_autonomous_e2e_test.c" "$VKCAD3D_O" \
  -o "$BUILD_DIR/verified_vkernel_cad3d_autonomous_e2e_test"
"$BUILD_DIR/verified_vkernel_cad3d_autonomous_e2e_test"

echo "=== 2t3. Emitting & running Stage P2 verified NativeBRepVKernelAnalyticXform x86-64 E2E + Guard-Page suite (6 exports / 17 fns) ==="
VKAX_S="$BUILD_DIR/verified_brep_vkernel_analytic_xform_x64.S"
VKAX_O="$BUILD_DIR/verified_brep_vkernel_analytic_xform_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelAnalyticXformAsm.lean --out "$VKAX_S" --stats)
gcc -c "$VKAX_S" -o "$VKAX_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_analytic_xform_e2e_test.c" "$VKAX_O" \
  -o "$BUILD_DIR/verified_vkernel_analytic_xform_e2e_test"
"$BUILD_DIR/verified_vkernel_analytic_xform_e2e_test"

echo "=== 2t4. Emitting & running Stage P3 verified NativeBRepVKernelCurvedBool x86-64 E2E + Guard-Page suite (9 exports / 16 fns) ==="
VKCB_S="$BUILD_DIR/verified_brep_vkernel_curved_bool_x64.S"
VKCB_O="$BUILD_DIR/verified_brep_vkernel_curved_bool_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelCurvedBoolAsm.lean --out "$VKCB_S" --stats)
gcc -c "$VKCB_S" -o "$VKCB_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_VKCB_X64 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_curved_bool_e2e_test.c" "$VKCB_O" \
  -o "$BUILD_DIR/verified_vkernel_curved_bool_e2e_test"
"$BUILD_DIR/verified_vkernel_curved_bool_e2e_test"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_EXPECT_WEAK_UNLINKED \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_curved_bool_e2e_test.c" \
  -o "$BUILD_DIR/verified_vkernel_curved_bool_weaklink_test"
"$BUILD_DIR/verified_vkernel_curved_bool_weaklink_test"

echo "=== 2t5. Emitting & running Tracks A-D verified x86-64 E2E suites (Fillet v2, StepImport, NurbsSsi, CurvedEval, FlintQqbar escalation, FreeformProd, HLR v2) ==="
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_fillet_v2_e2e_test.c" "$VKF_O" \
  -o "$BUILD_DIR/verified_vkernel_fillet_v2_e2e_test" -lm
"$BUILD_DIR/verified_vkernel_fillet_v2_e2e_test"

gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_VKERNEL_HLR \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_hlr_v2_e2e_test.c" "$VKHLR_O" \
  -o "$BUILD_DIR/verified_vkernel_hlr_v2_e2e_test"
"$BUILD_DIR/verified_vkernel_hlr_v2_e2e_test"

STEPIMP_S="$BUILD_DIR/verified_brep_step_import_x64.S"
STEPIMP_O="$BUILD_DIR/verified_brep_step_import_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitStepImportAsm.lean --out "$STEPIMP_S" --stats)
gcc -c "$STEPIMP_S" -o "$STEPIMP_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_step_import_e2e_test.c" "$STEPIMP_O" \
  -o "$BUILD_DIR/verified_step_import_e2e_test"
"$BUILD_DIR/verified_step_import_e2e_test"

NURBS_S="$BUILD_DIR/verified_brep_nurbs_ssi_x64.S"
NURBS_O="$BUILD_DIR/verified_brep_nurbs_ssi_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitNurbsSsiAsm.lean --out "$NURBS_S" --stats)
gcc -c "$NURBS_S" -o "$NURBS_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_nurbs_ssi_e2e_test.c" "$NURBS_O" \
  -o "$BUILD_DIR/verified_nurbs_ssi_e2e_test"
"$BUILD_DIR/verified_nurbs_ssi_e2e_test"

VKCE_S="$BUILD_DIR/verified_brep_vkernel_curved_eval_x64.S"
VKCE_O="$BUILD_DIR/verified_brep_vkernel_curved_eval_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelCurvedEvalAsm.lean --out "$VKCE_S" --stats)
gcc -c "$VKCE_S" -o "$VKCE_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_VKCE_X64 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_curved_eval_e2e_test.c" "$VKCE_O" \
  -o "$BUILD_DIR/verified_vkernel_curved_eval_e2e_test"
"$BUILD_DIR/verified_vkernel_curved_eval_e2e_test"

FLINTQ_S="$BUILD_DIR/verified_flint_qqbar_x64.S"
FLINTQ_O="$BUILD_DIR/verified_flint_qqbar_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitFlintQqbarAsm.lean --out "$FLINTQ_S" --stats)
gcc -c "$FLINTQ_S" -o "$FLINTQ_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_flint_escalation_e2e_test.c" "$VKALG_O" "$FLINTQ_O" \
  -o "$BUILD_DIR/verified_flint_escalation_e2e_test"
"$BUILD_DIR/verified_flint_escalation_e2e_test"

FFP_S="$BUILD_DIR/verified_brep_freeform_prod_x64.S"
FFP_O="$BUILD_DIR/verified_brep_freeform_prod_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitFreeformProdAsm.lean --out "$FFP_S" --stats)
gcc -c "$FFP_S" -o "$FFP_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64_FREEFORM_PROD \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_freeform_prod_e2e_test.c" "$FFP_O" \
  -o "$BUILD_DIR/verified_freeform_prod_e2e_test"
"$BUILD_DIR/verified_freeform_prod_e2e_test"

HXS_S="$BUILD_DIR/verified_brep_helix_sweep_x64.S"
HXS_O="$BUILD_DIR/verified_brep_helix_sweep_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitHelixSweepAsm.lean --out "$HXS_S" --stats)
gcc -c "$HXS_S" -o "$HXS_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_helix_sweep_e2e_test.c" "$HXS_O" \
  -o "$BUILD_DIR/verified_helix_sweep_e2e_test" -lm
"$BUILD_DIR/verified_helix_sweep_e2e_test"

SHOFF_S="$BUILD_DIR/verified_brep_shell_offset_x64.S"
SHOFF_O="$BUILD_DIR/verified_brep_shell_offset_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitShellOffsetAsm.lean --out "$SHOFF_S" --stats)
gcc -c "$SHOFF_S" -o "$SHOFF_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_shell_offset_e2e_test.c" "$SHOFF_O" \
  -o "$BUILD_DIR/verified_shell_offset_e2e_test" -lm
"$BUILD_DIR/verified_shell_offset_e2e_test"

VKST_S="$BUILD_DIR/verified_brep_vkernel_ssi_trace_x64.S"
VKST_O="$BUILD_DIR/verified_brep_vkernel_ssi_trace_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitVKernelSsiTraceAsm.lean --out "$VKST_S" --stats)
gcc -c "$VKST_S" -o "$VKST_O"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_VKST_X64 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_ssi_trace_e2e_test.c" "$VKST_O" \
  -o "$BUILD_DIR/verified_vkernel_ssi_trace_e2e_test" -lm
"$BUILD_DIR/verified_vkernel_ssi_trace_e2e_test"

echo "=== 2u. Building unified libvbrep.a (27 B-Rep .o / 329 syms) & running Ext1/Ext2 host + 600-seed CSG fuzzer (-O3, ASan, TSan) ==="
V5D_OBJS="$BUILD_DIR/v5d_x64_objs"
mkdir -p "$V5D_OBJS" "$BUILD_DIR/v5d_fuzz_step"
for f in "$PPROD_O" "$XFORM_O" "$MINKP_O" "$PBT_O" "$VKPOLY_O" "$VKALG_O" \
         "$QCSG_O" "$ATOTAL_O" "$VKAB_O" "$VKAX_O" "$VKCB_O" "$VKCE_O" "$VKST_O" "$VKCAD3D_O" \
         "$VKHLR_O" "$VKF_O" "$STEP_EXP_O" "$STEPV3_O" "$STEP_VER_O" "$STEPIMP_O" \
         "$NURBS_O" "$FFP_O" "$HXS_O" "$SHOFF_O" "$BSP3D_O" "$DCEL_O"; do
  ln -sf "$f" "$V5D_OBJS/$(basename "$f")"
done
ln -sf "$VKSSI_O" "$V5D_OBJS/verified_brep_vkernel_curved_ssi_x64.o"
SLVS2_S="$BUILD_DIR/verified_slvs2_krawczyk_x64.S"
SLVS2_O="$V5D_OBJS/verified_slvs2_krawczyk_x64.o"
(cd "$REPO_ROOT" && lake env lean --run scripts/EmitSlvs2Asm.lean --out "$SLVS2_S" --stats)
gcc -c "$SLVS2_S" -o "$SLVS2_O"
make -C "$BREP_ROOT/runtime" BUILD_DIR="$BUILD_DIR/v5d_rt" VERIFIED_X64_OBJ_DIR="$V5D_OBJS" libvbrep.a
V5D_AUDIT="$BREP_ROOT/scripts/check_strict_verified_only.sh"

g++ -std=c++20 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY \
  -I"$BREP_ROOT/runtime" -I"$BREP_ROOT/adapters/dune3d/verified_brep" \
  "$SCRIPT_DIR/verified_shell_helix_host_test.cpp" \
  -Wl,--whole-archive "$BUILD_DIR/v5d_rt/libvbrep.a" -Wl,--no-whole-archive \
  -o "$BUILD_DIR/verified_shell_helix_host_test" -lm
bash "$V5D_AUDIT" --expect-v5d --allow-no-slvs2 "$BUILD_DIR/verified_shell_helix_host_test"
"$BUILD_DIR/verified_shell_helix_host_test"

g++ -std=c++20 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY \
  -I"$BREP_ROOT/runtime" -I"$BREP_ROOT/adapters/dune3d/verified_brep" \
  "$SCRIPT_DIR/verified_nurbs_bool_host_test.cpp" \
  -Wl,--whole-archive "$BUILD_DIR/v5d_rt/libvbrep.a" -Wl,--no-whole-archive \
  -o "$BUILD_DIR/verified_nurbs_bool_host_test" -lm
bash "$V5D_AUDIT" --expect-v5d --allow-no-slvs2 "$BUILD_DIR/verified_nurbs_bool_host_test"
"$BUILD_DIR/verified_nurbs_bool_host_test"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_csg_fuzzer.c" \
  -Wl,--whole-archive "$BUILD_DIR/v5d_rt/libvbrep.a" -Wl,--no-whole-archive \
  -o "$BUILD_DIR/verified_vkernel_csg_fuzzer" -lpthread -lm
bash "$V5D_AUDIT" --expect-v5d --allow-no-slvs2 "$BUILD_DIR/verified_vkernel_csg_fuzzer"
"$BUILD_DIR/verified_vkernel_csg_fuzzer" --seeds 600 --step-dir "$BUILD_DIR/v5d_fuzz_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/v5d_fuzz_step/manifest.json"
fi
gcc -std=c11 -O1 -g -fsanitize=address,undefined,leak -Wall -Wextra -Werror \
  -DBREP_STRICT_VERIFIED_ONLY -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_csg_fuzzer.c" \
  -Wl,--whole-archive "$BUILD_DIR/v5d_rt/libvbrep.a" -Wl,--no-whole-archive \
  -o "$BUILD_DIR/verified_vkernel_csg_fuzzer_asan" -lpthread -lm
ASAN_OPTIONS=detect_leaks=1 "$BUILD_DIR/verified_vkernel_csg_fuzzer_asan" --seeds 600
gcc -std=c11 -O1 -g -fsanitize=thread -Wall -Wextra -Werror \
  -DBREP_STRICT_VERIFIED_ONLY -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_vkernel_csg_fuzzer.c" \
  -Wl,--whole-archive "$BUILD_DIR/v5d_rt/libvbrep.a" -Wl,--no-whole-archive \
  -o "$BUILD_DIR/verified_vkernel_csg_fuzzer_tsan" -lpthread -lm
"$BUILD_DIR/verified_vkernel_csg_fuzzer_tsan" --seeds 600 --threads 4

echo "=== 2v. Running Stage V5d strict cutover cross-audits (Dune 3D, SolveSpace, pybrep_query, OSS corpus) ==="
make -C "$BREP_ROOT/adapters/dune3d" BUILD_DIR="$BUILD_DIR/v5d_d3d" \
  VERIFIED_X64_OBJ_DIR="$V5D_OBJS" strict_test strict_test_asan
bash "$V5D_AUDIT" --expect-v5d --allow-no-slvs2 "$BUILD_DIR/v5d_d3d/strict_vkernel_standalone_test"
make -C "$BREP_ROOT/adapters/solvespace" BUILD_DIR="$BUILD_DIR/v5d_slvs" \
  VERIFIED_X64_OBJ_DIR="$V5D_OBJS" strict_test strict_test_asan
bash "$V5D_AUDIT" --expect-v5d --forbid-solvespace-srf "$BUILD_DIR/v5d_slvs/strict_solvespace_vkernel_test"
PY_STRICT_CACHE="$BUILD_DIR/v5d_pybrep_cache"
mkdir -p "$PY_STRICT_CACHE"
VERIFIED_X64_OBJ_DIR="$V5D_OBJS" PYBREP_CACHE_DIR="$PY_STRICT_CACHE" PYTHONDONTWRITEBYTECODE=1 \
  python3 -B "$BREP_ROOT/Query/python/_build.py" --strict-verified-only --force
bash "$V5D_AUDIT" --expect-v5d --allow-shared-lib "$PY_STRICT_CACHE/libpybrep_strict.so"
VERIFIED_X64_OBJ_DIR="$V5D_OBJS" PYBREP_CACHE_DIR="$PY_STRICT_CACHE" PYTHONDONTWRITEBYTECODE=1 \
  python3 -B "$BREP_ROOT/Query/python/test_pybrep_strict.py"
VERIFIED_X64_OBJ_DIR="$V5D_OBJS" PYBREP_CACHE_DIR="$PY_STRICT_CACHE" PYTHONDONTWRITEBYTECODE=1 \
  python3 -B "$SCRIPT_DIR/oss_corpus/test_oss_corpus.py"

echo "=== 3. Running FreeCAD adapter + TNP test suite (live verified x86-64) ==="
make -C "$BREP_ROOT/adapters/freecad" BUILD_DIR="$BUILD_DIR" X64_OBJ="$PURE_O" \
  STEP_EXPORT_OBJ="$STEP_EXP_O" STEP_VERIFY_OBJ="$STEP_VER_O" all
"$BUILD_DIR/freecad_adapter_test"

echo "=== 4. Running T25 8-thread deterministic stress test (live verified x86-64) ==="
make -C "$BREP_ROOT/runtime" BUILD_DIR="$BUILD_DIR" all
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_BSP3D \
  -DBREP_LINK_VERIFIED_X64_STEP_V2 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/t25_mt_stress.c" "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" \
  "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/t25_mt_stress" -lpthread -lm
"$BUILD_DIR/t25_mt_stress"

echo "=== 4a. Running Track G2+G6 live UV/BVH + NativeBRepBsp3D fast-path & face-side witness suites ==="
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_CERTS \
  -DBREP_LINK_VERIFIED_X64_DCEL2D -DBREP_LINK_VERIFIED_X64_BEZIER -DBREP_LINK_VERIFIED_X64_BSP3D \
  -DBREP_LINK_VERIFIED_X64_STEP_V2 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_live_uv_bvh_test.c" "$BREP_ROOT/runtime/brep_exact_core.c" \
  "$BREP_ROOT/runtime/brep_freeform.c" "$BREP_ROOT/runtime/brep_profiles.c" \
  "$BREP_ROOT/runtime/brep_minkowski.c" \
  "$PURE_O" "$DCEL_O" "$BEZ_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_live_uv_bvh_test" -lm
"$BUILD_DIR/verified_live_uv_bvh_test"

mkdir -p "$BUILD_DIR/g6_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
  -DBREP_LINK_VERIFIED_X64_DCEL2D -DBREP_LINK_VERIFIED_X64_BEZIER -DBREP_LINK_VERIFIED_X64_BSP3D \
  -DBREP_LINK_VERIFIED_X64_STEP_V2 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_g6_bsp3d_rays_test.c" "$BREP_ROOT/runtime/brep_exact_core.c" \
  "$PURE_O" "$DCEL_O" "$BEZ_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_g6_bsp3d_rays_test" -lm
"$BUILD_DIR/verified_g6_bsp3d_rays_test" --step-dir "$BUILD_DIR/g6_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 FREECAD_STEP_MANIFEST="$BUILD_DIR/g6_step/manifest.json" \
    freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py"
fi

echo "=== 4a2. Running Phase 6 P6-3 live verified STEP v2 end-to-end suite (AP214 Ed.3 + AP242 + tamper + FreeCAD) ==="
mkdir -p "$BUILD_DIR/p6_3_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_CERTS \
  -DBREP_LINK_VERIFIED_X64_BSP3D -DBREP_LINK_VERIFIED_X64_STEP_V2 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_step_v2_e2e_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$BUILD_DIR/brep_profiles.o" "$BUILD_DIR/brep_minkowski.o" "$BUILD_DIR/brep_freeform.o" \
  "$PURE_O" "$BEZ_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_step_v2_e2e_test" -lm
"$BUILD_DIR/verified_step_v2_e2e_test" --step-dir "$BUILD_DIR/p6_3_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" "$BUILD_DIR/p6_3_step/manifest.json"
fi

echo "=== 4a3. Running Phase 6 P6-2 live verified NativeBRepProfileProd E2E + STEP + FreeCAD suite ==="
mkdir -p "$BUILD_DIR/p6_2_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -DBREP_LINK_VERIFIED_X64_PROFILE_PROD -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_profile_prod_e2e_test.c" "$BUILD_DIR/brep_profiles.o" \
  "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$XFORM_O" "$PPROD_O" \
  -o "$BUILD_DIR/verified_profile_prod_e2e_test" -lm
"$BUILD_DIR/verified_profile_prod_e2e_test" --step-dir "$BUILD_DIR/p6_2_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/p6_2_step/manifest.json"
fi

echo "=== 4b. Running brep_profiles exact Arc2D/Revolve/Array/Mirror suite (live verified x86-64) ==="
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -DBREP_LINK_VERIFIED_X64_PROFILE_PROD -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/brep_profiles_test.c" "$BUILD_DIR/brep_profiles.o" \
  "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$XFORM_O" "$PPROD_O" \
  -o "$BUILD_DIR/brep_profiles_test" -lm
"$BUILD_DIR/brep_profiles_test"

echo "=== 4b2. Running Phase-6 P6-1 NativeBRepXformProd silicon + live C11 + STEP suite ==="
mkdir -p "$BUILD_DIR/xform_prod_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 \
  -DBREP_LINK_VERIFIED_X64_XFORM_PROD -DBREP_LINK_VERIFIED_X64_STEP_V2 -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_xform_prod_test.c" "$BUILD_DIR/brep_profiles.o" \
  "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$XFORM_O" \
  -o "$BUILD_DIR/verified_xform_prod_test" -lm
"$BUILD_DIR/verified_xform_prod_test" --step-dir "$BUILD_DIR/xform_prod_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/xform_prod_step/manifest.json"
fi

echo "=== 4b3. Running Track T1 NativeBRepPolyBoolTotal live brep_boolean_exec runtime suite (strong + weak link + FreeCAD STEP) ==="
mkdir -p "$BUILD_DIR/pbt_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_PBT_TEST_RUNTIME -DBREP_PBT_TEST_HAS_MINK_STEP \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_POLY_BOOL_TOTAL -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_poly_bool_total_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$BUILD_DIR/brep_minkowski.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$PBT_O" \
  -o "$BUILD_DIR/verified_poly_bool_total_runtime_test" -lm
"$BUILD_DIR/verified_poly_bool_total_runtime_test" --step-dir "$BUILD_DIR/pbt_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/pbt_step/manifest.json"
fi
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_PBT_TEST_WEAK_LINK -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_poly_bool_total_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_poly_bool_total_weaklink_test" -lm
"$BUILD_DIR/verified_poly_bool_total_weaklink_test"

echo "=== 4b4. Running Track T2b NativeBRepAnalyticTotal live silicon E2E suite (strong + weak link + FreeCAD STEP) ==="
mkdir -p "$BUILD_DIR/t2b_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_ATOTAL_TEST_HAS_MINK_STEP \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_ANALYTIC_TOTAL -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_analytic_total_e2e_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$BUILD_DIR/brep_minkowski.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$ATOTAL_O" \
  -o "$BUILD_DIR/verified_analytic_total_e2e_test" -lm
"$BUILD_DIR/verified_analytic_total_e2e_test" --step-dir "$BUILD_DIR/t2b_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/t2b_step/manifest.json"
fi
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_EXPECT_WEAK_UNLINKED -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_analytic_total_e2e_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_analytic_total_weaklink_test" -lm
"$BUILD_DIR/verified_analytic_total_weaklink_test"

echo "=== 4b5. Running Track T2a NativeBRepQuadricCsgProd live silicon E2E suite (strong + weak link + FreeCAD STEP) ==="
mkdir -p "$BUILD_DIR/t2a_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_QUADRIC_CSG_PROD -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_quadric_csg_prod_e2e_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$QCSG_O" \
  -o "$BUILD_DIR/verified_quadric_csg_prod_e2e_test" -lm
"$BUILD_DIR/verified_quadric_csg_prod_e2e_test" --step-dir "$BUILD_DIR/t2a_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" \
    "$BUILD_DIR/t2a_step/manifest.json"
fi
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_EXPECT_WEAK_UNLINKED -DBREP_LINK_VERIFIED_X64 \
  -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/verified_quadric_csg_prod_e2e_test.c" "$BUILD_DIR/brep_exact_core.o" \
  "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" \
  -o "$BUILD_DIR/verified_quadric_csg_prod_weaklink_test" -lm
"$BUILD_DIR/verified_quadric_csg_prod_weaklink_test"

echo "=== 4c. Running brep_minkowski exact rounding/filleting/chamfer/shelling suite (live verified x86-64) ==="
mkdir -p "$BUILD_DIR/minkowski_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -DBREP_LINK_VERIFIED_X64_MINKP -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/brep_minkowski_test.c" "$BUILD_DIR/brep_minkowski.o" \
  "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$MINKP_O" \
  -o "$BUILD_DIR/brep_minkowski_test" -lm
"$BUILD_DIR/brep_minkowski_test" --step-dir "$BUILD_DIR/minkowski_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" "$BUILD_DIR/minkowski_step/manifest.json"
fi

echo "=== 4c2. Running 4-part 3D-printed assembly benchmark (40 features, live verified x86-64) ==="
mkdir -p "$BUILD_DIR/assembly4_step"
gcc -std=c11 -O3 -Wall -Wextra -Werror -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_STEP_V2 \
  -DBREP_LINK_VERIFIED_X64_PROFILE_PROD -I"$BREP_ROOT/runtime" \
  "$SCRIPT_DIR/brep_4part_assembly_test.c" "$BUILD_DIR/brep_profiles.o" "$BUILD_DIR/brep_minkowski.o" \
  "$BUILD_DIR/brep_exact_core.o" "$PURE_O" "$BSP3D_O" "$STEP_EXP_O" "$STEP_VER_O" "$XFORM_O" "$MINKP_O" "$PPROD_O" \
  -o "$BUILD_DIR/brep_4part_assembly_test" -lm
"$BUILD_DIR/brep_4part_assembly_test" --step-dir "$BUILD_DIR/assembly4_step"
if command -v freecadcmd >/dev/null 2>&1; then
  PYTHONDONTWRITEBYTECODE=1 freecadcmd "$SCRIPT_DIR/verify_minkowski_freecad.py" "$BUILD_DIR/assembly4_step/manifest.json"
fi

echo "=== 4d. Running standalone SolveSpace R05-R08 + R03 torture suite (live verified x86-64) ==="
make -C "$BREP_ROOT/adapters/solvespace" BUILD_DIR="$BUILD_DIR" X64_OBJ="$PURE_O" \
  STEP_EXPORT_OBJ="$STEP_EXP_O" STEP_VERIFY_OBJ="$STEP_VER_O" r05_r08_test
"$BUILD_DIR/solvespace_r05_r08_test" --step-dir "$BUILD_DIR/r05_r08_step"

if [ -n "${SOLVESPACE_DIR:-}" ]; then
  echo "=== 5. Running SolveSpace head-to-head A/B suite (SOLVESPACE_DIR=$SOLVESPACE_DIR) ==="
  make -C "$BREP_ROOT/adapters/solvespace" SOLVESPACE_DIR="$SOLVESPACE_DIR" \
    BUILD_DIR="$BUILD_DIR" X64_OBJ="$PURE_O" STEP_EXPORT_OBJ="$STEP_EXP_O" STEP_VERIFY_OBJ="$STEP_VER_O" all
  "$BUILD_DIR/srf_ab_benchmark"
else
  echo "=== 5. SolveSpace suite skipped (set SOLVESPACE_DIR=/path/to/solvespace to run) ==="
fi

if [ -n "${DUNE3D_DIR:-}" ]; then
  echo "=== 6. Running Dune 3D SolidModelVerified suite (DUNE3D_DIR=$DUNE3D_DIR) ==="
  make -C "$BREP_ROOT/adapters/dune3d" DUNE3D_DIR="$DUNE3D_DIR" \
    BUILD_DIR="$BUILD_DIR" X64_OBJ="$PURE_O" BEZIER_X64_OBJ="$BEZ_O" \
    STEP_EXPORT_X64_OBJ="$STEP_EXP_O" STEP_VERIFY_X64_OBJ="$STEP_VER_O" all
  "$BUILD_DIR/dune3d_verified_bench"
else
  echo "=== 6. Dune 3D suite skipped (set DUNE3D_DIR=/path/to/dune3d to run) ==="
fi

if [ "$RENDER_ENABLED" -eq 1 ]; then
  echo "=== 7. Rendering visual-inspection report -> $RENDER_OUT ==="
  python3 "$SCRIPT_DIR/render_visual_report.py" "$BREP_RENDER_DIR" "$RENDER_OUT"
fi

echo "=== ALL B-REP TESTS PASSED ==="
