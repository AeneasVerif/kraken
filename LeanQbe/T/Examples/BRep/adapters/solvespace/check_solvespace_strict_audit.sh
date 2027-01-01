#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE
# (see adapters/solvespace/LICENSE for per-file license boundaries).
#
# Automated binary enforcement audit for Stage V5d-2 SolveSpace
# `-DBREP_STRICT_VERIFIED_ONLY` ELF executables:
#   1. Requires unstripped ELF EXEC/DYN with non-empty `.symtab`.
#   2. Enforces OCCT_LIBS=0 (ldd + readelf -d + static symbols).
#   3. Enforces UNVERIFIED_BREP_SYMS=0 (ZERO `^brep_` except the 27 strict
#      verified `*_img_base` labels, ZERO `^c11_`, ZERO `brep_exact_core`,
#      ZERO `brep_freeform_`/`brep_hlr_`/`brep_minkowski_`/`bezier_cert`,
#      ZERO legacy `CagBridge`/`CagMakeBox`/`CagExportToSShell`).
#   4. Enforces UNVERIFIED_SRF_BOOL_SYMS=0 (ZERO upstream `src/srf/` B-Rep
#      Boolean / extrusion / revolution / SSI / raycast / merge symbols!).
#   5. Requires ALL 27 verified LeanQbe x86-64 B-Rep families live-linked in defined
#      text symbols (`T`/`t`/`W`, >= 335 with SLVS2, >= 329 without).
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  check_solvespace_strict_audit.sh <binary_path> [--allow-no-slvs2] [--min-verified-syms N]
EOF
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

BIN=""
REQUIRE_SLVS2=1
MIN_VERIFIED=""

while [ $# -gt 0 ]; do
  case "$1" in
    --allow-no-slvs2)
      REQUIRE_SLVS2=0
      shift
      ;;
    --min-verified-syms)
      if [ $# -lt 2 ]; then
        echo "Error: --min-verified-syms requires an integer argument" >&2
        exit 2
      fi
      if ! printf '%s' "$2" | grep -Eq '^[0-9]+$'; then
        echo "Error: --min-verified-syms must be a non-negative integer (got '$2')" >&2
        exit 2
      fi
      MIN_VERIFIED="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    -*)
      echo "Error: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
    *)
      if [ -z "$BIN" ]; then
        BIN="$1"
        shift
      else
        echo "Error: unexpected extra argument: $1" >&2
        exit 2
      fi
      ;;
  esac
done

if [ -z "$BIN" ] || [ ! -f "$BIN" ]; then
  echo "Error: binary not found: ${BIN:-<empty>}" >&2
  exit 2
fi

if [ -z "$MIN_VERIFIED" ]; then
  if [ "$REQUIRE_SLVS2" -eq 1 ]; then
    MIN_VERIFIED=335
  else
    MIN_VERIFIED=329
  fi
fi

for tool in ldd readelf nm awk grep; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "Error: required audit tool '$tool' not found in PATH" >&2
    exit 2
  fi
done

ELF_HDR="$(readelf -h "$BIN" 2>/dev/null || true)"
if ! printf '%s\n' "$ELF_HDR" | grep -Eq '^[[:space:]]*Type:[[:space:]]*(EXEC|DYN)[[:space:]]'; then
  echo "FAIL: $BIN is not an ELF EXEC/DYN image" >&2
  exit 1
fi

FAIL=0

LDD_OCCT="$( (ldd "$BIN" 2>/dev/null || true) | grep -Ei '(libTK|libocct)' || true )"
ELF_OCCT="$( (readelf -d "$BIN" 2>/dev/null || true) | grep -E '\(NEEDED\)' | grep -Ei '(libTK|libocct)' || true )"
OCCT_COUNT=0
[ -n "$LDD_OCCT" ] && OCCT_COUNT=$((OCCT_COUNT + $(printf '%s\n' "$LDD_OCCT" | wc -l)))
[ -n "$ELF_OCCT" ] && OCCT_COUNT=$((OCCT_COUNT + $(printf '%s\n' "$ELF_OCCT" | wc -l)))
if [ "$OCCT_COUNT" -ne 0 ]; then
  echo "FAIL: OpenCASCADE dynamic libraries detected in $BIN" >&2
  FAIL=1
fi

NM_ALL="$(nm -C "$BIN" 2>/dev/null || true)"
if [ -z "$NM_ALL" ]; then
  echo "FAIL: missing or empty .symtab in $BIN (stripped binaries fail closed)" >&2
  exit 1
fi

SYM_NAMES="$(printf '%s\n' "$NM_ALL" | awk '
  $1 ~ /^[0-9a-fA-F]+$/ && NF >= 3 { $1=""; $2=""; sub(/^  */, ""); print; next }
  ($1 == "U" || $1 == "w" || $1 == "v") && NF >= 2 { $1=""; sub(/^  */, ""); print; next }
')"
DEF_TEXT_SYMS="$(printf '%s\n' "$NM_ALL" | awk '
  $1 ~ /^[0-9a-fA-F]+$/ && ($2 == "T" || $2 == "t" || $2 == "W") && NF >= 3 {
    $1=""; $2=""; sub(/^  */, ""); print
  }
')"

ALLOWED_IMG_BASE_RE='^brep_(profile_prod|xform_prod|minkowski_prod|bsp3d|poly_bool_total|dcel2d_cert|quadric_csg_prod|analytic_total|vkernel_poly|vkernel_alg|vkernel_curved_ssi|vkernel_analytic_bool|vkernel_analytic_xform|vkernel_curved_bool|vkernel_curved_eval|vkernel_ssi_trace|vkernel_cad3d|vkernel_hlr|vkernel_fillet|step_export|step_export_v3|step_verify|step_import|nurbs_ssi|freeform_prod|helix_sweep|shell_offset)_img_base$'
FORBIDDEN_BREP_RE='^(brep_|c11_)|SolidModelVerified|brep_freeform_|brep_hlr_|brep_minkowski_|brep_exact_core|^leanqbe_brep_(bezier|helix|lathe)_|^brep_(bezier_cert|pure_gpr_full|exact_rat)_img_base$|CagMakeBox|CagBooleanExecAndCertify|CagExportToSShell|CagImportFromSShell|CagMakeExtrudeFromLoopSet|CagMakeInvoluteGear|CagMakeR06|CagMakeR07|CagMakeR08|RatPoly::'
FORBIDDEN_SRF_BOOL_RE='SShell::MakeFrom(Boolean|UnionOf|DifferenceOf|IntersectionOf|AssemblyOf|ExtrusionOf|RevolutionOf|HelicalRevolutionOf|TransformationOf)|SShell::(MergeCoincidentSurfaces|ClassifyRegion|ClassifyEdge|AllPointsIntersecting|MakeIntersectionCurvesAgainst|CopyCurvesSplitAgainst|CopySurfacesTrimAgainst)|SSurface::(IntersectAgainst|MarchIntersection|AddExactIntersectionCurve|FromExtrusionOf|FromRevolutionOf|MakeCopyTrimAgainst|TriangulateInto)|SBspUv::'
FORBIDDEN_STATIC_OCCT_RE='(^|[^A-Za-z0-9_])(TopoDS_|BRepAlgo|BRepPrim|BRepBuilderAPI|BRepOffsetAPI|BRepFilletAPI|BRepTools|STEPControl_|STEPCAFControl_|Standard_Transient|gp_Pnt|gp_Vec|HLRBRep_)'

BAD_BREP="$(printf '%s\n' "$SYM_NAMES" | grep -Ev "$ALLOWED_IMG_BASE_RE" | grep -E "$FORBIDDEN_BREP_RE" || true)"
BAD_SRF="$(printf '%s\n' "$SYM_NAMES" | grep -E "$FORBIDDEN_SRF_BOOL_RE" || true)"
BAD_OCCT="$(printf '%s\n' "$SYM_NAMES" | grep -E "$FORBIDDEN_STATIC_OCCT_RE" || true)"

UNVERIFIED_BREP_COUNT=0
if [ -n "$BAD_BREP" ]; then
  UNVERIFIED_BREP_COUNT="$(printf '%s\n' "$BAD_BREP" | wc -l)"
  echo "FAIL: forbidden unverified B-Rep symbol(s) in $BIN ($UNVERIFIED_BREP_COUNT):" >&2
  printf '%s\n' "$BAD_BREP" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi

UNVERIFIED_SRF_COUNT=0
if [ -n "$BAD_SRF" ]; then
  UNVERIFIED_SRF_COUNT="$(printf '%s\n' "$BAD_SRF" | wc -l)"
  echo "FAIL: forbidden unverified src/srf/ B-Rep Boolean/SSI/surface symbol(s) in $BIN ($UNVERIFIED_SRF_COUNT):" >&2
  printf '%s\n' "$BAD_SRF" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi

if [ -n "$BAD_OCCT" ]; then
  OCCT_STATIC="$(printf '%s\n' "$BAD_OCCT" | wc -l)"
  OCCT_COUNT=$((OCCT_COUNT + OCCT_STATIC))
  echo "FAIL: static OpenCASCADE symbol(s) in $BIN ($OCCT_STATIC):" >&2
  printf '%s\n' "$BAD_OCCT" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi

REQUIRED_FAMILIES=(
  "leanqbe_brep_vk_"
  "leanqbe_brep_vkalg_"
  "leanqbe_brep_vkssi_"
  "leanqbe_brep_qcsg_"
  "leanqbe_brep_atotal_"
  "leanqbe_brep_vkab_"
  "leanqbe_brep_vkax_"
  "leanqbe_brep_vkcb_"
  "leanqbe_brep_vkce_"
  "leanqbe_brep_vkst_"
  "leanqbe_brep_vkcad3d_"
  "leanqbe_brep_vkhlr_"
  "leanqbe_brep_vkfillet_"
  "leanqbe_brep_prof_"
  "leanqbe_brep_xform_"
  "leanqbe_brep_minkp_"
  "leanqbe_brep_bsp3d_"
  "leanqbe_brep_pbt_"
  "leanqbe_brep_dcel2d_"
  "leanqbe_brep_step_"
  "leanqbe_brep_stepv3_"
  "leanqbe_brep_stepv_"
  "leanqbe_brep_stepimp_"
  "leanqbe_brep_nurbs_"
  "leanqbe_brep_ffp_"
  "leanqbe_brep_hxs_"
  "leanqbe_brep_shoff_"
)
if [ "$REQUIRE_SLVS2" -eq 1 ]; then
  REQUIRED_FAMILIES+=("leanqbe_slvs2_")
fi

MISSING_FAMILIES=()
for fam in "${REQUIRED_FAMILIES[@]}"; do
  cnt="$(printf '%s\n' "$DEF_TEXT_SYMS" | grep -c "^${fam}" || true)"
  if [ "$cnt" -eq 0 ]; then
    MISSING_FAMILIES+=("$fam")
    FAIL=1
  fi
done
if [ "${#MISSING_FAMILIES[@]}" -gt 0 ]; then
  echo "FAIL: missing required verified symbol family(ies) in $BIN: ${MISSING_FAMILIES[*]}" >&2
fi

VERIFIED_BREP_SYMS="$(printf '%s\n' "$DEF_TEXT_SYMS" | grep -Ev '^leanqbe_brep_(bezier|helix|lathe)_' | grep -c '^leanqbe_brep_' || true)"
VERIFIED_SLVS2_SYMS="$(printf '%s\n' "$DEF_TEXT_SYMS" | grep -c '^leanqbe_slvs2_' || true)"
VERIFIED_TOTAL=$((VERIFIED_BREP_SYMS + VERIFIED_SLVS2_SYMS))

if [ "$VERIFIED_TOTAL" -lt "$MIN_VERIFIED" ]; then
  echo "FAIL: verified symbol count $VERIFIED_TOTAL < required minimum $MIN_VERIFIED in $BIN" >&2
  FAIL=1
fi

echo "AUDIT_TARGET=$BIN"
echo "OCCT_LIBS=$OCCT_COUNT"
echo "UNVERIFIED_BREP_SYMS=$UNVERIFIED_BREP_COUNT"
echo "UNVERIFIED_SRF_BOOL_SYMS=$UNVERIFIED_SRF_COUNT"
echo "VERIFIED_LEANQBE_BREP_SYMS=$VERIFIED_BREP_SYMS"
echo "VERIFIED_LEANQBE_SLVS2_SYMS=$VERIFIED_SLVS2_SYMS"
echo "VERIFIED_LEANQBE_SYMS=$VERIFIED_TOTAL"

if [ "$FAIL" -ne 0 ]; then
  echo "SOLVESPACE_STRICT_VERIFIED_ONLY_AUDIT: FAIL"
  exit 1
fi

echo "SOLVESPACE_STRICT_VERIFIED_ONLY_AUDIT: PASS"
