#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
#
# Automated CI binary enforcement audit for Stage V1b/V5c/V5d `-DBREP_STRICT_VERIFIED_ONLY`
# ELF executables and shared objects (Dune 3D GUI, strict `.d3ddoc` E2E test
# binary, strict SolveSpace binaries, `libpybrep_strict.so`, and standalone strict tests).
#
# Fails closed (non-zero exit) if:
#   1. Target is not an unstripped ELF executable (or ELF DYN shared object when
#      `--allow-shared-lib` is passed; always rejects `.a` archives, `.o`
#      relocatables, or stripped binaries lacking `.symtab`).
#   2. ANY OpenCASCADE dynamic library (`libTK*`, `libocct*`) appears in `ldd`
#      or `readelf -d`.
#   3. ANY unverified C11 B-Rep symbol (`^brep_` except allowlisted verified strict
#      image base labels `^brep_..._img_base$` excluding `brep_bezier_cert_img_base`,
#      `^c11_`, any substring `SolidModelVerified`, `brep_freeform_`, `brep_hlr_`,
#      `brep_minkowski_`, `brep_exact_core`, `leanqbe_brep_bezier_`, static
#      OpenCASCADE C++ symbols `TopoDS_*`, `BRepAlgo*`, `BRepPrim*`,
#      `BRepBuilderAPI*`, etc., or—under `--forbid-solvespace-srf`—SolveSpace's
#      unverified `SShell::MakeFrom{Boolean,Union,Difference,Intersection,Extrusion,Revolution,HelicalRevolution}Of`
#      C++ symbols) appears anywhere in `.symtab`.
#   4. ANY required kernel-verified `leanqbe_brep_*` (or `leanqbe_slvs2_*`) family
#      is absent from defined text symbols (`T`, `t`, `W`; never weak-undef `w`):
#        - `--v1b-only`: 9 B-Rep families (+ SLVS2: 122 syms, without: 116)
#        - `--expect-v5c` (default): 12 B-Rep families (+ SLVS2: 175 syms, without: 169)
#        - `--expect-v5d`: all 27 B-Rep families incl. `vkssi`, `qcsg`, `atotal`,
#          `vkab`, `vkax`, `vkcb`, `vkce`, `vkst` (6), `vkcad3d` (22 exports),
#          `vkfillet` v2 (17), `vkhlr` v2 (19), `stepv3`, `stepimp`, `nurbs`,
#          `ffp`, `hxs` (5), `shoff` (6) (+ SLVS2: 335 syms, without: 329).
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  check_strict_verified_only.sh <binary_path> [--expect-v5d|--expect-v5c|--v1b-only] [--expect-min-verified-syms N] [--allow-no-slvs2] [--forbid-solvespace-srf] [--allow-shared-lib]
EOF
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

BIN=""
MIN_VERIFIED=""
REQUIRE_SLVS2=1
REQUIRE_V5C=1
REQUIRE_V5D=0
FORBID_SLVS_SRF=0
ALLOW_SHARED_LIB=0

while [ $# -gt 0 ]; do
  case "$1" in
    --expect-v5d)
      REQUIRE_V5D=1
      REQUIRE_V5C=1
      shift
      ;;
    --expect-v5c)
      REQUIRE_V5D=0
      REQUIRE_V5C=1
      shift
      ;;
    --v1b-only)
      REQUIRE_V5D=0
      REQUIRE_V5C=0
      shift
      ;;
    --forbid-solvespace-srf)
      FORBID_SLVS_SRF=1
      shift
      ;;
    --allow-shared-lib)
      ALLOW_SHARED_LIB=1
      shift
      ;;
    --expect-min-verified-syms)
      if [ $# -lt 2 ]; then
        echo "Error: --expect-min-verified-syms requires an integer argument" >&2
        exit 2
      fi
      if ! printf '%s' "$2" | grep -Eq '^[0-9]+$'; then
        echo "Error: --expect-min-verified-syms must be a non-negative integer (got '$2')" >&2
        exit 2
      fi
      MIN_VERIFIED="$2"
      shift 2
      ;;
    --allow-no-slvs2)
      REQUIRE_SLVS2=0
      shift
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
  if [ "$REQUIRE_V5D" -eq 1 ]; then
    if [ "$REQUIRE_SLVS2" -eq 1 ]; then
      MIN_VERIFIED=335
    else
      MIN_VERIFIED=329
    fi
  elif [ "$REQUIRE_V5C" -eq 1 ]; then
    if [ "$REQUIRE_SLVS2" -eq 1 ]; then
      MIN_VERIFIED=175
    else
      MIN_VERIFIED=169
    fi
  else
    if [ "$REQUIRE_SLVS2" -eq 1 ]; then
      MIN_VERIFIED=122
    else
      MIN_VERIFIED=116
    fi
  fi
fi

for tool in ldd readelf nm awk grep; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "Error: required audit tool '$tool' not found in PATH" >&2
    exit 2
  fi
done

# 1. Require a linked ELF EXEC or DYN image (reject `.a` archives, `.o`, non-ELF).
#    Unless `--allow-shared-lib` is set, require an executable (`ET_EXEC` or PIE `ET_DYN` with PT_INTERP / PIE).
ELF_HDR="$(readelf -h "$BIN" 2>/dev/null || true)"
ELF_TYPE="$(printf '%s\n' "$ELF_HDR" | awk '/^[[:space:]]*Type:/ { print $2; exit }')"
if [ "$ELF_TYPE" != "EXEC" ] && [ "$ELF_TYPE" != "DYN" ]; then
  echo "FAIL: $BIN is not an ELF EXEC/DYN image (rejecting archives/objects/non-ELF)" >&2
  exit 1
fi
if [ "$ELF_TYPE" = "DYN" ] && [ "$ALLOW_SHARED_LIB" -eq 0 ]; then
  HAS_INTERP="$( (readelf -l "$BIN" 2>/dev/null || true) | grep -Ec '^[[:space:]]*INTERP[[:space:]]' || true )"
  HAS_PIE="$( (readelf -d "$BIN" 2>/dev/null || true) | grep -Ec '\(FLAGS_1\).*\bPIE\b' || true )"
  if [ "$HAS_INTERP" -eq 0 ] && [ "$HAS_PIE" -eq 0 ]; then
    echo "FAIL: $BIN is a shared library (ELF DYN without PT_INTERP/PIE); pass --allow-shared-lib to audit .so images" >&2
    exit 1
  fi
fi

FAIL=0

# 2. Check dynamic library dependencies via both ldd and readelf -d.
LDD_OCCT="$( (ldd "$BIN" 2>/dev/null || true) | grep -Ei '(libTK|libocct)' || true )"
ELF_OCCT="$( (readelf -d "$BIN" 2>/dev/null || true) | grep -E '\(NEEDED\)' | grep -Ei '(libTK|libocct)' || true )"

OCCT_COUNT=0
if [ -n "$LDD_OCCT" ]; then
  OCCT_COUNT=$((OCCT_COUNT + $(printf '%s\n' "$LDD_OCCT" | wc -l)))
fi
if [ -n "$ELF_OCCT" ]; then
  OCCT_COUNT=$((OCCT_COUNT + $(printf '%s\n' "$ELF_OCCT" | wc -l)))
fi

if [ "$OCCT_COUNT" -ne 0 ]; then
  echo "FAIL: OpenCASCADE dynamic libraries detected in $BIN:" >&2
  [ -n "$LDD_OCCT" ] && printf '  [ldd] %s\n' "$LDD_OCCT" >&2
  [ -n "$ELF_OCCT" ] && printf '  [elf] %s\n' "$ELF_OCCT" >&2
  FAIL=1
fi

# 3. Require non-empty full `.symtab` via `nm -C` (no `nm -D` fallback; stripped binaries fail closed).
NM_ALL="$(nm -C "$BIN" 2>/dev/null || true)"
if [ -z "$NM_ALL" ]; then
  echo "FAIL: missing or empty .symtab in $BIN (stripped binaries cannot be audited)" >&2
  exit 1
fi

# Strictly parse nm rows:
#   - Defined symbols: `<hex_addr> <type> <name...>`
#   - Undefined symbols: `<type U/w/v> <name...>`
SYM_NAMES="$(printf '%s\n' "$NM_ALL" | awk '
  $1 ~ /^[0-9a-fA-F]+$/ && NF >= 3 { $1=""; $2=""; sub(/^  */, ""); print; next }
  ($1 == "U" || $1 == "w" || $1 == "v") && NF >= 2 { $1=""; sub(/^  */, ""); print; next }
')"
# Defined text symbols ONLY (T, t, W — NEVER undefined weak "w"!).
DEF_TEXT_SYMS="$(printf '%s\n' "$NM_ALL" | awk '
  $1 ~ /^[0-9a-fA-F]+$/ && ($2 == "T" || $2 == "t" || $2 == "W") && NF >= 3 {
    $1=""; $2=""; sub(/^  */, ""); print
  }
')"

if [ -z "$SYM_NAMES" ] || [ -z "$DEF_TEXT_SYMS" ]; then
  echo "FAIL: parsed zero symbols from $BIN" >&2
  exit 1
fi

# 4. Blanket ban on unverified C11 B-Rep symbols, optional freeform certified plugin
#    (`libbrep_freeform_certified.a`), legacy SolidModelVerified, and static OCCT C++ APIs.
#    Exclude ONLY verified strict assembly image base labels `^brep_[a-z0-9_]+_img_base$`
#    (while still rejecting `brep_bezier_cert_img_base` from `libbrep_freeform_certified.a`).
FORBIDDEN_BREP_REGEX='^(brep_|c11_)|SolidModelVerified|brep_freeform_|brep_hlr_|brep_minkowski_|brep_exact_core|^leanqbe_brep_(bezier|helix|lathe)_|^brep_bezier_cert_img_base$'
FORBIDDEN_STATIC_OCCT_REGEX='(^|[^A-Za-z0-9_])(TopoDS_|BRepAlgo|BRepPrim|BRepBuilderAPI|BRepOffsetAPI|BRepFilletAPI|BRepTools|STEPControl_|STEPCAFControl_|Standard_Transient|gp_Pnt|gp_Vec|HLRBRep_)'
FORBIDDEN_SLVS_SRF_REGEX='(^|[^A-Za-z0-9_])SShell::MakeFrom(Boolean|Union|Difference|Intersection|Extrusion|Revolution|HelicalRevolution)Of([^A-Za-z0-9_]|$)'

ALLOWED_IMG_BASE_REGEX='^brep_(profile_prod|xform_prod|minkowski_prod|bsp3d|poly_bool_total|dcel2d_cert|vkernel_poly|vkernel_alg|vkernel_curved_ssi|quadric_csg_prod|analytic_total|vkernel_analytic_bool|vkernel_analytic_xform|vkernel_curved_bool|vkernel_curved_eval|vkernel_ssi_trace|vkernel_cad3d|vkernel_hlr|vkernel_fillet|step_export|step_export_v3|step_verify|step_import|nurbs_ssi|freeform_prod|helix_sweep|shell_offset)_img_base$'
BAD_BREP="$(printf '%s\n' "$SYM_NAMES" | grep -Ev "$ALLOWED_IMG_BASE_REGEX" | grep -E "$FORBIDDEN_BREP_REGEX" || true)"
BAD_OCCT="$(printf '%s\n' "$SYM_NAMES" | grep -E "$FORBIDDEN_STATIC_OCCT_REGEX" || true)"
BAD_SLVS_SRF=""
if [ "$FORBID_SLVS_SRF" -eq 1 ]; then
  BAD_SLVS_SRF="$(printf '%s\n' "$SYM_NAMES" | grep -E "$FORBIDDEN_SLVS_SRF_REGEX" || true)"
fi

UNVERIFIED_COUNT=0
if [ -n "$BAD_BREP" ]; then
  UNVERIFIED_COUNT=$((UNVERIFIED_COUNT + $(printf '%s\n' "$BAD_BREP" | wc -l)))
  echo "FAIL: forbidden unverified C11 B-Rep or freeform plugin symbol(s) detected in $BIN:" >&2
  printf '%s\n' "$BAD_BREP" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi
if [ -n "$BAD_OCCT" ]; then
  OCCT_STATIC_COUNT="$(printf '%s\n' "$BAD_OCCT" | wc -l)"
  OCCT_COUNT=$((OCCT_COUNT + OCCT_STATIC_COUNT))
  echo "FAIL: static OpenCASCADE symbol(s) detected in $BIN ($OCCT_STATIC_COUNT):" >&2
  printf '%s\n' "$BAD_OCCT" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi
SLVS_SRF_COUNT=0
if [ -n "$BAD_SLVS_SRF" ]; then
  SLVS_SRF_COUNT="$(printf '%s\n' "$BAD_SLVS_SRF" | wc -l)"
  UNVERIFIED_COUNT=$((UNVERIFIED_COUNT + SLVS_SRF_COUNT))
  echo "FAIL: forbidden unverified SolveSpace SShell NURBS producer symbol(s) detected in $BIN ($SLVS_SRF_COUNT):" >&2
  printf '%s\n' "$BAD_SLVS_SRF" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi

# 5. Require every Stage V1b (+ V5c + V5d) verified kernel symbol family in defined text symbols.
REQUIRED_FAMILIES=(
  "leanqbe_brep_vk_"
  "leanqbe_brep_prof_"
  "leanqbe_brep_xform_"
  "leanqbe_brep_minkp_"
  "leanqbe_brep_bsp3d_"
  "leanqbe_brep_pbt_"
  "leanqbe_brep_dcel2d_"
  "leanqbe_brep_step_"
  "leanqbe_brep_stepv_"
)
if [ "$REQUIRE_V5C" -eq 1 ]; then
  REQUIRED_FAMILIES+=(
    "leanqbe_brep_vkalg_"
    "leanqbe_brep_vkhlr_"
    "leanqbe_brep_vkfillet_"
  )
fi
if [ "$REQUIRE_V5D" -eq 1 ]; then
  REQUIRED_FAMILIES+=(
    "leanqbe_brep_vkssi_"
    "leanqbe_brep_qcsg_"
    "leanqbe_brep_atotal_"
    "leanqbe_brep_vkab_"
    "leanqbe_brep_vkax_"
    "leanqbe_brep_vkcb_"
    "leanqbe_brep_vkce_"
    "leanqbe_brep_vkst_"
    "leanqbe_brep_vkcad3d_"
    "leanqbe_brep_stepv3_"
    "leanqbe_brep_stepimp_"
    "leanqbe_brep_nurbs_"
    "leanqbe_brep_ffp_"
    "leanqbe_brep_hxs_"
    "leanqbe_brep_shoff_"
  )
fi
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
echo "UNVERIFIED_BREP_SYMS=$UNVERIFIED_COUNT"
if [ "$FORBID_SLVS_SRF" -eq 1 ]; then
  echo "SOLVESPACE_SRF_SYMS=$SLVS_SRF_COUNT"
fi
echo "VERIFIED_LEANQBE_BREP_SYMS=$VERIFIED_BREP_SYMS"
echo "VERIFIED_LEANQBE_SLVS2_SYMS=$VERIFIED_SLVS2_SYMS"
echo "VERIFIED_LEANQBE_SYMS=$VERIFIED_TOTAL"

if [ "$FAIL" -ne 0 ]; then
  echo "STRICT_VERIFIED_ONLY_AUDIT: FAIL"
  exit 1
fi

echo "STRICT_VERIFIED_ONLY_AUDIT: PASS"
