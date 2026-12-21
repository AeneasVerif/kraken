#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
#
# Automated CI binary enforcement audit for Stage V1b/V5c `-DBREP_STRICT_VERIFIED_ONLY`
# ELF executables and shared objects (Dune 3D GUI, strict `.d3ddoc` E2E test
# binary, and standalone strict host tests).
#
# Fails closed (non-zero exit) if:
#   1. Target is not an unstripped ELF EXEC/DYN image (rejects `.a` archives,
#      `.o` relocatables, or stripped binaries lacking `.symtab`).
#   2. ANY OpenCASCADE dynamic library (`libTK*`, `libocct*`) appears in `ldd`
#      or `readelf -d`.
#   3. ANY unverified C11 B-Rep symbol (`^brep_` except verified strict image
#      base labels `^brep_[a-z0-9_]+_img_base$` excluding `brep_bezier_cert_img_base`,
#      `^c11_`, any substring `SolidModelVerified`, `brep_freeform_`, `brep_hlr_`,
#      `brep_minkowski_`, `brep_exact_core`, `leanqbe_brep_bezier_`, or static
#      OpenCASCADE C++ symbols `TopoDS_*`, `BRepAlgo*`, `BRepPrim*`,
#      `BRepBuilderAPI*`, etc.) appears anywhere in `.symtab`.
#   4. ANY required kernel-verified `leanqbe_brep_*` (or `leanqbe_slvs2_*`) family
#      is absent from defined text symbols (`T`, `t`, `W`; never weak-undef `w`),
#      including Stage V5c families `leanqbe_brep_vkalg_*`, `leanqbe_brep_vkhlr_*`,
#      and `leanqbe_brep_vkfillet_*` (175 verified symbols with SLVS2, 169 without).
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  check_strict_verified_only.sh <binary_path> [--expect-v5c|--v1b-only] [--expect-min-verified-syms N] [--allow-no-slvs2]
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

while [ $# -gt 0 ]; do
  case "$1" in
    --expect-v5c)
      REQUIRE_V5C=1
      shift
      ;;
    --v1b-only)
      REQUIRE_V5C=0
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
  if [ "$REQUIRE_V5C" -eq 1 ]; then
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
ELF_HDR="$(readelf -h "$BIN" 2>/dev/null || true)"
if ! printf '%s\n' "$ELF_HDR" | grep -Eq '^[[:space:]]*Type:[[:space:]]*(EXEC|DYN)[[:space:]]'; then
  echo "FAIL: $BIN is not an ELF EXEC/DYN image (rejecting archives/objects/non-ELF)" >&2
  exit 1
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

BAD_BREP="$(printf '%s\n' "$SYM_NAMES" | grep -Ev '^brep_(profile_prod|xform_prod|minkowski_prod|bsp3d|poly_bool_total|dcel2d_cert|vkernel_poly|vkernel_alg|vkernel_hlr|vkernel_fillet|step_export|step_verify)_img_base$' | grep -E "$FORBIDDEN_BREP_REGEX" || true)"
BAD_OCCT="$(printf '%s\n' "$SYM_NAMES" | grep -E "$FORBIDDEN_STATIC_OCCT_REGEX" || true)"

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

# 5. Require every Stage V1b (+ Stage V5c) verified kernel symbol family in defined text symbols.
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
echo "VERIFIED_LEANQBE_BREP_SYMS=$VERIFIED_BREP_SYMS"
echo "VERIFIED_LEANQBE_SLVS2_SYMS=$VERIFIED_SLVS2_SYMS"
echo "VERIFIED_LEANQBE_SYMS=$VERIFIED_TOTAL"

if [ "$FAIL" -ne 0 ]; then
  echo "STRICT_VERIFIED_ONLY_AUDIT: FAIL"
  exit 1
fi

echo "STRICT_VERIFIED_ONLY_AUDIT: PASS"
