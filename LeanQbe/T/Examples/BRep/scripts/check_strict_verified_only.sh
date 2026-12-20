#!/usr/bin/env bash
# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache-2.0 license as described in the file LICENSE.
#
# Automated CI binary enforcement audit for Stage V1b `-DBREP_STRICT_VERIFIED_ONLY`
# binaries (Dune 3D GUI, strict `.d3ddoc` E2E test binary, standalone strict tests).
#
# Fails closed (non-zero exit) if:
#   1. ANY OpenCASCADE library (`libTK*`, `libocct*`) appears in `ldd` or `readelf -d`.
#   2. ANY unverified C11 B-Rep producer/core symbol (`brep_boolean_exec`,
#      `brep_cert_check`, `brep_point_in_solid`, `brep_export_step_ap214`,
#      `brep_profiles_*`, `brep_minkowski_*`, `brep_freeform_*`, `brep_hlr_*`,
#      `brep_make_box_*`, `brep_shell_finalize`, `brep_exact_core`, `c11_xform_*`,
#      `c11_minkp_*`, or `SolidModelVerified::`) appears in the binary symbol table.
#   3. ANY required kernel-verified `leanqbe_brep_*` (or `leanqbe_slvs2_*`) family
#      is absent from the binary's defined text symbols.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  check_strict_verified_only.sh <binary_path> [--expect-min-verified-syms N] [--allow-no-slvs2]
EOF
}

if [ $# -lt 1 ]; then
  usage >&2
  exit 2
fi

BIN=""
MIN_VERIFIED=""
REQUIRE_SLVS2=1

while [ $# -gt 0 ]; do
  case "$1" in
    --expect-min-verified-syms)
      if [ $# -lt 2 ]; then
        echo "Error: --expect-min-verified-syms requires an integer argument" >&2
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
  if [ "$REQUIRE_SLVS2" -eq 1 ]; then
    MIN_VERIFIED=50
  else
    MIN_VERIFIED=40
  fi
fi

for tool in ldd readelf nm; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "Error: required audit tool '$tool' not found in PATH" >&2
    exit 2
  fi
done

FAIL=0

# 1. Check dynamic library dependencies via both ldd and readelf -d.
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
  echo "FAIL: OpenCASCADE libraries detected in $BIN:" >&2
  [ -n "$LDD_OCCT" ] && printf '  [ldd] %s\n' "$LDD_OCCT" >&2
  [ -n "$ELF_OCCT" ] && printf '  [elf] %s\n' "$ELF_OCCT" >&2
  FAIL=1
fi

# 2. Extract symbol table (full nm -C; fall back to dynamic if stripped).
NM_ALL="$(nm -C "$BIN" 2>/dev/null || nm -D -C "$BIN" 2>/dev/null || true)"
if [ -z "$NM_ALL" ]; then
  echo "FAIL: unable to read symbol table from $BIN via nm" >&2
  exit 1
fi

# Strip addresses and type letters -> extract raw symbol names on column 3+
# Format of `nm -C`: `<addr> <type> <name>` or `                 U <name>`
SYM_NAMES="$(printf '%s\n' "$NM_ALL" | awk '{ if (NF >= 3) { $1=""; $2=""; sub(/^  */, ""); print } else if (NF == 2) { print $2 } }')"
DEF_TEXT_SYMS="$(printf '%s\n' "$NM_ALL" | awk 'NF >= 3 && ($2 == "T" || $2 == "t" || $2 == "W" || $2 == "w") { $1=""; $2=""; sub(/^  */, ""); print }')"

# 3. Forbid ANY unverified C11 B-Rep producer/core symbol anywhere in the binary
# (exclude local verified `.S` base labels `brep_*_img_base` emitted by Emit*Asm.lean).
FORBIDDEN_REGEX='^(brep_boolean_exec|brep_cert_check|brep_point_in_solid|brep_export_step_ap214|brep_export_step_ap242|brep_export_step|brep_export_mesh|brep_make_box_|brep_make_extrude_|brep_make_cyl_|brep_make_sphere_|brep_make_torus_|brep_make_cone_|brep_make_revolve_profile_|brep_make_linear_array_|brep_make_polar_array_|brep_make_mirror_plane_|brep_shell_finalize|brep_shell_free|brep_shell_transform_|brep_ctx_init|brep_witness_init|brep_profiles_|brep_prof_seg_|brep_prof_loop_|brep_minkowski_|brep_chamfer_edges|brep_fillet_edges|brep_freeform_|brep_pipe_sweep_|brep_loft_profiles_|brep_hlr_|brep_exact_core|c11_xform_|c11_minkp_|dune3d::SolidModelVerified::)'

BAD_SYMS="$(printf '%s\n' "$SYM_NAMES" | grep -Ev '^brep_[a-z0-9_]+_img_base$' | grep -E "$FORBIDDEN_REGEX" || true)"
UNVERIFIED_COUNT=0
if [ -n "$BAD_SYMS" ]; then
  UNVERIFIED_COUNT="$(printf '%s\n' "$BAD_SYMS" | wc -l)"
  echo "FAIL: forbidden unverified C11 B-Rep symbol(s) detected in $BIN ($UNVERIFIED_COUNT):" >&2
  printf '%s\n' "$BAD_SYMS" | head -n 30 | sed 's/^/  /' >&2
  FAIL=1
fi

# 4. Require every Stage V1b verified kernel symbol family in defined text symbols.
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

VERIFIED_BREP_SYMS="$(printf '%s\n' "$DEF_TEXT_SYMS" | grep -c '^leanqbe_brep_' || true)"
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
