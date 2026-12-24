#!/usr/bin/env bash
# Fetch or locate the public Baochip-1x BIO gate-level netlist (`bio-labeled-redacted.v`)
# and its four companion Verilog files from `baochip/bio-sim` (branch `netlist`,
# commit `32150da23303706d1ef943f08e6ef62a278ff9c2`, Apache-2.0) and verify all five
# pinned SHA-256 digests against `BioArtifacts.allBioArtifactPins`.
#
# Note: All Tier-0 Lean modules under `LeanQbe/T/Examples/Quartz/Bao1x/Bio/` and all
# default targets in `tier1/` compile via `lake build` WITHOUT these files on disk.
# Only opt-in live Tier-1 targets (`bio_census`, `bio_cell_audit`, `bio_live_leaf_cec`,
# `bio_live_batch2_cec`, `bio_live_whole_block_cec`, `Bao1xBioLiveLeafThm`,
# `Bao1xBioMulAriscaLive`, `Bao1xBioLiveWholeBlock`) read them and verify their pinned
# SHA-256 digests fail-closed.
#
# Usage:
#   ./fetch_bio_netlist.sh [DEST_DIR]
#   # or copy from a local directory:
#   BAOCHIP_BIO_NETLIST_SRC_DIR="/path/to/bio-sim/rtl" ./fetch_bio_netlist.sh [DEST_DIR]
#   # or override the base URL:
#   BAOCHIP_BIO_NETLIST_BASE_URL="https://..." ./fetch_bio_netlist.sh [DEST_DIR]
set -euo pipefail

COMMIT="32150da23303706d1ef943f08e6ef62a278ff9c2"
DEFAULT_BASE_URL="https://raw.githubusercontent.com/baochip/bio-sim/${COMMIT}/rtl"
BASE_URL="${BAOCHIP_BIO_NETLIST_BASE_URL:-${DEFAULT_BASE_URL}}"
DEST_DIR="${1:-${BAOCHIP_BIO_NETLIST_DIR:-/tmp/bao1x_bio_netlist}}"

mkdir -p "${DEST_DIR}"

fetch_one() {
  local name="$1"
  local expected_sha="$2"
  local dest_file="${DEST_DIR}/${name}"

  if [ -f "${dest_file}" ]; then
    local actual
    actual="$(sha256sum "${dest_file}" | awk '{print $1}')"
    if [ "${actual}" = "${expected_sha}" ]; then
      echo "OK: ${dest_file} already present and matches pinned SHA-256 (${expected_sha})."
      return 0
    fi
    echo "WARNING: existing ${dest_file} has SHA-256 ${actual} != ${expected_sha}; re-fetching." >&2
  fi

  if [ -n "${BAOCHIP_BIO_NETLIST_SRC_DIR:-}" ] && [ -f "${BAOCHIP_BIO_NETLIST_SRC_DIR}/${name}" ]; then
    cp -f "${BAOCHIP_BIO_NETLIST_SRC_DIR}/${name}" "${dest_file}"
  else
    local url="${BASE_URL}/${name}"
    if command -v curl >/dev/null 2>&1; then
      curl -fSL "${url}" -o "${dest_file}"
    elif command -v wget >/dev/null 2>&1; then
      wget -O "${dest_file}" "${url}"
    else
      echo "ERROR: neither curl nor wget found to fetch ${url}." >&2
      exit 1
    fi
  fi

  local actual
  actual="$(sha256sum "${dest_file}" | awk '{print $1}')"
  if [ "${actual}" != "${expected_sha}" ]; then
    rm -f "${dest_file}"
    echo "ERROR: SHA-256 mismatch for ${name}: got ${actual}, expected ${expected_sha}" >&2
    exit 1
  fi
  echo "VERIFIED: ${dest_file} matches pinned SHA-256 (${expected_sha})."
}

fetch_one "bio-labeled-redacted.v" \
  "8c50c892313ad792b16270250478fd12828018a61ac608c5a70a52167a01c483"
fetch_one "stdcells_rtl.v" \
  "652d02b7e98376548dd9667f84f8e8db67ab172d66d1fbc15d7187b990458531"
fetch_one "mbdff.v" \
  "a112c50daf1200892447ef9d132be9ebb1ec6acab0b13642d13575e97b4c4cff"
fetch_one "oss_replacements.v" \
  "215393d6693735afe1697259da5d76aeb09ba663c430835f46ebcfb2725c9699"
fetch_one "bio_bdma_netlist_wrapper.v" \
  "b93c4155473c00a7a78b31e61a575518deaf2e1d20aae5fd09ab40cb76bde28c"

echo "export BAOCHIP_BIO_NETLIST_DIR=\"${DEST_DIR}\""
