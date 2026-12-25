#!/usr/bin/env bash
# Fetch or locate the external public Baochip-1x taped-out gate-level netlist
# (`vex-labeled-redacted-clean.v`, baochip/vex-sim @ 5ade4340797969f90fcc6d2211759b597eab243e)
# and verify its pinned SHA-256 digest against `CellLibAudit.sha256_vexRedactedClean`.
#
# Note: All Lean modules under `LeanQbe/T/Examples/Quartz/Bao1x/` (and default targets of
# `tier1/Bao1xNetlist/`) compile via `lake build` WITHOUT this netlist present on disk. Only
# building the opt-in live whole-chip target (`Bao1xLiveWholeChip`) reads it and verifies its
# SHA-256 via LeanQbe's verified x86-64 `sha256HashProc` (fail-closed).
#
# Usage:
#   ./fetch_netlist.sh [DEST_DIR]
#   # or override the download URL / copy from a local path:
#   BAOCHIP_NETLIST_URL="https://..." ./fetch_netlist.sh [DEST_DIR]
#   BAOCHIP_NETLIST_SRC="/path/to/vex-labeled-redacted-clean.v" ./fetch_netlist.sh [DEST_DIR]
set -euo pipefail

DEFAULT_URL="https://raw.githubusercontent.com/baochip/vex-sim/5ade4340797969f90fcc6d2211759b597eab243e/lib/netlist/vex-labeled-redacted-clean.v"
EXPECTED_SHA256="384a1f42a40e08994ca3a5c47ac3af6f61cb2f9c9204d11f68ba90de3049ba5b"
DEST_DIR="${1:-${BAOCHIP_NETLIST_DIR:-/tmp/bao1x_netlist}}"
DEST_FILE="${DEST_DIR}/vex-labeled-redacted-clean.v"
FETCH_URL="${BAOCHIP_NETLIST_URL:-${DEFAULT_URL}}"

mkdir -p "${DEST_DIR}"

if [ -f "${DEST_FILE}" ]; then
  ACTUAL="$(sha256sum "${DEST_FILE}" | awk '{print $1}')"
  if [ "${ACTUAL}" = "${EXPECTED_SHA256}" ]; then
    echo "OK: ${DEST_FILE} already present and matches pinned SHA-256 (${EXPECTED_SHA256})."
    echo "export BAOCHIP_NETLIST_DIR="${DEST_DIR}""
    exit 0
  fi
  echo "WARNING: existing ${DEST_FILE} has SHA-256 ${ACTUAL} != ${EXPECTED_SHA256}; re-fetching." >&2
fi

if [ -n "${BAOCHIP_NETLIST_SRC:-}" ] && [ -f "${BAOCHIP_NETLIST_SRC}" ]; then
  cp -f "${BAOCHIP_NETLIST_SRC}" "${DEST_FILE}"
elif [ -n "${FETCH_URL}" ]; then
  if command -v curl >/dev/null 2>&1; then
    curl -fSL "${FETCH_URL}" -o "${DEST_FILE}"
  elif command -v wget >/dev/null 2>&1; then
    wget -O "${DEST_FILE}" "${FETCH_URL}"
  else
    echo "ERROR: neither curl nor wget found to fetch ${FETCH_URL}." >&2
    exit 1
  fi
else
  echo "ERROR: set BAOCHIP_NETLIST_URL or BAOCHIP_NETLIST_SRC to fetch vex-labeled-redacted-clean.v." >&2
  echo "Expected SHA-256: ${EXPECTED_SHA256}" >&2
  exit 1
fi

ACTUAL="$(sha256sum "${DEST_FILE}" | awk '{print $1}')"
if [ "${ACTUAL}" != "${EXPECTED_SHA256}" ]; then
  rm -f "${DEST_FILE}"
  echo "ERROR: SHA-256 mismatch: got ${ACTUAL}, expected ${EXPECTED_SHA256}" >&2
  exit 1
fi

echo "VERIFIED: ${DEST_FILE} matches pinned SHA-256 (${EXPECTED_SHA256})."
echo "export BAOCHIP_NETLIST_DIR="${DEST_DIR}""
