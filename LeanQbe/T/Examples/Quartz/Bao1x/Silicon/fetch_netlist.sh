#!/usr/bin/env bash
# Fetch or locate the external Baochip-1x taped-out gate-level netlist (`vex-redacted-clean.v`)
# and verify its pinned SHA-256 digest against `CellLibAudit.sha256_vexRedactedClean`.
#
# Note: All Lean modules under `LeanQbe/T/Examples/Quartz/Bao1x/` (and default targets of
# `Bao1x/Netlist/`) compile via `lake build` WITHOUT this netlist present on disk. Only building
# the opt-in live whole-chip theorem (`cd LeanQbe/T/Examples/Quartz/Bao1x/Netlist && ./check.sh`
# or `lake build LiveWholeChip`) reads it and verifies its SHA-256 in pure Lean (fail-closed).
#
# Usage:
#   BAOCHIP_NETLIST_URL="https://..." ./fetch_netlist.sh [DEST_DIR]
#   # or copy from a local path:
#   BAOCHIP_NETLIST_SRC="/path/to/vex-redacted-clean.v" ./fetch_netlist.sh [DEST_DIR]
set -euo pipefail

EXPECTED_SHA256="b04ba39c68267ed62adac10115cab848eff5302e3b9e0e75ba7295a0416c801b"
DEST_DIR="${1:-${BAOCHIP_NETLIST_DIR:-/tmp/bao1x_netlist}}"
DEST_FILE="${DEST_DIR}/vex-redacted-clean.v"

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
elif [ -n "${BAOCHIP_NETLIST_URL:-}" ]; then
  if command -v curl >/dev/null 2>&1; then
    curl -fSL "${BAOCHIP_NETLIST_URL}" -o "${DEST_FILE}"
  elif command -v wget >/dev/null 2>&1; then
    wget -O "${DEST_FILE}" "${BAOCHIP_NETLIST_URL}"
  else
    echo "ERROR: neither curl nor wget found to fetch BAOCHIP_NETLIST_URL." >&2
    exit 1
  fi
else
  echo "ERROR: set BAOCHIP_NETLIST_URL or BAOCHIP_NETLIST_SRC to fetch vex-redacted-clean.v." >&2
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
