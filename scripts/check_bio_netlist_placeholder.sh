#!/usr/bin/env bash
# Fail-closed confidentiality guard for the Baochip-1x BIO netlist placeholder.
# Thin CLI wrapper invoking `scripts/_bio_guard.py` (R103 Part B #4).
#
# Usage: scripts/check_bio_netlist_placeholder.sh [--root <dir>] [--base <ref>] [--all-refs]
#        [--extra-forbidden-digest <bytes>:<sha256hex>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
BASE_REF=""
ALL_REFS=0
EXTRA_DIGESTS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --root) [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --root requires a directory" >&2; exit 2; }; ROOT="$2"; shift 2 ;;
    --root=*) ROOT="${1#--root=}"; [ -n "$ROOT" ] || { echo "ERROR: --root requires a directory" >&2; exit 2; }; shift ;;
    --base) [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --base requires a git ref" >&2; exit 2; }; BASE_REF="$2"; shift 2 ;;
    --base=*) BASE_REF="${1#--base=}"; [ -n "$BASE_REF" ] || { echo "ERROR: --base requires a git ref" >&2; exit 2; }; shift ;;
    --all-refs) ALL_REFS=1; shift ;;
    --extra-forbidden-digest)
      [ $# -ge 2 ] && [ -n "$2" ] || { echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2; exit 2; }
      EXTRA_DIGESTS+=("$2"); shift 2 ;;
    --extra-forbidden-digest=*)
      val="${1#--extra-forbidden-digest=}"
      [ -n "$val" ] || { echo "ERROR: --extra-forbidden-digest requires <bytes>:<sha256hex>" >&2; exit 2; }
      EXTRA_DIGESTS+=("$val"); shift ;;
    -h|--help) sed -n '2,6p' "${BASH_SOURCE[0]}"; exit 0 ;;
    *) echo "ERROR: unexpected argument: $1" >&2; exit 2 ;;
  esac
done

PY_GUARD="$SCRIPT_DIR/_bio_guard.py"
if [ ! -f "$PY_GUARD" ] && [ -f "$ROOT/scripts/_bio_guard.py" ]; then
  PY_GUARD="$ROOT/scripts/_bio_guard.py"
fi
[ -f "$PY_GUARD" ] || { echo "ERROR: missing _bio_guard.py alongside script or under $ROOT/scripts" >&2; exit 2; }

export GIT_OPTIONAL_LOCKS=0
export GIT_NO_REPLACE_OBJECTS=1
exec python3 -B "$PY_GUARD" "$ROOT" "$BASE_REF" "$ALL_REFS" "${BASH_SOURCE[0]}" "$PY_GUARD" ${EXTRA_DIGESTS[@]+"${EXTRA_DIGESTS[@]}"}
