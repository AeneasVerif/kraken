#!/usr/bin/env bash
set -euo pipefail

# Configure repo-local git custom merge driver for pure re-export LeanQbe hub files
# marked `merge=leanqbe-hub` in `.gitattributes`.
#
# Usage:
#   bash scripts/setup_git_merge_drivers.sh [--root <repo>] [--check]

ROOT=""
CHECK_ONLY=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --root)
      ROOT="${2:?missing argument to --root}"
      shift 2
      ;;
    --check)
      CHECK_ONLY=1
      shift
      ;;
    -h|--help)
      echo "Usage: bash scripts/setup_git_merge_drivers.sh [--root <repo>] [--check]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [ -z "$ROOT" ]; then
  ROOT="$(git rev-parse --show-toplevel 2>/dev/null || cd "$(dirname "$0")/.." && pwd)"
fi

DRIVER_NAME="LeanQbe pure re-export barrel/hub 3-way merge driver"
DRIVER_CMD="python3 -B scripts/sync_hubs.py --merge-driver %O %A %B %P"

if [ "$CHECK_ONLY" -eq 1 ]; then
  cur="$(git -C "$ROOT" config --get merge.leanqbe-hub.driver || true)"
  if [ "$cur" = "$DRIVER_CMD" ]; then
    echo "setup_git_merge_drivers --check: OK ($cur)"
    exit 0
  fi
  echo "setup_git_merge_drivers --check: missing or mismatched merge.leanqbe-hub.driver (got: ${cur:-<unset>})" >&2
  exit 1
fi

git -C "$ROOT" config merge.leanqbe-hub.name "$DRIVER_NAME"
git -C "$ROOT" config merge.leanqbe-hub.driver "$DRIVER_CMD"
echo "configured merge.leanqbe-hub.driver in $ROOT: $DRIVER_CMD"
