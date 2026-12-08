#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ANNEAL_REPO="${ANNEAL_REPO:-https://github.com/google/anneal.git}"
ANNEAL_REV="ae688ab6cedded0d482937f2df24f300a2544553"
LOCK_SHA256="1b5bc4f90fe40e230f9f3ef5918c14a760b0460211cf93579f1d7a4572fd760c"
DEST="$DIR/.lake/anneal"
LOCK_FILE="$DEST/trusted/lean/foundation-lock.json"

verify_pin() {
  [ -f "$LOCK_FILE" ] || return 1
  local got_rev got_sha
  got_rev="$(git -C "$DEST" rev-parse HEAD 2>/dev/null || true)"
  got_sha="$(sha256sum "$LOCK_FILE" | awk '{print $1}')"
  [ "$got_rev" = "$ANNEAL_REV" ] && [ "$got_sha" = "$LOCK_SHA256" ]
}

if verify_pin; then
  echo "anneal pin OK: $ANNEAL_REV ($LOCK_SHA256)"
  exit 0
fi

rm -rf "$DEST"
mkdir -p "$(dirname "$DEST")"

if [ -n "${ANNEAL_LOCAL_REPO:-}" ] && [ -d "$ANNEAL_LOCAL_REPO/.git" ]; then
  git clone --no-checkout --filter=blob:none "$ANNEAL_LOCAL_REPO" "$DEST"
  git -C "$DEST" sparse-checkout init --cone
  git -C "$DEST" sparse-checkout set trusted/lean
  git -C "$DEST" checkout --detach "$ANNEAL_REV"
else
  git init -q "$DEST"
  git -C "$DEST" remote add origin "$ANNEAL_REPO"
  git -C "$DEST" sparse-checkout init --cone
  git -C "$DEST" sparse-checkout set trusted/lean
  git -C "$DEST" fetch --depth 1 --filter=blob:none origin "$ANNEAL_REV"
  git -C "$DEST" checkout -q --detach FETCH_HEAD
fi

if ! verify_pin; then
  echo "ERROR: google/anneal pin verification failed at $DEST" >&2
  exit 1
fi

echo "anneal pin fetched & verified: $ANNEAL_REV ($LOCK_SHA256)"
