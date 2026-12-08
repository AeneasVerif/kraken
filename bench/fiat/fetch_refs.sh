#!/usr/bin/env bash
# Fetch pinned Fiat-Crypto and OpenSSL perlasm reference baselines into git-ignored bench/fiat/vendor/.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
VENDOR="$DIR/vendor"
FORCE=0

for arg in "$@"; do
  case "$arg" in
    --force) FORCE=1 ;;
    -h|--help)
      echo "Usage: $0 [--force]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

FIAT_URL="https://github.com/mit-plv/fiat-crypto.git"
FIAT_COMMIT="5899c99a657329d6453530345e23d5898f96dcf4"

OSSL_URL="https://github.com/openssl/openssl.git"
OSSL_TAG="openssl-3.6.5"
OSSL_COMMIT="c8bd5a57108599ac650bbae77fcabe3109dab2e8"

mkdir -p "$VENDOR"

fetch_sparse_repo() {
  local name="$1"
  local url="$2"
  local commit="$3"
  shift 3
  local dest="$VENDOR/$name"

  if [ "$FORCE" -eq 0 ] && [ -d "$dest/.git" ]; then
    local cur
    cur="$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)"
    if [ "$cur" = "$commit" ]; then
      echo "[$name] already pinned at $commit"
      return 0
    fi
  fi

  echo "[$name] fetching pinned commit $commit from $url ..."
  rm -rf "$dest"
  mkdir -p "$dest"
  if ! git -C "$dest" init -q; then
    echo "ERROR: git init failed for $name" >&2
    return 1
  fi
  git -C "$dest" remote add origin "$url"
  if ! git -C "$dest" fetch --depth=1 --filter=blob:none origin "$commit"; then
    echo "ERROR: failed to fetch $name ($commit) from $url (network blocked?)" >&2
    rm -rf "$dest"
    return 1
  fi
  git -C "$dest" sparse-checkout init --cone
  git -C "$dest" sparse-checkout set "$@"
  git -C "$dest" checkout -q FETCH_HEAD

  local actual
  actual="$(git -C "$dest" rev-parse HEAD)"
  if [ "$actual" != "$commit" ]; then
    echo "ERROR: $name HEAD mismatch: got $actual, expected $commit" >&2
    return 1
  fi
  echo "[$name] checked out $actual"
}

fetch_sparse_repo "fiat-crypto" "$FIAT_URL" "$FIAT_COMMIT" \
  "fiat-c/src" \
  "fiat-amd64/Readme.md" \
  "fiat-amd64/gentest.py" \
  "fiat-amd64/fiat_curve25519_carry_mul" \
  "fiat-amd64/fiat_curve25519_carry_square" \
  "fiat-amd64/fiat_curve25519_solinas_mul" \
  "fiat-amd64/fiat_curve25519_solinas_square" \
  "fiat-amd64/fiat_p256_mul" \
  "fiat-amd64/fiat_p256_square" \
  "fiat-amd64/fiat_poly1305_carry_mul" \
  "fiat-amd64/fiat_poly1305_carry_square" \
  "fiat-amd64/fiat_secp256k1_dettman_mul" \
  "fiat-amd64/fiat_secp256k1_dettman_square"

fetch_sparse_repo "openssl" "$OSSL_URL" "$OSSL_COMMIT" \
  "crypto/ec/asm" \
  "crypto/perlasm"

cat >"$VENDOR/VERSIONS.json" <<EOF
{
  "fiat_crypto": {
    "url": "$FIAT_URL",
    "commit": "$FIAT_COMMIT"
  },
  "openssl": {
    "url": "$OSSL_URL",
    "tag": "$OSSL_TAG",
    "commit": "$OSSL_COMMIT"
  }
}
EOF

echo "Pinned vendor sources ready in $VENDOR"
