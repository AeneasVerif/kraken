#!/usr/bin/env bash
# Deterministic out-of-repo SMT oracle fetcher (z3, cvc5, bitwuzla) with SHA-256 verification.
set -euo pipefail

DEFAULT_DEST="${SUNDANCE_ORACLES_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/sundance_oracles}"
DEST="$DEFAULT_DEST"
SOLVERS="z3,cvc5,bitwuzla"
DRY_RUN=0
CHECK_ONLY=0
OFFLINE=0
FORCE=0
CHECKSUM_FILE=""

Z3_VERSION="4.13.4"
CVC5_VERSION="1.2.1"
BITWUZLA_VERSION="0.7.0"

usage() {
  cat <<'EOF'
Usage: scripts/sundance/fetch_oracles.sh [options]

Options:
  --dest <dir>            Target out-of-repo directory (default: $SUNDANCE_ORACLES_DIR or ~/.cache/sundance_oracles)
  --solvers <csv>         Comma-separated subset of: z3,cvc5,bitwuzla
  --checksums <file>      Optional pinned SHA-256 file (sha256  filename lines)
  --check                 Verify installed binaries & print JSON summary without downloading
  --dry-run               Print pinned release plan and target paths without downloading
  --offline               Refuse network downloads; validate existing binaries only
  --force                 Re-download even if binary already exists
  -h, --help              Show this help
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --dest)
      [ "$#" -ge 2 ] || { echo "Missing --dest value" >&2; exit 2; }
      DEST="$2"
      shift 2
      ;;
    --solvers)
      [ "$#" -ge 2 ] || { echo "Missing --solvers value" >&2; exit 2; }
      SOLVERS="$2"
      shift 2
      ;;
    --checksums)
      [ "$#" -ge 2 ] || { echo "Missing --checksums value" >&2; exit 2; }
      CHECKSUM_FILE="$2"
      shift 2
      ;;
    --check)
      CHECK_ONLY=1
      shift
      ;;
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --offline)
      OFFLINE=1
      shift
      ;;
    --force)
      FORCE=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

HOST_ARCH="$(uname -m)"
case "$HOST_ARCH" in
  x86_64|amd64) ARCH_TAG="x86_64"; Z3_ARCH="x64-glibc-2.35"; CVC5_ARCH="x86_64"; BW_ARCH="x86_64" ;;
  aarch64|arm64) ARCH_TAG="aarch64"; Z3_ARCH="arm64-glibc-2.34"; CVC5_ARCH="arm64"; BW_ARCH="arm64" ;;
  *)
    echo "Unsupported host architecture: $HOST_ARCH" >&2
    exit 1
    ;;
esac

oracle_url() {
  case "$1" in
    z3)
      echo "https://github.com/Z3Prover/z3/releases/download/z3-${Z3_VERSION}/z3-${Z3_VERSION}-${Z3_ARCH}.zip"
      ;;
    cvc5)
      echo "https://github.com/cvc5/cvc5/releases/download/cvc5-${CVC5_VERSION}/cvc5-Linux-${CVC5_ARCH}-static.zip"
      ;;
    bitwuzla)
      echo "https://github.com/bitwuzla/bitwuzla/releases/download/${BITWUZLA_VERSION}/bitwuzla-linux-${BW_ARCH}-static.tar.gz"
      ;;
    *)
      echo "Unknown solver '$1'" >&2
      return 2
      ;;
  esac
}

oracle_version() {
  case "$1" in
    z3) echo "$Z3_VERSION" ;;
    cvc5) echo "$CVC5_VERSION" ;;
    bitwuzla) echo "$BITWUZLA_VERSION" ;;
    *) return 2 ;;
  esac
}

oracle_expected_sha() {
  local name="$1"
  local env_key
  env_key="SUNDANCE_ORACLE_SHA256_$(printf '%s' "$name" | tr '[:lower:]' '[:upper:]')"
  if [ -n "${!env_key:-}" ]; then
    printf '%s\n' "${!env_key}"
    return 0
  fi
  if [ -n "$CHECKSUM_FILE" ] && [ -f "$CHECKSUM_FILE" ]; then
    awk -v tgt="$name" '$2 == tgt || $2 ~ ("/" tgt "$") {print $1; exit}' "$CHECKSUM_FILE"
    return 0
  fi
  return 0
}

check_installed() {
  local bin_dir="$DEST/bin"
  local IFS=','
  local s
  local first=1
  printf '{"dest":"%s","arch":"%s","solvers":{' "$DEST" "$ARCH_TAG"
  for s in $SOLVERS; do
    local p="$bin_dir/$s"
    local found=0
    local sha=""
    if [ -x "$p" ]; then
      found=1
      sha="$(sha256sum "$p" | awk '{print $1}')"
    elif command -v "$s" >/dev/null 2>&1; then
      p="$(command -v "$s")"
      found=1
      sha="$(sha256sum "$p" | awk '{print $1}')"
    else
      p=""
    fi
    [ "$first" -eq 1 ] || printf ','
    first=0
    printf '"%s":{"version":"%s","installed":%s,"path":"%s","sha256":"%s"}' \
      "$s" "$(oracle_version "$s")" "$([ "$found" -eq 1 ] && echo true || echo false)" "$p" "$sha"
  done
  printf '}}\n'
}

if [ "$CHECK_ONLY" -eq 1 ]; then
  check_installed
  exit 0
fi

if [ "$DRY_RUN" -eq 1 ]; then
  IFS=','
  for s in $SOLVERS; do
    echo "solver=$s version=$(oracle_version "$s") arch=$ARCH_TAG dest=$DEST/bin/$s url=$(oracle_url "$s")"
  done
  exit 0
fi

# Guard against accidentally writing downloaded binaries inside a git repository.
if git -C "$(dirname "$DEST")" rev-parse --show-toplevel >/dev/null 2>&1; then
  TOP="$(git -C "$(dirname "$DEST")" rev-parse --show-toplevel)"
  case "$DEST" in
    "$TOP"*)
      echo "ERROR: fetch_oracles.sh refuses to write binaries inside git repo ($TOP): $DEST" >&2
      exit 2
      ;;
  esac
fi

if [ "$OFFLINE" -eq 1 ]; then
  check_installed
  exit 0
fi

mkdir -p "$DEST/bin" "$DEST/archives"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/sundance_oracles.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

IFS=','
for s in $SOLVERS; do
  bin_path="$DEST/bin/$s"
  if [ "$FORCE" -eq 0 ] && [ -x "$bin_path" ]; then
    echo "[$s] already present at $bin_path (sha256=$(sha256sum "$bin_path" | awk '{print $1}'))"
    continue
  fi
  url="$(oracle_url "$s")"
  archive="$DEST/archives/$(basename "$url")"
  echo "[$s] fetching $url ..."
  curl -fsSL --retry 3 -o "$archive" "$url"
  actual_sha="$(sha256sum "$archive" | awk '{print $1}')"
  exp_sha="$(oracle_expected_sha "$s")"
  if [ -n "$exp_sha" ] && [ "$actual_sha" != "$exp_sha" ]; then
    echo "ERROR: SHA-256 mismatch for $s: got $actual_sha, expected $exp_sha" >&2
    rm -f "$archive"
    exit 1
  fi
  ext_dir="$TMP_DIR/$s"
  mkdir -p "$ext_dir"
  case "$archive" in
    *.zip) unzip -q "$archive" -d "$ext_dir" ;;
    *.tar.gz|*.tgz) tar -xzf "$archive" -C "$ext_dir" ;;
    *) echo "Unsupported archive format: $archive" >&2; exit 1 ;;
  esac
  found_bin="$(find "$ext_dir" -type f -name "$s" | head -n 1 || true)"
  if [ -z "$found_bin" ]; then
    echo "ERROR: could not find '$s' binary inside $archive" >&2
    exit 1
  fi
  install -m 0755 "$found_bin" "$bin_path"
  echo "[$s] installed $bin_path (archive_sha256=$actual_sha)"
done

check_installed > "$DEST/VERSIONS.json"
echo "Oracle binaries ready in $DEST/bin"
