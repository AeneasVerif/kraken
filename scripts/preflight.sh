#!/usr/bin/env bash
# <2s local pre-flight gate before launching any `lake build` or posting `[done]`.
# Usage: scripts/preflight.sh [--kissat] [BASE_REF]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
RUN_KISSAT=0
BASE="HEAD~1"
BASE_SET=0

while [ $# -gt 0 ]; do
  case "$1" in
    --kissat)
      RUN_KISSAT=1
      shift
      ;;
    -h|--help)
      echo "Usage: scripts/preflight.sh [--kissat] [BASE_REF]"
      exit 0
      ;;
    *)
      if [ "$BASE_SET" -eq 0 ]; then
        BASE="$1"
        BASE_SET=1
        shift
      else
        echo "ERROR: unexpected argument: $1" >&2
        exit 2
      fi
      ;;
  esac
done

echo "== preflight: 1. whitespace & conflict markers =="
if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
  git diff --check "$BASE"
else
  git diff --check
fi

echo "== preflight: 1b. commit-message #[0-9]+ guard (<1s) =="
if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
  timeout 15 python3 -B - "$BASE" <<'PY'
import re, subprocess, sys
base = sys.argv[1]
pat = re.compile(r"(?:^|[^0-9A-Za-z_])#[0-9]+")
merge_pfx = re.compile(r"^Merge PR #[0-9]+:")
revs = subprocess.check_output(["git", "rev-list", f"{base}..HEAD"], text=True).split()
bad = []
for sha in revs:
    msg = subprocess.check_output(["git", "log", "-n1", "--format=%B", sha], text=True)
    subj, _, rest = msg.partition("\n")
    cleaned_subj = merge_pfx.sub("", subj, count=1)
    for ln_idx, ln in enumerate([cleaned_subj, *rest.splitlines()], 1):
        m = pat.search(ln)
        if m:
            bad.append(f"{sha[:8]}:{ln_idx}: disallowed '{m.group(0).strip()}' in commit message")
if bad:
    print("FAIL: commit message(s) contain #[0-9]+ GitHub auto-link syntax:", file=sys.stderr)
    for b in bad[:20]:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)
PY
fi

echo "== preflight: 2. firewall & strict hub sync (<1s) =="
timeout 30 python3 -B scripts/check_firewall.py --root "$ROOT" --require-isa --data-proof --purity-ref
timeout 30 python3 -B scripts/sync_hubs.py --root "$ROOT" --check --strict

echo "== preflight: 3. changed .lean hygiene (tokens, <2500 LOC, <=450L/decl, <=100c all, tracked imports, @[expose], P0-5) =="
timeout 30 python3 -B scripts/lean_imports.py preflight-hygiene "$BASE" "$ROOT"

# 4. If any Kissat C0 source changed, run <1s C99 extract + clang syntax/warning check!
kissat_c0_changed="$({
  if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
    git diff --name-only --diff-filter=ACMR "$BASE" 2>/dev/null || true
  else
    git diff --name-only --diff-filter=ACMR HEAD 2>/dev/null || true
  fi
  git ls-files --others --exclude-standard LeanQbe/T/Examples/Kissat 2>/dev/null || true
} | sort -u \
  | grep -E '^LeanQbe/T/Examples/Kissat/(Src/)?[^/]*\.lean$' \
  | grep -vE '(Proof|Lemmas|Spec|Arena|Inl|Hub|Bridge|Nv|SatSound)[0-9]*\.lean$' || true)"

if [ -n "$kissat_c0_changed" ]; then
  echo "== preflight: 4. Kissat C0-direct C99 syntax & warning fail-fast (<1s) =="
  TMP_C="$(mktemp "${TMPDIR:-/tmp}/preflight-c0.XXXXXX.c")"
  trap 'rm -f "$TMP_C"' EXIT
  TGT="fidelity"
  timeout 30 python3 -B bench/kissat/extract_c0_direct.py --target "$TGT" --out "$TMP_C"
  timeout 30 clang -std=c99 -O2 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
    -Wno-unused-variable -ILeanQbe/T/Frontend/C0 -fsyntax-only "$TMP_C"
  echo "preflight C0-direct ($TGT): OK (c0_sha256=$(sha256sum "$TMP_C" | awk '{print $1}'))"
fi

if [ "$RUN_KISSAT" -eq 1 ]; then
  echo "== preflight: 5. Kissat dual-arch fast preflight gate =="
  bash "$ROOT/scripts/kissat_fast_check.sh"
fi

echo "== preflight: ALL PASSED =="
