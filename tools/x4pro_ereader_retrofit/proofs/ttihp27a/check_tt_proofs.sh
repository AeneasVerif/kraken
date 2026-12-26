#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_FILE="$SCRIPT_DIR/Ttihp27aX4ProDriversProof.lean"
LOG_FILE="$SCRIPT_DIR/tt_proof_check.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
PREBUILT_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438/.lake/build/lib/lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
mkdir -p "$OLEAN_DIR"

echo "=== TTIHP27a (tt_um_tv0bio_harvard) X4 Pro Companion Driver Lean 4 Verification ===" | tee "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $PREBUILT_OLEAN_PATH (READ-ONLY)" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Static hygiene audit (strip Lean comments, then forbid sorry/admit/native_decide/bv_decide/axiom)
python3 - "$PROOF_FILE" <<'PY'
import re, sys
src = open(sys.argv[1]).read()
# Strip nested /- ... -/ block comments and -- line comments
out, i, n, depth = [], 0, len(src), 0
while i < n:
    if depth == 0 and src[i:i+2] == '--':
        while i < n and src[i] != '\n':
            i += 1
    elif src[i:i+2] == '/-':
        depth += 1
        i += 2
    elif depth > 0 and src[i:i+2] == '-/':
        depth -= 1
        i += 2
    elif depth == 0:
        out.append(src[i])
        i += 1
    else:
        if src[i] == '\n':
            out.append('\n')
        i += 1
clean = ''.join(out)
hits = []
for lineno, line in enumerate(clean.splitlines(), 1):
    # Allow `#print axioms` commands, forbid `axiom` declarations and forbidden tactics
    if re.search(r'^\s*#print\s+axioms\b', line):
        continue
    if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom)\b', line):
        hits.append(f"{lineno}: {line}")
if hits:
    print("ERROR: Disallowed proof keyword found in Lean code:\n" + "\n".join(hits))
    sys.exit(1)
PY
echo "[PASS] Static hygiene audit: 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms." | tee -a "$LOG_FILE"

# Bounded real Lean 4 kernel execution
START_TS="$(date +%s)"
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_OUT"' EXIT

systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% \
  env LEAN_PATH="$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/Ttihp27aX4ProDriversProof.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
RC=$?
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"

cat "$TMP_OUT" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"
echo "Lean exit code: $RC (elapsed: ${ELAPSED}s)" | tee -a "$LOG_FILE"

if [ "$RC" -ne 0 ]; then
  echo "[FAIL] Lean 4 kernel check exited with code $RC" | tee -a "$LOG_FILE"
  exit "$RC"
fi

# Verify zero warnings / zero errors / zero sorryAx / zero non-std3 axioms
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"
REPORTED_CNT="$(grep -c "^'Ttihp27aX4ProDriversProof\." "$TMP_OUT")"

echo "[PASS] Warnings: 0 | Errors: 0 | Non-std3 axioms: 0" | tee -a "$LOG_FILE"
echo "[PASS] #assert_std3 count: $ASSERT_CNT | #print axioms count: $AXIOM_CNT | Verified axioms lines: $REPORTED_CNT" | tee -a "$LOG_FILE"

if [ "$ASSERT_CNT" -ne "$AXIOM_CNT" ] || [ "$AXIOM_CNT" -ne "$REPORTED_CNT" ]; then
  echo "[FAIL] Mismatch between #assert_std3 ($ASSERT_CNT), #print axioms ($AXIOM_CNT), and kernel output ($REPORTED_CNT)!" | tee -a "$LOG_FILE"
  exit 1
fi

echo "=== ALL $REPORTED_CNT PUBLIC THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
