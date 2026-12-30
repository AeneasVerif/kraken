#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
EXTRACTOR="$SCRIPT_DIR/extract_elf_hot_proof.py"
DATA_FILE="$SCRIPT_DIR/Ttihp27aElfHotData.lean"
PROOF_FILE="$SCRIPT_DIR/Ttihp27aX4ProFwClosure.lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
LOG_FILE="$SCRIPT_DIR/tt_closure_check.log"

ELF_PATH="${1:-/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/ttihp27a/build/x4pro_companion_fw.elf}"
LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
PREBUILT_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438/.lake/build/lib/lean"

echo "=== TTIHP27a (tt_um_tv0bio_harvard) Wave-3 ELF-to-RTL Formal Proof Closure ===" | tee "$LOG_FILE"
echo "Source ELF : $ELF_PATH" | tee -a "$LOG_FILE"
echo "Data file  : $DATA_FILE" | tee -a "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $OLEAN_DIR:$PREBUILT_OLEAN_PATH (prebuilt READ-ONLY)" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Step 1: Extract real compiled `.text.hot` from ELF
python3 "$EXTRACTOR" --elf "$ELF_PATH" --out "$DATA_FILE" | tee -a "$LOG_FILE"

# Step 2: Static hygiene audit on BOTH generated data module and proof module
python3 - "$DATA_FILE" "$PROOF_FILE" <<'PY'
import re, sys
for path in sys.argv[1:]:
    src = open(path, encoding="utf-8").read()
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
        if re.search(r'^\s*#print\s+axioms\b', line):
            continue
        if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom)\b', line):
            hits.append(f"{path}:{lineno}: {line}")
    if hits:
        print("ERROR: Disallowed proof keyword found in Lean code:\n" + "\n".join(hits))
        sys.exit(1)
PY
echo "[PASS] Static hygiene audit: 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms." | tee -a "$LOG_FILE"

# Step 3: Bounded Lean 4 compilation of Ttihp27aElfHotData.lean -> .olean
mkdir -p "$OLEAN_DIR"
TMP_DATA_OUT="$(mktemp)"
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_DATA_OUT" "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% \
  env LEAN_PATH="$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/Ttihp27aElfHotData.olean" "$DATA_FILE" > "$TMP_DATA_OUT" 2>&1
RC_DATA=$?
if [ "$RC_DATA" -ne 0 ] || [ -s "$TMP_DATA_OUT" ]; then
  cat "$TMP_DATA_OUT" | tee -a "$LOG_FILE"
  if [ "$RC_DATA" -ne 0 ]; then
    echo "[FAIL] Ttihp27aElfHotData.lean compilation exited with code $RC_DATA" | tee -a "$LOG_FILE"
    exit "$RC_DATA"
  fi
fi

# Step 4: Bounded Lean 4 kernel check of Ttihp27aX4ProFwClosure.lean
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% \
  env LEAN_PATH="$OLEAN_DIR:$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/Ttihp27aX4ProFwClosure.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
RC=$?
set -e
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"

cat "$TMP_OUT" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"
echo "Lean exit code: $RC (elapsed: ${ELAPSED}s)" | tee -a "$LOG_FILE"

if [ "$RC" -ne 0 ]; then
  echo "[FAIL] Lean 4 kernel check exited with code $RC" | tee -a "$LOG_FILE"
  exit "$RC"
fi

# Step 5: Verify zero warnings / zero errors / zero sorryAx / zero non-std3 axioms
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_DATA_OUT" "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"
REPORTED_CNT="$(grep -c "^'Ttihp27aX4ProFwClosure\." "$TMP_OUT")"

echo "[PASS] Warnings: 0 | Errors: 0 | Non-std3 axioms: 0" | tee -a "$LOG_FILE"
echo "[PASS] #assert_std3 count: $ASSERT_CNT | #print axioms count: $AXIOM_CNT | Verified axioms lines: $REPORTED_CNT" | tee -a "$LOG_FILE"

if [ "$ASSERT_CNT" -ne "$AXIOM_CNT" ] || [ "$AXIOM_CNT" -ne "$REPORTED_CNT" ]; then
  echo "[FAIL] Mismatch between #assert_std3 ($ASSERT_CNT), #print axioms ($AXIOM_CNT), and kernel output ($REPORTED_CNT)!" | tee -a "$LOG_FILE"
  exit 1
fi

echo "=== ALL $REPORTED_CNT WAVE-3 CLOSURE PUBLIC THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
