#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
EXTRACTOR="$SCRIPT_DIR/extract_prod_elf_hot_proof.py"
ELF_FILE="/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf"
DATA_FILE="$SCRIPT_DIR/Ttihp27aProdElfHotData.lean"
PROOF_FILE="$SCRIPT_DIR/Ttihp27aProdElfHotProof.lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
LOG_FILE="$SCRIPT_DIR/tt_prod_elf_hot_check.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
PREBUILT_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

echo "=== TTIHP27a Shipped Production ELF .text.hot Lean 4 Proof (R1-H11 Closure) ===" | tee "$LOG_FILE"
echo "Source ELF : $ELF_FILE" | tee -a "$LOG_FILE"
echo "Data file  : $DATA_FILE" | tee -a "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $OLEAN_DIR:$PREBUILT_OLEAN_PATH" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

python3 "$EXTRACTOR" --elf "$ELF_FILE" --out "$DATA_FILE" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Static hygiene audit
python3 - "$DATA_FILE" "$PROOF_FILE" <<'PY'
import re, sys
for path in sys.argv[1:]:
    src = open(path, encoding="utf-8").read()
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n': i += 1
        elif src[i:i+2] == '/-':
            depth += 1; i += 2
        elif depth > 0 and src[i:i+2] == '-/':
            depth -= 1; i += 2
        elif depth == 0:
            out.append(src[i]); i += 1
        else:
            if src[i] == '\n': out.append('\n')
            i += 1
    clean = ''.join(out)
    for lineno, line in enumerate(clean.splitlines(), 1):
        if re.search(r'^\s*#print\s+axioms\b', line):
            continue
        if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom|unsafe)\b', line):
            print(f"ERROR: forbidden token in {path}:{lineno}: {line}", file=sys.stderr)
            sys.exit(1)
PY
echo "[PASS] Static hygiene audit: 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 unsafe." | tee -a "$LOG_FILE"

mkdir -p "$OLEAN_DIR"
cd "$SCRIPT_DIR"
TMP_DATA_OUT="$(mktemp)"
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_DATA_OUT" "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -DwarningAsError=true -o "$OLEAN_DIR/Ttihp27aProdElfHotData.olean" "$DATA_FILE" > "$TMP_DATA_OUT" 2>&1
DATA_END_TS="$(date +%s)"

set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$OLEAN_DIR:$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -DwarningAsError=true -o "$OLEAN_DIR/Ttihp27aProdElfHotProof.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
RC=$?
set -e
END_TS="$(date +%s)"

cat "$TMP_OUT" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"
echo "Lean exit code: $RC (data: $((DATA_END_TS - START_TS))s, proof: $((END_TS - DATA_END_TS))s)" | tee -a "$LOG_FILE"
if [ "$RC" -ne 0 ]; then
  exit "$RC"
fi

if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_DATA_OUT" "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected!" | tee -a "$LOG_FILE"
  exit 1
fi

EXPECTED=6
ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"
python3 - "$TMP_OUT" "$ASSERT_CNT" "$AXIOM_CNT" "$EXPECTED" <<'PY'
import re, sys
out, ac, pc, exp = open(sys.argv[1]).read(), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines, entries, i = out.splitlines(), [], 0
while i < len(lines):
    if lines[i].startswith("'Ttihp27aProdElfHotProof."):
        buf = lines[i]
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1; buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1
if ac != exp or pc != exp or len(entries) != exp:
    print(f"ERROR: expected {exp}, got assert={ac} print={pc} entries={len(entries)}", file=sys.stderr)
    sys.exit(1)
for ent in entries:
    if "does not depend on any axioms" in ent: continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
    if not m or ({a.strip() for a in m.group(1).split(",") if a.strip()} - allowed):
        print(f"ERROR: bad axioms in {ent}", file=sys.stderr); sys.exit(1)
print(f"[PASS] Axiom audit: {len(entries)}/{exp} public theorems strictly <= std3, 0 warnings, 0 errors.")
PY
echo "=== ALL $EXPECTED SHIPPED PROD ELF .text.hot THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
