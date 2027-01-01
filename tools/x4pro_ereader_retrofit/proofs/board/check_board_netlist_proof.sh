#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"
EXTRACTOR="$SCRIPT_DIR/extract_netlist_to_lean.py"
DATA_FILE="$SCRIPT_DIR/BoardNetlistData.lean"
PROOF_FILE="$SCRIPT_DIR/BoardNetlistClosureProof.lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
LOG_FILE="$SCRIPT_DIR/board_netlist_proof.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
# Prebuilt read-only Std3Guard .olean matching leanprover/lean4:nightly-2026-12-07
STD3_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

echo "=== Milestone M4: Whole-Board KiCad Netlist-to-Silicon Lean 4 Proof Bridge ===" | tee "$LOG_FILE"
echo "Extractor  : $EXTRACTOR" | tee -a "$LOG_FILE"
echo "Data file  : $DATA_FILE" | tee -a "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "Lean ver   : $($LEAN_BIN --version)" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $OLEAN_DIR:$STD3_OLEAN_PATH (Std3Guard READ-ONLY)" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Step 1: Extract real exported KiCad netlist.json files -> BoardNetlistData.lean
python3 "$EXTRACTOR" --out "$DATA_FILE" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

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
        if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom|unsafe)\b', line):
            hits.append(f"{path}:{lineno}: {line}")
    if hits:
        print("ERROR: Disallowed proof keyword found in Lean code:\n" + "\n".join(hits), file=sys.stderr)
        sys.exit(1)
PY
echo "[PASS] Static hygiene audit: 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 unsafe." | tee -a "$LOG_FILE"

# Step 3: Bounded Lean 4 compilation of BoardNetlistData.lean -> .olean
mkdir -p "$OLEAN_DIR"
TMP_DATA_OUT="$(mktemp)"
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_DATA_OUT" "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$STD3_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/BoardNetlistData.olean" "$DATA_FILE" > "$TMP_DATA_OUT" 2>&1
RC_DATA=$?
set -e
DATA_END_TS="$(date +%s)"
DATA_ELAPSED="$((DATA_END_TS - START_TS))"

if [ "$RC_DATA" -ne 0 ] || [ -s "$TMP_DATA_OUT" ]; then
  cat "$TMP_DATA_OUT" | tee -a "$LOG_FILE"
  if [ "$RC_DATA" -ne 0 ]; then
    echo "[FAIL] BoardNetlistData.lean compilation exited with code $RC_DATA" | tee -a "$LOG_FILE"
    exit "$RC_DATA"
  fi
fi
echo "[PASS] BoardNetlistData.lean -> .olean compiled cleanly (${DATA_ELAPSED}s, 0 warnings)." | tee -a "$LOG_FILE"

# Step 4: Bounded Lean 4 kernel check & .olean emission of BoardNetlistClosureProof.lean
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$OLEAN_DIR:$STD3_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/BoardNetlistClosureProof.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
RC=$?
set -e
END_TS="$(date +%s)"
PROOF_ELAPSED="$((END_TS - DATA_END_TS))"
TOTAL_ELAPSED="$((END_TS - START_TS))"

echo "" | tee -a "$LOG_FILE"
cat "$TMP_OUT" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"
echo "Lean exit code: $RC (data: ${DATA_ELAPSED}s, proof: ${PROOF_ELAPSED}s, total: ${TOTAL_ELAPSED}s)" | tee -a "$LOG_FILE"

if [ "$RC" -ne 0 ]; then
  echo "[FAIL] Lean 4 kernel check exited with code $RC" | tee -a "$LOG_FILE"
  exit "$RC"
fi

# Step 5: Verify zero warnings, zero errors, and strict <= std3 axioms on every public theorem
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_DATA_OUT" "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

EXPECTED_THEOREMS=24
ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"

if [ "$ASSERT_CNT" -ne "$EXPECTED_THEOREMS" ] || [ "$AXIOM_CNT" -ne "$EXPECTED_THEOREMS" ]; then
  echo "[FAIL] Expected exactly $EXPECTED_THEOREMS public theorems, got #assert_std3=$ASSERT_CNT, #print axioms=$AXIOM_CNT!" | tee -a "$LOG_FILE"
  exit 1
fi

python3 - "$TMP_OUT" "$ASSERT_CNT" "$AXIOM_CNT" <<'PY'
import re, sys

out = open(sys.argv[1], encoding="utf-8").read()
assert_cnt = int(sys.argv[2])
axiom_cnt = int(sys.argv[3])
allowed = {"propext", "Classical.choice", "Quot.sound"}

lines = out.splitlines()
entries = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("'BoardNetlistClosure."):
        buf = line
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if assert_cnt != axiom_cnt or axiom_cnt != len(entries):
    print(f"ERROR: mismatch #assert_std3={assert_cnt}, #print axioms={axiom_cnt}, kernel entries={len(entries)}", file=sys.stderr)
    sys.exit(1)

for ent in entries:
    if "does not depend on any axioms" in ent:
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
    if not m:
        print(f"ERROR: malformed axiom line: {ent}", file=sys.stderr)
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"ERROR: disallowed axioms {bad} in {ent}", file=sys.stderr)
        sys.exit(1)

print(f"[PASS] Axiom audit: {len(entries)}/{axiom_cnt} public theorems strictly <= std3, 0 warnings, 0 errors.")
PY
AUDIT_RC=$?
if [ "$AUDIT_RC" -ne 0 ]; then
  exit "$AUDIT_RC"
fi

echo "[PASS] #assert_std3 count: $ASSERT_CNT | #print axioms count: $AXIOM_CNT | Verified axioms lines: $AXIOM_CNT" | tee -a "$LOG_FILE"
echo "=== ALL $AXIOM_CNT WHOLE-BOARD NETLIST CLOSURE THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
