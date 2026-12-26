#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DATA_FILE="$SCRIPT_DIR/Ttihp27aElfHotData.lean"
PROOF_FILE="$SCRIPT_DIR/Ttihp27aHotLoopExecProof.lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
DATA_OLEAN="$OLEAN_DIR/Ttihp27aElfHotData.olean"
LOG_FILE="$SCRIPT_DIR/tt_m3_check.log"

ELF_PATH="${1:-/usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb/fw/ttihp27a/build/x4pro_companion_fw.elf}"
LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
PREBUILT_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

echo "=== TTIHP27a (tt_um_tv0bio_harvard) Wave-4 Milestone M3 Multi-Instruction Hot Loop Proof ===" | tee "$LOG_FILE"
echo "Source ELF : $ELF_PATH" | tee -a "$LOG_FILE"
echo "Data file  : $DATA_FILE (READ-ONLY)" | tee -a "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $OLEAN_DIR:$PREBUILT_OLEAN_PATH (prebuilt READ-ONLY)" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Step 1: Read-only integrity check of Ttihp27aElfHotData.lean against real ELF .text.hot
if [ ! -f "$DATA_FILE" ] || [ ! -f "$DATA_OLEAN" ]; then
  echo "[FAIL] Required prebuilt $DATA_FILE or $DATA_OLEAN is missing!" | tee -a "$LOG_FILE"
  exit 1
fi
python3 - "$ELF_PATH" "$DATA_FILE" <<'PY' | tee -a "$LOG_FILE"
import hashlib, re, struct, sys
elf_path, data_path = sys.argv[1], sys.argv[2]
data_src = open(data_path, encoding="utf-8").read()
m = re.search(r'def\s+elfHotSha256\s*:\s*String\s*:=\s*"([0-9a-f]{64})"', data_src)
if not m:
    print("[FAIL] Could not find elfHotSha256 in Ttihp27aElfHotData.lean")
    sys.exit(1)
expected_sha = m.group(1)
blob = open(elf_path, "rb").read()
if blob[:4] != b"\x7fELF" or blob[4] != 1 or blob[5] != 1:
    print("[FAIL] Not a 32-bit little-endian ELF file")
    sys.exit(1)
e_shoff, = struct.unpack_from("<I", blob, 32)
e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", blob, 46)
shstr_off, shstr_sz = struct.unpack_from("<II", blob, e_shoff + e_shstrndx * e_shentsize + 16)
shstr = blob[shstr_off:shstr_off + shstr_sz]
hot_bytes = None
for i in range(e_shnum):
    sh_name, _, _, _, sh_off, sh_sz = struct.unpack_from("<IIIIII", blob, e_shoff + i * e_shentsize)
    end = shstr.index(b"\x00", sh_name)
    name = shstr[sh_name:end].decode("ascii", errors="replace")
    if name == ".text.hot":
        hot_bytes = blob[sh_off:sh_off + sh_sz]
        break
if hot_bytes is None:
    print("[FAIL] Section .text.hot not found in ELF")
    sys.exit(1)
actual_sha = hashlib.sha256(hot_bytes).hexdigest()
if actual_sha != expected_sha:
    print(f"[FAIL] ELF .text.hot SHA-256 mismatch: elf={actual_sha} vs lean={expected_sha}")
    sys.exit(1)
print(f"[PASS] Read-only ELF .text.hot SHA-256 parity verified: {actual_sha} ({len(hot_bytes)} bytes)")
PY

# Step 2: Static hygiene audit on Ttihp27aHotLoopExecProof.lean
python3 - "$PROOF_FILE" <<'PY'
import re, sys
path = sys.argv[1]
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

# Step 3: Bounded Lean 4 kernel check of Ttihp27aHotLoopExecProof.lean
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% \
  env LEAN_PATH="$OLEAN_DIR:$PREBUILT_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/Ttihp27aHotLoopExecProof.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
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

# Step 4: Verify zero warnings / zero errors / zero sorryAx / zero non-std3 axioms
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

PUBLIC_CNT="$(grep -c '^theorem ' "$PROOF_FILE")"
ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"
REPORTED_CNT="$(grep -c "^'Ttihp27aHotLoopExecProof\." "$TMP_OUT")"

# Verify every reported axiom is strictly inside {propext, Classical.choice, Quot.sound}
python3 - "$TMP_OUT" <<'PY'
import re, sys
txt = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt)
if not entries:
    print("[FAIL] No #print axioms entries parsed from Lean output!")
    sys.exit(1)
for name, ax_str in entries:
    axs = [a.strip() for a in ax_str.split(",") if a.strip()]
    bad = [a for a in axs if a not in allowed]
    if bad:
        print(f"[FAIL] {name} uses disallowed axioms: {bad}")
        sys.exit(1)
PY

echo "[PASS] Warnings: 0 | Errors: 0 | Non-std3 axioms: 0" | tee -a "$LOG_FILE"
echo "[PASS] Public theorems: $PUBLIC_CNT | #assert_std3: $ASSERT_CNT | #print axioms: $AXIOM_CNT | Verified axioms lines: $REPORTED_CNT" | tee -a "$LOG_FILE"

if [ "$PUBLIC_CNT" -ne "$ASSERT_CNT" ] || [ "$ASSERT_CNT" -ne "$AXIOM_CNT" ] || [ "$AXIOM_CNT" -ne "$REPORTED_CNT" ]; then
  echo "[FAIL] Count mismatch: public($PUBLIC_CNT) vs #assert_std3($ASSERT_CNT) vs #print axioms($AXIOM_CNT) vs output($REPORTED_CNT)!" | tee -a "$LOG_FILE"
  exit 1
fi

echo "=== ALL $REPORTED_CNT WAVE-4 M3 PUBLIC THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
