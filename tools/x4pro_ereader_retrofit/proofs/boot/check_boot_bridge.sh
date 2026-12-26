#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
PROOF_FILE="$SCRIPT_DIR/BootAndBridgeProof.lean"
LOG_FILE="$SCRIPT_DIR/boot_bridge.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
STD3_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
mkdir -p "$OLEAN_DIR"
TV0BIO_H="/usr/local/google/home/andreser/kraken/leanqbe/main/LeanQbe/T/Examples/Quartz/TinySilicon/Tv0BioHarvard/demos/sdk/tv0bio.h"

echo "=== Milestone M7: Cross-MCU CRC-16, ESP32-C5HF4 Tile-Mux S4-VULN-1 & Baochip-1x Cold-Boot Proof ===" | tee "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "Lean ver   : $($LEAN_BIN --version)" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $STD3_OLEAN_PATH" | tee -a "$LOG_FILE"
echo "Timestamp  : $(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Step 1: Static hygiene + C-to-Lean verbatim constant parity audit
python3 - "$PROOF_FILE" "$REPO_ROOT" "$TV0BIO_H" <<'PY'
import re, sys
from pathlib import Path

proof_path = Path(sys.argv[1])
repo_root = Path(sys.argv[2])
tv0bio_path = Path(sys.argv[3])

src = proof_path.read_text(encoding="utf-8")

# Strip Lean comments (-- and nested /- ... -/)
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

# Forbidden proof keyword scan
hits = []
for lineno, line in enumerate(clean.splitlines(), 1):
    if re.search(r'^\s*#print\s+axioms\b', line):
        continue
    if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom|unsafe)\b', line):
        hits.append(f"{proof_path}:{lineno}: {line}")
if hits:
    print("ERROR: Disallowed proof keyword found:\n" + "\n".join(hits), file=sys.stderr)
    sys.exit(1)

# Verify exact parity with C sources
c5_h = (repo_root / "fw/esp32c5_boot/c5_tt_boot_mux.h").read_text(encoding="utf-8")
c5_c = (repo_root / "fw/esp32c5_boot/c5_tt_boot_mux.c").read_text(encoding="utf-8")
tv_h = tv0bio_path.read_text(encoding="utf-8")
bao_h = (repo_root / "fw/baochip1x/bao_boot_stage.h").read_text(encoding="utf-8")
bao_regs = (repo_root / "fw/baochip1x/bao_x4p_regs.h").read_text(encoding="utf-8")
bao_brd = (repo_root / "fw/baochip1x/bao_x4p_board.h").read_text(encoding="utf-8")

checks = [
    ("0x8408", "0x8408u" in c5_c and "0x8408#16" in clean),
    ("P16C=0x11021", "0x11021u" in tv_h and "0x11021#32" in clean),
    ("MU16C_32=0x11130", "0x11130u" in tv_h and "0x11130#32" in clean),
    ("MU16C_24=0x00111", "0x00111u" in tv_h and "0x00111#32" in clean),
    ("C5_CPU_HZ=240M", "240000000u" in c5_h and "240_000_000" in clean),
    ("C5_XTAL_HZ=48M", "48000000u" in c5_h and "48_000_000" in clean),
    ("C5_TT_MAX_TILE_INDEX=1023", "1023u" in c5_h and "1023" in clean),
    ("BAO_BOOT1_HDR_MAGIC=0x42414F31", "0x42414F31u" in bao_h and "0x42414F31#32" in clean),
    ("BAO_AORAM_SAFE_CTX_BASE=0x50300010", "0x50300010u" in bao_regs and "0x50300010" in clean),
    ("BAO_IFRAM0_BOOT1_BASE=0x5001F000", "0x5001F000u" in bao_regs and "0x5001F000" in clean),
    ("BAO_WDT_UNLOCK_KEY=0x1ACCE551", "0x1ACCE551u" in bao_regs and "0x1ACCE551#32" in clean),
    ("BAO_PCLK_APB_HZ=43750000", "43750000u" in bao_brd and "43_750_000" in clean),
]
for label, ok in checks:
    if not ok:
        print(f"ERROR: C-to-Lean constant parity failed for {label}", file=sys.stderr)
        sys.exit(1)

pub_thms = re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)
asserts = re.findall(r'^#assert_std3\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)
prints = re.findall(r'^#print\s+axioms\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)
if set(pub_thms) != set(asserts) or set(pub_thms) != set(prints) or len(pub_thms) != len(asserts):
    print(f"ERROR: public theorem / #assert_std3 / #print axioms mismatch: "
          f"thms={len(pub_thms)}, asserts={len(asserts)}, prints={len(prints)}", file=sys.stderr)
    sys.exit(1)

print(f"[PASS] Static hygiene + {len(checks)}/{len(checks)} C-to-Lean constant parity + {len(pub_thms)} public theorems audited.")
PY
echo "[PASS] Static hygiene audit: 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 unsafe." | tee -a "$LOG_FILE"

# Step 2: Bounded Lean 4 kernel verification
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$STD3_OLEAN_PATH" \
  "$LEAN_BIN" -o "$OLEAN_DIR/BootAndBridgeProof.olean" "$PROOF_FILE" > "$TMP_OUT" 2>&1
RC=$?
set -e
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"

echo "" | tee -a "$LOG_FILE"
cat "$TMP_OUT" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"
echo "Lean exit code: $RC (elapsed: ${ELAPSED}s)" | tee -a "$LOG_FILE"

if [ "$RC" -ne 0 ]; then
  echo "[FAIL] Lean 4 kernel check exited with code $RC" | tee -a "$LOG_FILE"
  exit "$RC"
fi

# Step 3: Verify 0 warnings, 0 errors, and strict <= std3 axioms on every public theorem
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"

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
    if line.startswith("'BootAndBridge."):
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

echo "[PASS] #assert_std3 count: $ASSERT_CNT | #print axioms count: $AXIOM_CNT | Elapsed: ${ELAPSED}s" | tee -a "$LOG_FILE"
echo "=== ALL $AXIOM_CNT MILESTONE M7 BOOT & BRIDGE THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
