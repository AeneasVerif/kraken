#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
PROOF_FILE="$SCRIPT_DIR/EReaderDriverSpecsProof.lean"
OLEAN_DIR="$SCRIPT_DIR/.olean"
OLEAN_FILE="$OLEAN_DIR/EReaderDriverSpecsProof.olean"
LOG_FILE="$SCRIPT_DIR/ereader_specs_check.log"
JSON_FILE="$SCRIPT_DIR/ereader_specs_theorems.json"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
STD3_OLEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

mkdir -p "$OLEAN_DIR"

RUN_TS="$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
LEAN_VER="$($LEAN_BIN --version)"

echo "=== E-Reader Functional Driver Specifications & Proofs Suite (5 Pillars) ===" | tee "$LOG_FILE"
echo "Proof file : $PROOF_FILE" | tee -a "$LOG_FILE"
echo "Olean file : $OLEAN_FILE" | tee -a "$LOG_FILE"
echo "Lean binary: $LEAN_BIN" | tee -a "$LOG_FILE"
echo "Lean ver   : $LEAN_VER" | tee -a "$LOG_FILE"
echo "LEAN_PATH  : $STD3_OLEAN_PATH" | tee -a "$LOG_FILE"
echo "Timestamp  : $RUN_TS" | tee -a "$LOG_FILE"
echo "" | tee -a "$LOG_FILE"

# Step 1: Static hygiene + C-to-Lean driver constant parity audit
python3 - "$PROOF_FILE" "$REPO_ROOT" <<'PY' | tee -a "$LOG_FILE"
import re, sys
from pathlib import Path

proof_path = Path(sys.argv[1])
repo_root = Path(sys.argv[2])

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
    stripped = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
    if re.search(r'\b(sorry|admit|native_decide|bv_decide|axiom|unsafe)\b', stripped):
        hits.append(f"{proof_path}:{lineno}: {line}")
if hits:
    print("ERROR: Disallowed proof keyword found:\n" + "\n".join(hits), file=sys.stderr)
    sys.exit(1)

# Verify constant parity with C driver headers
epd_h = (repo_root / "fw/baochip1x/bao_epd_driver.h").read_text(encoding="utf-8")
i2c_h = (repo_root / "fw/baochip1x/bao_i2c_sensors.h").read_text(encoding="utf-8")
sd_h  = (repo_root / "fw/baochip1x/bao_sd_spi_bio_dma.h").read_text(encoding="utf-8")
c5_h  = (repo_root / "fw/esp32c5_boot/c5_tt_boot_mux.h").read_text(encoding="utf-8")

checks = [
    ("BAO_EPD_WIDTH=800", "800u" in epd_h and "def epdWidth        : Nat := 800" in clean),
    ("BAO_EPD_HEIGHT=480", "480u" in epd_h and "def epdHeight       : Nat := 480" in clean),
    ("BAO_EPD_UC_TRES_HEIGHT=600", "600u" in epd_h and "def uc8279TresH     : Nat := 600" in clean),
    ("BAO_EPD_UC_GATE_OFFSET=120", "120u" in epd_h and "def uc8279GateOff   : Nat := 120" in clean),
    ("BAO_GT911_MAX_CONTACTS=4", "4u" in i2c_h and "4 < s.contactCount" in clean),
    ("BAO_SD_SECTOR_SIZE=512", "512u" in sd_h and "Fin 512" in clean),
    ("C5_RSP_ACK=0x80", "0x80u" in c5_h and "def c5RspAck          : UInt8 := 0x80" in clean),
    ("C5_RSP_NAK=0x81", "0x81u" in c5_h and "def c5RspNak          : UInt8 := 0x81" in clean),
]
for label, ok in checks:
    if not ok:
        print(f"ERROR: C-to-Lean constant parity failed for {label}", file=sys.stderr)
        sys.exit(1)

pub_thms = re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)
asserts  = re.findall(r'^#assert_std3\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)
prints   = re.findall(r'^#print\s+axioms\s+([A-Za-z0-9_]+)\b', clean, flags=re.M)

if len(pub_thms) < 24:
    print(f"ERROR: expected >= 24 public theorems, found {len(pub_thms)}", file=sys.stderr)
    sys.exit(1)

if set(pub_thms) != set(asserts) or set(pub_thms) != set(prints) or len(pub_thms) != len(asserts) or len(pub_thms) != len(prints):
    print(f"ERROR: public theorem / #assert_std3 / #print axioms mismatch: "
          f"thms={len(pub_thms)}, asserts={len(asserts)}, prints={len(prints)}", file=sys.stderr)
    sys.exit(1)

print(f"[PASS] Static hygiene + {len(checks)}/{len(checks)} C-to-Lean constant parity + {len(pub_thms)} public theorems audited.")
PY

# Step 2: Bounded Lean 4 kernel verification (-DwarningAsError=true + .olean emission)
TMP_OUT="$(mktemp)"
trap 'rm -f "$TMP_OUT"' EXIT

START_TS="$(date +%s)"
set +e
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  env LEAN_PATH="$STD3_OLEAN_PATH" \
  "$LEAN_BIN" -DwarningAsError=true -o "$OLEAN_FILE" "$PROOF_FILE" > "$TMP_OUT" 2>&1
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

# Step 3: Verify 0 warnings, 0 errors, strict <= std3 axioms, and emit ereader_specs_theorems.json
if grep -En '(warning:|error:|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)' "$TMP_OUT"; then
  echo "[FAIL] Warning, error, or non-std3 axiom detected in Lean output!" | tee -a "$LOG_FILE"
  exit 1
fi

ASSERT_CNT="$(grep -c '^#assert_std3 ' "$PROOF_FILE")"
AXIOM_CNT="$(grep -c '^#print axioms ' "$PROOF_FILE")"

python3 - "$PROOF_FILE" "$OLEAN_FILE" "$LOG_FILE" "$JSON_FILE" "$TMP_OUT" "$ASSERT_CNT" "$AXIOM_CNT" "$ELAPSED" "$RUN_TS" "$LEAN_VER" <<'PY' | tee -a "$LOG_FILE"
import hashlib, json, re, sys
from pathlib import Path

proof_file = Path(sys.argv[1])
olean_file = Path(sys.argv[2])
log_file   = Path(sys.argv[3])
json_file  = Path(sys.argv[4])
out_text   = Path(sys.argv[5]).read_text(encoding="utf-8")
assert_cnt = int(sys.argv[6])
axiom_cnt  = int(sys.argv[7])
elapsed_s  = int(sys.argv[8])
run_ts     = sys.argv[9]
lean_ver   = sys.argv[10]

allowed = {"propext", "Classical.choice", "Quot.sound"}

pillar_map = {
    "ssd1677AlignWindow_covers_rect": ("1_EPD_Window_Geometry_And_Rotations", "Covers [x, x+w) x [y, y+h) with 8-pixel aligned [x0, x1_excl) <= 800 and y1_excl <= 480."),
    "ssd1677AlignWindow_exact_bytes_bounded": ("1_EPD_Window_Geometry_And_Rotations", "Proves exact partial-window RAM stream ((x1_excl - x0)/8)*h is >= 1 and <= 48,000 B plane buffer."),
    "uc8279_ptl_gate_offset_in_bounds": ("1_EPD_Window_Geometry_And_Rotations", "Proves shifted UC8279 gate window [y+120, y+h+120) lies strictly inside [120, 600) TRES bounds."),
    "epd_rotate180_involution": ("1_EPD_Window_Geometry_And_Rotations", "Proves 180-degree pixel rotation on Fin 800 x Fin 480 is a strict involution and bijection."),
    "epd_portrait_landscape_bijection": ("1_EPD_Window_Geometry_And_Rotations", "Proves 90-degree (Fin 480 x Fin 800 -> Fin 800 x Fin 480) and 270-degree transforms are two-sided inverses."),
    "epdSmartStep_fastStreak_bounded": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Proves fastStreak <= maxFast holds across every epdSmartStep refresh transition."),
    "epdSmartStep_no_infinite_fast_without_scrub": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Proves any run of maxFast + 1 refreshes executes at least one HALF or FULL anti-ghosting charge-scrub."),
    "epdSmartStep_temp_jump_forces_scrub": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Proves |temp_c - lastScrubTemp| >= 5 never emits FAST, resets fastStreak = 0, and re-anchors lastScrubTemp."),
    "epdSmartStep_dtm1_ghost_free_invariant": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Proves dtm1OldPlane == displayedFrame == fbTarget after every FULL/HALF/FAST step (ghost-free differential drive)."),
    "epdSmartRun_trace_invariants": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Inductive lift proving fastStreak <= maxFast and dtm1OldPlane == displayedFrame across arbitrary multi-step traces."),
    "epd_tsset_clamp_in_safe_operating_range": ("2_EPD_AntiGhosting_Policy_TSSET_And_DTM1", "Proves clampTemp in [-10, 50] C and lossless 8-bit two's-complement TSSET encode/decode round-trip."),
    "gray4_planes_bijection": ("3_Gray4_Bitplanes_And_Atkinson_Dithering", "Proves two-sided bijection between Fin 4 grayscale levels and (LSB, MSB) dual bitplanes."),
    "atkinson_weights_bounded_conservation": ("3_Gray4_Bitplanes_And_Atkinson_Dithering", "Proves |6*(e/8)| <= (3/4)|e| <= |e| (strictly < |e| for e != 0) and 6-neighbor sum in [-486, 741] subset int16_t."),
    "atkinson_threshold_monotonic": ("3_Gray4_Bitplanes_And_Atkinson_Dithering", "Proves clampU8, quantGray4, and gray4LevelU8 are monotonically non-decreasing with clamped error <= 43."),
    "fat32Walk_terminates_and_rejects_cycles": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Proves fat32Walk terminates in <= maxClusters hops and returns .error .corruptCycle on any cyclic/unterminated FAT."),
    "fat32Walk_exact_on_acyclic_chain": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Proves fat32Walk recovers the exact k-cluster list on any valid chain <= maxClusters and proves chain.Nodup."),
    "fat32ClusterToLba_no_u32_overflow_and_injective": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Proves zero UInt32 wrap/overflow and strict injectivity of fat32ClusterToLba on validated BPB bounds."),
    "storage_fat32_usb_msc_mutual_exclusion": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Proves !(fat32Mounted && usbMscActive) invariance and zero-IO rejection of FAT32 ops during USB MSC."),
    "storageMutexRun_trace_invariant": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Inductive trace lift proving FAT32 and USB MSC are mutually exclusive across arbitrary command sequences."),
    "mscPartialSectorRmw_frame_property": ("4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex", "Proves partial-sector RMW updates [off, off+len) exactly and leaves all other bytes in 512-byte sector bit-identical."),
    "gt911_transform_800x480_in_bounds": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves X4 Pro GT911 swapXY + flipY transform lands in (x < 800, y < 480) and is a bijection."),
    "gt911_palm_rejection_and_gesture_determinism": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves contactCount > 4 forces .none and gesture classification is total and mutually exclusive across 7 classes."),
    "button_debouncer_rejects_single_sample_glitch": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves 2-sample hysteresis debouncer ignores any single-sample glitch while transitioning on 2-sample holds."),
    "book_sync_sliding_window_idempotent": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves C5_CMD_BOOK_BURST256 duplicate seqNum ACKs idempotently without offset drift and CRC mismatch NAKs cleanly."),
    "bookSyncRun_trace_safety": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Inductive stream lift proving writeOffset == storageBuf.length <= maxBookBytes across arbitrary burst streams."),
    "ereader_sleep_low_batt_blocks_rush_loads": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves vbatMv < 3100 forces wifiOn=false, touchOn=false, flBoostOn=false, frontlightPct=0 across all events."),
    "ereader_sleep_wake_roundtrip_preserves_reading_state": ("5_Touch_Debounce_BookSync_And_Sleep_Safety", "Proves DEEP_STANDBY -> WAKE cuts standby rails during sleep and restores (bookId, pageIdx, fastStreak, vcomDc) losslessly."),
    "ereader_driver_specs_master_certificate": ("Master_Capstone_Certificate", "Top-level <= std3 master theorem conjoining all 5 e-reader functional driver specification pillars."),
}

lines = out_text.splitlines()
entries = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("'EReaderDriverSpecs."):
        buf = line
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if assert_cnt != axiom_cnt or axiom_cnt != len(entries):
    print(f"ERROR: mismatch #assert_std3={assert_cnt}, #print axioms={axiom_cnt}, kernel entries={len(entries)}", file=sys.stderr)
    sys.exit(1)

theorem_records = []
for ent in entries:
    m_name = re.match(r"^'EReaderDriverSpecs\.([A-Za-z0-9_]+)'", ent)
    if not m_name:
        print(f"ERROR: malformed theorem name in {ent}", file=sys.stderr)
        sys.exit(1)
    short_name = m_name.group(1)
    full_name  = f"EReaderDriverSpecs.{short_name}"
    if "does not depend on any axioms" in ent:
        axs = []
    else:
        m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
        if not m_ax:
            print(f"ERROR: malformed axiom line: {ent}", file=sys.stderr)
            sys.exit(1)
        axs = [a.strip() for a in m_ax.group(1).split(",") if a.strip()]
        bad = set(axs) - allowed
        if bad:
            print(f"ERROR: disallowed axioms {bad} in {ent}", file=sys.stderr)
            sys.exit(1)
    pillar, summary = pillar_map.get(short_name, ("General", ""))
    theorem_records.append({
        "name": full_name,
        "short_name": short_name,
        "pillar": pillar,
        "axioms": axs,
        "std3_asserted": True,
        "summary": summary,
    })

manifest = {
    "suite_id": "EREADER-M9-DRIVER-SPECS",
    "title": "Lean 4 E-Reader Functional Driver Specifications & Machine-Checked Proofs (5 Pillars)",
    "target_device": "XTEink X4 Pro Replacement PCB Family (BaoInk-X4P & TTInk-X4P)",
    "timestamp_utc": run_ts,
    "proof_file": str(proof_file),
    "proof_sha256": hashlib.sha256(proof_file.read_bytes()).hexdigest(),
    "olean_file": str(olean_file),
    "olean_sha256": hashlib.sha256(olean_file.read_bytes()).hexdigest(),
    "runner_script": str(proof_file.parent / "check_ereader_specs.sh"),
    "log_file": str(log_file),
    "lean_toolchain": "leanprover/lean4:nightly-2026-12-07",
    "lean_version": lean_ver,
    "compiler_flags": ["-DwarningAsError=true"],
    "axiom_policy": "<= std3 ([propext, Classical.choice, Quot.sound]); 0 sorry, 0 admit, 0 native_decide, 0 bv_decide, 0 custom axioms, 0 unsafe, 0 warnings; verified with BOTH #assert_std3 AND #print axioms",
    "elapsed_seconds": elapsed_s,
    "public_theorem_count": len(theorem_records),
    "pillar_counts": {
        "1_EPD_Window_Geometry_And_Rotations": sum(1 for t in theorem_records if t["pillar"].startswith("1_")),
        "2_EPD_AntiGhosting_Policy_TSSET_And_DTM1": sum(1 for t in theorem_records if t["pillar"].startswith("2_")),
        "3_Gray4_Bitplanes_And_Atkinson_Dithering": sum(1 for t in theorem_records if t["pillar"].startswith("3_")),
        "4_FAT32_CycleSafety_LBA_And_USB_MSC_Mutex": sum(1 for t in theorem_records if t["pillar"].startswith("4_")),
        "5_Touch_Debounce_BookSync_And_Sleep_Safety": sum(1 for t in theorem_records if t["pillar"].startswith("5_")),
        "Master_Capstone_Certificate": sum(1 for t in theorem_records if t["pillar"] == "Master_Capstone_Certificate"),
    },
    "theorems": theorem_records,
}

json_file.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
print(f"[PASS] Axiom audit: {len(theorem_records)}/{axiom_cnt} public theorems strictly <= std3, 0 warnings, 0 errors.")
print(f"[PASS] Wrote theorem manifest: {json_file}")
PY

echo "[PASS] #assert_std3 count: $ASSERT_CNT | #print axioms count: $AXIOM_CNT | Elapsed: ${ELAPSED}s" | tee -a "$LOG_FILE"
echo "=== ALL $AXIOM_CNT E-READER FUNCTIONAL DRIVER SPECIFICATION THEOREMS MACHINE-CHECKED (<= std3, EXIT 0) ===" | tee -a "$LOG_FILE"
