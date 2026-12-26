#!/usr/bin/env bash
set -euo pipefail

# Milestone M6 — Unified Whole-Product Formal Verification Harness
# Modes:
#   ./run_all_proofs.sh          -> Fast audit (~10s): audits every suite log + hygiene +
#                                   strict C-to-Lean parity + regenerates TopSpecProvenanceData +
#                                   machine-checks BaoInkX4ProTopSpec.lean (<= std3, 0 warnings)
#   ./run_all_proofs.sh --full   -> Re-executes EVERY Lean 4 proof runner across Baochip-1x,
#                                   TTIHP27a, Board Netlist (M4), and Boot/Bridge (M7), then
#                                   runs the full M6 top-level audit & capstone proof!

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "${SCRIPT_DIR}"
OLEAN_DIR="${SCRIPT_DIR}/.olean"
DATA_FILE="${SCRIPT_DIR}/TopSpecProvenanceData.lean"
SPEC_FILE="${SCRIPT_DIR}/BaoInkX4ProTopSpec.lean"
LOG_FILE="${SCRIPT_DIR}/top_spec_check.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
BASE_LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

FULL_REBUILD=0
if [[ "${1:-}" == "--full" ]]; then
  FULL_REBUILD=1
fi

if [[ "${FULL_REBUILD}" -eq 1 ]]; then
  echo "=== [run_all_proofs --full] Re-running ALL Lean 4 proof suites from scratch ==="
  RUNNERS=(
    "${SCRIPT_DIR}/baochip1x/check_bao_proofs.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_fivecore_periphs.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_bio_closure.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_bio_wifi_spi.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_silicon_kernels.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_boot_silicon_kernels.sh"
    "${SCRIPT_DIR}/baochip1x/check_bao_noninterference.sh"
    "${SCRIPT_DIR}/ttihp27a/check_tt_proofs.sh"
    "${SCRIPT_DIR}/ttihp27a/check_tt_closure.sh"
    "${SCRIPT_DIR}/ttihp27a/check_tt_m2.sh"
    "${SCRIPT_DIR}/ttihp27a/check_tt_m3.sh"
    "${SCRIPT_DIR}/ttihp27a/check_tt_prod_elf_hot.sh"
    "${SCRIPT_DIR}/board/check_board_netlist_proof.sh"
    "${SCRIPT_DIR}/ereader/check_ereader_specs.sh"
  )
  if [[ -x "${SCRIPT_DIR}/boot/check_boot_bridge.sh" ]]; then
    RUNNERS+=("${SCRIPT_DIR}/boot/check_boot_bridge.sh")
  fi
  for r in "${RUNNERS[@]}"; do
    echo ">>> Running ${r}"
    "${r}"
  done
fi

echo "=== [run_all_proofs] Step 1: Generating cryptographic manifest & auditing all suites ==="
python3 "${SCRIPT_DIR}/gen_top_spec_manifest.py"

echo "=== [run_all_proofs] Step 2: Static hygiene check on BaoInkX4ProTopSpec.lean ==="
python3 - "${DATA_FILE}" "${SPEC_FILE}" <<'PY'
import re, sys
for path in sys.argv[1:]:
    src = open(path, "r", encoding="utf-8").read()
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n": i += 1
        elif src[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1; i += 2
        elif depth == 0:
            out.append(src[i]); i += 1
        else:
            if src[i] == "\n": out.append("\n")
            i += 1
    clean = "".join(out)
    for lineno, line in enumerate(clean.splitlines(), 1):
        if re.search(r"^\s*#print\s+axioms\b", line):
            continue
        stripped = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
        for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom", "unsafe"):
            if re.search(r"\b" + bad + r"\b", stripped):
                print(f"ERROR: forbidden token '{bad}' in {path}:{lineno}: {line}", file=sys.stderr)
                sys.exit(1)
print("[run_all_proofs] Static hygiene PASSED on TopSpecProvenanceData.lean & BaoInkX4ProTopSpec.lean")
PY

echo "=== [run_all_proofs] Step 3: Compiling .olean deps (Bao + TT + M4 + M7 + M9 + TopSpecProvenanceData) & BaoInkX4ProTopSpec.lean ==="
mkdir -p "${OLEAN_DIR}" "${SCRIPT_DIR}/baochip1x/.olean" "${SCRIPT_DIR}/ttihp27a/.olean" "${SCRIPT_DIR}/board/.olean" "${SCRIPT_DIR}/boot/.olean" "${SCRIPT_DIR}/ereader/.olean"
export LEAN_PATH="${OLEAN_DIR}:${SCRIPT_DIR}/baochip1x/.olean:${SCRIPT_DIR}/ttihp27a/.olean:${SCRIPT_DIR}/board/.olean:${SCRIPT_DIR}/boot/.olean:${SCRIPT_DIR}/ereader/.olean:${BASE_LEAN_PATH}"

{
  echo "# BaoInk-X4P & TTInk-X4P Milestone M6 Top-Level Spec Verification Log"
  echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# Lean Version: $(${LEAN_BIN} --version)"
  echo "---"
} > "${LOG_FILE}"

T0="$(date +%s)"
# Ensure M7 BootAndBridgeProof.olean and M9 EReaderDriverSpecsProof.olean are up-to-date for direct cross-module Lean kernel import
if [[ ! -f "${SCRIPT_DIR}/boot/.olean/BootAndBridgeProof.olean" || "${SCRIPT_DIR}/boot/BootAndBridgeProof.lean" -nt "${SCRIPT_DIR}/boot/.olean/BootAndBridgeProof.olean" ]]; then
  systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
    "${LEAN_BIN}" -o "${SCRIPT_DIR}/boot/.olean/BootAndBridgeProof.olean" "${SCRIPT_DIR}/boot/BootAndBridgeProof.lean" >/dev/null
fi
if [[ ! -f "${SCRIPT_DIR}/ereader/.olean/EReaderDriverSpecsProof.olean" || "${SCRIPT_DIR}/ereader/EReaderDriverSpecsProof.lean" -nt "${SCRIPT_DIR}/ereader/.olean/EReaderDriverSpecsProof.olean" ]]; then
  systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
    "${LEAN_BIN}" -o "${SCRIPT_DIR}/ereader/.olean/EReaderDriverSpecsProof.olean" "${SCRIPT_DIR}/ereader/EReaderDriverSpecsProof.lean" >/dev/null
fi
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" -o "${OLEAN_DIR}/TopSpecProvenanceData.olean" "${DATA_FILE}" 2>&1 | tee -a "${LOG_FILE}"
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" "${SPEC_FILE}" 2>&1 | tee -a "${LOG_FILE}"
T1="$(date +%s)"
ELAPSED="$((T1 - T0))"
echo "# Elapsed: ${ELAPSED}s" >> "${LOG_FILE}"

echo "=== [run_all_proofs] Step 4: Auditing M6 Top-Level Spec axioms & zero warnings ==="
python3 - "${SPEC_FILE}" "${LOG_FILE}" "${SCRIPT_DIR}/master_verification_manifest.json" <<'PY'
import json, re, sys
spec = open(sys.argv[1], "r", encoding="utf-8").read()
log = open(sys.argv[2], "r", encoding="utf-8").read()
manifest_path = sys.argv[3]

if re.search(r"(^|\n).*: warning:", log):
    print("ERROR: Lean emitted warnings in BaoInkX4ProTopSpec.lean!", file=sys.stderr); sys.exit(1)
if re.search(r"(^|\n).*: error", log):
    print("ERROR: Lean emitted errors in BaoInkX4ProTopSpec.lean!", file=sys.stderr); sys.exit(1)

expected = 11
assert_cnt = len(re.findall(r"^#assert_std3\s+BaoInkX4ProTopSpec\.", spec, flags=re.M))
print_cnt = len(re.findall(r"^#print\s+axioms\s+BaoInkX4ProTopSpec\.", spec, flags=re.M))
if assert_cnt != expected or print_cnt != expected:
    print(f"ERROR: expected {expected} #assert_std3 / #print axioms, got {assert_cnt} / {print_cnt}", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = log.splitlines()
entries, i = [], 0
while i < len(lines):
    if lines[i].startswith("'BaoInkX4ProTopSpec."):
        buf = lines[i]
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1; buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if len(entries) != expected:
    print(f"ERROR: expected {expected} #print axioms entries in log, found {len(entries)}", file=sys.stderr)
    sys.exit(1)

for ent in entries:
    if "does not depend on any axioms" in ent:
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
    if not m:
        print(f"ERROR: malformed axiom entry: {ent}", file=sys.stderr); sys.exit(1)
    bad = {a.strip() for a in m.group(1).split(",") if a.strip()} - allowed
    if bad:
        print(f"ERROR: disallowed axioms {bad} in {ent}", file=sys.stderr); sys.exit(1)

manifest = json.load(open(manifest_path, "r", encoding="utf-8"))
manifest["m6_top_spec_theorems"] = expected
manifest["grand_total_theorems"] = manifest["total_suite_theorems"] + expected
open(manifest_path, "w", encoding="utf-8").write(json.dumps(manifest, indent=2) + "\n")
print(
    f"[run_all_proofs] ALL PASS: M6 TopSpec {expected}/{expected} <= std3 + "
    f"{manifest['total_suite_theorems']} across {manifest['suite_count']} suites = "
    f"{manifest['grand_total_theorems']} GRAND TOTAL VERIFIED <= std3 THEOREMS (0 warnings, 0 drift)!"
)
PY
