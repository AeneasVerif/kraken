#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_FILE="${SCRIPT_DIR}/BaoX4ProDriversProof.lean"
LOG_FILE="${SCRIPT_DIR}/bao_proof_check.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
export LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"
OLEAN_DIR="${SCRIPT_DIR}/.olean"
mkdir -p "${OLEAN_DIR}"

echo "[check_bao_proofs] Lean binary : ${LEAN_BIN}"
echo "[check_bao_proofs] LEAN_PATH   : ${LEAN_PATH}"
echo "[check_bao_proofs] Proof file  : ${PROOF_FILE}"

# 1. Static source hygiene check (zero forbidden tactics/axioms in code)
python3 - "${PROOF_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
# Strip block comments /- ... -/ and line comments -- ...
no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
no_comments = re.sub(r"--[^\n]*", "", no_block)
for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom ", "unsafe "):
    if re.search(r"\b" + bad.strip() + (r"\s+" if bad.endswith(" ") else r"\b"), no_comments):
        print(f"ERROR: forbidden token '{bad.strip()}' found in {sys.argv[1]}", file=sys.stderr)
        sys.exit(1)
print("[check_bao_proofs] Static hygiene check PASSED (0 sorry/admit/native_decide/bv_decide/axiom/unsafe)")
PY

# 2. Run real Lean 4 kernel under resource limits (6G RAM, no swap, 400% CPU)
{
  echo "# Baochip-1x XTEink X4 Pro Lean 4 Formal Verification Log"
  echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# Lean Version: $(${LEAN_BIN} --version)"
  echo "# Proof File: ${PROOF_FILE}"
  echo "# LEAN_PATH: ${LEAN_PATH}"
  echo "---"
} > "${LOG_FILE}"

systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" -o "${OLEAN_DIR}/BaoX4ProDriversProof.olean" "${PROOF_FILE}" 2>&1 | tee -a "${LOG_FILE}"

# 3. Verify zero warnings, STD3_GUARD_PASS, and strict <= std3 axioms in log
python3 - "${LOG_FILE}" <<'PY'
import re, sys
log = open(sys.argv[1], "r", encoding="utf-8").read()
if re.search(r"(^|\n).*: warning:", log):
    print("ERROR: Lean emitted warnings!", file=sys.stderr)
    sys.exit(1)
if re.search(r"(^|\n).*: error", log):
    print("ERROR: Lean emitted errors!", file=sys.stderr)
    sys.exit(1)
if "STD3_GUARD_PASS: verified 23/23 public theorems strictly <= std3" not in log:
    print("ERROR: missing STD3_GUARD_PASS confirmation!", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
# Collapse multiline axiom listings
lines = log.splitlines()
entries = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("'BaoX4ProDrivers."):
        buf = line
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if len(entries) != 23:
    print(f"ERROR: expected 23 #print axioms entries, found {len(entries)}", file=sys.stderr)
    sys.exit(1)

for ent in entries:
    if "does not depend on any axioms" in ent:
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
    if not m:
        print(f"ERROR: malformed axiom entry: {ent}", file=sys.stderr)
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"ERROR: disallowed axioms {bad} in {ent}", file=sys.stderr)
        sys.exit(1)

print(f"[check_bao_proofs] Kernel & axiom audit PASSED: {len(entries)}/23 theorems strictly <= std3, 0 warnings, exit 0.")
PY
