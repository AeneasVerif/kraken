#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_FILE="${SCRIPT_DIR}/BaoX4ProFiveCoreAndPeriphsProof.lean"
LOG_FILE="${SCRIPT_DIR}/bao_fivecore_periphs.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
export LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"
OLEAN_DIR="${SCRIPT_DIR}/.olean"
mkdir -p "${OLEAN_DIR}"

echo "[check_bao_fivecore_periphs] Lean binary : ${LEAN_BIN}"
echo "[check_bao_fivecore_periphs] LEAN_PATH   : ${LEAN_PATH}"
echo "[check_bao_fivecore_periphs] Proof file  : ${PROOF_FILE}"

# 1. Static source hygiene check (zero forbidden tactics/axioms in non-comment Lean code)
python3 - "${PROOF_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
# Strip nested /- ... -/ block comments and -- line comments
out, i, n, depth = [], 0, len(src), 0
while i < n:
    if depth == 0 and src[i:i+2] == "--":
        while i < n and src[i] != "\n":
            i += 1
    elif src[i:i+2] == "/-":
        depth += 1
        i += 2
    elif depth > 0 and src[i:i+2] == "-/":
        depth -= 1
        i += 2
    elif depth == 0:
        out.append(src[i])
        i += 1
    else:
        if src[i] == "\n":
            out.append("\n")
        i += 1
clean = "".join(out)
for lineno, line in enumerate(clean.splitlines(), 1):
    if re.search(r"^\s*#print\s+axioms\b", line):
        continue
    for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom", "unsafe"):
        if re.search(r"\b" + bad + r"\b", line):
            print(f"ERROR: forbidden token '{bad}' found at line {lineno}: {line}", file=sys.stderr)
            sys.exit(1)
print("[check_bao_fivecore_periphs] Static hygiene check PASSED (0 sorry/admit/native_decide/bv_decide/axiom/unsafe)")
PY

# 2. Run real Lean 4 kernel under resource limits (6G RAM, no swap, 400% CPU)
{
  echo "# Baochip-1x FiveCore Composition & Peripheral Protocol Lean 4 Verification Log"
  echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# Lean Version: $(${LEAN_BIN} --version)"
  echo "# Proof File: ${PROOF_FILE}"
  echo "# LEAN_PATH: ${LEAN_PATH}"
  echo "---"
} > "${LOG_FILE}"

START_TS="$(date +%s)"
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" -o "${OLEAN_DIR}/BaoX4ProFiveCoreAndPeriphsProof.olean" "${PROOF_FILE}" 2>&1 | tee -a "${LOG_FILE}"
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"
echo "# Elapsed: ${ELAPSED}s" >> "${LOG_FILE}"

# 3. Verify zero warnings/errors, #assert_std3 count, STD3_GUARD_PASS, and strict <= std3 axioms
python3 - "${PROOF_FILE}" "${LOG_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
log = open(sys.argv[2], "r", encoding="utf-8").read()

if re.search(r"(^|\n).*: warning:", log):
    print("ERROR: Lean emitted warnings!", file=sys.stderr)
    sys.exit(1)
if re.search(r"(^|\n).*: error", log):
    print("ERROR: Lean emitted errors!", file=sys.stderr)
    sys.exit(1)

assert_cnt = len(re.findall(r"^#assert_std3\s+BaoX4ProFiveCoreAndPeriphs\.", src, flags=re.M))
print_cnt = len(re.findall(r"^#print\s+axioms\s+BaoX4ProFiveCoreAndPeriphs\.", src, flags=re.M))
if assert_cnt != 21 or print_cnt != 21:
    print(f"ERROR: expected 21 #assert_std3 and 21 #print axioms, found {assert_cnt} / {print_cnt}", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = log.splitlines()
entries = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("'BaoX4ProFiveCoreAndPeriphs."):
        buf = line
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if len(entries) != 21:
    print(f"ERROR: expected 21 #print axioms entries, found {len(entries)}", file=sys.stderr)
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

print(f"[check_bao_fivecore_periphs] Kernel & axiom audit PASSED: {len(entries)}/21 theorems strictly <= std3 (#assert_std3 + #print axioms), 0 warnings, exit 0.")
PY
