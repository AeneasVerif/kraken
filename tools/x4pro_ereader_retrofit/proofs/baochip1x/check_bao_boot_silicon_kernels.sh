#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_FILE="${SCRIPT_DIR}/BaoX4ProBootSiliconKernelsProof.lean"
LOG_FILE="${SCRIPT_DIR}/bao_boot_silicon_kernels.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
export LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"

echo "[check_bao_boot_silicon_kernels] Lean binary : ${LEAN_BIN}"
echo "[check_bao_boot_silicon_kernels] LEAN_PATH   : ${LEAN_PATH}"
echo "[check_bao_boot_silicon_kernels] Proof file  : ${PROOF_FILE}"

# 1. Static source hygiene check (zero forbidden tactics/axioms in non-comment Lean code)
python3 - "${PROOF_FILE}" <<'PY'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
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
print("[check_bao_boot_silicon_kernels] Static hygiene check PASSED (0 sorry/admit/native_decide/bv_decide/axiom/unsafe)")
PY

# 2. Run real Lean 4 kernel under resource limits (6G RAM, no swap, 400% CPU)
{
  echo "# Baochip-1x 11,548-FF Silicon Compiled-Binary Secure-Boot, Crypto & WDT Kernel Lean 4 Verification Log (M8)"
  echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# Lean Version: $(${LEAN_BIN} --version)"
  echo "# Proof File: ${PROOF_FILE}"
  echo "# LEAN_PATH: ${LEAN_PATH}"
  echo "---"
} > "${LOG_FILE}"

START_TS="$(date +%s)"
systemd-run --user --scope --quiet -p MemoryMax=12G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" "${PROOF_FILE}" 2>&1 | tee -a "${LOG_FILE}"
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"
echo "# Elapsed: ${ELAPSED}s" >> "${LOG_FILE}"

# 3. Verify zero warnings/errors, TCB firewall, 17/17 #assert_std3, STD3_GUARD_PASS, and <= std3 axioms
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

if "TCB_FIREWALL_OK: 17 exported theorems audited, 0 forbidden transitive type dependencies" not in log:
    print("ERROR: missing TCB_FIREWALL_OK confirmation!", file=sys.stderr)
    sys.exit(1)

assert_cnt = len(re.findall(r"^#assert_std3\s+BaoX4ProBootSiliconKernels\.", src, flags=re.M))
print_cnt = len(re.findall(r"^#print\s+axioms\s+BaoX4ProBootSiliconKernels\.", src, flags=re.M))
if assert_cnt != 17 or print_cnt != 17:
    print(f"ERROR: expected 17 #assert_std3 and 17 #print axioms, found {assert_cnt} / {print_cnt}", file=sys.stderr)
    sys.exit(1)

if "STD3_GUARD_PASS: verified 17/17 public theorems strictly <= std3" not in log:
    print("ERROR: missing STD3_GUARD_PASS confirmation!", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = log.splitlines()
entries = []
i = 0
while i < len(lines):
    line = lines[i]
    if line.startswith("'BaoX4ProBootSiliconKernels."):
        buf = line
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1
            buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1

if len(entries) != 17:
    print(f"ERROR: expected 17 #print axioms entries, found {len(entries)}", file=sys.stderr)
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

print(f"[check_bao_boot_silicon_kernels] Kernel, TCB firewall & axiom audit PASSED: {len(entries)}/17 theorems strictly <= std3 (#assert_std3 + #print axioms + 0 forbidden TCB deps), 0 warnings, exit 0.")
PY
