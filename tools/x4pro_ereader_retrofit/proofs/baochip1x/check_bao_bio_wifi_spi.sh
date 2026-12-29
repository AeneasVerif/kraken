#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROOF_FILE="${SCRIPT_DIR}/BaoX4ProBioWifiSpiProof.lean"
LOG_FILE="${SCRIPT_DIR}/bao_bio_wifi_spi.log"
C_FILE="${SCRIPT_DIR}/../../fw/baochip1x/bao_frontlight_wifi_companion.c"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
export LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"
OLEAN_DIR="${SCRIPT_DIR}/.olean"
mkdir -p "${OLEAN_DIR}"

echo "[check_bao_bio_wifi_spi] Auditing verbatim C words + static hygiene: ${PROOF_FILE}"
python3 - "${PROOF_FILE}" "${C_FILE}" <<'PY'
import re, sys

lean_src = open(sys.argv[1], "r", encoding="utf-8").read()
c_src = open(sys.argv[2], "r", encoding="utf-8").read()

# 1. Strip comments and audit forbidden tokens
out, i, n, depth = [], 0, len(lean_src), 0
while i < n:
    if depth == 0 and lean_src[i:i+2] == "--":
        while i < n and lean_src[i] != "\n":
            i += 1
    elif lean_src[i:i+2] == "/-":
        depth += 1; i += 2
    elif depth > 0 and lean_src[i:i+2] == "-/":
        depth -= 1; i += 2
    elif depth == 0:
        out.append(lean_src[i]); i += 1
    else:
        if lean_src[i] == "\n":
            out.append("\n")
        i += 1
clean = "".join(out)
for lineno, line in enumerate(clean.splitlines(), 1):
    if re.search(r"^\s*#print\s+axioms\b", line):
        continue
    for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom", "unsafe"):
        if re.search(r"\b" + bad + r"\b", line):
            print(f"ERROR: forbidden token '{bad}' at line {lineno}: {line}", file=sys.stderr)
            sys.exit(1)

# 2. Verify exact 46-word bit-for-bit equality with C source BAO_BIO_CORE0_SPI_IMEM
m_c = re.search(r"BAO_BIO_CORE0_SPI_IMEM\[[^\]]*\]\s*=\s*\{([^}]*)\}", c_src, re.S)
assert m_c, "BAO_BIO_CORE0_SPI_IMEM not found in C source"
c_words = [int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]{8})u?", m_c.group(1))]
m_l = re.search(r"def\s+baoBioCore0WifiSpiWords\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*\[([^\]]*)\]", clean, re.S)
assert m_l, "baoBioCore0WifiSpiWords not found in Lean source"
l_words = [int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]{8})#32", m_l.group(1))]
assert len(c_words) == 46 and c_words == l_words, (
    f"C/Lean word mismatch: len(c)={len(c_words)} len(l)={len(l_words)}"
)
print(f"[check_bao_bio_wifi_spi] static hygiene + 46/46 verbatim C word match PASSED")
PY

{
  echo "# BaoX4ProBioWifiSpi Lean 4 Verification Log"
  echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "# Lean Version: $(${LEAN_BIN} --version)"
  echo "# Proof File: ${PROOF_FILE}"
  echo "# LEAN_PATH: ${LEAN_PATH}"
  echo "---"
} > "${LOG_FILE}"

START_TS="$(date +%s)"
systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  "${LEAN_BIN}" -o "${OLEAN_DIR}/BaoX4ProBioWifiSpiProof.olean" "${PROOF_FILE}" 2>&1 | tee -a "${LOG_FILE}"
END_TS="$(date +%s)"
ELAPSED="$((END_TS - START_TS))"
echo "# Elapsed: ${ELAPSED}s" >> "${LOG_FILE}"

python3 - "${LOG_FILE}" "BaoX4ProBioWifiSpi" 8 <<'PY'
import re, sys
log = open(sys.argv[1], "r", encoding="utf-8").read()
ns, expected = sys.argv[2], int(sys.argv[3])
if re.search(r"(^|\n).*: warning:", log):
    print("ERROR: Lean emitted warnings!", file=sys.stderr); sys.exit(1)
if re.search(r"(^|\n).*: error", log):
    print("ERROR: Lean emitted errors!", file=sys.stderr); sys.exit(1)
guard_str = f"STD3_GUARD_PASS: verified {expected}/{expected} public theorems strictly <= std3"
if guard_str not in log:
    print(f"ERROR: missing '{guard_str}'", file=sys.stderr); sys.exit(1)
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = log.splitlines()
entries, i = [], 0
while i < len(lines):
    if lines[i].startswith(f"'{ns}."):
        buf = lines[i]
        while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
            i += 1; buf += " " + lines[i].strip()
        entries.append(buf)
    i += 1
if len(entries) != expected:
    print(f"ERROR: expected {expected} #print axioms entries, found {len(entries)}", file=sys.stderr)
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
print(f"[check_bao_bio_wifi_spi] PASSED {expected}/{expected} public theorems strictly <= std3, 0 warnings")
PY
echo "[check_bao_bio_wifi_spi] Elapsed: ${ELAPSED}s"
