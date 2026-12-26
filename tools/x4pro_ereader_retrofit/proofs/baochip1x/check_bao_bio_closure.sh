#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DMA_FILE="${SCRIPT_DIR}/BaoX4ProBioClosureProof.lean"
DMA_LOG="${SCRIPT_DIR}/bao_bio_closure.log"
TOP_FILE="${SCRIPT_DIR}/BaoX4ProBioTopImemLoadProof.lean"
TOP_LOG="${SCRIPT_DIR}/bao_bio_top_imem_load.log"

LEAN_BIN="/usr/local/google/home/andreser/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-12-07/bin/lean"
export LEAN_PATH="/usr/local/google/home/andreser/kraken/leanqbe/wt/audit-fix-branch/.lake/build/lib/lean"
OLEAN_DIR="${SCRIPT_DIR}/.olean"
mkdir -p "${OLEAN_DIR}"

run_and_audit() {
  local proof_file="$1"
  local log_file="$2"
  local ns="$3"
  local expected_cnt="$4"
  local label="$5"

  echo "[check_bao_bio_closure] Checking ${label}: ${proof_file}"
  python3 - "${proof_file}" "${label}" <<'PY'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
label = sys.argv[2]
out, i, n, depth = [], 0, len(src), 0
while i < n:
    if depth == 0 and src[i:i+2] == "--":
        while i < n and src[i] != "\n":
            i += 1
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
    for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom", "unsafe"):
        if re.search(r"\b" + bad + r"\b", line):
            print(f"ERROR [{label}]: forbidden token '{bad}' at line {lineno}: {line}", file=sys.stderr)
            sys.exit(1)
print(f"[check_bao_bio_closure] {label}: static hygiene PASSED")
PY

  {
    echo "# ${label} Lean 4 Verification Log"
    echo "# Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "# Lean Version: $(${LEAN_BIN} --version)"
    echo "# Proof File: ${proof_file}"
    echo "# LEAN_PATH: ${LEAN_PATH}"
    echo "---"
  } > "${log_file}"

  local start_ts end_ts elapsed base_mod
  base_mod="$(basename "${proof_file}" .lean)"
  start_ts="$(date +%s)"
  systemd-run --user --scope --quiet -p MemoryMax=6G -p MemorySwapMax=0 -p CPUQuota=400% -- \
    "${LEAN_BIN}" -o "${OLEAN_DIR}/${base_mod}.olean" "${proof_file}" 2>&1 | tee -a "${log_file}"
  end_ts="$(date +%s)"
  elapsed="$((end_ts - start_ts))"
  echo "# Elapsed: ${elapsed}s" >> "${log_file}"

  python3 - "${log_file}" "${ns}" "${expected_cnt}" "${label}" <<'PY'
import re, sys
log = open(sys.argv[1], "r", encoding="utf-8").read()
ns, expected, label = sys.argv[2], int(sys.argv[3]), sys.argv[4]
if re.search(r"(^|\n).*: warning:", log):
    print(f"ERROR [{label}]: Lean emitted warnings!", file=sys.stderr); sys.exit(1)
if re.search(r"(^|\n).*: error", log):
    print(f"ERROR [{label}]: Lean emitted errors!", file=sys.stderr); sys.exit(1)
guard_str = f"STD3_GUARD_PASS: verified {expected}/{expected} public theorems strictly <= std3"
if guard_str not in log:
    print(f"ERROR [{label}]: missing '{guard_str}'", file=sys.stderr); sys.exit(1)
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
    print(f"ERROR [{label}]: expected {expected} #print axioms entries, found {len(entries)}", file=sys.stderr)
    sys.exit(1)
for ent in entries:
    if "does not depend on any axioms" in ent:
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ent)
    if not m:
        print(f"ERROR [{label}]: malformed axiom entry: {ent}", file=sys.stderr); sys.exit(1)
    bad = {a.strip() for a in m.group(1).split(",") if a.strip()} - allowed
    if bad:
        print(f"ERROR [{label}]: disallowed axioms {bad} in {ent}", file=sys.stderr); sys.exit(1)
print(f"[check_bao_bio_closure] {label}: PASSED {expected}/{expected} strictly <= std3, 0 warnings")
PY
}

run_and_audit "${DMA_FILE}" "${DMA_LOG}" "BaoX4ProBioClosure" 8 "Core3-DMA-RTL-Closure"
run_and_audit "${TOP_FILE}" "${TOP_LOG}" "BaoX4ProBioTopImemLoad" 3 "TopImemLoadLift-11849FF"
echo "[check_bao_bio_closure] ALL 11/11 theorems verified strictly <= std3 (0 warnings)."
