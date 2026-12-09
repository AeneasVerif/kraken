#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
cd "$ROOT"
# shellcheck source=../../scripts/common.sh
source "$REPO_ROOT/scripts/common.sh"

RUN_SCOPE=()
build_cgroup_cmd RUN_SCOPE 18G "" leanqbe-builds.slice -- \
  env LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true LEAN_NUM_THREADS=4

echo "== [1/4] scan sundance_tactic/*.lean for forbidden tokens (0 axiom/sorry/import all) =="
timeout 60 python3 -B - <<'PY'
import pathlib, re, sys

files = sorted(f for f in pathlib.Path(".").rglob("*.lean") if ".lake" not in f.parts)

def strip_lean(src: str) -> str:
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1; i += 2; continue
            if ch == "-" and nxt == "/":
                depth -= 1; i += 2; continue
            if ch == "\n":
                out.append("\n")
            i += 1; continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                if src[i + 1] == "\n": out.append("\n")
                i += 2; continue
            if ch == '"':
                in_str = False; i += 1; continue
            if ch == "\n": out.append("\n")
            i += 1; continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1; i += 2; continue
        if ch == '"':
            in_str = True; out.append('""'); i += 1; continue
        out.append(ch)
        i += 1
    return "".join(out)

tok_re = re.compile(
    r"\b(?:sorry|admit|bv_decide|native_decide|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|decide\s+\+native"
)
axiom_re = re.compile(
    r"(?:^|;)\s*(?:(?:public|private|protected|unsafe|noncomputable|local|scoped)\s+)*axiom\b"
)
imp_all_re = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+all\b")
imp_by_re = re.compile(r"@\[[^\]]*\bimplemented_by\b")

hits = []
for f in files:
    cleaned = strip_lean(f.read_text(encoding="utf-8"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        if (
            tok_re.search(line)
            or axiom_re.search(line)
            or imp_all_re.match(line)
            or imp_by_re.search(line)
        ):
            hits.append(f"{f}:{lineno}: {line.strip()}")

if hits:
    print("\n".join(hits), file=sys.stderr)
    sys.exit(1)
print(f"token scan: OK ({len(files)} .lean files, 0 axiom / 0 sorry / 0 import all)")
PY

echo "== [2/4] build C99 solver (native/build.sh) =="
timeout 600 bash "$ROOT/native/build.sh"

echo "== [3/4] lake build --wfail SundanceTactic SundanceTacticTest =="
timeout 1800 "${RUN_SCOPE[@]}" lake build --wfail SundanceTactic SundanceTacticTest

echo "== [4/4] native solver parity smoke (native/test.sh) =="
timeout 600 env SUNDANCE_PARITY_INTERP="${SUNDANCE_PARITY_INTERP:-0}" bash "$ROOT/native/test.sh"

echo "== sundance_tactic/scripts/check.sh: ALL PASSED =="
