#!/usr/bin/env bash
# <2s local pre-flight gate before launching any `lake build` or posting `[done]`.
# Usage: scripts/preflight.sh [--kissat] [BASE_REF]
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
RUN_KISSAT=0
BASE="HEAD~1"
BASE_SET=0

while [ $# -gt 0 ]; do
  case "$1" in
    --kissat)
      RUN_KISSAT=1
      shift
      ;;
    -h|--help)
      echo "Usage: scripts/preflight.sh [--kissat] [BASE_REF]"
      exit 0
      ;;
    *)
      if [ "$BASE_SET" -eq 0 ]; then
        BASE="$1"
        BASE_SET=1
        shift
      else
        echo "ERROR: unexpected argument: $1" >&2
        exit 2
      fi
      ;;
  esac
done

echo "== preflight: 1. whitespace & conflict markers =="
if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
  git diff --check "$BASE"
else
  git diff --check
fi

echo "== preflight: 1b. commit-message #[0-9]+ guard (<1s) =="
if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
  timeout 15 python3 -B - "$BASE" <<'PY'
import re, subprocess, sys
base = sys.argv[1]
pat = re.compile(r"(?:^|[^0-9A-Za-z_])#[0-9]+")
merge_pfx = re.compile(r"^Merge PR #[0-9]+:")
revs = subprocess.check_output(["git", "rev-list", f"{base}..HEAD"], text=True).split()
bad = []
for sha in revs:
    msg = subprocess.check_output(["git", "log", "-n1", "--format=%B", sha], text=True)
    subj, _, rest = msg.partition("\n")
    cleaned_subj = merge_pfx.sub("", subj, count=1)
    for ln_idx, ln in enumerate([cleaned_subj, *rest.splitlines()], 1):
        m = pat.search(ln)
        if m:
            bad.append(f"{sha[:8]}:{ln_idx}: disallowed '{m.group(0).strip()}' in commit message")
if bad:
    print("FAIL: commit message(s) contain #[0-9]+ GitHub auto-link syntax:", file=sys.stderr)
    for b in bad[:20]:
        print(f"  {b}", file=sys.stderr)
    sys.exit(1)
PY
fi

echo "== preflight: 1c. large-file git-history guard (<1s) =="
timeout 15 python3 -B - "$BASE" "$ROOT" <<'PY'
import sys
from pathlib import Path

base = sys.argv[1]
root = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(root / "scripts"))
from lean_imports import run_git as _run_git  # noqa: E402

NON_LEAN_LIMIT = 100 * 1024  # 102,400 B
LEAN_LIMIT = 256 * 1024      # 262,144 B


def run_git(*args: str, text: bool = True):
    return _run_git(root, *args, text=text)


base_ref: str | None = None
if run_git("rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
    mb = run_git("merge-base", base, "HEAD")
    base_ref = mb.stdout.strip() if (mb.returncode == 0 and mb.stdout.strip()) else base
elif run_git("rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
    base_ref = "HEAD"

candidates: set[str] = set()
if base_ref is not None:
    diff_res = run_git(
        "-c", "core.quotepath=false",
        "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMR",
        base_ref,
        text=False,
    )
    if diff_res.returncode == 0:
        for raw_b in diff_res.stdout.split(b"\0"):
            if raw_b:
                candidates.add(raw_b.decode("utf-8"))
else:
    idx_res = run_git("-c", "core.quotepath=false", "ls-files", "-z", "--cached", text=False)
    if idx_res.returncode == 0:
        for raw_b in idx_res.stdout.split(b"\0"):
            if raw_b:
                candidates.add(raw_b.decode("utf-8"))

untracked_res = run_git(
    "-c", "core.quotepath=false", "ls-files", "-z", "--others", "--exclude-standard", text=False
)
if untracked_res.returncode == 0:
    for raw_b in untracked_res.stdout.split(b"\0"):
        if raw_b:
            candidates.add(raw_b.decode("utf-8"))

errs: list[str] = []
for rel in sorted(candidates):
    p = root / rel
    if not p.is_file():
        continue
    new_size = p.stat().st_size
    limit = LEAN_LIMIT if rel.endswith(".lean") else NON_LEAN_LIMIT
    old_size: int | None = None
    if base_ref is not None:
        sz_res = run_git("cat-file", "-s", f"{base_ref}:{rel}")
        if sz_res.returncode == 0 and sz_res.stdout.strip().isdigit():
            old_size = int(sz_res.stdout.strip())
    if new_size > limit and (old_size is None or new_size > old_size):
        kind = ".lean" if rel.endswith(".lean") else "non-.lean"
        old_desc = "new" if old_size is None else f"was {old_size} B"
        errs.append(
            f"{rel}: large {kind} file ({new_size} B > {limit} B limit, {old_desc}); "
            "fetch large external data outside git or split generated blobs"
        )

if errs:
    print("FAIL: large-file git-history guard rejected oversized file(s):", file=sys.stderr)
    for e in errs[:20]:
        print(f"  {e}", file=sys.stderr)
    sys.exit(1)
PY

echo "== preflight: 2. firewall & strict hub sync (<1s) =="
timeout 30 python3 -B scripts/check_firewall.py --root "$ROOT" --require-isa --data-proof --purity-ref
timeout 30 python3 -B scripts/sync_hubs.py --root "$ROOT" --check --strict

echo "== preflight: 3. changed .lean hygiene (tokens, <2500 LOC, <=450L/decl, <=100c all, tracked imports, @[expose], P0-5) =="
timeout 30 python3 -B scripts/lean_imports.py preflight-hygiene "$BASE" "$ROOT"

echo "== preflight: 3b. P0-1 TCB diff guard (unsafe) & C0 per-function Spec/Proofs guards (<1s) =="
timeout 30 python3 -B - "$BASE" "$ROOT" <<'PY'
import re
import sys
from pathlib import Path

base = sys.argv[1]
root = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(root / "scripts"))
from c0_layout import check_changed_file, check_legacy_ratchet  # noqa: E402
from lean_imports import (  # noqa: E402
    UNSAFE_ALLOWLIST,
    is_kraken_path,
    parse_diff_changed_lines,
    run_git as _run_git,
    strip_lean_code,
)

UNSAFE_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_'.])unsafe(?![A-Za-z0-9_'])")


def run_git(*args: str, text: bool = True):
    return _run_git(root, *args, text=text)


def add_full_file_lines(changed_lines_map: dict[str, set[int]], *git_args: str) -> None:
    res = run_git(*git_args, text=False)
    if res.returncode != 0:
        return
    for raw_b in res.stdout.split(b"\0"):
        if not raw_b:
            continue
        rel = raw_b.decode("utf-8")
        if rel not in changed_lines_map:
            p = root / rel
            if p.is_file():
                n_lines = len(p.read_text(encoding="utf-8").splitlines())
                changed_lines_map[rel] = set(range(1, n_lines + 1))


base_ref: str | None = None
if run_git("rev-parse", "--verify", f"{base}^{{commit}}").returncode == 0:
    mb = run_git("merge-base", base, "HEAD")
    base_ref = mb.stdout.strip() if (mb.returncode == 0 and mb.stdout.strip()) else base
elif run_git("rev-parse", "--verify", "HEAD^{commit}").returncode == 0:
    base_ref = "HEAD"

changed_lines_map: dict[str, set[int]] = {}
if base_ref is not None:
    diff_res = run_git(
        "-c", "core.quotepath=false",
        "diff", "-U0", "--no-renames", "--diff-filter=ACMR",
        "--src-prefix=a/", "--dst-prefix=b/",
        base_ref, "--", "*.lean",
    )
    if diff_res.returncode == 0:
        changed_lines_map.update(parse_diff_changed_lines(diff_res.stdout))
    name_res = run_git(
        "-c", "core.quotepath=false",
        "diff", "--name-only", "-z", "--no-renames", "--diff-filter=ACMR",
        base_ref, "--", "*.lean",
        text=False,
    )
    if name_res.returncode == 0:
        for raw_b in name_res.stdout.split(b"\0"):
            if raw_b:
                changed_lines_map.setdefault(raw_b.decode("utf-8"), set())
else:
    add_full_file_lines(changed_lines_map, "ls-files", "-z", "--cached", "--", "*.lean")

add_full_file_lines(
    changed_lines_map, "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean"
)

errs: list[str] = []
cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
for rel in sorted(changed_lines_map):
    if rel.startswith(("bv_decide_qbe/", "archive/")) or is_kraken_path(rel):
        continue
    p = root / rel
    if not p.is_file():
        continue
    changed_lines = changed_lines_map[rel]
    raw_text = p.read_text(encoding="utf-8")
    raw_lines = raw_text.splitlines()
    cleaned_lines = strip_lean_code(raw_text).splitlines()
    while len(cleaned_lines) < len(raw_lines):
        cleaned_lines.append("")

    changed_code = [
        (ln, cleaned_lines[ln - 1].strip())
        for ln in sorted(changed_lines)
        if 1 <= ln <= len(cleaned_lines) and cleaned_lines[ln - 1].strip()
    ]
    for ln, code in changed_code:
        if UNSAFE_TOKEN_RE.search(code):
            if rel == "scripts/AuditAxioms.lean" and "unsafe enableInitializersExecution" in code:
                continue
            if rel in UNSAFE_ALLOWLIST:
                continue
            errs.append(f"{rel}:{ln}: forbidden TCB token `unsafe` in `{code[:90]}`")

    errs.extend(
        check_changed_file(
            rel,
            raw_text,
            cleaned_lines,
            changed_lines,
            root,
            raw_lines=raw_lines,
            cfn_cache=cfn_cache,
            fail_on_gf_r7=True,
        )
    )

errs.extend(check_legacy_ratchet(changed_lines_map, base_ref, root, cfn_cache=cfn_cache))

if errs:
    print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
    sys.exit(1)
print(f"preflight P0-1 / Kissat guards: OK ({len(changed_lines_map)} changed .lean file(s))")
PY

# 3c. README claims & manifest soundness guard (<0.5s; skipped in minimal sandbox tests where the
# helper script isn't staged into the temporary git worktree).
if [ -f "$ROOT/scripts/check_readme_claims.py" ]; then
  echo "== preflight: 3c. README soundness claims & manifest guard (<1s) =="
  timeout 15 python3 -B "$ROOT/scripts/check_readme_claims.py" --root "$ROOT" --fast
fi

# 3c2. Static headlines.d/ module-existence & duplicate guard (<0.1s).
if [ -d "$ROOT/scripts/headlines.d" ]; then
  echo "== preflight: 3c2. headlines.d/ static module & duplicate guard (<1s) =="
  timeout 15 python3 -B - "$ROOT" <<'PY'
import sys
from pathlib import Path
root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "scripts"))
from lean_imports import check_headlines_static
errs = check_headlines_static(root)
if errs:
    print("FAIL: scripts/headlines.d/ static check failed:", file=sys.stderr)
    for e in errs[:40]:
        print(f"  {e}", file=sys.stderr)
    sys.exit(1)
PY
fi

# 3c3. Claims X64/Arm64 parity guard when LeanQbe/Claims/ changes (<0.2s).
if [ -f "$ROOT/scripts/check_claims_parity.py" ]; then
  claims_changed="$({
    if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
      git diff --name-only "$BASE" -- LeanQbe/Claims/ 2>/dev/null || true
    else
      git diff --name-only HEAD -- LeanQbe/Claims/ 2>/dev/null || true
    fi
    git ls-files --others --exclude-standard LeanQbe/Claims/ 2>/dev/null || true
  } | head -n 1 || true)"
  if [ -n "$claims_changed" ]; then
    echo "== preflight: 3c3. LeanQbe/Claims/ X64/Arm64 parity guard (<1s) =="
    timeout 15 python3 -B "$ROOT/scripts/check_claims_parity.py" --root "$ROOT"
  fi
fi

# 3d. Zero-dep `native/` TCB guard (Init-only, <=40 C lines, 0 `import all LeanQbeNative` repo-wide).
if [ -f "$ROOT/native/check.sh" ]; then
  echo "== preflight: 3d. native/ TCB & import-all guard (<1s) =="
  timeout 30 bash "$ROOT/native/check.sh" --static-only
fi

# 3e. Pack64VM primary switch-cliff & disasm guard (<1s; gracefully skips `.o` when unbuilt).
if [ -f "$ROOT/scripts/check_pack64_vm.py" ]; then
  echo "== preflight: 3e. Pack64VM primary switch-cliff & disasm guard (<1s) =="
  timeout 30 python3 -B "$ROOT/scripts/check_pack64_vm.py" --root "$ROOT"
fi

# 4. If any Kissat C0 source changed, run <1s C99 extract + clang syntax/warning check!
kissat_c0_changed="$({
  if git rev-parse --verify "${BASE}^{commit}" >/dev/null 2>&1; then
    git diff --name-only --diff-filter=ACMR "$BASE" 2>/dev/null || true
  else
    git diff --name-only --diff-filter=ACMR HEAD 2>/dev/null || true
  fi
  git ls-files --others --exclude-standard LeanQbe/T/Examples/Kissat 2>/dev/null || true
} | sort -u \
  | grep -E '^LeanQbe/T/Examples/Kissat/(Src/)?[^/]*\.lean$' \
  | grep -vE '(Proof|Lemmas|Spec|Arena|Inl|Hub|Bridge|Nv|SatSound)[0-9]*\.lean$' || true)"

if [ -n "$kissat_c0_changed" ]; then
  echo "== preflight: 4. Kissat C0-direct C99 syntax & warning fail-fast (<1s) =="
  TMP_C="$(mktemp "${TMPDIR:-/tmp}/preflight-c0.XXXXXX.c")"
  trap 'rm -f "$TMP_C"' EXIT
  TGT="fidelity"
  timeout 30 python3 -B bench/kissat/extract_c0_direct.py --target "$TGT" --out "$TMP_C"
  timeout 30 clang -std=c99 -O2 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror \
    -Wno-unused-variable -ILeanQbe/T/Frontend/C0 -fsyntax-only "$TMP_C"
  echo "preflight C0-direct ($TGT): OK (c0_sha256=$(sha256sum "$TMP_C" | awk '{print $1}'))"
fi

if [ "$RUN_KISSAT" -eq 1 ]; then
  echo "== preflight: 5. Kissat dual-arch fast preflight gate =="
  bash "$ROOT/scripts/kissat_fast_check.sh"
fi

echo "== preflight: ALL PASSED =="
