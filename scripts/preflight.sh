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

echo "== preflight: 2. firewall & strict hub sync (<1s) =="
timeout 30 python3 -B scripts/check_firewall.py --root "$ROOT" --require-isa --data-proof --purity-ref
timeout 30 python3 -B scripts/sync_hubs.py --root "$ROOT" --check --strict

echo "== preflight: 3. changed .lean hygiene (tokens, <2500 LOC, <=450L/decl, <=100c all, tracked imports, @[expose], P0-5) =="
timeout 30 python3 -B scripts/lean_imports.py preflight-hygiene "$BASE" "$ROOT"

echo "== preflight: 3b. P0-1 TCB diff guard (unsafe) & Kissat Proofs/Spec guards (<1s) =="
timeout 30 python3 -B - "$BASE" "$ROOT" <<'PY'
import re
import subprocess
import sys
from pathlib import Path

base = sys.argv[1]
root = Path(sys.argv[2]).resolve()
sys.path.insert(0, str(root / "scripts"))
from lean_imports import (  # noqa: E402
    TOP_DECL_RE,
    is_kraken_path,
    parse_diff_changed_lines,
    strip_lean_code,
)

UNSAFE_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_'.])unsafe(?![A-Za-z0-9_'])")
PUBLIC_SECTION_RE = re.compile(r"^(?:@\[[^\]]*\]\s+)*public\s+section(?:\s|$)")
KISSAT_PROOFS_PREFIX = "LeanQbe/T/Examples/Kissat/Proofs/"
KISSAT_SPEC_BASE_RE = re.compile(r"^LeanQbe/T/Examples/Kissat/Spec/[^/]+/Base\.lean$")
DEF_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s+)*(?:(?:public|private|protected|noncomputable|unsafe|"
    r"partial|local|scoped|meta|nonrec)\s+)*def\b(?:\s+([^\s:({\[<\"|]+))?"
)
SPEC_TYPE_AFTER_COLON_RE = re.compile(r"\s*Spec(?:\s|\[|$)")

# TODO: remove grandfathered Proofs/ files once refactored from `public section` to `public theorem`.
GRANDFATHERED_PROOFS_PUBLIC_SECTION: frozenset[str] = frozenset({
    "LeanQbe/T/Examples/Kissat/Proofs/Config.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/Basic.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_flag.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_get.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_has_id.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_masks.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_presets.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_restartint.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_stable.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_config_target.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Config/kissat_set_configuration.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Lib/ContractLemmas.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Lib/SubsystemCert.lean",
    # In-flight Wave 0/1 Dimacs PR (fc-kissat-w0-w1-dimacs @ 8242e593):
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/Basic.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_check_model.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_digit.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_ws.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_next_lit.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_parse_header.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_read_nat.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_clause.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_ws1.lean",
    "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_skip_ws_comments.lean",
})

# TODO(Wave 2 Spec/Tiers): remove wmGetSpec/wmSetSpec exemption once moved to Spec/Tiers/*.lean.
GRANDFATHERED_SPEC_BASE_DEFS: dict[str, frozenset[str]] = {
    "LeanQbe/T/Examples/Kissat/Spec/Config/Base.lean": frozenset({"wmGetSpec", "wmSetSpec"}),
}


def run_git(*args: str, text: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=text,
        check=False,
    )


def scan_top_level_sig(text: str, depth: int = 0) -> tuple[str, bool, bool, int]:
    """Return `(prefix_before_assign, has_top_assign, returns_spec, end_depth)` at depth 0."""
    returns_spec = False
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch == ":" and text[i : i + 2] == ":=" and depth == 0:
            return text[:i], True, returns_spec, depth
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if SPEC_TYPE_AFTER_COLON_RE.match(text[i + 1 :]):
                returns_spec = True
        i += 1
    return text, False, returns_spec, depth


def check_spec_base_file(
    rel: str,
    raw_lines: list[str],
    cleaned_lines: list[str],
    changed_lines: set[int],
) -> list[str]:
    """Reject newly added/changed `: Spec` function contracts in `Kissat/Spec/*/Base.lean`."""
    allowed_defs = GRANDFATHERED_SPEC_BASE_DEFS.get(rel, frozenset())
    errs: list[str] = []
    in_def: tuple[str, int, int, list[tuple[int, str]]] | None = None

    def flush_def_sig() -> None:
        nonlocal in_def
        if in_def is None:
            return
        d_name, _, _, sig_parts = in_def
        sig_text = " ".join(part for _, part in sig_parts)
        _, _, returns_spec, _ = scan_top_level_sig(sig_text)
        if returns_spec and d_name not in allowed_defs:
            if any(sln in changed_lines for sln, _ in sig_parts):
                d_start = sig_parts[0][0]
                errs.append(
                    f"{rel}:{d_start}: function `Spec` contract `{d_name}` belongs in "
                    "Spec/<File>/<fn>.lean, not Base.lean"
                )
        in_def = None

    for ln, raw_clean in enumerate(cleaned_lines, 1):
        code = raw_clean.strip()
        if not code:
            continue
        raw_ln = raw_lines[ln - 1]
        indent = len(raw_ln) - len(raw_ln.lstrip())
        if in_def is not None:
            d_name, d_indent, sig_depth, sig_parts = in_def
            if code.startswith(("@[", "|")) or (indent <= d_indent and TOP_DECL_RE.match(code)):
                flush_def_sig()
                if code.startswith("|"):
                    continue
            else:
                if code == "where" or code.endswith(" where"):
                    sig_parts.append((ln, code[:-5].rstrip()))
                    flush_def_sig()
                    continue
                prefix, has_assign, _, next_depth = scan_top_level_sig(code, sig_depth)
                sig_parts.append((ln, prefix))
                if has_assign:
                    flush_def_sig()
                else:
                    in_def = (d_name, d_indent, next_depth, sig_parts)
                continue
        m_def = DEF_START_RE.match(code)
        if m_def:
            d_name = m_def.group(1) or "<anon>"
            if code == "where" or code.endswith(" where"):
                in_def = (d_name, indent, 0, [(ln, code[:-5].rstrip())])
                flush_def_sig()
            else:
                prefix, has_assign, _, next_depth = scan_top_level_sig(code, 0)
                in_def = (d_name, indent, next_depth, [(ln, prefix)])
                if has_assign:
                    flush_def_sig()
    flush_def_sig()
    return errs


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
else:
    add_full_file_lines(changed_lines_map, "ls-files", "-z", "--cached", "--", "*.lean")

add_full_file_lines(
    changed_lines_map, "ls-files", "-z", "--others", "--exclude-standard", "--", "*.lean"
)

errs: list[str] = []
for rel in sorted(changed_lines_map):
    if rel.startswith(("bv_decide_qbe/", "archive/")) or is_kraken_path(rel):
        continue
    p = root / rel
    if not p.is_file():
        continue
    changed_lines = changed_lines_map[rel]
    if not changed_lines:
        continue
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
            errs.append(f"{rel}:{ln}: forbidden TCB token `unsafe` in `{code[:90]}`")

    if (
        rel.startswith(KISSAT_PROOFS_PREFIX)
        and rel.endswith(".lean")
        and rel not in GRANDFATHERED_PROOFS_PUBLIC_SECTION
    ):
        for ln, code in changed_code:
            if PUBLIC_SECTION_RE.match(code):
                errs.append(
                    f"{rel}:{ln}: module-wide `public section` forbidden in Kissat/Proofs/ "
                    "(mark exported theorems `public theorem` directly)"
                )

    if KISSAT_SPEC_BASE_RE.fullmatch(rel):
        errs.extend(check_spec_base_file(rel, raw_lines, cleaned_lines, changed_lines))

if errs:
    print("\n".join(f"FAIL: {e}" for e in errs[:40]), file=sys.stderr)
    sys.exit(1)
print(f"preflight P0-1 / Kissat guards: OK ({len(changed_lines_map)} changed .lean file(s))")
PY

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
