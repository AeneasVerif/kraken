#!/usr/bin/env python3
"""Mechanically verify LeanKernel upstream Lean 4.38.0 fidelity ledger & deviation patches.

Checks:
1. Every compiled C0 / C++0 / c0++1 function in LeanQbe/T/Examples/LeanKernel/
   (excluding standalone Accel/ and explicit test/mutation drivers) is explicitly
   listed in its per-file section of UPSTREAM_FIDELITY.md (zero undocumented fns).
2. Every symbol listed in the LeanKernel Function(s) column of UPSTREAM_FIDELITY.md
   exists in the corresponding .lean file (zero stale symbols, zero wildcards).
3. UPSTREAM_FIDELITY.md exists, is < 102,400 B, cites pinned Lean 4.38.0 SHA
   6cb9bf8b09, and defines every [DIV-*] tag referenced in its tables.
4. LeanQbe/T/Examples/LeanKernel/deviations/ exists, contains paired *.md / *.patch
   files (at least 01_jit_hook.{md,patch}), each strictly < 102,400 B, valid
   unified diffs referencing live repository paths, and cross-referenced from
   UPSTREAM_FIDELITY.md.

Optional flags:
  --verify-revert            Verify LIFO reverse application (`git apply --check -R`
                             and `git apply -R`) of all `deviations/*.patch` (individually
                             from top of stack and stacked together back to pure upstream)
                             plus byte-for-byte forward round-trip in a temporary copy.
  --verify-upstream <PATH>   Verify every `src/...:L1[-L2]` citation against an
                             upstream Lean 4.38.0 checkout.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

NON_LEAN_LIMIT = 100 * 1024  # 102,400 B (matches scripts/preflight.sh step_1c)
UPSTREAM_PIN_SHA = "6cb9bf8b09"

# Non-kernel-port drivers embedded inside proof/test files.
EXCLUDED_REL_FILES: frozenset[str] = frozenset(
    {
        "Runtime/Cert.lean",
        "SingleFile/MutationTest.lean",
    }
)

NOT_FN_NAMES: frozenset[str] = frozenset(
    {
        "if",
        "else",
        "while",
        "for",
        "switch",
        "return",
        "sizeof",
        "static_assert",
        "struct",
        "class",
        "enum",
        "union",
        "namespace",
        "typedef",
        "using",
        "do",
        "catch",
        "try",
        "case",
        "default",
        "operator",
        "public",
        "private",
        "protected",
        "extern",
        "template",
        "typename",
        "const",
        "constexpr",
    }
)

COMPILED_BLOCK_PRE_RE = re.compile(
    r"^[ \t]*(?:(?:lk_c0!|lk_cpp0!|lk_c0pp1!|lk_c0pp1_cyclic!|c0!|cpp0!)\s+\w+"
    r"|(?:private\s+)?meta\s+def\s+lkTc\w+CppSrc\d*\s*:)",
    re.MULTILINE,
)

COMPILED_BLOCK_PREFIX_RE = re.compile(
    r"^(?:(?:lk_c0!|lk_cpp0!|lk_c0pp1!|lk_c0pp1_cyclic!|c0!|cpp0!)\s+\w+"
    r"|(?:private\s+)?meta\s+def\s+lkTc\w+CppSrc\d*\s*:\s*String\s*:=)$"
)

FN_HDR_RE = re.compile(
    r"((?:[A-Za-z_][A-Za-z0-9_]*::)*~?[A-Za-z_][A-Za-z0-9_]*)"
    r"\s*\(([^()]*)\)\s*(?:const\s*)?(?::[^{]*)?$"
)

FILE_SECTION_RE = re.compile(r"^####\s+`([^`]+\.lean)`")
DIV_TAG_RE = re.compile(r"\[DIV-[A-Z0-9_-]+\]")
DIV_DEF_RE = re.compile(r"\*\*`(\[DIV-[A-Z0-9_-]+\])`")
BACKTICK_TOK_RE = re.compile(r"`([^`]+)`")
UPSTREAM_CITE_RE = re.compile(
    r"`(src/[A-Za-z0-9_./-]+\.(?:h|hpp|cpp|lean)):(\d+)(?:-(\d+))?`"
)


_C_COMMENT_OR_STR_RE = re.compile(
    r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|//[^\n]*|/\*[\s\S]*?\*/'
)
_NON_NL_RE = re.compile(r"[^\n]")
_LEAN_SCAN_RE = re.compile(r'--|/-|"')
_LEAN_STR_BODY_RE = re.compile(r'(?:\\.|[^"\\])*"', re.DOTALL)
_UNESC_RE = re.compile(r"\\(.)", re.DOTALL)
_C_TOK_RE = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|[{}]')


def strip_c_comments(s: str) -> str:
    """Replace // and /* */ comments with spaces while preserving strings and line structure."""
    def _repl(m: re.Match[str]) -> str:
        tok = m.group(0)
        if tok[0] in ('"', "'"):
            return tok
        return _NON_NL_RE.sub(" ", tok)

    return _C_COMMENT_OR_STR_RE.sub(_repl, s)


def extract_compiled_c_blocks(src: str) -> list[str]:
    """Extract compiled C0/C++0/c0++1 string blocks (excluding c0_header!/cpp0_header!)."""
    blocks: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        m = _LEAN_SCAN_RE.search(src, i)
        if m is None:
            break
        pos = m.start()
        tok = m.group(0)
        if tok == "--":
            nl = src.find("\n", pos + 2)
            i = n if nl == -1 else nl + 1
            continue
        if tok == "/-":
            depth = 1
            i = pos + 2
            while i < n and depth > 0:
                nxt_open = src.find("/-", i)
                nxt_close = src.find("-/", i)
                if nxt_close == -1:
                    i = n
                    break
                if nxt_open != -1 and nxt_open < nxt_close:
                    depth += 1
                    i = nxt_open + 2
                else:
                    depth -= 1
                    i = nxt_close + 2
            continue
        # Double-quoted string literal
        line_start = src.rfind("\n", 0, pos) + 1
        prefix = src[line_start:pos].strip()
        ms = _LEAN_STR_BODY_RE.match(src, pos + 1)
        if ms is None:
            break
        raw_body = src[pos + 1 : ms.end() - 1]
        i = ms.end()
        if COMPILED_BLOCK_PREFIX_RE.match(prefix) and "{" in raw_body and "}" in raw_body:
            body = _UNESC_RE.sub(
                lambda em: {"n": "\n", '"': '"', "\\": "\\"}.get(em.group(1), em.group(1)),
                raw_body,
            )
            blocks.append(body)
    return blocks


def extract_compiled_fns_from_block(raw_text: str) -> list[str]:
    """Extract compiled top-level, namespace-level, and out-of-line method definitions."""
    cleaned = strip_c_comments(raw_text)
    n = len(cleaned)
    stack: list[str] = []
    fns: list[str] = []
    pos = 0
    while pos < n:
        m = _C_TOK_RE.search(cleaned, pos)
        if m is None:
            break
        tok = m.group(0)
        i = m.start()
        if tok[0] in ('"', "'"):
            pos = m.end()
            continue
        if tok == "{":
            j = i - 1
            while j >= 0 and cleaned[j] not in ";{}":
                j -= 1
            hdr = cleaned[j + 1 : i].strip()
            hdr_lines = [l for l in hdr.splitlines() if not l.lstrip().startswith("#")]
            hdr_clean = " ".join(l.strip() for l in hdr_lines).strip()
            if any(x == "fn" for x in stack):
                stack.append("other")
                pos = i + 1
                continue
            if re.match(r'^extern\s+"C"\s*$', hdr_clean) or re.match(
                r"^namespace\b", hdr_clean
            ):
                stack.append("ns")
                pos = i + 1
                continue
            mc = re.match(
                r"^(?:template\s*<[^>]*>\s*)?(?:class|struct)\s+([A-Za-z_][A-Za-z0-9_]*)",
                hdr_clean,
            )
            if mc and "(" not in hdr_clean:
                stack.append(f"class:{mc.group(1)}")
                pos = i + 1
                continue
            if (
                re.match(r"^(?:typedef\s+)?(?:struct|union|enum)\b", hdr_clean)
                and "(" not in hdr_clean
            ):
                stack.append("other")
                pos = i + 1
                continue
            m_fn = FN_HDR_RE.search(hdr_clean)
            if m_fn:
                fname = m_fn.group(1)
                short = fname.split("::")[-1].lstrip("~")
                if short not in NOT_FN_NAMES and not hdr_clean.startswith("typedef"):
                    depth = 1
                    k = i + 1
                    while k < n and depth > 0:
                        mk = _C_TOK_RE.search(cleaned, k)
                        if mk is None:
                            k = n
                            break
                        tk = mk.group(0)
                        k = mk.end()
                        if tk == "{":
                            depth += 1
                        elif tk == "}":
                            depth -= 1
                    in_class = any(x.startswith("class:") for x in stack)
                    if not in_class and not re.search(r"\binline\b", hdr_clean):
                        fns.append(fname)
                    pos = k
                    continue
            stack.append("other")
            pos = i + 1
            continue
        else:  # "}"
            if stack:
                stack.pop()
            pos = i + 1
            continue
    return fns


def collect_leankernel_c0_fns(lk_root: Path) -> dict[str, list[str]]:
    """Return {rel_path: [fn_names...]} for all compiled C0/C++0/c0++1 files in LeanKernel."""
    result: dict[str, list[str]] = {}
    for p in sorted(lk_root.rglob("*.lean")):
        rel = p.relative_to(lk_root).as_posix()
        if rel.startswith("Accel/") or rel in EXCLUDED_REL_FILES:
            continue
        txt = p.read_text(encoding="utf-8")
        if not COMPILED_BLOCK_PRE_RE.search(txt):
            continue
        fns: list[str] = []
        for blk in extract_compiled_c_blocks(txt):
            fns.extend(extract_compiled_fns_from_block(blk))
        if fns:
            result[rel] = fns
    return result


def parse_fidelity_ledger(
    ledger_text: str,
) -> tuple[dict[str, list[str]], set[str], set[str], list[str]]:
    """Parse per-file LeanKernel function tables, defined [DIV-*] tags, and cited [DIV-*] tags."""
    errors: list[str] = []
    file_fns: dict[str, list[str]] = {}
    current_file: str | None = None
    in_table = False
    lk_col_idx = 2
    cited_divs: set[str] = set()

    for lineno, raw in enumerate(ledger_text.splitlines(), 1):
        line = raw.strip()
        m_sec = FILE_SECTION_RE.match(line)
        if m_sec:
            current_file = m_sec.group(1)
            in_table = False
            if current_file in file_fns:
                errors.append(
                    f"UPSTREAM_FIDELITY.md:{lineno}: duplicate section for `{current_file}`"
                )
            else:
                file_fns[current_file] = []
            continue
        if line.startswith("## ") or line.startswith("### "):
            current_file = None
            in_table = False
            continue
        if current_file is None:
            continue
        if not line.startswith("|"):
            in_table = False
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) < 4:
            continue
        # Detect header row vs separator row vs data row
        if all(set(c) <= {"-", ":", " "} and "-" in c for c in cells):
            in_table = True
            continue
        if not in_table:
            # Header row: find LeanKernel Function(s) column
            for idx, hdr in enumerate(cells):
                if "leankernel" in hdr.lower():
                    lk_col_idx = idx
                    break
            continue

        # Data row inside a per-file correspondence table
        for tag in DIV_TAG_RE.findall(line):
            cited_divs.add(tag)

        if lk_col_idx >= len(cells):
            errors.append(
                f"UPSTREAM_FIDELITY.md:{lineno}: table row has fewer columns than header"
            )
            continue
        lk_cell = cells[lk_col_idx]
        for tok in BACKTICK_TOK_RE.findall(lk_cell):
            if "*" in tok or "{" in tok or "}" in tok:
                errors.append(
                    f"UPSTREAM_FIDELITY.md:{lineno}: wildcard/brace glob `{tok}` not allowed "
                    f"in `{current_file}` table; list every function explicitly"
                )
                continue
            file_fns[current_file].append(tok)

    # Extract defined [DIV-*] tags from Section 3 (or anywhere marked **`[DIV-...]`**)
    defined_divs = set(DIV_DEF_RE.findall(ledger_text))
    return file_fns, defined_divs, cited_divs, errors


def check_deviations(
    repo_root: Path,
    lk_root: Path,
    ledger_text: str,
    verify_revert: bool,
) -> tuple[int, list[str]]:
    """Verify deviations/*.{md,patch} presence, pairing, size < 102,400 B, and diff validity."""
    errors: list[str] = []
    dev_dir = lk_root / "deviations"
    if not dev_dir.is_dir():
        return 0, [f"missing deviations directory: {dev_dir.relative_to(repo_root)}"]

    patches = sorted(dev_dir.glob("*.patch"))
    docs = sorted(dev_dir.glob("*.md"))
    if not patches:
        errors.append("deviations/: no *.patch files found (expected at least 01_jit_hook.patch)")

    patch_stems = {p.stem for p in patches}
    doc_stems = {d.stem for d in docs}
    for req in ("01_jit_hook", "02_std3_clean_caching"):
        if req not in patch_stems:
            errors.append(f"deviations/: missing required `{req}.patch`")
    for stem in sorted(patch_stems - doc_stems):
        errors.append(f"deviations/: `{stem}.patch` missing companion `{stem}.md`")
    for stem in sorted(doc_stems - patch_stems):
        errors.append(f"deviations/: `{stem}.md` missing companion `{stem}.patch`")

    for entry in sorted(dev_dir.iterdir()):
        if not entry.is_file():
            continue
        rel = entry.relative_to(repo_root).as_posix()
        sz = entry.stat().st_size
        if sz == 0:
            errors.append(f"{rel}: file is empty (0 B)")
        if sz >= NON_LEAN_LIMIT:
            errors.append(f"{rel}: size {sz} B >= {NON_LEAN_LIMIT} B limit")
        if entry.suffix in (".md", ".patch") and entry.name not in ledger_text:
            errors.append(
                f"UPSTREAM_FIDELITY.md: missing cross-reference to `deviations/{entry.name}`"
            )

    all_touched_rels: set[str] = set()
    for patch in patches:
        rel = patch.relative_to(repo_root).as_posix()
        txt = patch.read_text(encoding="utf-8")
        targets_checked = 0
        has_minus_hdr = False
        has_plus_hdr = False
        has_hunk = False
        in_file_hdr = False
        for ln in txt.splitlines():
            if ln.startswith("diff --git "):
                in_file_hdr = True
                continue
            if ln.startswith("@@ "):
                in_file_hdr = False
                has_hunk = True
                continue
            if in_file_hdr:
                if ln.startswith("--- "):
                    has_minus_hdr = True
                    if ln.startswith("--- b/"):
                        errors.append(
                            f"{rel}: reversed diff header `{ln}` (expected canonical `--- a/...`)"
                        )
                    elif ln.startswith("--- a/"):
                        all_touched_rels.add(ln[6:].strip())
                elif ln.startswith("+++ "):
                    has_plus_hdr = True
                    if ln.startswith("+++ a/"):
                        errors.append(
                            f"{rel}: reversed diff header `{ln}` (expected canonical `+++ b/...`)"
                        )
                    elif ln.startswith("+++ b/"):
                        targets_checked += 1
                        target_rel = ln[6:].strip()
                        all_touched_rels.add(target_rel)
                        target = repo_root / target_rel
                        if not target.is_file():
                            errors.append(
                                f"{rel}: patch target `{target_rel}` does not exist in repository"
                            )
        if not (has_minus_hdr and has_plus_hdr and has_hunk):
            errors.append(f"{rel}: not a valid unified diff (missing ---/+++/@@ headers)")
            continue
        if targets_checked == 0:
            errors.append(
                f"{rel}: 0 canonical `+++ b/...` patch targets verified (vacuous diff)"
            )

    if verify_revert and patches and not errors:
        errors.extend(_verify_patch_stack_revert(repo_root, patches, all_touched_rels))

    return len(patches), errors


def _verify_patch_stack_revert(
    repo_root: Path,
    patches: list[Path],
    touched_rels: set[str],
) -> list[str]:
    """Verify LIFO reverse patch stack (`git apply -R` top-to-bottom) and forward round-trip."""
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="lk_verify_revert_") as tmp_dir:
        tmp_root = Path(tmp_dir)
        subprocess.run(
            ["git", "-C", str(tmp_root), "init", "-q"],
            capture_output=True,
            check=False,
        )
        for rel_s in sorted(touched_rels):
            src = repo_root / rel_s
            if src.is_file():
                dst = tmp_root / rel_s
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)

        # 1. LIFO reverse stack: verifies top patch alone (e.g. 02) and stacked revert (02 -> 01).
        for patch in reversed(patches):
            rel = patch.relative_to(repo_root).as_posix()
            for flags in (["apply", "--check", "-R"], ["apply", "-R"]):
                proc = subprocess.run(
                    ["git", "-C", str(tmp_root), *flags, str(patch)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc.returncode != 0:
                    msg = (proc.stderr or proc.stdout).strip().splitlines()[:3]
                    errors.append(
                        f"{rel}: `git {' '.join(flags)}` failed in LIFO stack: {' | '.join(msg)}"
                    )
                    return errors

        # 2. Forward round-trip: re-apply 01 -> 02 and check byte-for-byte identity with repo_root.
        for patch in patches:
            rel = patch.relative_to(repo_root).as_posix()
            proc = subprocess.run(
                ["git", "-C", str(tmp_root), "apply", str(patch)],
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode != 0:
                msg = (proc.stderr or proc.stdout).strip().splitlines()[:3]
                errors.append(
                    f"{rel}: forward round-trip `git apply` failed: {' | '.join(msg)}"
                )
                return errors

        for rel_s in sorted(touched_rels):
            orig = repo_root / rel_s
            rt_f = tmp_root / rel_s
            if orig.is_file() != rt_f.is_file() or (
                orig.is_file() and orig.read_bytes() != rt_f.read_bytes()
            ):
                errors.append(
                    f"{rel_s}: forward round-trip mismatch after LIFO revert + re-apply"
                )
    return errors


def verify_upstream_citations(ledger_text: str, upstream_root: Path) -> list[str]:
    """Verify every `src/...:L1[-L2]` upstream citation exists and is within line bounds."""
    errors: list[str] = []
    cache: dict[str, int] = {}
    for m in UPSTREAM_CITE_RE.finditer(ledger_text):
        rel = m.group(1)
        start = int(m.group(2))
        end = int(m.group(3)) if m.group(3) else start
        if rel not in cache:
            p = upstream_root / rel
            if not p.is_file():
                cache[rel] = -1
            else:
                cache[rel] = len(p.read_text(encoding="utf-8", errors="replace").splitlines())
        nlines = cache[rel]
        if nlines < 0:
            errors.append(f"upstream citation `{rel}`: file not found under {upstream_root}")
        elif start < 1 or end < start or end > nlines:
            errors.append(
                f"upstream citation `{rel}:{start}-{end}` out of range (file has {nlines} lines)"
            )
    return errors


def check_repo(
    repo_root: Path,
    verify_revert: bool,
    upstream_root: Path | None,
) -> tuple[int, int, int, list[str]]:
    errors: list[str] = []
    lk_root = repo_root / "LeanQbe" / "T" / "Examples" / "LeanKernel"
    ledger_path = lk_root / "UPSTREAM_FIDELITY.md"
    if not ledger_path.is_file():
        return 0, 0, 0, [f"missing fidelity ledger: {ledger_path.relative_to(repo_root)}"]

    ledger_size = ledger_path.stat().st_size
    if ledger_size >= NON_LEAN_LIMIT:
        errors.append(
            f"UPSTREAM_FIDELITY.md: size {ledger_size} B >= {NON_LEAN_LIMIT} B limit"
        )

    ledger_text = ledger_path.read_text(encoding="utf-8")
    if UPSTREAM_PIN_SHA not in ledger_text:
        errors.append(f"UPSTREAM_FIDELITY.md: missing pinned upstream Lean SHA `{UPSTREAM_PIN_SHA}`")

    code_map = collect_leankernel_c0_fns(lk_root)
    doc_map, defined_divs, cited_divs, parse_errs = parse_fidelity_ledger(ledger_text)
    errors.extend(parse_errs)

    code_files = set(code_map.keys())
    doc_files = set(doc_map.keys())
    for rel in sorted(code_files - doc_files):
        errors.append(
            f"UPSTREAM_FIDELITY.md: missing per-file section `#### \\`{rel}\\`` "
            f"({len(code_map[rel])} compiled C0/c0++1 fns)"
        )
    for rel in sorted(doc_files - code_files):
        errors.append(
            f"UPSTREAM_FIDELITY.md: stale section `#### \\`{rel}\\`` "
            f"(no compiled C0/c0++1 functions found in file)"
        )

    total_fns = 0
    for rel in sorted(code_files & doc_files):
        code_list = code_map[rel]
        doc_list = doc_map[rel]
        total_fns += len(code_list)
        code_set = set(code_list)
        doc_set = set(doc_list)
        # Check duplicate entries inside doc_list
        seen: set[str] = set()
        for fn in doc_list:
            if fn in seen:
                errors.append(
                    f"UPSTREAM_FIDELITY.md ({rel}): duplicate function entry `{fn}`"
                )
            seen.add(fn)
        for fn in sorted(code_set - doc_set):
            errors.append(f"{rel}: undocumented C0/c0++1 function `{fn}`")
        for fn in sorted(doc_set - code_set):
            errors.append(
                f"UPSTREAM_FIDELITY.md ({rel}): stale/non-existent symbol `{fn}`"
            )

    for tag in sorted(cited_divs - defined_divs):
        errors.append(
            f"UPSTREAM_FIDELITY.md: divergence tag `{tag}` cited in table but not defined "
            "in Section 3 (`**`[DIV-...]`**`)"
        )

    num_patches, dev_errs = check_deviations(repo_root, lk_root, ledger_text, verify_revert)
    errors.extend(dev_errs)

    if upstream_root is not None:
        errors.extend(verify_upstream_citations(ledger_text, upstream_root))

    return len(code_files), total_fns, num_patches, errors


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify LeanKernel upstream Lean 4.38.0 fidelity ledger & deviation patches."
    )
    ap.add_argument("--root", default=".", help="Repository root directory")
    ap.add_argument(
        "--verify-revert",
        action="store_true",
        help="Also run `git apply --check -R` on every deviations/*.patch",
    )
    ap.add_argument(
        "--verify-upstream",
        default=None,
        help="Optional path to upstream Lean 4.38.0 checkout to check file:line citations",
    )
    args = ap.parse_args()
    repo_root = Path(args.root).resolve()
    up_root = Path(args.verify_upstream).resolve() if args.verify_upstream else None
    nfiles, nfns, npatches, errors = check_repo(repo_root, args.verify_revert, up_root)
    if errors:
        for e in errors[:60]:
            print(f"FAIL: {e}", file=sys.stderr)
        if len(errors) > 60:
            print(f"... ({len(errors) - 60} more errors)", file=sys.stderr)
        return 1
    print(
        f"check_lk_upstream_fidelity: OK "
        f"({nfiles} files, {nfns} C0/c0++1 fns, 0 undocumented, 0 stale, "
        f"{npatches} deviation patch(es) < {NON_LEAN_LIMIT} B)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
