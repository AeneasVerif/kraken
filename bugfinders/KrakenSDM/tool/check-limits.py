#!/usr/bin/env python3
"""Fail if a KrakenSDM Lean file or the translator raises a resource limit, or if a hand-written proof
unfolds one of the large per-form or per-instruction matches with `simp`.

Raising `maxRecDepth`, `maxHeartbeats` or `synthInstance.maxHeartbeats` hides proofs that need
refactoring, so none may appear in the hand-written Lean files, in the header the translator
emits into the generated ones, or in `lakefile.toml` (where a `[leanOptions]` entry would raise it
for every file). `ALLOWED` lists the exceptions still being removed, as
`(path, declaration)`; the list only shrinks.

`FormName.run` and `FormName.encoding` are matches with one arm per form, and `rows`,
`Instr.inScope` and `Instr.isEncodable` matches with one arm per instruction shape; unfolding them
with `simp` builds or tries their equation lemmas, seconds per proof and growing with every form or
constructor added. Rewrite with `rfl` lemmas instead: the generated `FormName.run_<FORM>` and simp
set `form_encoding`, and the simp set `instr_eqns`.

Usage: python3 bugfinders/KrakenSDM/tool/check-limits.py   (from anywhere; exit 1 on a violation)
"""
import pathlib
import re
import sys

OPTION = re.compile(r"set_option\s+(maxRecDepth|maxHeartbeats|synthInstance\.maxHeartbeats)\b")
# The same options set for whole packages or libraries in the lakefile (`[leanOptions]`,
# `leanOptions = {…}`, `moreLeanArgs = ["-D…"]`, `weak.…`).
LAKE_OPTION = re.compile(r"\b(maxRecDepth|maxHeartbeats|synthInstance\.maxHeartbeats)\b")
DECL = re.compile(r"\b(theorem|lemma|def|instance|abbrev)\s+(\S+)")
# A simp-like tactic's lemma list, and a bare `FormName.run` (not `FormName.run_<FORM>`).
SIMP_LIST = re.compile(r"\b(?:simp_all|simp|dsimp)\b[^\[\n]*\[")
NAMES = r"(?<![\w.])(?:FormName\.run|FormName\.encoding|rows|Instr\.inScope|Instr\.isEncodable)"
# In a lemma list, a bare entry (followed by `,` or `]`): `rows (.avx ...) val = ...` is a term.
RUN = re.compile(NAMES + r"(?=\s*[,\]])")
# After `unfold`, any mention.
UNFOLD = re.compile(r"\bunfold\b[^\n]*")
UNFOLD_NAME = re.compile(NAMES + r"(?![_\w.'])")

# Being removed by the resource-limit refactor; do not add entries.
ALLOWED = set()


def declaration_after(lines, i):
    for line in lines[i:i + 8]:
        m = DECL.search(line)
        if m:
            return m.group(2)
    return "?"


def run_unfolds(path):
    """The places where `path` unfolds one of the large matches (`NAMES`) with `simp` or `unfold`."""
    text = path.read_text()
    hits = []
    for m in SIMP_LIST.finditer(text):
        depth, j = 1, m.end()
        while depth and j < len(text):
            depth += {"[": 1, "]": -1}.get(text[j], 0)
            j += 1
        hits += [r.start() for r in RUN.finditer(text, m.end(), j)]
    for u in UNFOLD.finditer(text):
        hits += [r.start() for r in UNFOLD_NAME.finditer(text, u.start(), u.end())]
    return [f"{path}:{text.count(chr(10), 0, h) + 1}: unfolds {UNFOLD_NAME.match(text, h).group(0)}; "
            "rewrite with its rfl lemmas" for h in sorted(set(hits))]


def main():
    # Paths are relative to the repository root, three levels above this script.
    root = pathlib.Path(__file__).resolve().parents[3]
    sdm = pathlib.Path("bugfinders/KrakenSDM")
    files = [p.relative_to(root) for p in sorted((root / sdm).glob("**/*.lean"))
             if "Generated" not in p.parts]
    files += [p.relative_to(root) for p in sorted((root / sdm).glob("translate/*.py"))]
    bad = []
    for rel in files:
        path = root / rel
        lines = path.read_text().split("\n")
        for i, line in enumerate(lines):
            m = OPTION.search(line)
            if not m:
                continue
            if path.suffix == ".py":
                bad.append(f"{rel}:{i + 1}: {m.group(1)} in the generated-file header")
                continue
            name = declaration_after(lines, i)
            if (str(rel), name) in ALLOWED:
                continue
            bad.append(f"{rel}:{i + 1}: {m.group(1)} on {name}")
    lakefile = root / "lakefile.toml"
    if lakefile.exists():
        for i, line in enumerate(lakefile.read_text().split("\n")):
            m = LAKE_OPTION.search(line.split("#", 1)[0])
            if m:
                bad.append(f"lakefile.toml:{i + 1}: {m.group(1)} in the lakefile")
    unfolds = [u for rel in files if rel.suffix == ".lean" for u in run_unfolds(root / rel)]
    for b in bad + unfolds:
        print(b)
    print(f"{len(bad)} raised resource limits ({len(ALLOWED)} allowed exception(s) being removed)")
    print(f"{len(unfolds)} unfoldings of a large match")
    return 1 if bad or unfolds else 0


if __name__ == "__main__":
    sys.exit(main())
