#!/usr/bin/env python3
"""The scope ledger has no catch-all arm.

`Scope.lean` lists what the headline leaves out (`Instr.knownGap`), and the shapes in scope that
have no encoding (`Instr.deadShape`, with `Instr.literalOnly`). It names every `Operation`
constructor, and splits every operand `Instr.inScope` looks inside into all of its constructors, so
that a new Kraken constructor breaks the build there instead of falling silently into an arm that
says "no gap". A catch-all arm (`| _ => false`, `| i => ...`, `| _, _ => ...`) would undo that.
This check fails on any match arm, in any match in the file, one of whose alternatives is made of
wildcards and variables only.

Usage: bugfinders/KrakenASL/translate/check-scope.py [--self-test] [FILE]
`--self-test` also checks that a catch-all arm added to the file is caught.
"""

import argparse
import re
import sys
from pathlib import Path

SCOPE = Path(__file__).resolve().parent.parent / "Scope.lean"


def code_lines(text):
    """The lines of `text` with comments and docstrings blanked out (line numbers kept)."""
    out, depth = [], 0
    for line in text.splitlines():
        kept, i = [], 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif not depth and line.startswith("--", i):
                break
            else:
                if not depth:
                    kept.append(line[i])
                i += 1
        out.append("".join(kept))
    return out


def split_top(s, sep):
    """`s` split at `sep` outside brackets."""
    parts, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if ch == sep and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return parts


VAR = re.compile(r"^(?:_|[a-z][A-Za-z0-9_']*)$")


def catch_alls(text):
    """(line number, arm) for each arm with an alternative of wildcards and variables only."""
    bad = []
    lines = code_lines(text)
    for n, line in enumerate(lines, 1):
        m = re.match(r"^\s*\|(.*)$", line)
        if not m:
            continue
        lhs = m.group(1).split("=>", 1)[0]
        for alt in split_top(lhs, "|"):
            pats = [p.strip() for p in split_top(alt, ",")]
            if pats and all(VAR.match(p) for p in pats):
                bad.append((n, line.strip()))
                break
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("file", nargs="?", default=str(SCOPE))
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    text = Path(args.file).read_text()
    for name in ("knownGap", "deadShape", "literalOnly"):
        if f"def _root_.Kraken.AArch64.Instr.{name}" not in text:
            sys.exit(f"{args.file}: no Instr.{name}")
    bad = catch_alls(text)
    for n, arm in bad:
        print(f"{args.file}:{n}: catch-all arm: {arm}")
    if args.self_test:
        for arm in ("  | _ => false", "  | i => i.inScope", "  | _, _ => false",
                    "  | .NOP | _ => false"):
            probe = text.replace("\nend KrakenASL", f"\n{arm}\nend KrakenASL")
            if not catch_alls(probe)[len(bad):]:
                sys.exit(f"self-test: the arm {arm.strip()!r} is not caught")
        print("self-test: catch-all arms are caught")
    if bad:
        sys.exit(1)
    print(f"{args.file}: no catch-all arm")


if __name__ == "__main__":
    main()
