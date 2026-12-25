#!/usr/bin/env python3
"""Fail if a KrakenASL Lean file, the lowering, or the lakefile raises a resource limit.

Raising `maxRecDepth`, `maxHeartbeats` or `synthInstance.maxHeartbeats` hides proofs that need
refactoring, so none may appear in a Lean file under `bugfinders/KrakenASL` (hand-written or
generated), in what the lowering emits into the generated ones (`translate/ocaml/*.ml`), or in
`lakefile.toml` (where an option entry would raise it for every file). There are no exceptions.

Usage: python3 bugfinders/KrakenASL/translate/check-limits.py [--self-test]   (exit 1 on a violation)
`--self-test` also checks that a raised limit in a Lean file and in the lakefile is caught.
"""
import argparse
import pathlib
import re
import sys

LIMITS = r"\b(maxRecDepth|maxHeartbeats|synthInstance\.maxHeartbeats)\b"
OPTION = re.compile(r"set_option\s+" + LIMITS)
# The same options set for whole packages or libraries in the lakefile (`[leanOptions]`,
# `leanOptions = {...}`, `moreLeanArgs = ["-D..."]`, `weak....`).
LAKE_OPTION = re.compile(LIMITS)

ROOT = pathlib.Path(__file__).resolve().parents[3]
ASL = pathlib.Path("bugfinders/KrakenASL")


def lean_hits(name, text):
    """`name:line: option` for each raised limit in Lean source or lowering code `text`."""
    return [f"{name}:{text.count(chr(10), 0, m.start()) + 1}: {m.group(1)}"
            for m in OPTION.finditer(text)]


def lake_hits(name, text):
    """As `lean_hits`, for the lakefile: any mention of a limit outside a comment."""
    return [f"{name}:{i + 1}: {m.group(1)} in the lakefile"
            for i, line in enumerate(text.split("\n"))
            if (m := LAKE_OPTION.search(line.split("#", 1)[0]))]


def violations():
    """Every raised limit in the files this check covers."""
    files = sorted((ROOT / ASL).glob("**/*.lean")) + sorted((ROOT / ASL).glob("translate/ocaml/*.ml"))
    bad = [h for p in files if ".cache" not in p.parts
           for h in lean_hits(p.relative_to(ROOT), p.read_text())]
    lakefile = ROOT / "lakefile.toml"
    if lakefile.exists():
        bad += lake_hits("lakefile.toml", lakefile.read_text())
    return bad


def self_test():
    """The check catches a raised limit in a Lean file and in the lakefile."""
    assert lean_hits("t.lean", "theorem x : True := by\n  trivial\nset_option maxHeartbeats 400000 in\n")
    assert lean_hits("t.ml", 'out "set_option maxRecDepth 4000\\n";')
    assert lake_hits("lakefile.toml", "[leanOptions]\nmaxHeartbeats = 400000\n")
    assert not lake_hits("lakefile.toml", "# no maxHeartbeats here\n")
    print("self-test: raised limits are caught")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    bad = violations()
    for b in bad:
        print(b)
    print(f"{len(bad)} raised resource limits")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
