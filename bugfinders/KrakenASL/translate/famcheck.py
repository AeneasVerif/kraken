#!/usr/bin/env python3
"""Check the fields read or written through register-family types.

Arm's release uses register-family types (`SCTLRType`, `ESRType`, ...)
without declaring them; `asl/interface.asl` gives each the layout of one
member register (ASL_FINDINGS.md, finding 3). `ocaml/famcheck.ml` lists every
field access through a family value in the slice and our replacements, and
compares the field's position in each member register's own type, as declared
in the bundled `registers.asl`. This script runs it and compares its report
with `famcheck-expected.txt`, so that a new release (or a change to the slice
or the replacements) cannot silently add a field, a family or a mismatch.
Each mismatch in the expected report names the Lean theorem showing that the
mismatching register is never selected under `Inv`.

Run after `prepare.py`. Usage: bugfinders/KrakenASL/translate/famcheck.py
    [--registers FILE] [--expected FILE] [--update]

`--registers` replaces the bundled registers.asl (for negative controls);
`--update` rewrites the report part of the expected file (review the diff,
and add a Lean theorem for every new mismatch).
"""

import argparse
import sys
from pathlib import Path

from prepare import CACHE, HERE, check_sources, run


def report_lines(text):
    """The report part of an expected file: its lines not starting with `#`."""
    return [l for l in text.splitlines() if not l.startswith("#")]


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--registers", type=Path, default=CACHE / "bundled" / "registers.asl")
    ap.add_argument("--expected", type=Path, default=HERE / "famcheck-expected.txt")
    ap.add_argument("--update", action="store_true")
    args = ap.parse_args()
    check_sources(CACHE / "ocaml", CACHE / "herdtools7")
    run("dune", "build", "./ocaml/famcheck.exe", cwd=CACHE)
    exe = CACHE / "_build" / "default" / "ocaml" / "famcheck.exe"
    asl = HERE / "asl"
    got = run(exe, "--registers", args.registers, "--interface", asl / "interface.asl",
              CACHE / "out" / "slice.asl", asl / "replacements.asl")
    print(got, end="")
    text = args.expected.read_text()
    if args.update:
        comments = [l for l in text.splitlines() if l.startswith("#")]
        args.expected.write_text("\n".join(comments) + "\n" + got)
        print(f"updated {args.expected}")
        return
    if report_lines(text) != got.splitlines():
        import difflib
        diff = difflib.unified_diff(report_lines(text), got.splitlines(), str(args.expected),
                                    "famcheck", lineterm="")
        sys.exit("famcheck: the report differs from the expected one:\n" + "\n".join(diff))
    print(f"famcheck: report matches {args.expected}")


if __name__ == "__main__":
    main()
