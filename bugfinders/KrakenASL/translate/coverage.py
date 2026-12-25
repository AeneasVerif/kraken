#!/usr/bin/env python3
"""Function-level coverage of the differential test (`difftest.py --coverage`), on the `aslref` side.

For the test run only, a copy of the slice and of `asl/replacements.asl`, and each test's harness,
get a `__debug__(ID);` statement at the start of every function body (and of every getter and
setter). `__debug__` is ASL's debugging print: it writes `ID -> ID` to standard error and, unlike
`print`, adds no side effect to the type checker's analysis, so a `readonly` or `pure` function
stays one and the copy type-checks as the original does. The statement has no other effect: the
outcome is still compared with the Lean side, which runs the trusted translation unchanged, so an
instrumentation that changed behaviour would show up as disagreements. Nothing here touches the
slice that `prepare.py` lowers or the Lean translation.

`aslref` may evaluate some functions while type-checking (constant folding); those prints are
measured once by type-checking the instrumented files without running them (`--no-exec`) and
subtracted from every test's counts.

Usage: bugfinders/KrakenASL/translate/coverage.py REPORT.json... [--md OUT.md] [--triage FILE]
merges coverage files written by `difftest.py --coverage` and prints, by function, how often the
tests executed it, and the triaged list of functions never executed.
"""

import argparse
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ID_BASE = 7_000_000  # debug values are ID_BASE + index: distinct from anything else printed

_HEAD = re.compile(r"^((?:readonly |noreturn |pure |impdef |implementation )*)(func|accessor) +(\w+)")
_ACC = re.compile(r"^(\s+)(readonly +)?(getter|setter)\s*$")


class Table:
    """The instrumented functions: entries[i] = (source tag, name, kind, line in the original)."""

    def __init__(self):
        self.entries = []
        self.index = {}

    def add(self, tag, name, kind, line):
        # A test's harness is generated per test: its functions are keyed by name alone.
        key = (tag, name, kind, 0 if tag == "harness" else line)
        if key not in self.index:
            self.index[key] = len(self.entries)
            self.entries.append(key)
        return ID_BASE + self.index[key]

    def instrument(self, text, tag, skip=()):
        """`text` with a debug statement after each function's (getter's, setter's) `begin`."""
        lines = text.splitlines()
        out = []
        i = 0
        while i < len(lines):
            line = lines[i]
            m = _HEAD.match(line)
            if not m or m.group(3) in skip:
                out.append(line)
                i += 1
                continue
            name, kind = m.group(3), m.group(2)
            start = i
            while lines[i] != "begin" and not re.search(r"\bbegin\s*$", lines[i]):
                out.append(lines[i])
                i += 1
            out.append(lines[i])
            i += 1
            if kind == "func":
                fkind = "impdef" if "impdef" in m.group(1) else (
                    "implementation" if "implementation" in m.group(1) else "func")
                out.append(f"    __debug__({self.add(tag, name, fkind, start + 1)});")
                continue
            # An accessor: instrument its getter and setter, up to the accessor's `end;`.
            while i < len(lines) and lines[i] != "end;":
                out.append(lines[i])
                a = _ACC.match(lines[i])
                if a:
                    out.append(f"{a.group(1)}    __debug__({self.add(tag, name, a.group(3), i + 1)});")
                i += 1
        return "\n".join(out) + "\n"


_DEBUG = re.compile(r"(?:File [^\n]*?:\s*)?\b(7\d{6})\s*->\s*(7\d{6})\b\n?")


def parse_debug(stderr):
    """(counts by index, stderr without the debug records)."""
    counts = {}
    for m in _DEBUG.finditer(stderr):
        if m.group(1) == m.group(2):
            k = int(m.group(1)) - ID_BASE
            counts[k] = counts.get(k, 0) + 1
    return counts, _DEBUG.sub("", stderr)


def static_counts(aslref, files):
    """Debug records printed while `aslref` only type-checks `files`."""
    r = subprocess.run([str(aslref), "--version-eac1", "--no-exec", *map(str, files)],
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"instrumented slice does not type-check:\n{(r.stdout + r.stderr)[-3000:]}")
    return parse_debug(r.stderr)[0]


def read_names(path):
    return {l.split("#")[0].strip(): l.split("#", 1)[1].strip() if "#" in l else ""
            for l in path.read_text().splitlines() if l.split("#")[0].strip()}


def load_triage(path):
    """`name: category: reason` lines (category one of unreachable, cut, gap, harness)."""
    out = {}
    if path and Path(path).exists():
        for l in Path(path).read_text().splitlines():
            l = l.strip()
            if not l or l.startswith("#"):
                continue
            name, cat, why = (s.strip() for s in l.split(":", 2))
            out[name] = (cat, why)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("reports", nargs="+")
    ap.add_argument("--md", help="write the report as Markdown here")
    ap.add_argument("--triage", default=str(HERE / "coverage-triage.txt"),
                    help="triage of never-executed functions (name: category: reason)")
    args = ap.parse_args()
    cuts = read_names(HERE / "cuts.txt")
    entries, counts, tests = None, {}, 0
    for p in args.reports:
        d = json.loads(Path(p).read_text())
        e = [tuple(x) for x in d["entries"]]
        if entries is None:
            entries = e
        elif e != entries:
            raise SystemExit(f"{p}: instrumented a different set of functions")
        tests += d["tests"]
        for k, v in d["counts"].items():
            counts[int(k)] = counts.get(int(k), 0) + v
    triage = load_triage(args.triage)
    # A function counts once per (source, name, kind): overloads and getter/setter separately.
    # The harness overrides every `impdef` function with an `implementation` of the same name
    # (the base value, or the test's choice), so an `impdef` counts as executed when its
    # implementation in the harness is: its own body is never meant to run.
    harness = {}
    for k, (tag, name, _, _) in enumerate(entries):
        if tag == "harness":
            harness[name] = harness.get(name, 0) + counts.get(k, 0)
    rows = []
    for k, (tag, name, kind, line) in enumerate(entries):
        if tag == "harness":
            continue
        c = counts.get(k, 0) + (harness.get(name, 0) if kind == "impdef" else 0)
        rows.append((tag, name, kind, line, c))
    hit = [r for r in rows if r[4]]
    miss = [r for r in rows if not r[4]]
    out = [f"# Function coverage of the differential test (aslref side)", "",
           f"Tests: {tests}. Functions (bodies, getters and setters) in the slice and "
           f"replacements: {len(rows)}; executed: {len(hit)}; never executed: {len(miss)}.", ""]
    by = {}
    used = set()
    for r in miss:
        # A triage entry is keyed `name/kind` (e.g. `SCTLR_EL1/setter`), `*/kind`, or `name`.
        key = next((k for k in (f"{r[1]}/{r[2]}", f"*/{r[2]}", r[1]) if k in triage), None)
        if key:
            used.add(key)
            cat, why = triage[key]
        elif r[1] in cuts:
            cat, why = "cut", cuts[r[1]]
        else:
            cat, why = "UNTRIAGED", ""
        by.setdefault(cat, []).append((r, why))
    out += ["## Never executed, by triage", ""]
    for cat in sorted(by, key=lambda c: (c != "UNTRIAGED", c)):
        out += [f"### {cat} ({len(by[cat])})", ""]
        for (tag, name, kind, line, _), why in sorted(by[cat], key=lambda x: x[0][1]):
            out.append(f"- `{name}` ({kind}, {tag}:{line}){': ' + why if why else ''}")
        out.append("")
    stale = sorted(set(triage) - used)
    if stale:
        out += ["## Triage entries for functions that were executed (stale)", "",
                *[f"- `{n}`" for n in stale], ""]
    out += ["## Executed", "", "| function | kind | source | executions |", "|---|---|---|---|"]
    for tag, name, kind, line, c in sorted(hit, key=lambda r: r[1]):
        out.append(f"| `{name}` | {kind} | {tag}:{line} | {c} |")
    text = "\n".join(out) + "\n"
    if args.md:
        Path(args.md).write_text(text)
    print("\n".join(out[:out.index("## Executed")]))
    print(f"executed {len(hit)} / {len(rows)}; never executed {len(miss)} "
          f"({', '.join(f'{c} {len(v)}' for c, v in sorted(by.items()))})")


if __name__ == "__main__":
    main()
