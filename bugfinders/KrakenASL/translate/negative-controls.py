#!/usr/bin/env python3
"""Negative controls: each assumption of the theorems, and some trusted components, is needed.

For each control in `negative-controls.toml`, in a throwaway copy of the repository (the working
tree, with `Generated/`, `.lake/build` and, for a `command` control, `.cache`), applies the
control's exact text replacements and builds its module or runs its command, then reports one
of:

  assumption needed  the build fails in the expected file (and declaration, if given), or the
                     command fails with the expected output;
  NOT NEEDED         everything builds: our proof does not use the assumption (for a control
                     with `expect = "pass"`, this is the expected result, reported as "not
                     needed (expected)");
  control broken     a replacement does not match exactly once, or the build fails for another
                     reason (a parse error, an error only in other files or declarations, a
                     command failing with other output).

A control shows that OUR proof needs the assumption, not that Kraken is wrong without it. It also
lists the rows of the clause table in `Statement.lean` ("The environment, clause by clause") that
no control covers. The controls run one at a time.

`--list` builds nothing: it lists the controls and the clause rows, and exits 1 if a control
cannot apply (a `find` that does not occur exactly once, or a missing file or declaration).

Usage: bugfinders/KrakenASL/translate/negative-controls.py [--only REGEX] [--keep] [--list]
Run `prepare.py` and `lake build KrakenASL` first, so that the copies rebuild only what a control
changes.
"""

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
KRAKEN_ASL = HERE.parent
ROOT = KRAKEN_ASL.parent.parent


def clause_rows():
    """The clause names of the table in Statement.lean: `Inv.<field>` for each field in a row."""
    text = (KRAKEN_ASL / "Statement.lean").read_text()
    section = text.split("## The environment, clause by clause", 1)[1]
    table = section[section.index("| Clause |"):].splitlines()[2:]
    rows = []
    for line in table:
        if not line.startswith("| `"):
            break
        rows.append([f"Inv.{n}" for n in re.findall(r"`(\w+)`", line.split("|")[1])])
    return rows


def copy_tree(dst, with_cache):
    """The working tree (no `.git`) into `dst`, with the build outputs, so that a build there
    rebuilds only what a control changes."""
    def ignore(d, names):  # the repository's own .git only (.cache/herdtools7 keeps its own)
        skip = {".git"} if Path(d) == ROOT else set()
        if Path(d) == KRAKEN_ASL and not with_cache:
            skip.add(".cache")
        return skip & set(names)
    shutil.copytree(ROOT, dst, symlinks=True, ignore=ignore)
    if with_cache:  # prepare.py refuses tool sources from another tree
        link = dst / "bugfinders/KrakenASL/.cache/ocaml"
        link.unlink()
        link.symlink_to(dst / "bugfinders/KrakenASL/translate/ocaml")


def apply(dst, edits):
    """Apply the replacements; the reason if one does not match exactly once."""
    for e in edits:
        p = dst / e["file"]
        if not p.exists():
            return f"{e['file']}: no such file"
        text = p.read_text()
        n = text.count(e["find"])
        if n != 1:
            return f"{e['file']}: the text to replace occurs {n} times: {e['find'][:60]!r}"
        p.write_text(text.replace(e["find"], e["replace"]))
    return None


_ERR = re.compile(r"^error: (?:\./)?([^\s:]+\.lean):(\d+):(\d+): (.*)$", re.M)
_PARSE = re.compile(r"unexpected token|unexpected identifier|expected term|unknown constant|"
                    r"unknown identifier|unterminated")


_DECL = re.compile(r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|"
                   r"partial|nonrec)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|"
                   r"inductive)\s+([^\s:({\[]+)")


def decl_at(path, line):
    """The name of the declaration enclosing `line` (1-based) of `path`."""
    lines = path.read_text().splitlines()[:line]
    for l in reversed(lines):
        m = _DECL.match(l)
        if m:
            return m.group(1)
    return "?"


def broken(c):
    """Why the control cannot apply at the working tree, without building: a `find` that does not
    occur exactly once, or a missing file or declaration. None if it can."""
    for e in c["edits"]:
        p = ROOT / e["file"]
        if not p.exists():
            return f"{e['file']}: no such file"
        n = p.read_text().count(e["find"])
        if n != 1:
            return f"{e['file']}: the text to replace occurs {n} times: {e['find'][:60]!r}"
    if c.get("command") or c.get("expect") == "pass":
        return None
    p = ROOT / c["expect"]
    if not p.exists():
        return f"{c['expect']}: no such file"
    if c.get("decl"):
        names = {m.group(1) for m in map(_DECL.match, p.read_text().splitlines()) if m}
        if c["decl"] not in names:
            return f"{c['expect']}: no declaration {c['decl']}"
    return None


def judge_build(dst, c, out, rc):
    errors = [(f, int(l), msg) for f, l, _, msg in _ERR.findall(out)]
    if rc == 0 and not errors:
        return ("not needed (expected)", "") if c.get("expect") == "pass" else ("NOT NEEDED", "")
    if not errors:
        return "control broken", "the build failed without a Lean error: " + out.strip()[-300:]
    where = [(f, decl_at(dst / f, l), msg) for f, l, msg in errors]
    summary = "; ".join(f"{f}:{d}: {m[:80]}" for f, d, m in where[:4])
    if c.get("expect") == "pass":
        return "control broken", "expected to build: " + summary
    if any(_PARSE.search(m) for _, _, m in where):
        return "control broken", "parse or name error: " + summary
    hit = [w for w in where if w[0] == c["expect"] and (not c.get("decl") or w[1] == c["decl"])]
    if not hit:
        return "control broken", "fails elsewhere: " + summary
    return "assumption needed", summary


def run_control(c, keep):
    cmd = c.get("command")
    tmp = Path(tempfile.mkdtemp(prefix="kasl-nc-"))
    dst = tmp / "repo"
    try:
        copy_tree(dst, with_cache=bool(cmd))
        err = apply(dst, c["edits"])
        if err:
            return "control broken", err
        if cmd:
            r = subprocess.run(cmd, shell=True, cwd=dst, capture_output=True, text=True)
            out = r.stdout + r.stderr
            if r.returncode == 0:
                return "NOT NEEDED", ""
            if re.search(c["fail_output"], out):
                line = next((l for l in out.splitlines() if re.search(c["fail_output"], l)), "")
                return "assumption needed", line.strip()[:200]
            return "control broken", "failed with other output: " + out.strip()[-300:]
        r = subprocess.run(["lake", "build", c["module"]], cwd=dst, capture_output=True, text=True)
        return judge_build(dst, c, r.stdout + r.stderr, r.returncode)
    finally:
        if keep:
            print(f"    kept {dst}")
        else:
            shutil.rmtree(tmp, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--only", default="", help="run only the controls whose name matches")
    ap.add_argument("--keep", action="store_true", help="keep the throwaway copies")
    ap.add_argument("--list", action="store_true", help="list the controls and uncovered rows")
    ap.add_argument("--controls", default=str(HERE / "negative-controls.toml"))
    args = ap.parse_args()
    controls = tomllib.loads(Path(args.controls).read_text())["control"]
    covered = {s.strip() for c in controls for s in c["clause"].split(",")}
    uncovered = [r for r in clause_rows() if not any(n in covered for n in r)]
    results = []
    for c in controls:
        if not re.search(args.only, c["name"]) or args.list:
            continue
        t = time.time()
        print(f"{c['name']} ...", flush=True)
        verdict, detail = run_control(c, args.keep)
        results.append((c, verdict, detail))
        print(f"    {verdict} ({time.time() - t:.0f}s){': ' + detail if detail else ''}", flush=True)
    if results:
        print("\n| control | for | result |\n|---|---|---|")
        for c, verdict, _ in results:
            print(f"| {c['name']} | {c['clause']} | {verdict} |")
    print("\nclause rows without a control: " +
          (", ".join(" ".join(r) for r in uncovered) if uncovered else "none"))
    bad = [c for c, v, _ in results if v in ("control broken", "NOT NEEDED")]
    if args.list:
        print("clause rows: " + "; ".join(" ".join(r) for r in clause_rows()))
        for c in controls:
            why = broken(c)
            print(f"- {c['name']}: {c['clause']}{'  BROKEN: ' + why if why else ''}")
            if why:
                bad.append(c)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
