#!/usr/bin/env python3
"""Check `Cls.requires` (Features.lean) against the decode text of Arm's ASL.

Many instruction classes begin their decode by testing a feature and raising an
Undefined Instruction exception without it. `Features.lean` lists, for each
class the encoder emits, the features its decode needs (`Cls.requires`); the
theorems assume them (`FeaturesOK`, Statement.lean). This script reads the
decode section of every class in `roots.txt` from the bundled ASL and fails if

- a class tests a feature before an Undefined Instruction exception and
  `Cls.requires` does not list exactly the features that test needs, or
- the test has a form the table cannot express (a choice between features, or
  a feature that matters only for some field values): such a class needs the
  table's definition extended, and review.

The ASL is the ground truth. The instruction XML also names a feature per
class (`arch_variant`), but it over-reports (a class whose body only reads a
feature; operand tables), so differences from the XML are printed for triage
and never fail.

Run after `prepare.py`. Usage: bugfinders/KrakenASL/translate/check-features.py
    [--self-test]

`--self-test` also checks that the check fails on a table with an entry
removed and with an entry added, using a gated class outside the scope
(`instr_ldapr_iclass_no_offset`, which needs FEAT_LRCPC).
"""

import argparse
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

from prepare import CACHE, KRAKEN_ASL, RELEASE

HERE = Path(__file__).resolve().parent
ISA = CACHE / "spec" / f"ISA_A64_xml_A_profile-{RELEASE}"
INSTRUCTIONS = CACHE / "bundled" / "instructions.asl"
SELF_TEST_CLASS, SELF_TEST_FEATURE = "instr_ldapr_iclass_no_offset", "FEAT_LRCPC"

FEAT = r"IsFeatureImplemented\((FEAT_\w+)\)"


def read_names(path):
    return [l.split("#")[0].strip() for l in path.read_text().splitlines() if l.split("#")[0].strip()]


def decode_sections(text):
    """The decode section of each class function, by name."""
    out = {}
    for chunk in re.split(r"(?m)^(?=func instr_)", text)[1:]:
        name = re.match(r"func (\w+)", chunk).group(1)
        m = re.search(r"// beginning of decode section(.*?)// end of decode section", chunk, re.S)
        if m is None:
            sys.exit(f"check-features.py: no decode section markers in {name}")
        out[name] = m.group(1)
    return out


def gates(decode):
    """What the decode's feature tests need. Returns (features, problems): the features of every
    test of the form `if !F then UNDEFINED` or `if !F || !G ... then UNDEFINED` (all needed), and
    a description of every other test that mentions a feature and leads to UNDEFINED."""
    needed, problems = [], []
    for m in re.finditer(r"if\s+(.*?)\s+then\s+EndOfDecode\(Decode_UNDEF\)", decode, re.S):
        cond = " ".join(m.group(1).split())
        if "IsFeatureImplemented" not in cond:
            continue
        bare = cond
        while bare.startswith("(") and bare.endswith(")"):
            bare = bare[1:-1].strip()
        parts = [p.strip() for p in bare.split("||")]
        if all(re.fullmatch("!" + FEAT, p) for p in parts):
            needed += [re.fullmatch("!" + FEAT, p).group(1) for p in parts]
        else:
            problems.append(cond)
    # A feature test anywhere else in the decode section may still gate it (through a helper,
    # or an `else`): report it, so that a person looks.
    counted = len(re.findall(FEAT, " ".join(
        m.group(1) for m in re.finditer(r"if\s+(.*?)\s+then\s+EndOfDecode\(Decode_UNDEF\)", decode, re.S))))
    other = len(re.findall(FEAT, decode)) - counted
    return sorted(set(needed)), problems, other


def table(text):
    """`Cls.requires` as written in Features.lean: class -> sorted features. The catch-all arm
    gives the empty list."""
    m = re.search(r"def _root_\.KrakenASL\.Spec\.Cls\.requires : Cls → List Feature\n(.*?)(?:\n\n|\nend )",
                  text, re.S)
    if m is None:
        sys.exit("check-features.py: cannot find Cls.requires in Features.lean")
    out = {}
    for arm in re.finditer(r"\|\s*(.*?)\s*=>\s*\[(.*?)\]", m.group(1), re.S):
        feats = sorted(re.findall(r"FEAT_\w+", arm.group(2)))
        for cls in re.findall(r"\.(instr_\w+)", arm.group(1)):
            if cls in out:
                sys.exit(f"check-features.py: {cls} has two arms in Cls.requires")
            out[cls] = feats
    if not re.search(r"\|\s*_\s*=>\s*\[\]", m.group(1)):
        sys.exit("check-features.py: Cls.requires has no catch-all arm `| _ => []`")
    return out


def xml_variants():
    """The features the XML names for each class function (`arch_variant` under `iclass`)."""
    out = {}
    for path in sorted(ISA.glob("*.xml")):
        try:
            root = ET.parse(path).getroot()
        except ET.ParseError:
            continue
        if root.tag != "instructionsection" or root.get("type") != "instruction":
            continue
        classes = root.findall("./classes/iclass")
        for ic in classes:
            name = "instr_" + root.get("id").lower()
            if len(classes) > 1:
                name += "_" + ic.get("id")
            out[name] = sorted({v.get("feature") for v in ic.findall("./arch_variants/arch_variant")
                                if v.get("feature")})
    return out


def check(names, sections, tab):
    errors, notes = [], []
    for name in names:
        if name not in sections:
            errors.append(f"{name}: not in the bundled ASL")
            continue
        needed, problems, other = gates(sections[name])
        listed = tab.get(name, [])
        for cond in problems:
            errors.append(f"{name}: a feature test Cls.requires cannot express: `if {cond} then UNDEFINED`")
        if needed != listed:
            errors.append(f"{name}: the decode needs {needed or 'no feature'}, Cls.requires lists "
                          f"{listed or 'none'}")
        if other:
            notes.append(f"{name}: {other} other feature test(s) in the decode section (not before "
                         f"UNDEFINED): read them")
    for name in sorted(set(tab) - set(names)):
        errors.append(f"{name}: in Cls.requires but not a class in roots.txt")
    return errors, notes


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    names = read_names(HERE / "roots.txt")
    sections = decode_sections(INSTRUCTIONS.read_text())
    tab = table((KRAKEN_ASL / "Features.lean").read_text())
    errors, notes = check(names, sections, tab)
    for n in notes:
        print("note:", n)
    variants = xml_variants()
    for name in names:
        asl = gates(sections[name])[0] if name in sections else []
        if name in variants and variants[name] != asl:
            print(f"triage: {name}: the XML names {variants[name] or 'no feature'}, the decode needs "
                  f"{asl or 'none'}")
    for e in errors:
        print("error:", e)
    if errors:
        sys.exit(f"check-features.py: {len(errors)} error(s)")
    gated = sum(1 for n in names if tab.get(n))
    print(f"check-features.py: {len(names)} classes; {gated} need a feature; Cls.requires agrees with "
          f"the decode text")
    if args.self_test:
        c, f = SELF_TEST_CLASS, SELF_TEST_FEATURE
        if gates(sections[c])[0] != [f]:
            sys.exit(f"check-features.py: self-test: {c} is no longer gated by {f} alone")
        missing, _ = check(names + [c], sections, tab)
        if not any(c in e and "lists none" in e for e in missing):
            sys.exit("check-features.py: self-test: a gated class without an entry was not caught")
        extra, _ = check(names, sections, {**tab, names[0]: [f]})
        if not any(names[0] in e for e in extra):
            sys.exit("check-features.py: self-test: an entry the decode does not need was not caught")
        if not gates("if !IsFeatureImplemented(FEAT_A) && !IsFeatureImplemented(FEAT_B) then "
                     "EndOfDecode(Decode_UNDEF); end;")[1]:
            sys.exit("check-features.py: self-test: a choice between features was not reported")
        print("check-features.py: self-test passed (missing entry, extra entry and inexpressible "
              "test are caught)")


if __name__ == "__main__":
    main()
