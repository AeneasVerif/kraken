#!/usr/bin/env python3
"""Check that Arm's feature model still has the rule `Inv.hcxEl2` assumes.

`Statement.lean` assumes one rule of Arm's feature model (`HcxEl2`): the
constraint `(FEAT_AA64 && FEAT_HCX) ==> FEAT_AA64EL2` of FEAT_HCX in
`Features.json`. The translated spec leaves the features free, so nothing else
ties the clause to Arm's file. This script fails unless the bundled
`Features.json` still lists the constraint under FEAT_HCX, so that a release
that drops or changes it cannot go unnoticed.

Run after `prepare.py`. Usage: bugfinders/KrakenASL/translate/featrule.py
    [--features FILE] [--self-test]

`--features` replaces the bundled Features.json; `--self-test` also checks
that the check fails on a copy of the file without the constraint.
"""

import argparse
import copy
import json
import sys
from pathlib import Path

from prepare import CACHE

FEATURE = "FEAT_HCX"
RULE = "(FEAT_AA64 && FEAT_HCX) ==> FEAT_AA64EL2"


def render(node, top=True):
    """A constraint of Features.json as text: identifiers and binary operations, with the
    operands of a nested operation in parentheses; anything else as its node type."""
    kind = node.get("_type")
    if kind == "AST.Identifier":
        return node["value"]
    if kind == "AST.BinaryOp":
        text = f"{render(node['left'], False)} {node['op']} {render(node['right'], False)}"
        return text if top else f"({text})"
    return f"<{kind}>"


def parameter(features, name):
    """The parameter `name` of a parsed Features.json, or None."""
    return next((p for p in features["parameters"] if p.get("name") == name), None)


def check(features):
    """An error message, or None if FEAT_HCX has the rule."""
    p = parameter(features, FEATURE)
    if p is None:
        return f"{FEATURE} is not a parameter of Features.json"
    found = [render(c) for c in p.get("constraints", [])]
    if RULE not in found:
        return f"{FEATURE} no longer has the constraint {RULE!r} (it has {found})"
    return None


def without_rule(features):
    """A copy of `features` with the rule removed from FEAT_HCX's constraints."""
    out = copy.deepcopy(features)
    p = parameter(out, FEATURE)
    p["constraints"] = [c for c in p["constraints"] if render(c) != RULE]
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--features", type=Path, default=CACHE / "spec" / "Features.json")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    features = json.loads(args.features.read_text())
    err = check(features)
    if err:
        sys.exit(f"featrule: {err}; Inv.hcxEl2 (Statement.lean) assumes it")
    print(f"featrule: {FEATURE} has the constraint {RULE}")
    if args.self_test:
        if check(without_rule(features)) is None:
            sys.exit("featrule: self-test failed: the check passes without the constraint")
        print("featrule: self-test: the check fails without the constraint")


if __name__ == "__main__":
    main()
