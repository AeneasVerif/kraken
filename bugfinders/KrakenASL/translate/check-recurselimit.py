#!/usr/bin/env python3
"""Pin the spec's recursion limits, and show in `aslref` that ours is needed.

The lowering honours `recurselimit` (`ocaml/lower.ml`, ASL_FINDINGS.md, findings 9 and 22), and
`Proofs/RecLimit.lean` proves that our limit, 3, is never reached, so any larger limit gives the
same model. This script guards what the proof cannot see: which limits the spec carries, and that
3 is NEEDED (a smaller limit is reached in a configuration some processor has).

1. The pin (also run by `prepare.py`; `--pin` runs only this):
   - Arm's declaration of `ELUsingAArch32` in the bundled shared pseudocode still carries
     `recurselimit 1`. When Arm changes it, this fails, and our replacement (with 3, in
     `asl/replacements.asl`) should be reconsidered and dropped.
   - The slice and our ASL carry exactly one `recurselimit`: our `ELUsingAArch32`'s, 3. A new one
     fails, so that it is reviewed (and `Proofs/RecLimit.lean` extended) before it is lowered.
2. `aslref` on the deepest nesting of `ELUsingAArch32` (`depth3` in `difftest.py`'s
   `RECURSION_CONFIGS`): with our replacement's limit rewritten to 2, a recursion-limit error; as
   committed, 3, it runs. Also a Cortex-A55-class configuration with the kernel at EL1 (`depth2`):
   an error at 1, none at 2. This is evidence about Arm's limit (1 is too small), not part of the
   model's soundness. `difftest.py --config` runs the same configurations on both sides.

Usage: bugfinders/KrakenASL/translate/check-recurselimit.py [--pin] [--shared FILE]
Run `prepare.py` first.
"""

import argparse
import random
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / ".cache"
SHARED = CACHE / "bundled/shared_pseudocode.asl"
SLICE = CACHE / "out/slice.asl"
OURS = [HERE / "asl/replacements.asl", HERE / "asl/interface.asl"]

ARM_LIMIT = "1"  # Arm's limit on ELUsingAArch32 in the pinned release
OUR_LIMIT = "3"  # ours (asl/replacements.asl)
DECL = r"func ELUsingAArch32\(el : bits\(2\)\) => boolean\s+recurselimit (\w+)"


def code(text):
    """`text` without its `//` comments."""
    return re.sub(r"//[^\n]*", "", text)


def pin(shared):
    """The reasons the pin fails (empty if it holds)."""
    errors = []
    arm = re.findall(DECL, code(shared.read_text()))
    if arm != [ARM_LIMIT]:
        errors.append(f"{shared}: Arm's ELUsingAArch32 carries recurselimit {', '.join(arm) or 'none'}, not "
                      f"{ARM_LIMIT}. Reconsider our replacement (asl/replacements.asl, "
                      f"ASL_FINDINGS.md, finding 22).")
    found = []
    for p in [SLICE] + OURS:
        for m in re.finditer(r"\brecurselimit\b", code(p.read_text())):
            found.append((p, code(p.read_text())[:m.start()].count("\n") + 1))
    ours = re.findall(DECL, code(OURS[0].read_text()))
    if ours != [OUR_LIMIT] or len(found) != 1 or found[0][0] != OURS[0]:
        where = ", ".join(f"{p.name}:{n}" for p, n in found) or "none"
        errors.append(f"expected exactly one recurselimit in the slice and our ASL, ours on "
                      f"ELUsingAArch32 ({OUR_LIMIT}); found: {where}. Proofs/RecLimit.lean "
                      f"covers only that one (ASL_FINDINGS.md, finding 9).")
    return errors


# The probe the harness calls in place of an instruction class.
PROBE = """
func KrakenProbeEL0(w : bits(32))
begin
    println("ELUsingAArch32(EL0) " ++ (if ELUsingAArch32(EL0) then "TRUE" else "FALSE"));
end;
"""

# (configuration, limit, whether aslref must stop at the limit)
CASES = [("depth3", "2", True), ("depth3", OUR_LIMIT, False),
         ("depth2", "1", True), ("depth2", "2", False)]


def with_aslref():
    """Run CASES; the reasons they fail."""
    sys.path.insert(0, str(HERE))
    import difftest as D  # noqa: E402  (after prepare.py: it reads the cache when imported)
    impls = D.oracle_impls(SLICE.read_text()) + PROBE
    committed = D.REPLACEMENTS.read_text()
    errors = []
    with tempfile.TemporaryDirectory() as tmp:
        if committed.count(f"recurselimit {OUR_LIMIT}") != 1:
            return ["cannot find our recurselimit in asl/replacements.asl"]
        for cfg, limit, stops in CASES:
            text = committed.replace(f"recurselimit {OUR_LIMIT}", f"recurselimit {limit}")
            D.REPLACEMENTS = Path(tmp) / f"replacements-{limit}.asl"
            D.REPLACEMENTS.write_text(text)
            feats, regs = D.RECURSION_CONFIGS[cfg]
            t = D.make_test(random.Random(1), "p", "KrakenProbeEL0", [(0, 0, [])], word=0)
            t["feats"], t["sysregs"] = list(feats), list(regs.items())
            out, err, _ = D.run_aslref((t, impls, tmp, None))
            stopped = "failure" in out and "recursion limit reached" in err.lower()
            ok = out.split(" ")[1:2] == ["ok"]
            verdict = "recursion-limit error" if stopped else ("ok" if ok else "other: " + err)
            print(f"{cfg}, recurselimit {limit}: {verdict}")
            if (stops and not stopped) or (not stops and not ok):
                errors.append(f"{cfg}, recurselimit {limit}: expected "
                              f"{'a recursion-limit error' if stops else 'ok'}, got {verdict}")
    return errors


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--pin", action="store_true", help="only the pin (no aslref runs)")
    ap.add_argument("--shared", type=Path, default=SHARED,
                    help="the bundled shared pseudocode (default: the cache's)")
    args = ap.parse_args()
    errors = pin(args.shared)
    if not errors:
        print(f"recurselimit pin holds: Arm's ELUsingAArch32 {ARM_LIMIT}, ours {OUR_LIMIT}, "
              f"no other in the slice")
    if not args.pin and not errors:
        errors = with_aslref()
    for e in errors:
        print("check-recurselimit.py: " + e, file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
