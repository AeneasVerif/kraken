#!/usr/bin/env python3
"""Pin the spec's recursion limits, and show in `aslref` why ours differs.

The translation ignores `recurselimit` (it bounds recursion with fuel, `Asl.recFuel`), so every
`recurselimit` the slice carries is checked here instead (ASL_FINDINGS.md, findings 9 and 22).

1. The pin (also run by `prepare.py`; `--pin` runs only this):
   - Arm's declaration of `ELUsingAArch32` in the bundled shared pseudocode still carries
     `recurselimit 1`. When Arm changes it, this fails, and our replacement (with 3, in
     `asl/replacements.asl`) should be reconsidered and dropped.
   - The slice and our ASL carry exactly one `recurselimit`: our `ELUsingAArch32`'s, 3. A new one
     fails, so that no limit is ignored unnoticed.
2. `aslref` on the deepest nesting of `ELUsingAArch32` (finding 22: AArch32 at EL0 to EL2,
   FEAT_VHE, FEAT_SEL2, FEAT_Secure, AArch64 at every level, SCR_EL3.{NS,RW,EEL2} = 1): with our
   replacement's limit rewritten to 2, a recursion-limit error; as committed, 3, it runs. Also a
   Cortex-A55-class configuration with the kernel at EL1 (depth 2): an error at 1, none at 2.

Usage: KrakenASL/translate/check-recurselimit.py [--pin] [--shared FILE]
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
                      f"ELUsingAArch32 ({OUR_LIMIT}); found: {where}. The translation ignores "
                      f"recurselimit (ASL_FINDINGS.md, finding 9).")
    return errors


# The probe the harness calls in place of an instruction class.
PROBE = """
func KrakenProbeEL0(w : bits(32))
begin
    println("ELUsingAArch32(EL0) " ++ (if ELUsingAArch32(EL0) then "TRUE" else "FALSE"));
end;
"""

AA64 = ["FEAT_AA64EL0", "FEAT_AA64EL1", "FEAT_AA64EL2", "FEAT_AA64EL3"]
SCR_NS, SCR_RW, SCR_EEL2 = 1 << 0, 1 << 10, 1 << 18
HCR_RW = 1 << 31
CONFIGS = {
    "depth 3": (AA64 + ["FEAT_AA32EL0", "FEAT_AA32EL1", "FEAT_AA32EL2", "FEAT_VHE",
                        "FEAT_Secure", "FEAT_SEL2"],
                {"SCR_EL3": SCR_NS | SCR_RW | SCR_EEL2, "HCR_EL2": HCR_RW}),
    # AArch32 at every level, VHE, EL2 and EL3; the kernel at EL1 (HCR_EL2.{E2H,TGE} not both 1).
    "A55 class, kernel at EL1 (depth 2)": (
        AA64 + ["FEAT_AA32EL0", "FEAT_AA32EL1", "FEAT_AA32EL2", "FEAT_AA32EL3", "FEAT_VHE",
                "FEAT_Secure"],
        {"SCR_EL3": SCR_NS | SCR_RW, "HCR_EL2": HCR_RW}),
}
# (configuration, limit, whether aslref must stop at the limit)
CASES = [("depth 3", "2", True), ("depth 3", OUR_LIMIT, False),
         ("A55 class, kernel at EL1 (depth 2)", "1", True),
         ("A55 class, kernel at EL1 (depth 2)", "2", False)]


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
            feats, regs = CONFIGS[cfg]
            t = D.make_test(random.Random(1), "p", "KrakenProbeEL0", [(0, 0, [])], word=0)
            t["feats"], t["sysregs"] = feats, list(regs.items())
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
