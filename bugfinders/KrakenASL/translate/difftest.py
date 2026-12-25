#!/usr/bin/env python3
"""Differential test: the Lean translation of Arm's ASL against `aslref`.

For random instruction words of each instruction class in `roots.txt`, and random registers,
flags and memory, runs the class's function in `aslref` (the reference interpreter, on the slice
and our replacements, as type-checked by `prepare.py`) and in the Lean translation
(`lake exe kraken_asl_run`), from the same state, and compares the outcome: normal end, ASL
exception (with its kind) or failure, then every general-purpose register, SP_EL0, NZCV, PC and
the memory window.

Both sides take the same implementation choices: every `impdef` function answers its result
type's base value (the harness below overrides each one with an `implementation`; the Lean
translation reads oracles, which `St.init` sets to the same values), and `ARBITRARY` takes
`aslref`'s choices (`kraken_asl_run`).

Usage: bugfinders/KrakenASL/translate/difftest.py [--seed S] [--per-class N] [--jobs J] [--only REGEX]
       [--config depth2|depth3] [--step] ...
Run `prepare.py` and `lake build kraken_asl_run` first.
"""

import argparse
import concurrent.futures
import json
import random
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
KRAKEN_ASL = HERE.parent
ROOT = KRAKEN_ASL.parent.parent
CACHE = KRAKEN_ASL / ".cache"
ISA = next((CACHE / "spec").glob("ISA_A64_xml_A_profile-*"))
ASLREF = CACHE / "_build/default/herdtools7/asllib/aslref.exe"
SLICE = CACHE / "out/slice.asl"
REPLACEMENTS = HERE / "asl/replacements.asl"
MEM = 256  # bytes in the memory window

# Features every test's processor has (AArch64 at EL0 and EL1), and features each test adds with
# probability 1/2, so that both the feature's code and its absence are exercised.
BASE_FEATURES = ["FEAT_AA64EL0", "FEAT_AA64EL1"]
# Statistical profiling and the branch record buffer are included: their entry points
# (`SPEBranch`, `BRBEBranch`) are in the slice; only the record-writing code is cut, which a
# test reaches only if its random registers happen to enable profiling or records at EL0.
OPTIONAL_FEATURES = ["FEAT_AA64EL2", "FEAT_AA64EL3", "FEAT_BTI", "FEAT_GCS", "FEAT_MTE",
                     "FEAT_MTE2", "FEAT_LSE2", "FEAT_PAuth", "FEAT_SVE", "FEAT_SME", "FEAT_CPA",
                     "FEAT_LS64", "FEAT_RAS", "FEAT_MPAM", "FEAT_SPE", "FEAT_BRBE"]

# Implementation-defined values (`ImpDefInt("...")` and so on), chosen per test among the values
# the spec allows (its assertions, or the Arm ARM where they are silent); keys not listed answer
# the base value. Both sides read the same choices.
IMPDEF_INT = {
    # The spec asserts 16 to 4096 (AllInSCAGranule), but then converts the value to
    # AddressSize, integer{3..64} (AllInAlignedQuantity), which fails above 64: a spec
    # inconsistency (ASL_FINDINGS.md, finding 1). Only 16, 32 and 64 run.
    "Aligned quantity for atomic access": [16, 32, 64],
    "Max implemented SVL": [128, 256, 512, 1024, 2048],
    "Max implemented VL": [128, 256, 512, 1024, 2048],
}
IMPDEF_BOOL = [
    "EDWAR is not valid on watchpoint debug event",
    "FAR is not valid on watchpoint exception",
    "ISB generates Branch records",
    "ISV on second stage translation table walk",
    "SPE prev br on eret",
    "SPE prev br on exception",
    "SPE prev br on isb",
    "WPTV field is valid",
]
IMPDEF_BIT = ["WPF value on TRUE Watchpoint match"]

# The system registers of the slice (name, width), which no test sets otherwise: in half of the
# tests all are zero, as in `St.init`, but for EDSCR (`make_test`); in the other half (a "wild"
# configuration) each is random with probability 1/2, and so is each feature the slice mentions
# (`slice_features`), so that the code paths of other configurations run (EL2 and EL3 controls,
# VHE, alignment checks, big-endian data, MTE, GCS, profiling, ...), whether or not they meet
# `Inv`. Both sides set the same values (`Diff/Run.lean`, `sysregs`, has the same list).
SYSREGS = [(r, 64) for r in [
    "BRBCR_EL1", "BRBCR_EL2", "BRBFCR_EL1", "CPACR_EL1", "CPTR_EL2", "CPTR_EL3", "DBGPRCR_EL1",
    "GCSCRE0_EL1", "GCSCR_EL1", "GCSCR_EL2", "GCSCR_EL3", "GCSPR_EL0", "HCRX_EL2", "HCR_EL2",
    "MDCR_EL2", "MDCR_EL3", "OSDLR_EL1", "OSLSR_EL1", "PMBLIMITR_EL1", "PMBSR_EL1", "PMBSR_EL2",
    "PMBSR_EL3", "PMSCR_EL1", "PMSCR_EL2", "SCR_EL3", "SCTLR2_EL1", "SCTLR2_EL2", "SCTLR2_EL3",
    "SCTLR_EL1", "SCTLR_EL2", "SCTLR_EL3", "SMCR_EL1", "SMCR_EL2", "SMCR_EL3", "TCR_EL1",
    "TCR_EL2", "TCR_EL3", "ZCR_EL1", "ZCR_EL2", "ZCR_EL3"]] + [(r, 32) for r in [
    "DBGOSDLR", "DBGPRCR", "EDSCR", "HCR", "HCR2", "HSCTLR", "SCR", "SCTLR"]]


# Fixed configurations that nest `ELUsingAArch32` (the one subprogram with a `recurselimit`)
# deeply, for `--config` (ASL_FINDINGS.md, finding 22): each replaces every test's features and
# system registers (but EDSCR). At EL0, `depth3` nests 3 activations (AArch32 at EL0 to EL2,
# FEAT_VHE, FEAT_SEL2, FEAT_Secure, SCR_EL3.{NS,RW,EEL2} = 1); `depth2`, AArch32 at EL1 with
# FEAT_VHE and the kernel at EL1 (no shipping core we know of), nests 2.
# `check-recurselimit.py` runs them in `aslref` with lower limits.
_AA64 = ["FEAT_AA64EL0", "FEAT_AA64EL1", "FEAT_AA64EL2", "FEAT_AA64EL3"]
_SCR_NS, _SCR_RW, _SCR_EEL2, _HCR_RW = 1 << 0, 1 << 10, 1 << 18, 1 << 31
RECURSION_CONFIGS = {
    "depth3": (_AA64 + ["FEAT_AA32EL0", "FEAT_AA32EL1", "FEAT_AA32EL2", "FEAT_VHE",
                        "FEAT_Secure", "FEAT_SEL2"],
               {"SCR_EL3": _SCR_NS | _SCR_RW | _SCR_EEL2, "HCR_EL2": _HCR_RW}),
    # AArch32 at every level, VHE, EL2 and EL3; the kernel at EL1 (HCR_EL2.{E2H,TGE} not both 1).
    "depth2": (_AA64 + ["FEAT_AA32EL0", "FEAT_AA32EL1", "FEAT_AA32EL2", "FEAT_AA32EL3",
                        "FEAT_VHE", "FEAT_Secure"],
               {"SCR_EL3": _SCR_NS | _SCR_RW, "HCR_EL2": _HCR_RW}),
}
LIMIT_FAILURE = ("recursion limit reached", "recursion_limit_in_")  # aslref's, the Lean side's


def in_config(t, name):
    """`t` in the fixed configuration `name` (RECURSION_CONFIGS)."""
    feats, regs = RECURSION_CONFIGS[name]
    t["feats"] = list(feats)
    t["sysregs"] = [(r, v) for r, v in t["sysregs"] if r == "EDSCR"] + list(regs.items())
    return t


def slice_features(_cache=[]):
    """Every feature the slice asks `IsFeatureImplemented` about, in order of first mention (a
    test with a wild configuration has each with probability 1/2)."""
    if not _cache:
        found = re.findall(r"IsFeatureImplemented\((FEAT_\w+)\)", SLICE.read_text())
        _cache.extend(dict.fromkeys(found))
    return _cache


def read_names(path):
    return [l.split("#")[0].strip() for l in path.read_text().splitlines() if l.split("#")[0].strip()]


def _load_encodings_py():
    """`translate/encodings.py`, which reads the classes' encodings for `Generated/Encodings.lean`
    (loaded by path: its module name is the standard library's `encodings`)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("kraken_encodings", HERE / "encodings.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


ENC = _load_encodings_py()
CONSTRAINTS = ENC.index_constraints(ISA)


def encodings(fname):
    """The encodings of an instruction class function, as `Generated/Encodings.lean` has them:
    (mask, value, exclusions) per encoding."""
    return [(m, v, ex) for _, m, v, ex in ENC.class_encodings(ISA, fname, CONSTRAINTS)]


def rand64(rng):
    r = rng.random()
    if r < 0.15:
        return rng.choice([0, 1, 2, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF,
                           0xFFFFFFFF, 0x80000000, 0x7FFFFFFF, 0x100000000])
    if r < 0.35:
        return rng.getrandbits(8)
    if r < 0.5:
        return rng.getrandbits(32)
    return rng.getrandbits(64)


def make_test(rng, tid, fname, encs, word=None):
    # A word of the class: an encoding's fixed bits, and none of its exclusions (Arm's constraints
    # on fields, under which the word is not the class's, and `step` rejects it).
    while word is None:
        mask, val, ex = rng.choice(encs)
        w = (rng.getrandbits(32) & ~mask) | val
        if all(w & a != b for a, b in ex):
            word = w
    base = rng.getrandbits(40) << 8
    regs = [rand64(rng) for _ in range(31)]
    rn, rt = (word >> 5) & 31, word & 31
    if rng.random() < 0.7 and rn != 31:  # point the base register into the window
        regs[rn] = base + rng.randrange(0, MEM)
    sp = rand64(rng)
    if rng.random() < 0.7:
        sp = base + 16 * rng.randrange(0, MEM // 16)
        if rng.random() < 0.2:  # misaligned, in the window (SP alignment checks)
            sp += rng.randrange(1, 16)
    pc = rng.getrandbits(46) << 2
    mem = bytes(rng.getrandbits(8) for _ in range(MEM))
    feats = BASE_FEATURES + [f for f in OPTIONAL_FEATURES if rng.random() < 0.5]
    impdefs = ([("I", k, rng.choice(v)) for k, v in IMPDEF_INT.items()]
               + [("B", k, rng.getrandbits(1)) for k in IMPDEF_BOOL]
               + [("b", k, rng.getrandbits(1)) for k in IMPDEF_BIT])
    nzcv = rng.getrandbits(4)
    sysregs = []
    if rng.random() < 0.5:  # a wild configuration: random system registers, any features
        sysregs = [(r, rng.getrandbits(w)) for r, w in SYSREGS if rng.random() < 0.5]
        if rng.random() < 0.5:  # the GCS pointer in the window, so that GCS records work
            sysregs = [(r, v) for r, v in sysregs if r != "GCSPR_EL0"]
            sysregs.append(("GCSPR_EL0", base + 8 * rng.randrange(1, MEM // 8)))
    if rng.random() < 0.875:
        # Not halted in Debug state: EDSCR.STATUS = 0b000010 ("PE is running"). With EDSCR zero,
        # as in `St.init`, the spec's `Halted()` holds, and the code it guards (profiling,
        # pointer checks, branch target checks, ...) would never run.
        edscr = dict(sysregs).get("EDSCR", 0)
        sysregs = [(r, v) for r, v in sysregs if r != "EDSCR"]
        sysregs.append(("EDSCR", (edscr & ~0x3F) | 0b000010))
        feats = BASE_FEATURES + [f for f in slice_features() if f not in BASE_FEATURES
                                 and rng.random() < 0.5]
    return {"id": tid, "fname": fname, "word": word, "pc": pc, "sp": sp, "nzcv": nzcv,
            "base": base, "mem": mem, "regs": regs, "feats": feats, "impdefs": impdefs,
            "sysregs": sysregs}


def test_line(t):
    fn = ("step:" + t["fname"]) if t.get("step") else t["fname"]
    return " ".join([t["id"], fn, f"{t['word']:x}", f"{t['pc']:x}", f"{t['sp']:x}",
                     f"{t['nzcv']:x}", f"{t['base']:x}", t["mem"].hex(), ",".join(t["feats"]),
                     ";".join(f"{k}={key.replace(' ', '_')}={v}" for k, key, v in t["impdefs"])]
                    + [f"{r:x}" for r in t["regs"]]
                    + [",".join(f"{r}={v:x}" for r, v in t["sysregs"]) or "-"])


def oracle_impls(slice_text):
    """`implementation` overrides answering base values, for every `impdef` function with a
    result, except our memory (implemented by the harness)."""
    out = []
    for m in re.finditer(r"^((?:readonly |noreturn |pure )*)impdef (func [^\n]*?=>\s*([^\n]+?))\s*$",
                         slice_text, re.M):
        head, ret = m.group(2), m.group(3)
        name = re.match(r"func (\w+)", head).group(1)
        if (name.startswith("KrakenMem") or name in ("IsFeatureImplemented", "ImpDefInt", "ImpDefBool",
                                                      "ImpDefBit") or "noreturn" in m.group(1)):
            continue
        out.append(f"{m.group(1)}implementation {head}\nbegin\n    var r : {ret};\n    return r;\nend;\n")
    return "\n".join(out)


def impdef_impl(name, ty, dflt, pairs):
    body = "".join(f'    if x == "{k}" then return {v}; end;\n' for k, v in pairs)
    return (f"readonly implementation func {name}(x : string) => {ty}\nbegin\n{body}"
            f"    return {dflt};\nend;\n")


def harness(t, impls):
    feats = " || ".join(f"f == {f}" for f in t["feats"])
    lines = [impls, f"""
readonly implementation func IsFeatureImplemented(f : Feature) => boolean
begin
    return {feats};
end;
{impdef_impl("ImpDefInt", "integer", "0", [(k, str(v)) for c, k, v in t["impdefs"] if c == "I"])}
{impdef_impl("ImpDefBool", "boolean", "FALSE", [(k, "TRUE" if v else "FALSE") for c, k, v in t["impdefs"] if c == "B"])}
{impdef_impl("ImpDefBit", "bit", "'0'", [(k, f"'{v}'") for c, k, v in t["impdefs"] if c == "b"])}
var KrakenMemBytes : array [[{MEM}]] of bits(8);
let KrakenMemBase : integer = {t['base']};

readonly implementation func KrakenMemMapped(address : bits(64), bytes : integer) => boolean
begin
    return UInt(address) >= KrakenMemBase && UInt(address) + bytes <= KrakenMemBase + {MEM};
end;

readonly implementation func KrakenMemRead{{size : integer{{8, 16, 32, 64, 128, 256}}}}(address : bits(64)) => bits(size)
begin
    var v : bits(size);
    for i = 0 to (size DIV 8) - 1 do
        v[8*i +: 8] = KrakenMemBytes[[(UInt(address) - KrakenMemBase) + i]];
    end;
    return v;
end;

implementation func KrakenMemWrite{{size : integer{{8, 16, 32, 64, 128, 256}}}}(address : bits(64), value : bits(size))
begin
    for i = 0 to (size DIV 8) - 1 do
        KrakenMemBytes[[(UInt(address) - KrakenMemBase) + i]] = value[8*i +: 8];
    end;
end;

func main() => integer
begin"""]
    for i, b in enumerate(t["mem"]):
        lines.append(f"    KrakenMemBytes[[{i}]] = {b}[7:0];")
    for i, r in enumerate(t["regs"]):
        lines.append(f"    _R[[{i}]] = {r}[63:0];")
    widths = dict(SYSREGS)
    for r, v in t["sysregs"]:
        lines.append(f"    _{r} = {v}[{widths[r] - 1}:0];")
    n = t["nzcv"]
    lines.append(f"    _PC = {t['pc']}[63:0];")
    lines.append(f"    _SP_EL0 = {t['sp']}[63:0];")
    lines.append(f"    PSTATE.N = '{n >> 3 & 1}'; PSTATE.Z = '{n >> 2 & 1}'; "
                 f"PSTATE.C = '{n >> 1 & 1}'; PSTATE.V = '{n & 1}';")
    # With --step, the reference for the step glue: Arm's top-level loop advances the PC by 4
    # after an instruction that did not branch. A branch is detected here by a change of `_PC`,
    # independently of the translator's `krakenBranched` flag. A branch to its own address looks
    # like a fall-through here, so it would be reported as a disagreement (never hidden); with
    # random immediates it is vanishingly rare. An `EndOfInstructionException` with reason
    # `Retired` is taken as normal completion, as `step` takes it: Arm's ASL has no handler for it,
    # so this mirrors our reading (`TRUST.md`) and is not independent evidence for it.
    lines.append(f"""    var status : string = "ok";
    let pc0 : bits(64) = _PC;
    var branched : boolean = FALSE;
    try
        {t['fname']}({t['word']}[31:0]);
        branched = _PC != pc0;
        if {'TRUE' if t.get('step') else 'FALSE'} && !branched then _PC = _PC + 4; end;
    catch
        when e : EndOfInstructionException =>
            if {'TRUE' if t.get('step') else 'FALSE'} && e.reason == EndOfInstructionReason_Retired then
                if _PC == pc0 then _PC = _PC + 4; end;
            else
                status = "other exception";
            end;
        when e : KrakenException => status = "exception " ++ e.exc.exceptype;
        otherwise => status = "other exception";
    end;
    var m : bits({8 * MEM});
    for i = 0 to {MEM - 1} do
        m[8*i +: 8] = KrakenMemBytes[[i]];
    end;
    var line : string = "{t['id']} " ++ status;
    for i = 0 to 30 do
        line = line ++ " " ++ _R[[i]];
    end;
    line = line ++ " " ++ _SP_EL0 ++ " " ++ (PSTATE.N :: PSTATE.Z :: PSTATE.C :: PSTATE.V) ++ " " ++ _PC ++ " " ++ m;
    println(line);
    return 0;
end;
""")
    return "\n".join(lines)


def run_aslref(args):
    t, impls, tmp, cov = args
    path = Path(tmp) / f"{t['id']}.asl"
    text = harness(t, impls)
    files = [SLICE, REPLACEMENTS]
    if cov:  # the instrumented copies (coverage.py); the harness's own functions too
        text = cov["table"].instrument(text, "harness", skip=("main",))
        files = cov["files"]
    path.write_text(text)
    r = subprocess.run([str(ASLREF), "--version-eac1", *map(str, files), str(path)],
                       capture_output=True, text=True)
    path.unlink()
    counts, stderr = {}, r.stderr
    if cov:
        counts, stderr = COVERAGE.parse_debug(r.stderr)
        counts = {k: v - cov["static"].get(k, 0) for k, v in counts.items()}
    out = [l for l in r.stdout.splitlines() if l.startswith(t["id"] + " ")]
    if r.returncode != 0 or not out:
        err = (r.stdout + stderr).strip().splitlines()
        return f"{t['id']} failure", "\n".join(err[-6:]), counts
    return out[0], "", counts


def _load_coverage_py():
    import importlib.util
    spec = importlib.util.spec_from_file_location("kraken_coverage", HERE / "coverage.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


COVERAGE = _load_coverage_py()


def coverage_setup(tmp, sample, impls):
    """Instrumented copies of the slice and replacements in `tmp` (coverage.py), and the debug
    records `aslref` prints while only type-checking them with a sample harness."""
    table = COVERAGE.Table()
    files = []
    for src, tag in [(SLICE, "slice"), (REPLACEMENTS, "replacements")]:
        p = Path(tmp) / f"cov-{tag}.asl"
        p.write_text(table.instrument(src.read_text(), tag))
        files.append(p)
    h = Path(tmp) / "cov-sample.asl"
    h.write_text(table.instrument(harness(sample, impls), "harness", skip=("main",)))
    static = COVERAGE.static_counts(ASLREF, files + [h])
    h.unlink()
    return {"table": table, "files": files, "static": static}


def generate(seed, per_class, only="", word=None, step=False, config=None):
    """The tests for one run: `per_class` random tests of each class in `roots.txt` matching
    `only` (or of `word`, in each class it belongs to), in the fixed configuration `config` if
    given."""
    rng = random.Random(seed)
    fnames = [f for f in read_names(HERE / "roots.txt") if re.search(only, f)]
    tests = []
    for f in fnames:
        encs = encodings(f)
        if word is not None and not any(word & m == v and all(word & a != b for a, b in ex)
                                        for m, v, ex in encs):
            continue
        for k in range(per_class):
            tests.append(make_test(rng, f"t{len(tests)}", f, encs, word))
    for t in tests:
        t["step"] = step
        if config:
            in_config(t, config)
    return tests


def normalize(line):
    # aslref prints an enumeration label bare; Lean's `repr` qualifies it. A failure may carry
    # its message after `#`.
    line = re.sub(r" #\S*", "", line)
    return re.sub(r"exception \S*\.(\w+)", r"exception \1", line)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--per-class", type=int, default=3)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--only", default="", help="regex on function names")
    ap.add_argument("--show", type=int, default=10, help="disagreements to print")
    ap.add_argument("--word", type=lambda x: int(x, 16), default=None,
                    help="test only this word (hex), in each selected class whose fixed bits it has "
                         "(e.g. NOP's d503201f under instr_nop and instr_hint)")
    ap.add_argument("--step", action="store_true",
                    help="run the Lean side through KrakenASL.step (the trusted step glue); the "
                         "aslref side adds the PC advance of a non-branching instruction")
    ap.add_argument("--coverage", metavar="OUT.json",
                    help="run aslref on instrumented copies of the slice and replacements "
                         "(coverage.py) and write how often each function ran")
    ap.add_argument("--lean-bin", metavar="PATH",
                    help="run this kraken_asl_run binary instead of `lake exe kraken_asl_run` "
                         "(for parallel runs, which must not each invoke lake)")
    ap.add_argument("--json", metavar="OUT.json", help="write the outcome counts here")
    ap.add_argument("--config", choices=sorted(RECURSION_CONFIGS),
                    help="run every test in this fixed configuration, which nests ELUsingAArch32 "
                         "deeply (RECURSION_CONFIGS)")
    ap.add_argument("--expect-limit", action="store_true",
                    help="a negative control (negative-controls.toml): exit 1 with 'both sides "
                         "stop at the recursion limit' if both sides agree on every test and some "
                         "test fails at the recursion limit on both; exit 0 otherwise")
    args = ap.parse_args()
    tests = generate(args.seed, args.per_class, args.only, args.word, args.step, args.config)
    impls = oracle_impls(SLICE.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        cov = coverage_setup(tmp, tests[0], impls) if args.coverage and tests else None
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
            ref = list(ex.map(run_aslref, [(t, impls, tmp, cov) for t in tests]))
    if cov:
        total = {}
        for _, _, c in ref:
            for k, v in c.items():
                total[k] = total.get(k, 0) + v
        Path(args.coverage).write_text(json.dumps({
            "seed": args.seed, "per_class": args.per_class, "step": args.step,
            "tests": len(tests), "entries": cov["table"].entries,
            "counts": {str(k): v for k, v in sorted(total.items()) if v > 0}}))
    ref = [(r, err) for r, err, _ in ref]
    cmd = [args.lean_bin] if args.lean_bin else ["lake", "exe", "kraken_asl_run"]
    lean = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                          input="".join(test_line(t) + "\n" for t in tests))
    if lean.returncode != 0:
        sys.exit(f"kraken_asl_run failed:\n{lean.stderr[-3000:]}")
    lean_lines = {l.split(" ")[0]: l for l in lean.stdout.splitlines()}
    stats = {"agree": 0, "disagree": 0}
    kinds = {}
    shown = 0
    for t, (r, err) in zip(tests, ref):
        l = lean_lines.get(t["id"], f"{t['id']} missing")
        status = r.split(" ")[1] if " " in r else "?"
        kinds[status] = kinds.get(status, 0) + 1
        if normalize(r) == normalize(l):
            stats["agree"] += 1
            continue
        stats["disagree"] += 1
        if shown < args.show:
            shown += 1
            print(f"DISAGREE {t['id']} {t['fname']} word={t['word']:08x}")
            ra, la = normalize(r).split(" "), normalize(l).split(" ")
            names = ["id", "status"] + [f"x{i}" for i in range(31)] + ["sp_el0", "nzcv", "pc", "mem"]
            for n, a, b in zip(names, ra + [""] * 40, la + [""] * 40):
                if a != b:
                    print(f"  {n}: aslref {a[:80]}  lean {b[:80]}")
            if err:
                print("  aslref: " + err.replace("\n", "\n          "))
            if "#" in l:
                print("  lean: " + l.split("#", 1)[1].replace("_", " "))
    # Why aslref failed, by message and instruction class.
    why = {}
    for t, (r, err) in zip(tests, ref):
        if err:
            lines = err.splitlines()
            loc = next((l.strip() for l in lines if l.startswith("File ")), "")
            key = next((l.strip() for l in reversed(lines) if "error" in l.lower()),
                       lines[-1].strip()) + "  " + re.sub(r"^File \S*/", "", loc)
            why.setdefault(key, set()).add(t["fname"])
    for key, fs in sorted(why.items(), key=lambda kv: -len(kv[1])):
        print(f"aslref failure ({len(fs)} classes): {key[:150]}\n    e.g. {', '.join(sorted(fs)[:4])}")
    print(f"tests {len(tests)} ({len({t['fname'] for t in tests})} classes); outcomes {kinds}; "
          f"agree {stats['agree']}, disagree {stats['disagree']}")
    if args.json:
        Path(args.json).write_text(json.dumps({
            "seed": args.seed, "per_class": args.per_class, "step": args.step,
            "tests": len(tests), "classes": len({t["fname"] for t in tests}),
            "outcomes": kinds, **stats,
            "aslref_failures": {k: sorted(v) for k, v in why.items()}}, indent=1) + "\n")
    limited = sum(1 for t, (r, err) in zip(tests, ref)
                  if LIMIT_FAILURE[0] in err.lower() and LIMIT_FAILURE[1] in lean_lines.get(t["id"], ""))
    if args.config:
        print(f"recursion-limit failures on both sides: {limited}")
    if args.expect_limit:
        if stats["disagree"] == 0 and limited:
            sys.exit(f"both sides stop at the recursion limit ({limited} tests), and agree")
        sys.exit(0)
    sys.exit(1 if stats["disagree"] else 0)


if __name__ == "__main__":
    main()
