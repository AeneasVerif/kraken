#!/usr/bin/env python3
"""Three-way comparison: Kraken, the translated spec, and an AArch64 processor (or QEMU).

`lake exe kraken_asl_diff hw SEED COUNT` prints random instructions in KrakenASL's scope with their
word, address, branch target (if any), initial state, and the outcomes Kraken and the spec predict
(each run twice, with opposite choices for unspecified values). It cycles through the encoder's
classes, so every class gets tests. For each test, this script builds a static AArch64 Linux binary
that:

1. maps the data memory and every 64 KiB chunk the test's code touches, at fixed addresses
   (`MAP_FIXED_NOREPLACE`, so a collision with anything already mapped stops the test instead of
   overwriting it; 64 KiB chunks work with 4, 16 and 64 KiB pages);
2. writes the word at the test's address, a landing pad `brk #0` at the address after it and, for a
   branch, another at the branch's target, then makes the code read-only and executable;
3. installs a handler for SIGTRAP, SIGSEGV, SIGBUS and SIGILL, on its own stack, that writes the
   signal number, code and fault address, then X0-X30, SP, PC and PSTATE from the signal context,
   and the data memory to standard output, then exits (`hwharness.py` builds the binary);
4. loads NZCV, SP and X0-X30 from the test and branches to the word.

The instruction completed when the handler was entered by SIGTRAP at a landing pad; the PC in the
context then tells where control went (the address after the word: fall-through or not a branch;
the target: taken), and the context's registers, including X30 for `BL`/`BLR`, are the outcome. Any
other signal is a fault.

Branching to the word needs one register for the target. The harness uses X17 and reloads it from
the test with the first instruction executed at the target page: the word is preceded by
`ldr x17, <literal>` at the test's address minus 4, with the literal just before it, so every
register holds the test's value when the word runs. The generator (`Diff/Kraken.lean`,
`rndHwTest`) keeps every address the test touches in 0x08000000-0x18010000 (a load (literal):
0x110010-0x1F0000, within its reach of the data memory), away from this binary (linked at
0x20000000) and the data memory (0x100000), never lets a branch land on the
literal, the `ldr` or the word itself, and gives a register-indirect branch a landing address in
that window (never `XZR`). `ADR` and `ADRP` run at the exact address the generator chose, which is
often the first or last word of a page, so `ADRP`'s page arithmetic shows.

It runs the binaries natively on an AArch64 host, under `qemu-aarch64` (the default elsewhere), or
on a remote machine (`--ssh HOST`: all binaries are copied in one go and run there in a loop), and
compares. A component counts when a side determines it (both of its runs agree). Verdicts:

- KRAKEN!=HW: Kraken determines a value the processor does not produce, or completes where the
  processor faults. Kraken is unsound on this processor.
- SPEC!=HW: the spec determines a value the processor does not produce, or they disagree on
  faulting. The translation, Arm's spec or the processor is wrong; `RATCHET.md` says how to tell.

QEMU is not evidence about real processors: a disagreement seen only under QEMU never justifies an
errata override or any change to the theorems or their lists of exceptions; it is investigated and
recorded in `ASL_FINDINGS.md`. Exits 1 on any disagreement (under QEMU too), on any test the
harness could not run, or when a class has fewer than `--min-per-class` tests that ran.

What the harness assumes or cannot show:

- Linux runs user space with TCR_EL1.TBI0 set (top-byte-ignore), which `Inv` allows; the theorems
  claim nothing for a branch to a tagged target, and Kraken faults on a tagged data address (GAP-2).
  The random tests keep the top byte of every address zero. A fixed set of tagged tests
  (`kraken_asl_diff hwtag 1 2`: `LDR X`, `STR X`, `LDR X` pre-indexed, `LDRB`, `LDP X`, `STP X`,
  two each, the base register tagged with 0x5A; `--no-tagged` skips them) observes the difference
  (Kraken issue #399). Each is `known #399 (tagged data)` when the processor completes as Kraken
  does for the untagged address (the tag kept in the base register, written back or not), Kraken
  faults, and the spec faults (a data abort) or fails (a model failure: the memory replacement's
  `KrakenAddrCheck`); any other outcome is `#399 CHANGED`, which fails the run: either the processor
  does not ignore the top byte of data addresses (GAP-2's premise is wrong) or Kraken no longer
  faults (#399 fixed; update these tests).
- Branch target identification (GAP-7): the binary has no BTI property note and its code pages are
  mapped without `PROT_BTI`, so nothing is guarded and the harness never sees a Branch Target
  exception. Neither model has one; this harness does not test BTI.
- The Guarded Control Stack (GAP-8) is off: Linux enables it only on a process's request.
- QEMU user mode does not check SP alignment (SCTLR_EL1.SA0) or data alignment (SCTLR_EL1.A),
  does not model caches, and is one implementation's reading of the architecture; on a real
  processor both alignment checks are Linux's settings (SA0 set, A clear). Instruction fetch
  faults and PC alignment faults are not exercised (GAP-1): every target is a mapped, aligned
  landing pad.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from hwharness import (CHANGED_TAGGED, KNOWN_TAGGED, adrp_kind, check, determined, harness,  # noqa: E402
                       hw_comps, parse, tagged_check)
import hwharness  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent.parent


def tools():
    """GNU as and ld for AArch64: the cross tools, or the native ones on an AArch64 host."""
    return hwharness.tools() or sys.exit("GNU as/ld for AArch64 not found (set KRAKEN_AARCH64_PREFIX)")


def build(t, tmp, i, as_ld):
    src, obj, exe = (Path(tmp) / f"t{i}.{e}" for e in ("s", "o", "elf"))
    src.write_text(harness(t))
    subprocess.run([as_ld[0], "-o", obj, src], check=True)
    subprocess.run([as_ld[1], "-static", "-Ttext=0x20000000", "-o", exe, obj], check=True)
    return exe

def run_local(exe, how):
    cmd = [str(exe)] if how == "native" else ["qemu-aarch64", str(exe)]
    try:
        return subprocess.run(cmd, capture_output=True, timeout=30).stdout
    except subprocess.TimeoutExpired:
        return b""


def run_ssh(exes, host, tmp):
    """Copies every binary to HOST in one go, runs them there and fetches the outputs."""
    rdir = subprocess.run(["ssh", host, "mktemp -d"], capture_output=True, text=True,
                          check=True).stdout.strip()
    subprocess.run(["scp", "-q"] + [str(e) for e in exes] + [f"{host}:{rdir}/"], check=True)
    loop = (f"cd {shlex.quote(rdir)} && for f in t*.elf; do timeout 30 ./$f > ${{f%.elf}}.out "
            "2>/dev/null; done")
    subprocess.run(["ssh", host, loop], check=False)
    outdir = Path(tmp) / "out"
    outdir.mkdir()
    subprocess.run(["scp", "-q", f"{host}:{rdir}/*.out", str(outdir)], check=False)
    subprocess.run(["ssh", host, f"rm -rf {shlex.quote(rdir)}"], check=False)
    outs = []
    for e in exes:
        p = outdir / (e.stem + ".out")
        outs.append(p.read_bytes() if p.exists() else b"")
    return outs



def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=300)
    ap.add_argument("--tests", metavar="FILE",
                    help="read the tests (the output of `kraken_asl_diff hw`) from FILE")
    where = ap.add_mutually_exclusive_group()
    where.add_argument("--native", action="store_true")
    where.add_argument("--qemu", action="store_true")
    where.add_argument("--ssh", metavar="HOST")
    ap.add_argument("--min-per-class", type=int, default=1, metavar="N",
                    help="fail if a class has fewer than N tests that ran (default 1)")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--show", type=int, default=10)
    ap.add_argument("--classes", action="store_true", help="print the per-class table in full")
    ap.add_argument("--no-tagged", dest="tagged", action="store_false",
                    help="skip the tagged-address tests (Kraken issue #399)")
    args = ap.parse_args()
    how = ("native" if args.native or (not args.qemu and not args.ssh and platform.machine() == "aarch64")
           else args.ssh if args.ssh else "qemu")
    if how == "qemu" and not shutil.which("qemu-aarch64"):
        sys.exit("qemu-aarch64 not found")
    as_ld = tools()
    if args.tests:
        lines = Path(args.tests).read_text().splitlines()
    else:
        lines = subprocess.run(["lake", "exe", "kraken_asl_diff", "hw", str(args.seed), str(args.count)],
                               cwd=ROOT, capture_output=True, text=True, check=True).stdout.splitlines()
        if args.tagged:
            # The tagged tests are a fixed set: the same seed and count every run.
            lines += subprocess.run(["lake", "exe", "kraken_asl_diff", "hwtag", "1", "2"], cwd=ROOT,
                                    capture_output=True, text=True, check=True).stdout.splitlines()
    objs = [json.loads(l) for l in lines if l.startswith("{")]
    classes = next(o["classes"] for o in objs if "classes" in o)
    tests = [o for o in objs if "word" in o and "tag" not in o]
    tagged = [o for o in objs if "tag" in o] if args.tagged else []
    stats = {"agree": 0, "KRAKEN!=HW": 0, "SPEC!=HW": 0, "harness": 0}
    if args.tagged:
        stats |= {KNOWN_TAGGED: 0, CHANGED_TAGGED: 0}
    per = {c: collections.Counter() for c in classes}
    adrp = collections.Counter()
    tagged_spec = collections.Counter()
    shown = 0
    with tempfile.TemporaryDirectory() as tmp:
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            exes = list(pool.map(lambda it: build(it[1], tmp, it[0], as_ld),
                                 enumerate(tests + tagged)))
            if how in ("native", "qemu"):
                outs = list(pool.map(lambda e: run_local(e, how), exes))
            else:
                outs = run_ssh(exes, how, tmp)
        outs, tagged_outs = outs[:len(tests)], outs[len(tests):]
        for t, out in zip(tagged, tagged_outs):
            res = parse(out)
            if res is None:
                stats["harness"] += 1
                print(f"HARNESS tagged word=0x{t['word']:08x} pc=0x{t['pc']:x}: no dump")
                continue
            why, spec = tagged_check(t, hw_comps(t, res))
            tagged_spec[spec] += 1
            if why:
                stats[CHANGED_TAGGED] += 1
                r = f"x{t['tagReg']}"
                print(f"{CHANGED_TAGGED} {t['cls']} word=0x{t['word']:08x} {r}={t['init'][r]}: "
                      + "; ".join(why[:4]))
            else:
                stats[KNOWN_TAGGED] += 1
        for t, out in zip(tests, outs):
            cls = per.setdefault(t["cls"], collections.Counter())
            cls["tests"] += 1
            res = parse(out)
            if res is None:
                stats["harness"] += 1
                if shown < args.show:
                    shown += 1
                    print(f"HARNESS word=0x{t['word']:08x} pc=0x{t['pc']:x}: no dump")
                continue
            cls["ran"] += 1
            hw = hw_comps(t, res)
            if hw is None:
                cls["fault"] += 1
            elif t.get("target") is not None:
                cls["taken" if int(hw["pc"], 16) == t["target"] else "fell through"] += 1
            if t["cls"] == "instr_adrp":
                adrp.update(adrp_kind(t))
            bad = []
            for side, key, tag in (("Kraken", "kraken", "KRAKEN!=HW"), ("Spec", "spec", "SPEC!=HW")):
                d = check(side, determined(t[key]), hw)
                if d:
                    stats[tag] += 1
                    bad += [f"{tag} {x}" for x in d]
            if not bad:
                stats["agree"] += 1
            elif shown < args.show:
                shown += 1
                print(f"{t['cls']} word=0x{t['word']:08x} pc=0x{t['pc']:x}: " + "; ".join(bad[:4]))
    short = [c for c in classes if per[c]["ran"] < args.min_per_class]
    if args.classes:
        for c, k in sorted(per.items()):
            extra = "".join(f" {x} {k[x]}" for x in ("fault", "taken", "fell through") if k[x])
            print(f"  {c}: tests {k['tests']} ran {k['ran']}{extra}")
    ran = [per[c]["ran"] for c in classes]
    print(f"classes {len(classes)}; tests that ran per class: min {min(ran)} max {max(ran)}; "
          f"below --min-per-class {args.min_per_class}: {short or 'none'}")
    br = {c: per[c] for c in classes if per[c]["taken"] or per[c]["fell through"]}
    if br:
        print("branches (taken/fell through): " +
              ", ".join(f"{c[6:]} {k['taken']}/{k['fell through']}" for c, k in sorted(br.items())))
    if adrp:
        print("adrp: " + ", ".join(f"{k} {v}" for k, v in sorted(adrp.items())))
    if tagged:
        print(f"tagged data (#399): {len(tagged)} tests; expected: processor completes as for the "
              f"untagged address, Kraken faults; spec: "
              + ", ".join(f"{k} {v}" for k, v in sorted(tagged_spec.items())))
    print(f"[{how}] tests {len(tests)}" + (f" + {len(tagged)} tagged" if tagged else "")
          + f"; {stats}")
    if how == "qemu" and (stats["KRAKEN!=HW"] or stats["SPEC!=HW"]):
        print("QEMU is not evidence about real processors: investigate, and record in "
              "ASL_FINDINGS.md; never change the theorems or the exception lists for it.")
    sys.exit(1 if stats["KRAKEN!=HW"] or stats["SPEC!=HW"] or stats["harness"] or short
             or stats.get(CHANGED_TAGGED) else 0)


if __name__ == "__main__":
    main()
