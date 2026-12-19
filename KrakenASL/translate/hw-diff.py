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
3. installs a handler for SIGTRAP, SIGSEGV, SIGBUS and SIGILL, on its own stack, that writes X0-X30,
   SP, PC and PSTATE from the signal context, the signal number, and the data memory to standard
   output, then exits;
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
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
MEM_BASE = 0x100000
MEM_SIZE = 256
NREG = 31
CHUNK = 0x10000
SIGTRAP = 5
# The dump the handler writes: X0-X30, SP, PC, PSTATE (NZCV in bits 31..28), signal number, then
# memory.
DUMP = struct.Struct(f"<{NREG}QQQQQ")
BRK = 0xD4200000
LDR_X17_DOT_MINUS_8 = 0x58FFFFD1

HANDLER = r"""
// Signal handler: (signo x0, siginfo x1, ucontext x2). The mcontext in a Linux AArch64 ucontext
// is at offset 176: fault_address (8), regs[31] (248), sp, pc, pstate.
handler:
    ldr x3, =signo
    str x0, [x3]
    add x19, x2, #184           // &regs[0]
    mov x0, #1                  // write(1, regs..pstate, 31*8 + 3*8)
    mov x1, x19
    mov x2, #272
    mov x8, #64
    svc #0
    mov x0, #1                  // write(1, &signo, 8)
    ldr x1, =signo
    mov x2, #8
    mov x8, #64
    svc #0
    mov x0, #1                  // write(1, data, MEM_SIZE)
    ldr x1, =MEM_BASE_ADDR
    mov x2, #MEM_SIZE_BYTES
    mov x8, #64
    svc #0
    mov x0, #0                  // exit_group(0)
    mov x8, #94
    svc #0
fail:                           // a set-up system call failed: exit_group(2)
    mov x0, #2
    mov x8, #94
    svc #0
"""


def mmap(addr, length, prot):
    # mmap(addr, length, prot, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE, -1, 0); a kernel
    # without MAP_FIXED_NOREPLACE treats it as a hint, so the result must be `addr`.
    return [f"    ldr x0, ={addr}", f"    ldr x1, ={length}", f"    mov x2, #{prot}",
            "    ldr x3, =0x100022", "    mov x4, #-1", "    mov x5, #0", "    mov x8, #222",
            "    svc #0", f"    ldr x1, ={addr}", "    cmp x0, x1", "    b.ne fail"]


def mprotect(addr, length, prot):
    return [f"    ldr x0, ={addr}", f"    ldr x1, ={length}", f"    mov x2, #{prot}",
            "    mov x8, #226", "    svc #0", "    cbnz x0, fail"]


def sigaction(signo):
    # rt_sigaction(signo, &act, NULL, 8) with act = {handler, SA_SIGINFO|SA_ONSTACK|SA_RESTORER}.
    return [f"    mov x0, #{signo}", "    ldr x1, =act", "    mov x2, #0", "    mov x3, #8",
            "    mov x8, #134", "    svc #0", "    cbnz x0, fail"]


def bools(s):
    return [c == "1" for c in s]


def code_words(t):
    """The words the harness writes around the test, as (address, word)."""
    pc, x17 = t["pc"], int(t["init"]["x17"], 16)
    words = [(pc - 12, x17 & 0xFFFFFFFF), (pc - 8, x17 >> 32), (pc - 4, LDR_X17_DOT_MINUS_8),
             (pc, t["word"]), (pc + 4, BRK)]
    target = t.get("target")
    if target is not None and target != pc + 4:
        assert target % 4 == 0 and not pc - 12 <= target <= pc, t
        words.append((target, BRK))
    return words


def landings(t):
    return {t["pc"] + 4} | ({t["target"]} if t.get("target") is not None else set())


def harness(t):
    init, pc = t["init"], t["pc"]
    mem = bytes(0 if init[f"mem[{i}]"] == "-" else int(init[f"mem[{i}]"]) for i in range(MEM_SIZE))
    n, z, c, v = bools(init["nzcv"])
    flags = (n << 31) | (z << 30) | (c << 29) | (v << 28)
    words = code_words(t)
    chunks = sorted({a & ~(CHUNK - 1) for a, _ in words})
    assert MEM_BASE & ~(CHUNK - 1) not in chunks
    lines = [".text", ".global _start", "_start:"]
    lines += mmap(MEM_BASE & ~(CHUNK - 1), CHUNK, 3)
    for ch in chunks:
        lines += mmap(ch, CHUNK, 3)
    # Signal stack, so a corrupt SP does not stop the handler: sigaltstack(&ss, NULL).
    lines += ["    ldr x0, =ss", "    mov x1, #0", "    mov x8, #132", "    svc #0", "    cbnz x0, fail"]
    lines += sigaction(5) + sigaction(11) + sigaction(7) + sigaction(4)
    # Data memory.
    lines += ["    ldr x1, =data", f"    ldr x0, ={MEM_BASE}", f"    mov x2, #{MEM_SIZE}",
              "1:  ldrb w3, [x1], #1", "    strb w3, [x0], #1", "    subs x2, x2, #1", "    b.ne 1b"]
    # Code: [pc-12] literal x17 (8 bytes), [pc-4] ldr x17, [pc-12]; [pc] the word; landing pads.
    for a, w in words:
        lines += [f"    ldr x0, ={a}", f"    ldr w1, ={w}", "    str w1, [x0]", "    dc cvau, x0"]
    lines += ["    dsb ish"]
    for a, _ in words:
        lines += [f"    ldr x0, ={a}", "    ic ivau, x0"]
    lines += ["    dsb ish"]
    for ch in chunks:
        lines += mprotect(ch, CHUNK, 5)
    lines += ["    isb"]
    # State: NZCV, SP, then X0-X30 except X17, then branch through X17 to pc-4.
    lines += [f"    ldr x0, ={flags}", "    msr nzcv, x0", f"    ldr x0, ={int(init['sp'], 16)}",
              "    mov sp, x0"]
    for i in range(30, -1, -1):
        if i != 17:
            lines.append(f"    ldr x{i}, ={int(init[f'x{i}'], 16)}")
    lines += [f"    ldr x17, ={pc - 4}", "    br x17", "    .ltorg"]
    text = "\n".join(lines) + "\n"
    text += HANDLER.replace("MEM_BASE_ADDR", str(MEM_BASE)).replace("MEM_SIZE_BYTES", str(MEM_SIZE))
    text += "    .ltorg\n.data\n.align 4\nact:\n    .quad handler\n    .quad 0x0C000004\n    .quad 0\n"
    text += "    .quad 0\n.align 4\nss:\n    .quad sigstk\n    .quad 0\n    .quad 16384\n"
    text += "signo:\n    .quad 0\n"
    text += "data:\n" + "".join(f"    .byte {b}\n" for b in mem)
    text += ".bss\n.align 4\nsigstk:\n    .skip 16384\n"
    return text


def tools():
    """GNU as and ld for AArch64: the cross tools, or the native ones on an AArch64 host."""
    for prefix in (os.environ.get("KRAKEN_AARCH64_PREFIX"), "aarch64-linux-gnu-", ""):
        if prefix is None:
            continue
        if prefix == "" and platform.machine() != "aarch64":
            continue
        if shutil.which(prefix + "as") and shutil.which(prefix + "ld"):
            return prefix + "as", prefix + "ld"
    sys.exit("GNU as/ld for AArch64 not found (set KRAKEN_AARCH64_PREFIX)")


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


def parse(out):
    if len(out) != DUMP.size + MEM_SIZE:
        return None
    vals = DUMP.unpack(out[:DUMP.size])
    regs, sp, pc, pstate, signo = vals[:NREG], vals[NREG], vals[NREG + 1], vals[NREG + 2], vals[NREG + 3]
    return regs, sp, pc, pstate, signo, out[DUMP.size:]


def hw_comps(t, res):
    """The processor's outcome in the components the Lean side prints, or None for a fault."""
    regs, sp, pc, pstate, signo, mem = res
    if signo != SIGTRAP or pc not in landings(t):
        return None
    comps = {f"x{i}": hex(regs[i]) for i in range(NREG)}
    comps["sp"] = hex(sp)
    comps["nzcv"] = "".join("1" if pstate >> b & 1 else "0" for b in (31, 30, 29, 28))
    comps["pc"] = hex(pc)
    for i in range(MEM_SIZE):
        comps[f"mem[{i}]"] = str(mem[i])
    return comps


def determined(pair):
    a, b = pair
    if "fault" in a or "fault" in b or "specFail" in a or "specFail" in b:
        return None
    return {k: a[k] for k in a if a[k] == b.get(k)}


def norm(v):
    return hex(int(v, 16)) if isinstance(v, str) and v.startswith("0x") else v


def check(side, det, hw):
    # A side that faults claims nothing about the outcome (Kraken proves nothing about a faulting
    # instruction), so only a side that completes can disagree with the processor.
    if det is None:
        return []
    if hw is None:
        return [f"{side} completes, processor faults"]
    return [f"{k}: {side.lower()} {v} hw {hw[k]}" for k, v in det.items()
            if k in hw and norm(v) != norm(hw[k])]


KNOWN_TAGGED = "known #399 (tagged data)"
CHANGED_TAGGED = "#399 CHANGED"


def tagged_check(t, hw):
    """For a tagged test (`hwtag`): how the outcome differs from the known divergence (Kraken issue
    #399: the processor ignores the tag, Kraken faults), and the spec's outcome. `hw` is the
    processor's outcome (`hw_comps`)."""
    why = []
    if hw is None:
        why.append("processor faults (top-byte-ignore off for data?)")
    else:
        exp = determined(t["untagged"])
        if exp is None:
            why.append("Kraken faults on the untagged address too")
        else:
            r = f"x{t['tagReg']}"
            exp[r] = hex(int(exp[r], 16) | t["tag"] << 56)
            why += [f"{k}: hw {hw[k]} expected {v}" for k, v in exp.items()
                    if k in hw and norm(v) != norm(hw[k])]
    if not all("fault" in k for k in t["kraken"]):
        why.append("Kraken does not fault (#399 fixed? update these tests)")
    if all("fault" in s for s in t["spec"]):
        spec = "data abort"
    elif all("specFail" in s for s in t["spec"]):
        spec = "model failure"
    else:
        spec = "other"
        kinds = ["fault" if "fault" in s else "fails" if "specFail" in s else "completes"
                 for s in t["spec"]]
        why.append(f"spec neither faults nor fails in both runs: {kinds}")
    return why, spec


def adrp_kind(t):
    """For an `ADRP` test: whether the address is page-aligned, and whether the target's page
    differs from the instruction's."""
    w = t["word"]
    imm = ((w >> 5) & 0x7FFFF) << 2 | (w >> 29) & 3
    return ("pc page-aligned" if t["pc"] % 4096 == 0 else "pc not page-aligned",
            "same page" if imm == 0 else "other page")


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
