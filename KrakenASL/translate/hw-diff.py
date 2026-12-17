#!/usr/bin/env python3
"""Three-way comparison: Kraken, the translated spec, and an AArch64 processor (or QEMU).

`lake exe kraken_asl_diff hw SEED COUNT` prints random instructions in KrakenASL's scope with their
word, address, initial state, and the outcomes Kraken and the spec predict (each run twice, with
opposite choices for unspecified values). For each, this script builds a static AArch64 Linux
binary that:

1. maps the data memory, the code page holding the test's address, and a dump page, at fixed
   addresses;
2. writes the word at the test's address, followed by `brk #0`;
3. installs a handler for SIGTRAP, SIGSEGV, SIGBUS and SIGILL that writes X0-X30, SP, PC and NZCV
   from the signal context, and the data memory, to standard output, then exits;
4. loads NZCV, SP and X0-X30 from the test and branches to the word.

The `brk` after the word (or a fault in the word) enters the handler. Control "fell through" when
the PC in the context is the test's address plus 4, and the context's registers are the outcome.

It runs the binary natively on an AArch64 host, under `qemu-aarch64` (the default elsewhere), or on
a remote machine (`--ssh HOST`), and compares. A component counts when a side determines it (both of
its runs agree). Verdicts:

- KRAKEN!=HW: Kraken determines a value the processor does not produce, or completes where the
  processor faults. Kraken is unsound on this processor.
- SPEC!=HW: the spec determines a value the processor does not produce, or they disagree on
  faulting. The translation, Arm's spec or the processor is wrong; `RATCHET.md` says how to tell.

Under QEMU a disagreement is recorded only (plan decision 11.4): QEMU is not evidence about real
processors and never justifies an errata override. Exits 1 on any disagreement.

Branching to the word needs one register for the target. The harness uses X17 and reloads it from
the test with the first instruction executed at the target page: the word is preceded by
`ldr x17, <literal>` at the test's address minus 4, with the literal just before it, so every
register holds the test's value when the word runs.

Linux runs user space with TCR_EL1.TBI0 set (top-byte-ignore); `Inv.untagged` assumes it clear.
The tests keep the top byte of every address zero, so the difference does not show (GAP-2).
"""

import argparse
import json
import platform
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
# The dump the handler writes: X0-X30, SP, PC, PSTATE (NZCV in bits 31..28), then memory.
DUMP = struct.Struct(f"<{NREG}QQQQ")

HANDLER = r"""
// Signal handler: (signo x0, siginfo x1, ucontext x2). The mcontext in a Linux AArch64 ucontext
// is at offset 176: fault_address (8), regs[31] (248), sp, pc, pstate.
handler:
    add x19, x2, #184           // &regs[0]
    mov x0, #1                  // write(1, regs..pstate, 31*8 + 3*8)
    mov x1, x19
    mov x2, #272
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
"""


def mmap(addr, length, prot):
    # mmap(addr, length, prot, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED, -1, 0)
    return [f"    ldr x0, ={addr}", f"    ldr x1, ={length}", f"    mov x2, #{prot}",
            "    mov x3, #0x32", "    mov x4, #-1", "    mov x5, #0", "    mov x8, #222", "    svc #0"]


def sigaction(signo):
    # rt_sigaction(signo, &act, NULL, 8) with act = {handler, flags = SA_SIGINFO|SA_ONSTACK... }
    return [f"    mov x0, #{signo}", "    adr x1, act", "    mov x2, #0", "    mov x3, #8",
            "    mov x8, #134", "    svc #0"]


def bools(s):
    return [c == "1" for c in s]


def harness(t):
    init, pc, word = t["init"], t["pc"], t["word"]
    mem = bytes(0 if init[f"mem[{i}]"] == "-" else int(init[f"mem[{i}]"]) for i in range(MEM_SIZE))
    n, z, c, v = bools(init["nzcv"])
    flags = (n << 31) | (z << 30) | (c << 29) | (v << 28)
    page = (pc - 16) & ~0xFFF
    lines = [".text", ".global _start", "_start:"]
    lines += mmap(MEM_BASE & ~0xFFF, 0x1000, 3)
    lines += mmap(page, 0x2000, 7)
    # Signal stack, so a corrupt SP does not stop the handler: sigaltstack(&ss, NULL).
    lines += ["    adr x0, ss", "    mov x1, #0", "    mov x8, #132", "    svc #0"]
    lines += sigaction(5) + sigaction(11) + sigaction(7) + sigaction(4)
    # Data memory.
    lines += ["    adr x1, data", f"    ldr x0, ={MEM_BASE}", f"    mov x2, #{MEM_SIZE}",
              "1:  ldrb w3, [x1], #1", "    strb w3, [x0], #1", "    subs x2, x2, #1", "    b.ne 1b"]
    # Code at the test's address: [pc-12] literal x17 (8 bytes), [pc-4] ldr x17, [pc-12];
    # [pc] the word; [pc+4] brk #0.
    x17 = int(init["x17"], 16)
    lines += [f"    ldr x0, ={pc - 12}", f"    ldr x1, ={x17}", "    str x1, [x0]",
              f"    ldr w1, =0x58ffffd1", "    str w1, [x0, #8]",          # ldr x17, .-8
              f"    ldr w1, ={word}", "    str w1, [x0, #12]",
              "    ldr w1, =0xd4200000", "    str w1, [x0, #16]",        # brk #0
              f"    ldr x0, ={page}", "    ldr x1, =0x2000", "2:  dc cvau, x0", "    ic ivau, x0",
              "    add x0, x0, #64", "    subs x1, x1, #64", "    b.ne 2b", "    dsb ish", "    isb"]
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
    text += "data:\n" + "".join(f"    .byte {b}\n" for b in mem)
    text += ".bss\n.align 4\nsigstk:\n    .skip 16384\n"
    return text


def build(t, tmp, i):
    src, obj, exe = (Path(tmp) / f"t{i}.{e}" for e in ("s", "o", "elf"))
    src.write_text(harness(t))
    subprocess.run(["aarch64-linux-gnu-as", "-o", obj, src], check=True)
    subprocess.run(["aarch64-linux-gnu-ld", "-static", "-Ttext=0x20000000", "-o", exe, obj],
                   check=True)
    return exe


def run(exe, how):
    cmd = {"native": [str(exe)], "qemu": ["qemu-aarch64", str(exe)]}.get(how)
    if cmd is None:  # ssh HOST
        host = how
        subprocess.run(["scp", "-q", str(exe), f"{host}:/tmp/{exe.name}"], check=True)
        cmd = ["ssh", host, f"/tmp/{exe.name}"]
    out = subprocess.run(cmd, capture_output=True, timeout=30).stdout
    if len(out) != DUMP.size + MEM_SIZE:
        return None
    vals = DUMP.unpack(out[:DUMP.size])
    regs, sp, pc, pstate = vals[:NREG], vals[NREG], vals[NREG + 1], vals[NREG + 2]
    return regs, sp, pc, pstate, out[DUMP.size:]


def hw_comps(t, res):
    """The processor's outcome in the components the Lean side prints, or None for a fault."""
    regs, sp, pc, pstate, mem = res
    if pc != t["pc"] + 4:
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


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=100)
    where = ap.add_mutually_exclusive_group()
    where.add_argument("--native", action="store_true")
    where.add_argument("--qemu", action="store_true")
    where.add_argument("--ssh", metavar="HOST")
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    how = ("native" if args.native or (not args.qemu and not args.ssh and platform.machine() == "aarch64")
           else args.ssh if args.ssh else "qemu")
    if how == "qemu" and not shutil.which("qemu-aarch64"):
        sys.exit("qemu-aarch64 not found")
    lean = subprocess.run(["lake", "exe", "kraken_asl_diff", "hw", str(args.seed), str(args.count)],
                          cwd=ROOT, capture_output=True, text=True, check=True)
    tests = [json.loads(l) for l in lean.stdout.splitlines() if l.startswith("{")]
    stats = {"agree": 0, "KRAKEN!=HW": 0, "SPEC!=HW": 0, "harness": 0}
    shown = 0
    with tempfile.TemporaryDirectory() as tmp:
        for i, t in enumerate(tests):
            res = run(build(t, tmp, i), how)
            if res is None:
                stats["harness"] += 1
                continue
            hw = hw_comps(t, res)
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
                print(f"word=0x{t['word']:08x} pc=0x{t['pc']:x}: " + "; ".join(bad[:4]))
    print(f"[{how}] tests {len(tests)}; {stats}")
    if how == "qemu" and (stats["KRAKEN!=HW"] or stats["SPEC!=HW"]):
        print("QEMU disagreements are recorded only (plan decision 11.4); see ASL_FINDINGS.md.")
    sys.exit(1 if stats["KRAKEN!=HW"] or stats["SPEC!=HW"] or stats["harness"] else 0)


if __name__ == "__main__":
    main()
