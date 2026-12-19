"""The hardware harness shared by `hw-diff.py` and `hw-session.py`.

A test is a dict in the shape `kraken_asl_diff hw` prints (`cls`, `word`, `pc`, `target`,
`membase`, `init` with `x0`..`x30`, `sp`, `nzcv` and `mem[i]`), whether it came from `lake` or from
a line of the checked-in test data (`read_line`). `harness(t)` writes the assembly of a static
AArch64 Linux binary that runs the test's word and dumps the outcome from a signal handler;
`parse` reads the dump. `hw-diff.py`'s docstring describes the binary.
"""

import collections
import os
import platform
import shutil
import struct

MEM_BASE = 0x100000
MEM_SIZE = 256
NREG = 31
CHUNK = 0x10000
SIGILL, SIGTRAP, SIGBUS, SIGSEGV = 4, 5, 7, 11
SIGNAMES = {SIGILL: "SIGILL", SIGTRAP: "SIGTRAP", SIGBUS: "SIGBUS", SIGSEGV: "SIGSEGV"}
# The dump the handler writes: the start of the siginfo (signal number, errno, code, padding,
# fault address), then from the mcontext the kernel's fault_address, X0-X30, SP, PC and PSTATE
# (NZCV in bits 31..28), then the data memory.
SIGINFO = struct.Struct("<iiiiQ")
MCONTEXT = struct.Struct(f"<Q{NREG}QQQQ")
DUMP_SIZE = SIGINFO.size + MCONTEXT.size
BRK = 0xD4200000
LDR_X17_DOT_MINUS_8 = 0x58FFFFD1

HANDLER = r"""
// Signal handler: (signo x0, siginfo x1, ucontext x2). The mcontext in a Linux AArch64 ucontext
// is at offset 176: fault_address (8), regs[31] (248), sp, pc, pstate.
handler:
    mov x20, x1
    add x19, x2, #176           // &fault_address
    mov x0, #1                  // write(1, siginfo, 24)
    mov x1, x20
    mov x2, #24
    mov x8, #64
    svc #0
    mov x0, #1                  // write(1, fault_address..pstate, 8 + 31*8 + 3*8)
    mov x1, x19
    mov x2, #280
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


def munmap(addr, length):
    return [f"    ldr x0, ={addr}", f"    ldr x1, ={length}", "    mov x8, #215", "    svc #0",
            "    cbnz x0, fail"]


def mprotect(addr, length, prot):
    return [f"    ldr x0, ={addr}", f"    ldr x1, ={length}", f"    mov x2, #{prot}",
            "    mov x8, #226", "    svc #0", "    cbnz x0, fail"]


def sigaction(signo):
    # rt_sigaction(signo, &act, NULL, 8) with act = {handler, SA_SIGINFO|SA_ONSTACK|SA_RESTORER}.
    return [f"    mov x0, #{signo}", "    ldr x1, =act", "    mov x2, #0", "    mov x3, #8",
            "    mov x8, #134", "    svc #0", "    cbnz x0, fail"]


def bools(s):
    return [c == "1" for c in s]


def membase(t):
    return t.get("membase", MEM_BASE)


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


def guards(t):
    """The 64 KiB chunks next to the data memory that must be unmapped: for a straddling pair
    (`kind` `straddle`), the chunk above a data memory that ends a chunk, or the chunk below one
    that starts a chunk. The harness maps and unmaps each first, so a chunk that was mapped stops
    the test."""
    if t.get("kind") != "straddle":
        return []
    b = membase(t)
    if (b + MEM_SIZE) % CHUNK == 0:
        return [b + MEM_SIZE]
    assert b % CHUNK == 0, t
    return [b - CHUNK]


def harness(t):
    init, pc, base = t["init"], t["pc"], membase(t)
    mem = bytes(0 if init[f"mem[{i}]"] == "-" else int(init[f"mem[{i}]"]) for i in range(MEM_SIZE))
    n, z, c, v = bools(init["nzcv"])
    flags = (n << 31) | (z << 30) | (c << 29) | (v << 28)
    words = code_words(t)
    chunks = sorted({a & ~(CHUNK - 1) for a, _ in words})
    dchunk = base & ~(CHUNK - 1)
    assert dchunk not in chunks and (base + MEM_SIZE - 1) & ~(CHUNK - 1) == dchunk, t
    gs = guards(t)
    assert not set(gs) & set(chunks), t
    lines = [".text", ".global _start", "_start:"]
    for g in gs:
        lines += mmap(g, CHUNK, 3) + munmap(g, CHUNK)
    lines += mmap(dchunk, CHUNK, 3)
    for ch in chunks:
        lines += mmap(ch, CHUNK, 3)
    # Signal stack, so a corrupt SP does not stop the handler: sigaltstack(&ss, NULL).
    lines += ["    ldr x0, =ss", "    mov x1, #0", "    mov x8, #132", "    svc #0", "    cbnz x0, fail"]
    lines += sigaction(SIGTRAP) + sigaction(SIGSEGV) + sigaction(SIGBUS) + sigaction(SIGILL)
    # Data memory.
    lines += ["    ldr x1, =data", f"    ldr x0, ={base}", f"    mov x2, #{MEM_SIZE}",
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
    text += HANDLER.replace("MEM_BASE_ADDR", str(base)).replace("MEM_SIZE_BYTES", str(MEM_SIZE))
    text += "    .ltorg\n.data\n.align 4\nact:\n    .quad handler\n    .quad 0x0C000004\n    .quad 0\n"
    text += "    .quad 0\n.align 4\nss:\n    .quad sigstk\n    .quad 0\n    .quad 16384\n"
    text += "data:\n" + "".join(f"    .byte {b}\n" for b in mem)
    text += ".bss\n.align 4\nsigstk:\n    .skip 16384\n"
    return text


def tools():
    """GNU as and ld for AArch64: the cross tools, or the native ones on an AArch64 host; None if
    there are none."""
    for prefix in (os.environ.get("KRAKEN_AARCH64_PREFIX"), "aarch64-linux-gnu-", ""):
        if prefix is None:
            continue
        if prefix == "" and platform.machine() != "aarch64":
            continue
        if shutil.which(prefix + "as") and shutil.which(prefix + "ld"):
            return prefix + "as", prefix + "ld"
    return None


Dump = collections.namedtuple("Dump", "signo code addr fault regs sp pc pstate mem")


def parse(out, t=None):
    """The handler's dump, or None if the binary did not write a whole one."""
    if len(out) != DUMP_SIZE + MEM_SIZE:
        return None
    signo, _, code, _, addr = SIGINFO.unpack(out[:SIGINFO.size])
    vals = MCONTEXT.unpack(out[SIGINFO.size:DUMP_SIZE])
    return Dump(signo, code, addr, vals[0], vals[1:NREG + 1], vals[NREG + 1], vals[NREG + 2],
                vals[NREG + 3], out[DUMP_SIZE:])


def hw_comps(t, res):
    """The processor's outcome in the components the Lean side prints, or None for a fault."""
    if res.signo != SIGTRAP or res.pc not in landings(t):
        return None
    comps = {f"x{i}": hex(res.regs[i]) for i in range(NREG)}
    comps["sp"] = hex(res.sp)
    comps["nzcv"] = "".join("1" if res.pstate >> b & 1 else "0" for b in (31, 30, 29, 28))
    comps["pc"] = hex(res.pc)
    for i in range(MEM_SIZE):
        comps[f"mem[{i}]"] = str(res.mem[i])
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


def spec_kind(spec):
    """What the spec does in both runs: `data abort` (both fault), `model failure` (both fail), or
    `other`."""
    if all("fault" in s for s in spec):
        return "data abort"
    if all("specFail" in s for s in spec):
        return "model failure"
    return "other"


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
    spec = spec_kind(t["spec"])
    if spec == "other":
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


# The checked-in test data: one test per line,
#   NAME KIND CLASS word=W pc=P target=T membase=B nzcv=NZCV sp=S x0=.. x30=.. mem=HEX asm=TEXT
# with numbers in hexadecimal without a prefix, `target=-` for none, and `mem` the MEM_SIZE bytes
# at `membase` (`--` for a byte that is not in the data memory).

def data_line(name, kind, t):
    """The test data's line for the test `t` (inputs only: no outcome of either model)."""
    init = t["init"]
    h = lambda v: f"{v:x}"
    regs = " ".join(f"x{i}={int(init[f'x{i}'], 16):x}" for i in range(NREG))
    mem = "".join("--" if init[f"mem[{i}]"] == "-" else f"{int(init[f'mem[{i}]']):02x}"
                  for i in range(MEM_SIZE))
    target = "-" if t.get("target") is None else h(t["target"])
    asm = " ".join(t.get("asm", "?").split())
    return (f"{name} {kind} {t['cls']} word={t['word']:08x} pc={h(t['pc'])} target={target} "
            f"membase={h(membase(t))} nzcv={init['nzcv']} sp={int(init['sp'], 16):x} {regs} "
            f"mem={mem} asm={asm}")


def read_line(line):
    """A test (as `harness` takes it) from a line of the test data, with `name`."""
    head, asm = line.split(" asm=", 1)
    ws = head.split()
    name, kind, cls = ws[:3]
    kv = dict(w.split("=", 1) for w in ws[3:])
    init = {f"x{i}": hex(int(kv[f"x{i}"], 16)) for i in range(NREG)}
    init["sp"] = hex(int(kv["sp"], 16))
    init["nzcv"] = kv["nzcv"]
    mem = kv["mem"]
    assert len(mem) == 2 * MEM_SIZE, name
    for i in range(MEM_SIZE):
        b = mem[2 * i:2 * i + 2]
        init[f"mem[{i}]"] = "-" if b == "--" else str(int(b, 16))
    return {"name": name, "kind": kind, "cls": cls, "word": int(kv["word"], 16),
            "pc": int(kv["pc"], 16), "target": None if kv["target"] == "-" else int(kv["target"], 16),
            "membase": int(kv["membase"], 16), "init": init, "asm": asm}
