#!/usr/bin/env python3
"""Three-way comparison: Kraken, the spec model, and a processor.

`lake exe kraken_sdm_diff hw SEED COUNT` gives random instructions in KrakenSDM's scope with their
bytes, address, initial state, and the outcomes Kraken and the spec model predict (each run twice,
with opposite choices for unspecified values, as in the differential test). For each, this script
builds a static binary that loads the initial state, runs exactly those bytes at that address, and
dumps the registers, flags, the low 256 bits of ymm0-15, which way control went, and the data memory.
It runs the binary natively, or under Intel SDE with `--sde`, and compares.

A component counts when a side determines it (both of its runs agree). Verdicts:

- KRAKEN!=HW: Kraken determines a value the processor does not produce, or completes where the
  processor faults. Kraken is unsound on this processor.
- kraken-stricter: Kraken faults where the processor completes. Not unsound (Kraken proves nothing
  about a faulting instruction), but Kraken is incomplete on this processor.
- SPEC!=HW: the spec model determines a value the processor does not produce, or the two disagree on
  faulting. The model, the SDM or the processor is wrong; `RATCHET.md` says how to tell.
- harness: Kraken or the model faults on a memory access outside its 256 bytes of data memory, which
  the processor completes because the whole page is mapped. Not a divergence.

Exits 1 on any KRAKEN!=HW or SPEC!=HW. `RATCHET.md` lists the known emulator bugs and processor
differences these runs show.
"""

import argparse
import json
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]    # the repository root
HARNESS = 0x20000000
STACK = 0x30001000          # top of the harness stack: [STACK - 4096, STACK)
REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
FLAGS = [("cf", 0), ("pf", 2), ("af", 4), ("zf", 6), ("sf", 7), ("of", 11)]
# The vector registers the harness loads and dumps: ymm0-15 (256 bits each) natively, or with
# `--sde` on an AVX-512 chip zmm0-31 (512 bits each), so that EVEX instructions on registers 16-31
# or with zmm operands start from the test's state and are compared in full.
VEC = {"ymm": (16, 32), "zmm": (32, 64)}
MODE = "ymm"


def nvec() -> int:
    return VEC[MODE][0]


def vbytes() -> int:
    return VEC[MODE][1]


def out_size() -> int:
    """Registers, rflags, the vector registers, which exit was taken; then memory."""
    return 16 * 8 + 8 + nvec() * vbytes() + 8


def program(t: dict) -> str:
    regs = [int(v, 16) for v in t["regs"]]
    rflags = 0x2 | sum(1 << bit for (_, bit), on in zip(FLAGS + [("df", 10)], t["flags"]) if on)
    bits = 8 * vbytes()
    ymm = [int(v, 16) & ((1 << bits) - 1) for v in t["zmm"][:nvec()]]
    reg = "%zmm" if MODE == "zmm" else "%ymm"
    mov = "vmovdqu64" if MODE == "zmm" else "vmovdqu"
    OUT = out_size()
    mem = t["mem"]
    pc = t["pc"]
    insn = ", ".join("0x" + b for b in t["bytes"].split())
    save = []
    for exit_no in (1, 2):
        save += [f"save{exit_no}:"]
        save += [f"    movq %{r}, out + {i * 8}(%rip)" for i, r in enumerate(REGS)]
        save += [f"    movq ${STACK}, %rsp", "    pushfq", "    popq %rax", f"    movq %rax, out + 128(%rip)"]
        save += [f"    {mov} {reg}{i}, out + {136 + vbytes() * i}(%rip)" for i in range(nvec())]
        save += [f"    movq ${exit_no}, out + {136 + vbytes() * nvec()}(%rip)", "    jmp finish"]
    target = t["target"]
    tgt = [".section .ttgt, \"ax\"", "    jmp save2"] if target is not None else []
    return "\n".join([
        ".section .tdata, \"aw\"",
        "    .byte " + ", ".join(str(b) for b in mem),
        ".section .tstack, \"aw\", @nobits",
        "    .space 4096",
        ".data",
        "init_ymm:",
        *[f"    .quad " + ", ".join(hex((y >> (64 * k)) & (2 ** 64 - 1)) for k in range(vbytes() // 8)) for y in ymm],
        ".bss",
        f"out: .space {OUT}",
        ".section .tinsn, \"ax\"",
        f"    .byte {insn}",
        "    jmp save1",
        *tgt,
        ".text",
        ".globl _start",
        "_start:",
        f"    movq ${STACK}, %rsp",
        *[f"    {mov} init_ymm + {vbytes() * i}(%rip), {reg}{i}" for i in range(nvec())],
        f"    movabsq ${rflags:#x}, %rax",
        "    pushq %rax",
        "    popfq",
        *[f"    movabsq ${v:#x}, %{r}" for r, v in zip(REGS, regs)],
        f"    jmp {pc:#x}",
        *save,
        "finish:",
        "    movq $1, %rax",
        "    movq $1, %rdi",
        "    leaq out(%rip), %rsi",
        f"    movq ${OUT}, %rdx",
        "    syscall",
        "    movq $1, %rax",
        "    movq $1, %rdi",
        f"    movq ${t['memBase']}, %rsi",
        f"    movq ${len(mem)}, %rdx",
        "    syscall",
        "    movq $60, %rax",
        "    xorq %rdi, %rdi",
        "    syscall",
        "",
    ])


def mappable(t: dict) -> bool:
    """Whether the test's sections can be placed without overlapping each other or the harness."""
    pc, n = t["pc"], len(t["bytes"].split())
    target = t["target"]
    if target is None:
        return True
    if not (0x10000 <= target < 0x7fff00000000):
        return False
    busy = [(pc, pc + n + 5), (t["memBase"], t["memBase"] + 4096), (HARNESS, HARNESS + 0x100000),
            (STACK - 4096, STACK)]
    return all(target + 5 <= a or b <= target for a, b in busy) and abs(target - HARNESS) < 2 ** 31


def build(t: dict, tmp: Path) -> Path:
    s, o, exe = tmp / "t.s", tmp / "t.o", tmp / "t"
    s.write_text(program(t))
    subprocess.run(["as", "-o", str(o), str(s)], check=True, capture_output=True)
    script = tmp / "t.ld"
    tgt = f"  .ttgt {t['target']:#x} : {{ *(.ttgt) }}\n" if t["target"] is not None else ""
    script.write_text(
        "SECTIONS {\n"
        f"  .text {HARNESS:#x} : {{ *(.text) }}\n"
        "  .data : { *(.data) }\n"
        "  .bss : { *(.bss) }\n"
        f"  .tstack {STACK - 4096:#x} (NOLOAD) : {{ *(.tstack) }}\n"
        f"  .tdata {t['memBase']:#x} : {{ *(.tdata) }}\n"
        f"  .tinsn {t['pc']:#x} : {{ *(.tinsn) }}\n"
        f"{tgt}"
        "  /DISCARD/ : { *(.note*) *(.comment) }\n"
        "}\n")
    subprocess.run(["ld", "-T", str(script), "-o", str(exe), str(o)], check=True, capture_output=True)
    return exe


def run(exe: Path, sde, chip: str = "") -> dict:
    cmd = ([str(sde)] + ([f"-{chip}"] if chip else []) + ["--", str(exe)]) if sde else [str(exe)]
    r = subprocess.run(cmd, capture_output=True, timeout=60)
    OUT = out_size()
    if r.returncode != 0 or len(r.stdout) < OUT:
        return {"fault": f"exit {r.returncode}"}
    raw = r.stdout
    vals = struct.unpack("<16QQ", raw[:136])
    comps = {REGS[i]: vals[i] for i in range(16)}
    rflags = vals[16]
    for name, bit in FLAGS:
        comps[name] = bool(rflags >> bit & 1)
    comps["df"] = bool(rflags >> 10 & 1)
    for i in range(nvec()):
        comps[f"zmm{i}"] = int.from_bytes(raw[136 + vbytes() * i:136 + vbytes() * (i + 1)], "little")
    comps["exit"] = struct.unpack("<Q", raw[136 + vbytes() * nvec():OUT])[0]
    for j, b in enumerate(raw[OUT:]):
        comps[f"mem[{j}]"] = b
    return {"comps": comps}


def model_value(name: str, v: str):
    """A component as Kraken or the model reports it, in the processor's terms."""
    if name in ("cf", "pf", "af", "zf", "sf", "of", "df"):
        return v == "true"
    if name.startswith("mem["):
        m = re.fullmatch(r"\(some (\d+)\)", v)
        return int(m.group(1)) if m else None
    x = int(v, 16)
    if name.startswith("zmm"):
        if int(name[3:]) >= nvec():
            return None     # not loaded or dumped by the harness in this mode
        return x & ((1 << (8 * vbytes())) - 1)
    return x


def determined(rs: list) -> dict:
    """The components both runs of a side agree on, or "fault" if both fault, or None."""
    a, b = rs
    if "fault" in a and "fault" in b:
        return "fault"
    if "comps" not in a or "comps" not in b:
        return None
    da, db = dict(a["comps"]), dict(b["comps"])
    return {n: model_value(n, va) for n, va in da.items() if db.get(n) == va}


def show(x):
    return hex(x) if isinstance(x, int) and not isinstance(x, bool) else x


def compare(t: dict, hw: dict) -> list:
    """Divergences, as (verdict, text)."""
    out = []
    n = len(t["bytes"].split())
    for side, label in (("kraken", "KRAKEN!=HW"), ("spec", "SPEC!=HW")):
        d = determined(t[side])
        if d is None:
            continue
        if d == "fault":
            if "comps" in hw:
                # The model's memory is the 256 bytes at memBase; the processor has the whole page.
                # Kraken faulting where the processor completes is not unsoundness.
                verdict = "harness" if t["memFault"] else "kraken-stricter" if side == "kraken" else label
                out.append((verdict, f"{side} faults, processor completes"))
            continue
        if "fault" in hw:
            out.append((label, f"processor faults ({hw['fault']}), {side} completes"))
            continue
        c = hw["comps"]
        for name, v in d.items():
            if name == "pc":
                exit_no = c["exit"]
                got = t["pc"] + n if exit_no == 1 else t["target"]
            else:
                got = c.get(name)
            if v is not None and got != v:
                out.append((label, f"{name}: {side} {show(v)}, processor {show(got)}"))
    return out


# SDE chips with AVX-512 (`sde64 -help`): the harness then loads and compares zmm0-31 in full.
AVX512_CHIPS = {"skx", "clx", "cpx", "icl", "icx", "tgl", "spr", "emr", "gnr", "gnr256", "dmr", "future", "future-ag"}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("seed", type=int, nargs="?", default=1)
    ap.add_argument("count", type=int, nargs="?", default=300)
    ap.add_argument("--sde", action="store_true", help="run under tool/sde/sde64 instead of natively")
    ap.add_argument("--show", type=int, default=20, help="divergences to print")
    ap.add_argument("--chip", default="spr",
                    help="with --sde, the processor SDE emulates (an `sde64 -<chip>` option; default `spr`, "
                         "Sapphire Rapids, which has AVX-512, SHA, ADX and BMI2). Without it SDE emulates the host, "
                         "and on a host without AVX-512 every EVEX instruction raises #UD, a harness failure "
                         "(RATCHET.md, cause 1). Empty for the host.")
    args = ap.parse_args()
    sde = ROOT / "tool/sde/sde64" if args.sde else None
    global MODE
    MODE = "zmm" if sde and args.chip in AVX512_CHIPS else "ymm"
    if sde and not sde.exists():
        print("run tool/get-sde.sh first", file=sys.stderr)
        return 2
    lines = subprocess.run(["lake", "exe", "kraken_sdm_diff", "hw", str(args.seed), str(args.count)],
                           cwd=ROOT, check=True, capture_output=True, text=True).stdout.splitlines()
    stats = {"tests": 0, "skipped": 0, "agree": 0, "harness": 0, "KRAKEN!=HW": 0, "kraken-stricter": 0,
             "SPEC!=HW": 0}
    shown = 0
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for line in lines:
            t = json.loads(line)
            if not mappable(t) or any("specFail" in r for r in t["spec"]):
                stats["skipped"] += 1
                continue
            stats["tests"] += 1
            hw = run(build(t, tmp), sde, args.chip)
            diffs = compare(t, hw)
            kinds = {k for k, _ in diffs}
            if not kinds:
                stats["agree"] += 1
            for k in ("KRAKEN!=HW", "kraken-stricter", "SPEC!=HW", "harness"):
                if k in kinds:
                    stats[k] += 1
            if kinds - {"harness"} and shown < args.show:
                shown += 1
                print(f"{t['asm']} [{t['bytes']}] {t['form']}:")
                for k, why in diffs:
                    print(f"  {k} {why}")
    where = f"[{MODE}0-{nvec() - 1}] Intel SDE ({'-' + args.chip if args.chip else 'host CPU'})" if sde else "native " + Path("/proc/cpuinfo").read_text().split("model name")[1].split(":")[1].split("\n")[0].strip()
    print(f"{where}: " + ", ".join(f"{k} {v}" for k, v in stats.items()))
    return 1 if stats["KRAKEN!=HW"] or stats["SPEC!=HW"] else 0


if __name__ == "__main__":
    sys.exit(main())
