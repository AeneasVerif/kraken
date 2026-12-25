#!/usr/bin/env python3
"""A hardware test session: the checked-in tests run on an AArch64 Linux machine, judged here.

`translate/hw-session.sh` is the entry point; this script does the work. Subcommands:

- `export [--check]` (needs `lake`): generates the test data in `bugfinders/KrakenASL/hwtests/` from the
  generator (`kraken_asl_diff hw`, `hwtag`, `hwkind`; deterministic), inputs only, and its
  `SHA256SUMS`. `--check` regenerates and fails if the checked-in data differs.
- `run [--out FILE|DIR] [--runner CMD]` (on the target; needs python3 and an assembler and linker,
  not `lake`): checks the data against `SHA256SUMS`, builds one static binary per test with the
  machine's own tools (`hwharness.harness`), runs every test once on one CPU of each core type
  (CPUs grouped by `MIDR_EL1`), captures the environment, and writes
  `results-<host>-<UTC time>.tar.gz`.
- `judge RESULTS.tar.gz` (needs `lake`): checks the tarball, the data and the generator agree,
  recomputes both models' predictions, and compares, per core type. Writes a Markdown report next
  to the tarball; exits 1 on any disagreement.
- `kvm [--out FILE|DIR]` (on the target: Linux with /dev/kvm, or macOS with
  Hypervisor.framework; needs python3, an assembler and a C compiler): runs the `kvm*` tests at EL0
  in a minimal virtual machine (`translate/kvm/`), once per core type, under EL1 configurations
  Linux never gives a process (`kvm.CONFIGS`), and writes the same kind of tarball. `all` (Linux)
  is `run` and `kvm` into one tarball.
- `selftest`: `run` under `qemu-aarch64` with the cross tools, with synthetic `kvm` results made
  from the spec's predictions (or, with `KRAKEN_QEMU_SYSTEM` set to a qemu-system-aarch64, the
  guest run under QEMU's TCG), then `judge`; then checks that `judge` refuses kvm results whose
  calibration is wrong.

The kinds of test, and what is expected of each, are in `KINDS` and `translate/README.md`
("Running on hardware").
"""

import argparse
import collections
import concurrent.futures
import datetime
import hashlib
import io
import json
import os
import platform
import re
import shutil
import socket
import struct
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent / "kvm"))
import hwharness as H  # noqa: E402
import kvm as K  # noqa: E402

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "bugfinders" / "KrakenASL" / "hwtests"
SEED = 1
PER_CLASS = 10
TIMEOUT = 10

# kind, the generator's arguments (`PER_CLASS` times the number of classes for `main`), and what
# the kind tests.
KINDS = [
    ("main", None, "random instructions of every class (`kraken_asl_diff hw`)"),
    ("tagdata", ["hwtag", "1", "2"], "loads and stores through a tagged base register (#399)"),
    ("tagbr", ["hwkind", "tagbr", str(SEED), "4"], "BR/BLR/RET to a tagged address (#399)"),
    ("missp", ["hwkind", "missp", str(SEED), "2"], "loads and stores through a misaligned SP"),
    ("straddle", ["hwkind", "straddle", str(SEED), "8"],
     "pairs with one element mapped and the other in an unmapped 64 KiB chunk"),
    ("unpred", ["hwkind", "unpred", str(SEED), "3"],
     "CONSTRAINED UNPREDICTABLE loads and stores (#396), recorded only"),
]
KIND_NAMES = [k for k, _, _ in KINDS]
# The `kvm` step's kinds: `kvm<configuration>` (`kvm.CONFIGS`), run at EL0 in a virtual machine.
KVM_KINDS = [
    ("kvmcal", ["hwcfg", "cal", str(SEED), "274"],
     "calibration, Linux's EL0 configuration: the first 274 tests of `main`"),
    ("kvmalign", ["hwcfg", "align", str(SEED), "2"],
     "loads and stores at any byte of the data memory, with SCTLR_EL1.A set"),
    ("kvmsa0", ["hwcfg", "sa0", str(SEED), "2"],
     "loads and stores through a misaligned SP, with SCTLR_EL1.SA0 clear"),
    ("kvme0e", ["hwcfg", "e0e", str(SEED), "2"],
     "loads and stores, with SCTLR_EL1.E0E set (big-endian data at EL0)"),
    ("kvmtbi", ["hwcfg", "tbi", str(SEED), "4"],
     "tagged loads, stores and branches, with TCR_EL1.TBI0 clear"),
]
KVM_NAMES = [k for k, _, _ in KVM_KINDS]
ALL_NAMES = KIND_NAMES + KVM_NAMES


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def say(*a):
    print(*a, flush=True)


# ---------------------------------------------------------------------------------------------
# Generating the data (dev machine, `lake`)

def lake(args):
    return subprocess.run(["lake", "exe", "kraken_asl_diff", *args], cwd=ROOT, capture_output=True,
                          text=True, check=True).stdout


def generate():
    """The generator's tests of every kind, with both models' predictions: {kind: (args, tests)}."""
    classes = next(json.loads(l)["classes"] for l in lake(["hw", str(SEED), "0"]).splitlines()
                   if l.startswith('{"classes"'))
    out = {}
    for kind, args, _ in KINDS + KVM_KINDS:
        if args is None:
            args = ["hw", str(SEED), str(PER_CLASS * len(classes))]
        objs = [json.loads(l) for l in lake(args).splitlines() if l.startswith("{")]
        tests = [o for o in objs if "word" in o]
        for i, t in enumerate(tests):
            t["name"], t["kind"] = f"{kind}-{i:04d}", kind
        out[kind] = (args, tests)
    return classes, out


def data_text(kind, args, tests):
    desc = next(d for k, _, d in KINDS + KVM_KINDS if k == kind)
    head = [
        f"# KrakenASL hardware tests, kind `{kind}`: {desc}.",
        "# INPUTS ONLY: each line is one test's input (the instruction as Kraken prints it, its",
        "# 32-bit word and address, where a branch's landing pad goes, and the initial state). No",
        "# outcome predicted by Kraken or the spec model is stored; `hw-session.sh judge`",
        "# recomputes them from the generator and checks it still produces exactly these lines.",
        f"# Generated by `lake exe kraken_asl_diff {' '.join(args)}` (deterministic) via",
        # The old path is kept on purpose: these bytes are hashed into SHA256SUMS, which the
        # recorded hardware sessions (hwresults/) were run and judged against.
        "# `bash KrakenASL/translate/hw-session.sh export`; `... check` fails if this file differs.",
        f"# Tests: {len(tests)}; classes: {len(set(t['cls'] for t in tests))}.",
    ] + ([f"# Run at EL0 in a virtual machine by `hw-session.sh kvm`, configuration `{kind[3:]}`: "
          f"{K.CONFIGS[kind[3:]][2]}."] if kind in KVM_NAMES else []) + [
        "# Fields: NAME KIND CLASS word pc target membase nzcv sp x0..x30 mem asm. Numbers are",
        "# hexadecimal without a prefix; target `-` is none; mem is the 256 bytes at membase.",
    ]
    return "\n".join(head + [H.data_line(t["name"], kind, t) for t in tests]) + "\n"


def sums_text(texts):
    return "".join(f"{sha256(texts[k].encode())}  {k}.txt\n" for k in ALL_NAMES)


def export(check):
    _, gen = generate()
    texts = {k: data_text(k, *gen[k]) for k in ALL_NAMES}
    files = {f"{k}.txt": texts[k] for k in ALL_NAMES} | {"SHA256SUMS": sums_text(texts)}
    if check:
        bad = []
        for f, text in files.items():
            p = DATA / f
            old = p.read_text() if p.exists() else ""
            if old != text:
                ol, nl = old.splitlines(), text.splitlines()
                diff = [i for i in range(max(len(ol), len(nl)))
                        if (ol[i] if i < len(ol) else None) != (nl[i] if i < len(nl) else None)]
                bad.append(f"{f}: {len(diff)} line(s) differ, first at line {diff[0] + 1}")
        for b in bad:
            say("hwtests differ from the generator:", b)
        say("hwtests: " + ("OUT OF DATE (run hw-session.sh export)" if bad else "up to date"))
        return 1 if bad else 0
    DATA.mkdir(exist_ok=True)
    for f, text in files.items():
        (DATA / f).write_text(text)
    total = sum(len(t.encode()) for t in files.values())
    for k in ALL_NAMES:
        say(f"  {k}: {len(gen[k][1])} tests")
    say(f"wrote {DATA} ({total} bytes)")
    return 0


# ---------------------------------------------------------------------------------------------
# Reading the data (target; no `lake`)

def read_sums(d=DATA):
    sums = {}
    for line in (d / "SHA256SUMS").read_text().splitlines():
        h, f = line.split()
        sums[f] = h
    return sums


def load_data(d=DATA, names=ALL_NAMES):
    """The checked-in tests, after checking `SHA256SUMS`: (sums, {kind: [test]})."""
    sums = read_sums(d)
    for f, h in sums.items():
        if sha256((d / f).read_bytes()) != h:
            sys.exit(f"{d / f}: sha256 does not match SHA256SUMS (edited data? re-export)")
    tests = {}
    for k in names:
        lines = [l for l in (d / f"{k}.txt").read_text().splitlines() if l and not l.startswith("#")]
        tests[k] = [H.read_line(l) for l in lines]
    return sums, tests


# ---------------------------------------------------------------------------------------------
# Building and running (target)

def toolchain():
    """How to assemble and link: GNU as + ld, or clang + ld.lld (or ld). `KRAKEN_HW_TOOLS=gnu` or
    `clang` forces one."""
    want = os.environ.get("KRAKEN_HW_TOOLS", "auto")
    if want in ("auto", "gnu"):
        gnu = H.tools()
        if gnu:
            return {"kind": "gnu", "as": [gnu[0]], "ld": gnu[1], "ldargs": ["-Ttext=0x20000000"]}
    if want in ("auto", "clang"):
        clang = shutil.which("clang")
        pre = os.environ.get("KRAKEN_AARCH64_PREFIX", "aarch64-linux-gnu-")
        ld = shutil.which("ld.lld") or (shutil.which("ld") if platform.machine() == "aarch64"
                                        else shutil.which(pre + "ld"))
        if clang and ld:
            # (lld puts the ELF headers in a segment of their own at its default image base,
            # 0x200000, in the tests' window: move the whole image instead of only .text)
            lld = ld.endswith("lld")
            return {"kind": "clang", "as": [clang, "--target=aarch64-linux-gnu", "-c", "-x",
                                            "assembler"], "ld": ld,
                    "ldargs": ["--image-base=0x20000000"] if lld else ["-Ttext=0x20000000"]}
    sys.exit("no assembler and linker for AArch64 (GNU as+ld, or clang+ld.lld); see preflight")


def tool_versions(tc):
    out = []
    for cmd in ([tc["as"][0], "--version"], [tc["ld"], "--version"]):
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=20)
            out.append(f"$ {' '.join(cmd)}\n{(r.stdout or r.stderr).strip()}")
        except Exception as e:  # noqa: BLE001
            out.append(f"$ {' '.join(cmd)}\n{e}")
    return "\n".join(out) + "\n"


def assemble(src, exe, tc):
    obj = exe.with_suffix(".o")
    r = subprocess.run(tc["as"] + ["-o", str(obj), str(src)], capture_output=True, text=True)
    if r.returncode == 0:
        r = subprocess.run([tc["ld"], "-static", *tc["ldargs"], "-o", str(exe), str(obj)],
                           capture_output=True, text=True)
    obj.unlink(missing_ok=True)
    return r.returncode == 0, r.stderr


# The environment probe: writes 20 quadwords to standard output (see `PROBE_FIELDS`).
PROBE = r"""
.text
.global _start
_start:
    mov x19, sp
    ldr x20, =out
    ldr x0, [x19]               // argc; auxv follows argv, NULL, envp, NULL
    add x1, x19, #16
    add x1, x1, x0, lsl #3
1:  ldr x2, [x1], #8
    cbnz x2, 1b
2:  ldp x2, x3, [x1], #16
    cbz x2, 9f
    cmp x2, #16                 // AT_HWCAP
    b.ne 3f
    str x3, [x20, #16]
3:  cmp x2, #26                 // AT_HWCAP2
    b.ne 4f
    str x3, [x20, #24]
4:  cmp x2, #29                 // AT_HWCAP3
    b.ne 5f
    str x3, [x20, #32]
5:  cmp x2, #6                  // AT_PAGESZ
    b.ne 2b
    str x3, [x20, #40]
    b 2b
9:  mov x0, #56                 // prctl(PR_GET_TAGGED_ADDR_CTRL)
    mov x1, #0
    mov x2, #0
    mov x3, #0
    mov x4, #0
    mov x8, #167
    svc #0
    str x0, [x20, #0]
    mov x0, #51                 // prctl(PR_SVE_GET_VL)
    mov x1, #0
    mov x8, #167
    svc #0
    str x0, [x20, #8]
    mov x0, #61                 // prctl(PR_PAC_GET_ENABLED_KEYS)
    mov x1, #0
    mov x8, #167
    svc #0
    str x0, [x20, #136]
    mov x0, #74                 // prctl(PR_GET_SHADOW_STACK_STATUS, &status)
    add x1, x20, #152
    mov x2, #0
    mov x8, #167
    svc #0
    str x0, [x20, #144]
    ldr x3, [x20, #16]
    tbz x3, #11, 8f             // HWCAP_CPUID: the kernel emulates EL0 reads of ID registers
    mrs x0, S3_0_C0_C0_0        // MIDR_EL1
    str x0, [x20, #48]
    mrs x0, S3_0_C0_C6_0        // ID_AA64ISAR0_EL1
    str x0, [x20, #56]
    mrs x0, S3_0_C0_C6_1        // ID_AA64ISAR1_EL1
    str x0, [x20, #64]
    mrs x0, S3_0_C0_C6_2        // ID_AA64ISAR2_EL1
    str x0, [x20, #72]
    mrs x0, S3_0_C0_C4_0        // ID_AA64PFR0_EL1
    str x0, [x20, #80]
    mrs x0, S3_0_C0_C4_1        // ID_AA64PFR1_EL1
    str x0, [x20, #88]
    mrs x0, S3_0_C0_C7_0        // ID_AA64MMFR0_EL1
    str x0, [x20, #96]
    mrs x0, S3_0_C0_C7_1        // ID_AA64MMFR1_EL1
    str x0, [x20, #104]
    mrs x0, S3_0_C0_C7_2        // ID_AA64MMFR2_EL1
    str x0, [x20, #112]
    mrs x0, S3_0_C0_C0_6        // REVIDR_EL1
    str x0, [x20, #128]
    mov x0, #1
    str x0, [x20, #120]
8:  mov x0, #1                  // write(1, out, 160)
    mov x1, x20
    mov x2, #160
    mov x8, #64
    svc #0
    mov x0, #0
    mov x8, #94
    svc #0
    .ltorg
.data
.align 4
out:
    .skip 160
"""
PROBE_FIELDS = ["PR_GET_TAGGED_ADDR_CTRL", "PR_SVE_GET_VL", "AT_HWCAP", "AT_HWCAP2", "AT_HWCAP3",
                "AT_PAGESZ", "MIDR_EL1", "ID_AA64ISAR0_EL1", "ID_AA64ISAR1_EL1",
                "ID_AA64ISAR2_EL1", "ID_AA64PFR0_EL1", "ID_AA64PFR1_EL1", "ID_AA64MMFR0_EL1",
                "ID_AA64MMFR1_EL1", "ID_AA64MMFR2_EL1", "id registers read", "REVIDR_EL1",
                "PR_PAC_GET_ENABLED_KEYS", "PR_GET_SHADOW_STACK_STATUS (return)",
                "shadow stack status"]


def decode_probe(raw):
    if len(raw) != 160:
        return f"probe wrote {len(raw)} bytes, not 160\n"
    vals = [int.from_bytes(raw[8 * i:8 * i + 8], "little") for i in range(20)]
    v = dict(zip(PROBE_FIELDS, vals))
    out = [f"{k}: 0x{x:x}" + (f" ({x - 2 ** 64})" if x >= 2 ** 63 else "") for k, x in v.items()]
    tac = v["PR_GET_TAGGED_ADDR_CTRL"]
    if tac < 2 ** 63:
        out.append(f"  tagged address ABI enabled: {tac & 1}; MTE TCF sync {tac >> 1 & 1} "
                   f"async {tac >> 2 & 1}; MTE tag mask 0x{tac >> 3 & 0xFFFF:x}")
    hw, hw2 = v["AT_HWCAP"], v["AT_HWCAP2"]
    out.append(f"  HWCAP_CPUID {hw >> 11 & 1} HWCAP_SVE {hw >> 22 & 1} HWCAP_PACA {hw >> 30 & 1} "
               f"HWCAP_PACG {hw >> 31 & 1} HWCAP2_BTI {hw2 >> 17 & 1} HWCAP2_MTE {hw2 >> 18 & 1}")
    return "\n".join(out) + "\n"


def sh(cmd, timeout=30):
    """A command's output for the environment capture (never fails)."""
    try:
        r = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=timeout)
        return f"$ {cmd}\n{r.stdout}{r.stderr}" + (f"[exit {r.returncode}]\n" if r.returncode else "")
    except Exception as e:  # noqa: BLE001
        return f"$ {cmd}\n[{e}]\n"


KCONFIG = re.compile(r"^(# )?CONFIG_(ARM64_(VA_BITS|PA_BITS|MTE|GCS|TAGGED_ADDR_ABI|BTI|PTR_AUTH|"
                     r"4K_PAGES|16K_PAGES|64K_PAGES|SVE|SME|POE|HAFT)|PGTABLE_LEVELS)")
DMESG = re.compile(r"CPU features|detected|MTE|GCS|SVE|kvm", re.I)


def capture_env(env, runner):
    """The machine's environment, into the directory `env`."""
    (env / "uname.txt").write_text(sh("uname -a") + sh("cat /etc/os-release"))
    (env / "cpuinfo.txt").write_text(sh("cat /proc/cpuinfo"))
    (env / "lscpu.txt").write_text(sh("lscpu"))
    cpus = []
    base = Path("/sys/devices/system/cpu")
    for d in sorted(base.glob("cpu[0-9]*"), key=lambda p: int(p.name[3:])):
        row = [d.name]
        for f in ("regs/identification/midr_el1", "regs/identification/revidr_el1",
                  "cpu_capacity", "online"):
            p = d / f
            try:
                row.append(f"{f.split('/')[-1]}={p.read_text().strip()}")
            except OSError:
                row.append(f"{f.split('/')[-1]}=?")
        cpus.append(" ".join(row))
    (env / "cpus.txt").write_text("\n".join(cpus) + "\n")
    try:
        maps = Path("/proc/self/maps").read_text()
        top = max(int(l.split("-")[1].split()[0], 16) for l in maps.splitlines())
        (env / "memory.txt").write_text(sh("getconf PAGESIZE") +
                                        f"highest mapped address of this process: 0x{top:x}\n"
                                        f"/proc/self/maps:\n{maps}")
    except OSError as e:
        (env / "memory.txt").write_text(sh("getconf PAGESIZE") + f"/proc/self/maps: {e}\n")
    if platform.system() == "Darwin":
        (env / "macos.txt").write_text(sh("sw_vers") + sh("sysctl kern.hv_support kern.osversion "
                                                          "machdep.cpu.brand_string") +
                                       sh("sysctl hw") + sh("xcode-select -p") +
                                       sh("clang --version"))
    if Path("/dev/kvm").exists():
        (env / "kvm.txt").write_text(sh("ls -l /dev/kvm") + sh("id"))
    cfg = ""
    for src in ("/proc/config.gz", f"/boot/config-{platform.release()}"):
        try:
            if src.endswith(".gz"):
                import gzip
                text = gzip.open(src, "rt").read()
            else:
                text = Path(src).read_text()
            cfg += f"from {src}:\n" + "".join(l + "\n" for l in text.splitlines() if KCONFIG.match(l))
            break
        except OSError as e:
            cfg += f"{src}: {e}\n"
    (env / "kconfig.txt").write_text(cfg)
    d = sh("dmesg")
    (env / "dmesg.txt").write_text("".join(l + "\n" for l in d.splitlines()
                                           if DMESG.search(l) or l.startswith(("$", "["))))
    (env / "toolchain.txt").write_text(
        "".join(sh(f"{c} --version 2>&1 | head -n 2") for c in
                ("as", "ld", "aarch64-linux-gnu-as", "aarch64-linux-gnu-ld", "clang", "ld.lld",
                 "cc", "python3", "bash", "taskset", "qemu-aarch64")))
    if runner:
        (env / "runner.txt").write_text(f"runner: {' '.join(runner)}\n" +
                                        sh(f"{runner[0]} --version"))


def core_types(runner):
    """One CPU of each core type (CPUs grouped by MIDR_EL1), and a note: [(label, cpu, midr)]."""
    if runner:
        return [("qemu", None, None)], f"under {runner[0]}: unpinned, once"
    allowed = os.sched_getaffinity(0)
    midr = {}
    for d in Path("/sys/devices/system/cpu").glob("cpu[0-9]*"):
        try:
            midr[int(d.name[3:])] = (d / "regs/identification/midr_el1").read_text().strip()
        except OSError:
            pass
    groups = collections.OrderedDict()
    for cpu in sorted(midr):
        if cpu in allowed:
            groups.setdefault(midr[cpu], cpu)
    if not groups:
        return [("unpinned", None, None)], "no MIDR_EL1 in /sys: unpinned, once"
    if not shutil.which("taskset"):
        return [("unpinned", None, None)], "taskset missing: unpinned, once"
    if len(groups) == 1:
        m, cpu = next(iter(groups.items()))
        return [(f"midr-{int(m, 16):x}", None, m)], "one core type: unpinned, once"
    return ([(f"cpu{cpu}-midr-{int(m, 16):x}", cpu, m) for m, cpu in groups.items()],
            f"{len(groups)} core types: each pinned (taskset) to its first CPU")


def run_one(exe, cpu, runner):
    cmd = (["taskset", "-c", str(cpu)] if cpu is not None else []) + list(runner) + [str(exe)]
    t0 = time.monotonic()
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=TIMEOUT)
        return r.returncode, r.stdout, r.stderr, False, time.monotonic() - t0
    except subprocess.TimeoutExpired as e:
        return None, e.stdout or b"", e.stderr or b"", True, time.monotonic() - t0


def run_user(res, tmp, runner, jobs, tests, t0):
    """The user-mode tests: (cores, note, the number of build failures, the toolchain)."""
    allt = [t for k in KIND_NAMES for t in tests[k]]
    tc = toolchain()
    say(f"tools: {tc['as'][0]} + {tc['ld']} ({tc['kind']})")
    bins = tmp / "bin"
    bins.mkdir()

    def build(t):
        src = bins / f"{t['name']}.s"
        src.write_text(H.harness(t))
        ok, err = assemble(src, bins / f"{t['name']}.elf", tc)
        src.unlink()
        return t["name"], ok, err

    say(f"building {len(allt)} binaries on this machine ...")
    (bins / "probe.s").write_text(PROBE)
    ok, err = assemble(bins / "probe.s", bins / "probe.elf", tc)
    if not ok:
        sys.exit(f"cannot build the probe:\n{err}")
    failed = []
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for i, (name, ok, err) in enumerate(pool.map(build, allt)):
            if not ok:
                failed.append(f"{name}: {err}")
            if (i + 1) % 500 == 0:
                say(f"  {i + 1}/{len(allt)}")
    (res / "logs" / "build.log").write_text("".join(f + "\n" for f in failed))
    say(f"built in {time.monotonic() - t0:.0f}s; {len(failed)} failed")
    if failed:
        say("first failure: " + failed[0][:2000])
    types, note = core_types(runner)
    say(f"core types: {note}: " + ", ".join(l for l, _, _ in types))
    cores = []
    for label, cpu, midr in types:
        d = res / "dumps" / label
        d.mkdir(parents=True)
        rc, raw, err, _, _ = run_one(bins / "probe.elf", cpu, runner)
        (res / "env" / f"probe-{label}.bin").write_bytes(raw)
        (res / "env" / f"probe-{label}.txt").write_text(
            f"exit {rc}\n{err.decode(errors='replace')}" + decode_probe(raw))
        status, errlog = [], []
        t1 = time.monotonic()
        pjobs = jobs if cpu is None else 2

        def go(t):
            exe = bins / f"{t['name']}.elf"
            if not exe.exists():
                return t["name"], "nobinary", b"", b""
            rc, outb, errb, timedout, _ = run_one(exe, cpu, runner)
            return t["name"], "timeout" if timedout else rc, outb, errb

        with concurrent.futures.ThreadPoolExecutor(pjobs) as pool:
            for i, (name, rc, outb, errb) in enumerate(pool.map(go, allt)):
                (d / f"{name}.bin").write_bytes(outb)
                status.append(f"{name}\t{rc}\t{len(outb)}")
                if errb:
                    errlog.append(f"{name}: {errb.decode(errors='replace')}")
                if (i + 1) % 500 == 0:
                    say(f"  {label}: {i + 1}/{len(allt)}")
        (d / "status.tsv").write_text("".join(s + "\n" for s in status))
        (res / "logs" / f"run-{label}.stderr.log").write_text("".join(errlog))
        say(f"  {label}: {len(allt)} tests in {time.monotonic() - t1:.0f}s")
        cores.append({"label": label, "cpu": cpu, "midr": midr})
    (res / "index.tsv").write_text("".join(f"{t['name']}\t{t['kind']}\t{t['cls']}\n"
                                           for t in allt))
    return cores, note, len(failed), tc


def kvm_cores():
    """Where the `kvm` step runs: [(label, cpu to pin to, MIDR, command prefix)], and a note.
    Linux: one CPU of each core type (CPUs grouped by MIDR_EL1, labelled as `core_types` does),
    pinned by the monitor. macOS has no CPU affinity: once as is, and once with background QoS
    (`taskpolicy -b`), which macOS runs on the efficiency cores."""
    if platform.system() == "Darwin":
        out = [("unpinned", None, None, [])]
        if shutil.which("taskpolicy"):
            out.append(("background-qos", None, None, ["taskpolicy", "-b"]))
        return out, ("macOS: no CPU affinity; once as is" +
                     (" and once with background QoS (taskpolicy -b: efficiency cores)"
                      if len(out) > 1 else ""))
    allowed = os.sched_getaffinity(0)
    midr = {}
    for d in Path("/sys/devices/system/cpu").glob("cpu[0-9]*"):
        try:
            midr[int(d.name[3:])] = (d / "regs/identification/midr_el1").read_text().strip()
        except OSError:
            pass
    groups = collections.OrderedDict()
    for cpu in sorted(midr):
        if cpu in allowed:
            groups.setdefault(midr[cpu], cpu)
    if not groups:
        return [("unpinned", None, None, [])], "no MIDR_EL1 in /sys: unpinned, once"
    if len(groups) == 1:
        m = next(iter(groups))
        return [(f"midr-{int(m, 16):x}", None, m, [])], "one core type: unpinned, once"
    return ([(f"cpu{cpu}-midr-{int(m, 16):x}", cpu, m, []) for m, cpu in groups.items()],
            f"{len(groups)} core types: the monitor pinned to the first CPU of each")


def run_kvm(res, tmp, tests, vmm=None, synthetic=None):
    """The `kvm` step: builds the guest and the monitor on this machine and runs every `kvm*`
    kind once per core type. `vmm` replaces the monitor (a command; development: QEMU), and
    `synthetic` (a function from a kind's tests to the output) the run (selftest). Returns the
    step's metadata."""
    kd = res / "kvm"
    kd.mkdir()
    img, how = K.build_guest(tmp)
    say(f"kvm: guest {len(img)} bytes ({how})")
    if synthetic:
        cmd, monitor = None, "synthetic results (from the spec's predictions)"
        # (labelled as `selftest`'s user-mode run, so the calibration is compared with it)
        cores, note = [("qemu", None, None, [])], "synthetic, once"
    elif vmm:
        cmd, monitor = list(vmm), " ".join(vmm)
        cores, note = [("qemu", None, None, [])], f"under {vmm[-1]}: once"
    else:
        exe, monitor, blog = K.build_vmm(tmp)
        (res / "logs" / "kvm-build.log").write_text(blog)
        cmd = [str(exe)]
        cores, note = kvm_cores()
    say(f"kvm: monitor {monitor}; {note}")
    meta = {"guest": how, "guest_sha256": sha256(img), "monitor": monitor, "core_note": note,
            "cores": [], "counts": {k: len(tests[k]) for k in KVM_NAMES}, "notes": {}}
    vm = tmp / "vm"
    vm.mkdir()
    for label, cpu, midr, prefix in cores:
        d = kd / label
        d.mkdir()
        log, notes = [], {}
        t1 = time.monotonic()
        hdr = None
        for kind in KVM_NAMES:
            cfg = kind[3:]
            if synthetic:
                out, n = synthetic(kind, tests[kind]), []
            else:
                recs = [K.encode_test(t, cfg) for t in tests[kind]]
                out, n = K.run_batch(cmd, img, recs, vm, cpu, prefix, log=log)
            (d / f"{kind}.bin").write_bytes(out)
            notes[kind] = n
            h = K.decode_header(out)
            if h["magic"] == K.OUT_MAGIC:
                hdr = h
            say(f"  {label}: {kind}: {len(tests[kind])} tests" + (f"; {len(n)} note(s): {n[0]}"
                                                                  if n else ""))
        (res / "logs" / f"kvm-{label}.log").write_text("".join(l + "\n" for l in log))
        (res / "env" / f"kvm-{label}.txt").write_text(
            "the guest's view (output header):\n" +
            ("".join(f"{k}: 0x{v:x}\n" for k, v in hdr.items()) if hdr else "none\n"))
        say(f"  {label}: done in {time.monotonic() - t1:.0f}s")
        meta["cores"].append({"label": label, "cpu": cpu, "midr": midr, "prefix": prefix})
        meta["notes"][label] = notes
    (kd / "index.tsv").write_text("".join(f"{t['name']}\t{t['kind']}\t{t['cls']}\n"
                                          for k in KVM_NAMES for t in tests[k]))
    return meta


def run(out, runner, jobs, steps=("user",), vmm=None, synthetic=None):
    t0 = time.monotonic()
    native = platform.system() == "Linux" and platform.machine() == "aarch64"
    if "user" in steps and not runner and not native:
        sys.exit(f"not AArch64 Linux ({platform.system()} {platform.machine()}); "
                 "use `selftest` to run under QEMU")
    if "kvm" in steps and not (vmm or synthetic) and not (
            native or (platform.system() == "Darwin" and platform.machine() == "arm64")):
        sys.exit(f"kvm: needs AArch64 Linux with /dev/kvm or an Apple silicon Mac "
                 f"({platform.system()} {platform.machine()})")
    sums, tests = load_data()
    names = (KIND_NAMES if "user" in steps else []) + (KVM_NAMES if "kvm" in steps else [])
    say(f"data: {sum(len(tests[k]) for k in names)} tests (" +
        ", ".join(f"{k} {len(tests[k])}" for k in names) + "); SHA256SUMS ok")
    with tempfile.TemporaryDirectory(prefix="kasl-hw-") as tmp:
        tmp = Path(tmp)
        res = tmp / "results"
        (res / "env").mkdir(parents=True)
        (res / "logs").mkdir()
        cores, note, nfailed, tc = [], "", 0, None
        if "user" in steps:
            cores, note, nfailed, tc = run_user(res, tmp, runner, jobs, tests, t0)
        kmeta = run_kvm(res, tmp, tests, vmm, synthetic) if "kvm" in steps else None
        say("capturing the environment ...")
        capture_env(res / "env", runner)
        if tc:
            (res / "env" / "toolchain-used.txt").write_text(tool_versions(tc))

        def git(*a):
            try:
                return subprocess.run(["git", "-C", str(ROOT), *a], capture_output=True, text=True,
                                      timeout=30).stdout.strip()
            except Exception:  # noqa: BLE001
                return "unknown"

        now = datetime.datetime.now(datetime.timezone.utc)
        host = socket.gethostname() or "unknown"
        meta = {
            "host": host, "utc": now.isoformat(timespec="seconds"),
            "mode": "qemu" if runner else "native", "runner": runner, "steps": list(steps),
            "machine": platform.machine(), "kernel": platform.release(),
            "system": platform.system(),
            "commit": git("rev-parse", "HEAD"),
            "dirty": git("status", "--porcelain", "--", "bugfinders/KrakenASL/hwtests", "bugfinders/KrakenASL/translate"),
            "data": sums, "toolchain": tc["kind"] if tc else None, "core_note": note,
            "cores": cores, "counts": {k: len(tests[k]) for k in KIND_NAMES} if cores else {},
            "build_failures": nfailed, "kvm": kmeta,
            "seconds": round(time.monotonic() - t0),
        }
        (res / "meta.json").write_text(json.dumps(meta, indent=1) + "\n")
        files = sorted(p for p in res.rglob("*") if p.is_file())
        (res / "MANIFEST").write_text("".join(f"{sha256(p.read_bytes())}  {p.relative_to(res)}\n"
                                              for p in files))
        safe = re.sub(r"[^A-Za-z0-9._-]", "_", host)
        name = f"results-{safe}-{now.strftime('%Y%m%dT%H%M%SZ')}.tar.gz"
        out = (Path(out) / name if out and Path(out).is_dir() else Path(out or name)).resolve()
        with tarfile.open(out, "w:gz") as tar:
            tar.add(res, arcname="results")
    say(f"done in {time.monotonic() - t0:.0f}s. Results: {out}")
    say(f"RESULTS {out}")
    return 0


# ---------------------------------------------------------------------------------------------
# Judging (dev machine, `lake`)

def extract(tarpath, into):
    with tarfile.open(tarpath) as tar:
        for m in tar.getmembers():
            if m.name.startswith("/") or ".." in Path(m.name).parts or not (m.isfile() or m.isdir()):
                sys.exit(f"{tarpath}: unexpected member {m.name}")
        if hasattr(tarfile, "data_filter"):
            tar.extractall(into, filter="data")
        else:
            tar.extractall(into)
    res = Path(into) / "results"
    for line in (res / "MANIFEST").read_text().splitlines():
        h, f = line.split(None, 1)
        if sha256((res / f).read_bytes()) != h:
            sys.exit(f"{tarpath}: {f} does not match the MANIFEST")
    return res


def pair_bytes(word):
    return 8 if word >> 30 == 2 else 4


def base_reg(word):
    return word >> 5 & 31


class Judge:
    def __init__(self, mode):
        self.mode = mode
        self.stats = collections.Counter()
        self.per = collections.defaultdict(collections.Counter)
        self.lines = []
        self.notes = collections.defaultdict(collections.Counter)
        self.shapes = collections.defaultdict(collections.Counter)
        self.fail = collections.Counter()

    def bad(self, cat, msg, fail=True):
        self.stats[cat] += 1
        if fail:
            self.fail[cat] += 1
        if sum(1 for l in self.lines if l.startswith(cat)) < 12:
            self.lines.append(f"{cat} {msg}")

    def main(self, t, res):
        c = self.per[t["cls"]]
        c["tests"] += 1
        if res is None:
            return self.bad("harness", f"{t['name']} {t['cls']}: no dump")
        c["ran"] += 1
        hw = H.hw_comps(t, res)
        if hw is None:
            c["fault"] += 1
        bad = []
        for side, key, tag in (("Kraken", "kraken", "KRAKEN!=HW"), ("Spec", "spec", "SPEC!=HW")):
            d = H.check(side, H.determined(t[key]), hw)
            if d:
                self.stats[tag] += 1
                self.fail[tag] += 1
                bad += [f"{tag} {x}" for x in d]
        if bad:
            self.lines.append(f"{t['name']} {t['cls']} word=0x{t['word']:08x} pc=0x{t['pc']:x}: "
                              + "; ".join(bad[:4]))
        else:
            self.stats["agree"] += 1

    def tagdata(self, t, res):
        if res is None:
            return self.bad("harness", f"{t['name']}: no dump")
        why, spec = H.tagged_check(t, H.hw_comps(t, res))
        self.notes["tagdata spec"][spec] += 1
        if why:
            self.bad(H.CHANGED_TAGGED, f"(tagged data) {t['name']} {t['cls']}: " + "; ".join(why[:4]))
        else:
            self.stats[H.KNOWN_TAGGED] += 1

    def tagbr(self, t, res):
        # The spec side is predicted from the witness with top-byte-ignore on for user addresses
        # (`witnessTbi`, Linux's configuration), so it lands at the untagged address as the
        # processor does: Kraken (which keeps the tag in the PC) is the side that differs.
        cat_ok = "known #399 (tagged branch: Kraken differs, spec agrees with hardware)"
        cat_bad = "#399 CHANGED (tagged branch)"
        if res is None:
            return self.bad("harness", f"{t['name']}: no dump")
        why = []
        land = t["target"]
        tagged = land | t["tag"] << 56
        hw = H.hw_comps(t, res)
        if hw is None:
            why.append(f"processor did not land at the untagged address: "
                       f"{H.SIGNAMES.get(res.signo, res.signo)} at pc 0x{res.pc:x}")
        kd = H.determined(t["kraken"])
        if kd is None or int(kd.get("pc", "0x0"), 16) != tagged:
            why.append(f"Kraken's PC is not the tagged address ({kd and kd.get('pc')}; "
                       "#399 fixed? update these tests)")
        elif hw is not None:
            exp = dict(kd, pc=hex(land))
            why += [f"{k}: hw {hw[k]} expected {v}" for k, v in exp.items()
                    if k in hw and H.norm(v) != H.norm(hw[k])]
        sd = H.determined(t["spec"])
        spc = ("faults" if sd is None else "PC keeps the tag" if int(sd["pc"], 16) == tagged
               else "PC untagged" if int(sd["pc"], 16) == land else f"PC {sd['pc']}")
        self.notes["tagbr spec"][spc] += 1
        # The spec (top-byte-ignore on) must complete and agree with the processor.
        sbad = ([f"spec does not complete ({spc})"] if sd is None and hw is not None
                else H.check("Spec", sd, hw))
        if sbad:
            self.bad("SPEC!=HW", f"(tagged branch) {t['name']} {t['cls']}: " + "; ".join(sbad[:4]))
        if why:
            self.bad(cat_bad, f"{t['name']} {t['cls']}: " + "; ".join(why[:4]))
        elif not sbad:
            self.stats[cat_ok] += 1

    def missp(self, t, res):
        if res is None:
            return self.bad("harness", f"{t['name']}: no dump")
        if not all("fault" in k for k in t["kraken"]):
            self.bad("missp KRAKEN COMPLETES", f"{t['name']} {t['cls']}: Kraken does not fault")
        if H.spec_kind(t["spec"]) != "data abort":
            self.bad("missp SPEC DOES NOT FAULT", f"{t['name']}: spec with SA0 set: {t['spec']}")
        hw = H.hw_comps(t, res)
        if hw is None:
            self.stats["missp: processor faults (SA0 set)"] += 1
            self.notes["missp signal"][H.SIGNAMES.get(res.signo, str(res.signo))] += 1
            return
        d = H.check("Spec", H.determined(t["specSa0Clear"]), hw)
        self.notes["missp completes; spec with SA0 clear"]["agrees" if not d else "differs"] += 1
        if self.mode == "qemu":
            self.stats["missp: qemu: not checked"] += 1
        else:
            self.bad("SA0 CLEAR?", f"{t['name']} {t['cls']} sp={t['init']['sp']}: the processor "
                     "completes a load/store through a misaligned SP" + (f" ({d[0]})" if d else ""))

    def straddle(self, t, res):
        if res is None:
            return self.bad("harness", f"{t['name']}: no dump")
        hw = H.hw_comps(t, res)
        if hw is not None:
            self.bad("STRADDLE COMPLETES", f"{t['name']} {t['cls']} ({t['edge']}): the processor "
                     "completes a pair with one element unmapped")
        if not all("fault" in k for k in t["kraken"]):
            self.bad("straddle KRAKEN COMPLETES", f"{t['name']}: Kraken does not fault")
        if H.spec_kind(t["spec"]) != "data abort":
            self.bad("straddle SPEC", f"{t['name']}: spec does not raise a data abort: {t['spec']}")
        if hw is not None:
            return
        self.stats["straddle: processor faults"] += 1
        self.notes["straddle signal"][H.SIGNAMES.get(res.signo, str(res.signo))] += 1
        b, mb = pair_bytes(t["word"]), t["membase"]
        first = mb + H.MEM_SIZE if t["edge"] == "upper" else mb - b
        self.notes["straddle si_addr"]["= first unmapped byte" if res.addr == first
                                       else "other"] += 1
        if t["cls"].startswith("instr_stp"):
            rng = range(H.MEM_SIZE - b, H.MEM_SIZE) if t["edge"] == "upper" else range(b)
            init = bytes(int(t["init"][f"mem[{i}]"]) for i in rng)
            self.notes["straddle STP mapped half"][
                "unchanged" if bytes(res.mem[i] for i in rng) == init else "written"] += 1
        n = base_reg(t["word"])
        before = int(t["init"]["sp" if n == 31 else f"x{n}"], 16)
        after = res.sp if n == 31 else res.regs[n]
        if t["word"] >> 23 & 3 in (1, 3):  # post- or pre-indexed
            self.notes["straddle writeback (pre/post-indexed)"][
                "base unchanged" if before == after else "base written back"] += 1

    def unpred(self, t, res):
        shape = f"{t['cls']}: {t['shape']}"
        if res is None:
            what = "no dump"
        else:
            hw = H.hw_comps(t, res)
            kd = H.determined(t["kraken"])
            if hw is None:
                what = H.SIGNAMES.get(res.signo, f"signal {res.signo}")
            elif kd is None:
                what = "completes; Kraken faults"
            else:
                d = [x.split(":")[0] for x in H.check("Kraken", kd, hw)]
                shared = f"x{base_reg(t['word'])}"
                kinds = sorted({"memory" if k.startswith("mem") else k if k in ("sp", "pc", "nzcv")
                                else "other registers" for k in d if k != shared})
                what = ("matches Kraken's meaning" if not d else
                        "differs: " + ", ".join((["the shared register"] if shared in d else [])
                                                + kinds))
        self.shapes[shape][what] += 1
        self.stats["unpred (recorded)"] += 1

    def report(self, label):
        out = [f"### {label}", ""]
        out.append("| category | tests |")
        out.append("|---|---|")
        out += [f"| {k} | {v} |" for k, v in sorted(self.stats.items())]
        out.append("")
        if self.per:
            ran = [c["ran"] for c in self.per.values()]
            out.append(f"main: {len(self.per)} classes; tests that ran per class: min {min(ran)} "
                       f"max {max(ran)}; faults (both sides agree) "
                       f"{sum(c['fault'] for c in self.per.values())}")
            out.append("")
        for k, c in sorted(self.notes.items()):
            out.append(f"- {k}: " + ", ".join(f"{a} {b}" for a, b in sorted(c.items())))
        if self.shapes:
            out += ["", "Unpredictable shapes (recorded, never fail):", ""]
            out += [f"- {s}: " + ", ".join(f"{a} {b}" for a, b in sorted(c.items()))
                    for s, c in sorted(self.shapes.items())]
        if self.lines:
            out += ["", "Details:", "", "```"] + self.lines + ["```"]
        out.append("")
        return out



# The kvm step's outcomes. A fault is compared at the level of its class (`esr_class`): alignment,
# SP alignment, translation (with address size), permission, and others by exception class.

def esr_class(esr):
    ec, fsc = esr >> 26 & 0x3F, esr & 0x3F
    if ec in (0x20, 0x21, 0x24, 0x25):
        pre = "fetch " if ec in (0x20, 0x21) else ""
        if fsc == 0x21:
            return pre + "alignment"
        if fsc <= 0x07:
            return pre + "translation"
        if 0x08 <= fsc <= 0x0B:
            return pre + "access flag"
        if 0x0C <= fsc <= 0x0F:
            return pre + "permission"
        return pre + f"abort 0x{fsc:x}"
    return {0x00: "undefined", 0x0E: "illegal state", 0x15: "svc", 0x22: "pc alignment",
            0x26: "sp alignment", 0x3C: "brk"}.get(ec, f"exception class 0x{ec:x}")


SPEC_EXC = {"DataAbort": 0x24, "InstructionAbort": 0x20, "SPAlignment": 0x26,
            "PCAlignment": 0x22, "Uncategorized": 0x00, "SupervisorCall": 0x15,
            "SoftwareBreakpoint": 0x3C, "IllegalState": 0x0E}


def spec_fault_class(msg):
    m = re.search(r"Exception_(\w+)(?: iss (0x[0-9a-f]+))?", msg)
    if not m:
        return msg
    ec = SPEC_EXC.get(m.group(1))
    return m.group(1) if ec is None else esr_class(ec << 26 | int(m.group(2) or "0", 16))


def model_outcome(pair, t=None, kraken=False):
    """A model's outcome from its two runs: ("ok", the determined components), ("fault", class or
    None for Kraken, whose faults have no class), or ("none", why)."""
    a, b = pair
    if "fault" in a and "fault" in b:
        if kraken:
            return ("fault", None)
        ca, cb = spec_fault_class(a["fault"]), spec_fault_class(b["fault"])
        return ("fault", ca) if ca == cb else ("none", f"faults differ ({ca}, {cb})")
    if "specFail" in a and "specFail" in b:
        # A tagged address with top-byte-ignore off: the tag is part of the address, which is
        # beyond the 48-bit range: a translation fault, outside the slice (GAP-2).
        if t is not None and t.get("addrTop") == "63" and t.get("target") is None:
            return ("fault", "translation")
        return ("none", "model failure")
    if any("fault" in x or "specFail" in x for x in pair):
        return ("none", "one run faults")
    return ("ok", H.determined(pair))


def kvm_hw(t, r):
    """The processor's outcome in the guest: ("ok", components), ("fetch", components: a branch
    completed and the fetch at its target faulted, GAP-1), ("fault", class), or ("bad", why)."""
    if r.status == 0:
        return ("bad", "not run")
    if r.status >= 0x100:
        return ("bad", "hung (timeout)" if r.status == 0x103 else "stopped the guest")
    if r.status >= 16:
        return ("bad", f"input rejected by the guest (reason {r.status - 16})")
    if r.status != 1:
        return ("bad", {2: "IRQ", 3: "FIQ", 4: "SError"}.get(r.status, f"status {r.status}"))
    comps = {f"x{i}": hex(r.regs[i]) for i in range(H.NREG)}
    comps["sp"] = hex(r.sp)
    comps["nzcv"] = "".join("1" if r.spsr >> b & 1 else "0" for b in (31, 30, 29, 28))
    comps["pc"] = hex(r.elr)
    for i in range(H.MEM_SIZE):
        comps[f"mem[{i}]"] = str(r.mem[i])
    ec = r.esr >> 26 & 0x3F
    if ec == 0x3C and r.elr in H.landings(t):
        return ("ok", comps)
    if ec == 0x20 and r.elr == r.far:
        if r.elr == t["pc"]:
            return ("bad", "the test's word could not be fetched")
        return ("fetch", comps)
    return ("fault", esr_class(r.esr))


def kvm_diff(pred, hw):
    """How the processor's outcome differs from a model's prediction ([] if it agrees)."""
    pk, pv = pred
    hk, hv = hw
    if pk == "ok":
        if hk not in ("ok", "fetch"):
            return [f"predicted to complete; processor: {hv} fault"]
        return [f"{k}: predicted {v} hw {hv[k]}" for k, v in pv.items()
                if k in hv and H.norm(v) != H.norm(hv[k])]
    if hk in ("ok", "fetch"):
        return [f"predicted {pv or 'a'} fault; processor completes"]
    return [] if pv is None or pv == hv else [f"predicted {pv} fault; processor: {hv} fault"]


def kvm_agree(a, b):
    """Whether two models' outcomes agree."""
    if a[0] == "none" or b[0] == "none" or a[0] != b[0]:
        return False
    if a[0] == "fault":
        return a[1] is None or b[1] is None or a[1] == b[1]
    return all(H.norm(v) == H.norm(b[1][k]) for k, v in a[1].items() if k in b[1])


def kvm_test(j, t, r, cfg):
    """Judges one kvm test (`r`, the guest's record) into the `Judge` `j`."""
    hw = kvm_hw(t, r)
    j.notes[f"{t['kind']} processor"][
        "completes" if hw[0] == "ok" else "completes, fetch faults" if hw[0] == "fetch"
        else hw[1] if hw[0] == "fault" else "harness"] += 1
    if hw[0] == "bad":
        return j.bad("harness", f"{t['name']} {t['cls']}: {hw[1]}")
    sctlr, tcr, _, clause = K.CONFIGS[cfg]
    key = "spec"
    if (r.sctlr ^ sctlr) & K.CONFIG_BITS or (r.tcr ^ tcr) & K.TCR_TBI0:
        if (r.sctlr ^ K.LINUX_SCTLR) & K.CONFIG_BITS or not r.tcr & K.TCR_TBI0:
            return j.bad("harness", f"{t['name']}: SCTLR_EL1 0x{r.sctlr:x} TCR_EL1 0x{r.tcr:x} "
                         "read back as neither the configuration's nor Linux's")
        # The processor does not implement the configuration (the bit is RES0): it ran Linux's.
        key = "specLinux"
        j.stats[f"{cfg}: not implemented (reads back as Linux's); judged as Linux's"] += 1
    spec = model_outcome(t[key], t)
    where = f"{t['name']} {t['cls']} word=0x{t['word']:08x} pc=0x{t['pc']:x}"
    if spec[0] == "none":
        j.stats["spec: no prediction (recorded)"] += 1
        j.notes["spec: no prediction"][spec[1]] += 1
    else:
        d = kvm_diff(spec, hw)
        if d:
            j.bad("SPEC!=HW", f"{where}: " + "; ".join(d[:4]))
        else:
            j.stats["HW == SPEC"] += 1
    kr = model_outcome(t["kraken"], kraken=True)
    if kr[0] == "none":
        j.stats["Kraken: undetermined (recorded)"] += 1
        return
    d = kvm_diff(kr, hw)
    if not d:
        j.stats["Kraken agrees with the processor"] += 1
        return
    linux = model_outcome(t["specLinux"], t)
    if (clause and key == "spec" and spec[0] != "none" and not kvm_agree(spec, linux)
            and kvm_agree(kr, linux)):
        j.stats[f"KRAKEN divergence: outside {clause}, expected"] += 1
    elif kr[0] == "fault":
        j.stats["Kraken faults, processor completes (claims nothing)"] += 1
    else:
        j.bad("KRAKEN!=HW", f"{where}: " + "; ".join(d[:4]))


def kvm_vs_user(t, r, u):
    """For a calibration test, how the guest's outcome differs from the same test's in user mode
    (`u`, the dump; None if it wrote none)."""
    hw = kvm_hw(t, r)
    if u is None or hw[0] == "bad":
        return []
    uc = H.hw_comps(t, u)
    if uc is None:
        return [] if hw[0] == "fault" else ["completes in the guest, faults in user mode"]
    if hw[0] != "ok":
        return [f"faults in the guest ({hw[1]}), completes in user mode"]
    return [f"{k}: guest {v} user {uc[k]}" for k, v in hw[1].items() if H.norm(v) != H.norm(uc[k])]


def same_input(a, b):
    return all(a[k] == b[k] for k in ("word", "pc", "target", "membase", "init"))


def judge_kvm(res, meta, byname, report):
    """The kvm step's part of `judge`: appends to `report`; returns whether anything failed."""
    km = meta["kvm"]
    report += ["## kvm: EL0 in a virtual machine", "",
               f"- guest: {km['guest']} (sha256 {km['guest_sha256'][:16]}); monitor: "
               f"{km['monitor']}",
               f"- core types: {km['core_note']}",
               "- configurations: " + "; ".join(f"`{c}` {v[2]}" for c, v in K.CONFIGS.items()),
               "- tests: " + ", ".join(f"{k} {v}" for k, v in km["counts"].items()), ""]
    index = [l.split("\t") for l in (res / "kvm" / "index.tsv").read_text().splitlines()]
    want = [t["name"] for k in KVM_NAMES for t in byname["__kvm__"][k]]
    if [n for n, _, _ in index] != want:
        sys.exit("REFUSED: the kvm results' index does not list the data's kvm tests")
    user_cores = {c["label"] for c in meta.get("cores") or []}
    main_tests = byname["__kvm__"].get("__main__", [])
    failed = False
    for core in km["cores"]:
        label = core["label"]
        d = res / "kvm" / label
        outs = {k: (d / f"{k}.bin").read_bytes() for k in KVM_NAMES}
        hdr = K.decode_header(outs["kvmcal"])
        report += [f"### kvm: {label}", "",
                   f"guest view: MIDR_EL1 0x{hdr['MIDR_EL1']:x}, ID_AA64MMFR0_EL1 "
                   f"0x{hdr['ID_AA64MMFR0_EL1']:x} (BigEnd "
                   f"{hdr['ID_AA64MMFR0_EL1'] >> 8 & 0xF}, BigEndEL0 "
                   f"{hdr['ID_AA64MMFR0_EL1'] >> 16 & 0xF}), guest version {hdr['version']}", ""]
        for kind in KVM_NAMES:
            for n in meta["kvm"]["notes"].get(label, {}).get(kind, []):
                report.append(f"- {kind}: {n}")
        judges = {}
        for kind in KVM_NAMES:
            j = Judge(meta["mode"])
            out = outs[kind]
            tests = byname["__kvm__"][kind]
            if len(out) != K.out_size(len(tests)):
                j.bad("harness", f"{kind}: output of {len(out)} bytes")
            else:
                for i, t in enumerate(tests):
                    kvm_test(j, t, K.decode_result(out, i), kind[3:])
            judges[kind] = j
        # Calibration: the same tests as the first lines of `main`; with the user-mode results
        # of the same core type in the tarball, the outcomes must be the same too.
        cal = judges["kvmcal"]
        if label in user_cores:
            ud = res / "dumps" / label
            n = 0
            for i, t in enumerate(byname["__kvm__"]["kvmcal"]):
                m = main_tests[i] if i < len(main_tests) else None
                if m is None or not same_input(t, m):
                    cal.bad("calibration", f"{t['name']}: not the input of main's line {i + 1}")
                    continue
                p = ud / f"{m['name']}.bin"
                u = H.parse(p.read_bytes()) if p.exists() else None
                dd = kvm_vs_user(t, K.decode_result(outs["kvmcal"], i), u)
                n += 1
                if dd:
                    cal.bad("calibration", f"{t['name']} vs {m['name']}: " + "; ".join(dd[:4]))
            cal.notes["calibration vs user mode (same core type)"][f"compared {n}"] += 1
        refused = bool(+cal.fail)
        failed |= refused
        for kind in KVM_NAMES:
            j = judges[kind]
            cfg = kind[3:]
            report += j.report(f"{label}: {kind} ({K.CONFIGS[cfg][2]})")[1:]
            if kind == "kvmcal" and refused:
                report += ["**REFUSED: the calibration (Linux's configuration) differs from the "
                           "spec's predictions or the user-mode results; the other "
                           "configurations' results on this core type are not judged (a fault "
                           "in the guest?)**", ""]
                break
            failed |= bool(+j.fail)
    return failed


def judge(tarpath):
    tarpath = Path(tarpath).resolve()
    with tempfile.TemporaryDirectory(prefix="kasl-judge-") as tmp:
        res = extract(tarpath, tmp)
        meta = json.loads((res / "meta.json").read_text())
        sums = read_sums()
        for f, h in sums.items():
            if sha256((DATA / f).read_bytes()) != h:
                sys.exit(f"REFUSED: {DATA / f} does not match SHA256SUMS (edited data?)")
        if meta["data"] != sums:
            sys.exit("REFUSED: the results were made with other test data than this checkout's "
                     f"(results: commit {meta['commit']}); check out that commit")
        head = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True,
                              text=True).stdout.strip()
        # Another checkout (e.g. a descendant with corrected predictions) is accepted as long as
        # its test data and generator inputs are the results' (checked above and below); the
        # predictions are always recomputed here.
        rel = ("" if meta["commit"] == head else
               f"; judged at {head}, " + ("a descendant" if subprocess.run(
                   ["git", "-C", str(ROOT), "merge-base", "--is-ancestor", meta["commit"], head],
                   capture_output=True).returncode == 0 else "not a descendant")
               + " of it, with identical hwtests data; predictions recomputed at that checkout")
        say("regenerating the tests and predictions (lake) ...")
        _, gen = generate()
        for k in ALL_NAMES:
            if sha256(data_text(k, *gen[k]).encode()) != sums[f"{k}.txt"]:
                sys.exit(f"REFUSED: the generator no longer produces hwtests/{k}.txt "
                         "(run hw-session.sh check; re-export and rerun on the target)")
        steps = meta.get("steps", ["user"])
        index = []
        if "user" in steps:
            index = [l.split("\t") for l in (res / "index.tsv").read_text().splitlines()]
            if [n for n, _, _ in index] != [t["name"] for k in KIND_NAMES for t in gen[k][1]]:
                sys.exit("REFUSED: the results' index does not list the data's tests")
        byname = {t["name"]: t for k in KIND_NAMES for t in gen[k][1]}
        report = [f"# KrakenASL hardware session: {meta['host']}, {meta['utc']}", "",
                  f"- results: `{tarpath.name}`; mode: {meta['mode']}"
                  + (f" (`{' '.join(meta['runner'])}`)" if meta["runner"] else ""),
                  f"- machine: {meta['machine']}, kernel {meta['kernel']}; toolchain "
                  f"{meta['toolchain']}; build failures {meta['build_failures']}",
                  f"- commit {meta['commit']}" + (" (dirty)" if meta["dirty"] else "")
                  + rel + "; data sha256 match this checkout and the generator",
                  f"- steps: {', '.join(steps)}; core types: {meta['core_note']}",
                  f"- tests: " + ", ".join(f"{k} {v}" for k, v in meta["counts"].items()), ""]
        failed = False
        for core in meta["cores"] if "user" in steps else []:
            j = Judge(meta["mode"])
            d = res / "dumps" / core["label"]
            for name, kind, _ in index:
                t = byname[name]
                p = d / f"{name}.bin"
                dump = H.parse(p.read_bytes()) if p.exists() else None
                getattr(j, kind)(t, dump)
            label = core["label"] + (f" (cpu {core['cpu']})" if core["cpu"] is not None else "")
            report += j.report(label)
            failed |= bool(+j.fail)
        if "kvm" in steps:
            kv = {k: gen[k][1] for k in KVM_NAMES}
            kv["__main__"] = gen["main"][1]
            failed |= judge_kvm(res, meta, {"__kvm__": kv}, report)
        verdict = "FAIL: disagreements or unexpected outcomes (see above)" if failed else \
            "PASS: no disagreement"
        report += [f"**{verdict}**", ""]
        text = "\n".join(report)
        say(text)
        md = tarpath.with_name(tarpath.name.removesuffix(".tar.gz") + ".md")
        md.write_text(text)
        say(f"report: {md}")
        return 1 if failed else 0


def synthetic_kvm(gen, corrupt=False):
    """For `selftest`: a stand-in for the kvm step's run that writes, for each test, the outcome
    the spec predicts in its configuration (the first run's choices), as the guest would record
    it. With `corrupt`, the first calibration test that completes gets a wrong X5, which `judge`
    must refuse."""
    preds = {t["name"]: t for k in KVM_NAMES for t in gen[k][1]}
    esrs = {"alignment": 0x24 << 26 | 0x21, "translation": 0x24 << 26 | 0x07,
            "permission": 0x24 << 26 | 0x0F, "sp alignment": 0x26 << 26, "undefined": 0,
            "pc alignment": 0x22 << 26, "fetch translation": 0x20 << 26 | 0x07}

    def make(kind, tests):
        sctlr, tcr = K.CONFIGS[kind[3:]][:2]
        out = bytearray(K.out_size(len(tests)))
        hdr = [0] * len(K.HDR_FIELDS)
        hdr[0], hdr[1], hdr[2], hdr[19], hdr[20] = (K.OUT_MAGIC, 1, len(tests), len(tests),
                                                    K.GUEST_VERSION)
        struct.pack_into(f"<{len(hdr)}Q", out, 0, *hdr)
        bad = corrupt and kind == "kvmcal"
        for i, t in enumerate(tests):
            p = preds[t["name"]]
            spec = model_outcome(p["spec"], p)
            init = p["init"]
            if spec[0] == "none":
                k = model_outcome(p["kraken"], kraken=True)
                spec, comps = (k, p["kraken"][0]) if k[0] == "ok" else (("fault", "translation"),
                                                                       None)
            else:
                comps = p["spec"][0] if spec[0] == "ok" else None
            c = comps or init
            regs = [int(c[f"x{n}"], 16) for n in range(H.NREG)]
            fl = H.bools(c["nzcv"])
            spsr = fl[0] << 31 | fl[1] << 30 | fl[2] << 29 | fl[3] << 28
            mem = bytes(0 if c[f"mem[{n}]"] == "-" else int(c[f"mem[{n}]"])
                        for n in range(H.MEM_SIZE))
            far = 0
            if comps is not None:
                elr = int(comps["pc"], 16)
                if elr in H.landings(t):
                    esr = 0x3C << 26 | 1 << 25
                else:
                    esr, far = 0x20 << 26 | 1 << 25 | 0x04, elr
                if bad:
                    regs[5] ^= 1
                    bad = False
            else:
                elr, esr = t["pc"], esrs.get(spec[1], 0x24 << 26 | 0x10) | 1 << 25
            rec = [1, esr, far, elr, spsr, int(c["sp"], 16), sctlr, tcr] + regs + [0]
            o = K.HDR_SIZE + i * K.REC_SIZE
            struct.pack_into("<40Q", out, o, *rec)
            out[o + 320:o + 320 + H.MEM_SIZE] = mem
        return bytes(out)
    return make


def selftest(keep):
    with tempfile.TemporaryDirectory(prefix="kasl-selftest-") as tmp:
        out = Path(keep or Path(tmp) / "results-selftest.tar.gz")
        qemu = os.environ.get("KRAKEN_QEMU_SYSTEM")
        say("generating the predictions for synthetic kvm results (lake) ...")
        _, gen = generate()
        vmm = K.qemu_monitor(qemu) if qemu else None
        if run(out, ["qemu-aarch64"], os.cpu_count() or 1, ("user", "kvm"), vmm=vmm,
               synthetic=None if qemu else synthetic_kvm(gen)):
            return 1
        if judge(out):
            return 1
        # A wrong calibration must make `judge` refuse the kvm results.
        bad = Path(tmp) / "results-selftest-badcal.tar.gz"
        run(bad, ["qemu-aarch64"], 1, ("kvm",), synthetic=synthetic_kvm(gen, corrupt=True))
        rc = judge(bad)
        md = bad.with_name(bad.name[:-len(".tar.gz")] + ".md").read_text()
        if rc != 1 or "REFUSED: the calibration" not in md:
            say("SELFTEST FAILED: judge did not refuse kvm results with a wrong calibration")
            return 1
        say("selftest: judge refuses kvm results with a wrong calibration, as it should")
        return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("export")
    e.add_argument("--check", action="store_true")
    for name in ("run", "kvm", "all"):
        r = sub.add_parser(name)
        r.add_argument("--out", help="the tarball, or a directory for it (default: here)")
        r.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
        if name != "kvm":
            r.add_argument("--runner", help="run each binary under this command (e.g. "
                           "qemu-aarch64)")
        if name != "run":
            r.add_argument("--vmm", help="the monitor command instead of building one (e.g. "
                           "`python3 bugfinders/KrakenASL/translate/kvm/qemu-vmm.py QEMU`: development)")
    jd = sub.add_parser("judge")
    jd.add_argument("results")
    s = sub.add_parser("selftest")
    s.add_argument("--keep", help="write the tarball here instead of a temporary directory")
    a = ap.parse_args()
    if a.cmd == "export":
        return export(a.check)
    if a.cmd in ("run", "kvm", "all"):
        steps = {"run": ("user",), "kvm": ("kvm",), "all": ("user", "kvm")}[a.cmd]
        runner = getattr(a, "runner", None)
        vmm = getattr(a, "vmm", None)
        return run(a.out, runner.split() if runner else [], a.jobs, steps,
                   vmm=vmm.split() if vmm else None)
    if a.cmd == "judge":
        return judge(a.results)
    return selftest(a.keep)


if __name__ == "__main__":
    sys.exit(main())
