"""The `kvm` step of the hardware session: tests run at EL0 in a minimal virtual machine.

`translate/hw-session.py` uses this module; it runs on the target (Linux with /dev/kvm, or macOS
with Hypervisor.framework) with python3 only (3.9 or later: macOS's command line tools), and here.

The pieces:

- `guest.S`: a bare-metal AArch64 image, entered at EL1, that runs a batch of tests at EL0 with
  the EL1 configuration each test asks for (`SCTLR_EL1`, `TCR_EL1.TBI0`) and records the outcome
  (`build_guest` assembles it with no linker: `section_bytes` takes the code from the object).
- `vmm-kvm.c` (Linux) and `vmm-hvf.c` (macOS): the virtual machine monitors, ~300 lines each, that
  load the guest and the input, run one vCPU until the guest powers off, and write the output
  region to a file (`build_vmm`).
- here: the input (`encode_input`), the output (`decode_output`), the batch runner that restarts
  after a test that hangs (`run_batch`), and the configurations (`CONFIGS`).

The protocol between the guest and a monitor (both monitors implement it):

- one RAM region at guest physical `RAM_BASE` (`RAM_SIZE`), zero-filled; no devices, no
  interrupt controller, no timer; one vCPU;
- the image at `RAM_BASE` (at most `IMAGE_MAX` bytes), the input at `INPUT_ADDR` (at most
  `INPUT_MAX`);
- entry at `RAM_BASE` in EL1h with DAIF masked and the MMU off;
- the guest ends with `hvc #0`, x0 = PSCI SYSTEM_OFF (0x84000008); the monitor then writes guest
  memory `[OUTPUT_ADDR, OUTPUT_ADDR + OUTSIZE)` to the output file (also after a timeout or an
  unexpected exit, so that the progress can be read);
- `vmm GUEST INPUT OUTPUT OUTSIZE TIMEOUT_S [CPU]`; exit status 0 powered off, 2 set-up error, 3
  timeout, 4 unexpected exit.

Input: a header at `INPUT_ADDR` (u64: magic `IN_MAGIC`, count, first test), then `REC_SIZE`-byte
records from `INPUT_ADDR + 0x1000` (u64 index): 0 `SCTLR_EL1`, 1 `TCR_EL1`, 2 PC, 3 SP, 4
`SPSR_EL1` (NZCV; EL0t), 5 the data memory's address, 6 the number of chunks, 7 the number of
words, 8-15 the 64 KiB chunks to map at EL0 (bit 0 set: data, read-write; clear: code, read-only
and executable), 16-31 (address, word) pairs, 32-62 X0-X30, 64-95 the data memory (256 bytes).

Output: a header at `OUTPUT_ADDR` (u64 index): 0 magic `OUT_MAGIC`, 1 status (0 running, 1 done,
2 the guest took an exception itself), 2 the test in progress (or the count when done), 3-5 that
exception's ESR, ELR and FAR, 6 MIDR_EL1, 7 MPIDR_EL1, 8 REVIDR_EL1, 9-11 ID_AA64MMFR0-2_EL1,
12-13 ID_AA64PFR0-1_EL1, 14-16 ID_AA64ISAR0-2_EL1, 17 CTR_EL0, 18 the guest's SCTLR_EL1, 19 tests
done, 20 the guest's version, 21 the vector of that exception; then `REC_SIZE`-byte result
records from `OUTPUT_ADDR + 0x1000` (u64 index): 0 status (1 synchronous exception from EL0, 2
IRQ, 3 FIQ, 4 SError, 16 + n the record was rejected, 0 not run), 1 ESR_EL1, 2 FAR_EL1, 3
ELR_EL1, 4 SPSR_EL1, 5 SP_EL0, 6-7 SCTLR_EL1 and TCR_EL1 as read back before the return to EL0,
8-38 X0-X30, 40-71 the data memory.
"""

import collections
import os
import platform
import shutil
import struct
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import hwharness as H  # noqa: E402

RAM_BASE = 0x40000000
RAM_SIZE = 0x04000000
IMAGE_MAX = 0x00400000
INPUT_ADDR = RAM_BASE + 0x00400000
INPUT_MAX = 0x00C00000
OUTPUT_ADDR = RAM_BASE + 0x01000000
OUTPUT_MAX = 0x02000000          # (the monitors allow 0x03000000; the guest's tables follow)
REC_SIZE = 1024
HDR_SIZE = 0x1000
IN_MAGIC = 0x4e49564b4c53414b
OUT_MAGIC = 0x314d564b4c53414b
GUEST_VERSION = 1
MAX_TESTS = min((INPUT_MAX - HDR_SIZE) // REC_SIZE, (OUTPUT_MAX - HDR_SIZE) // REC_SIZE)
BATCH_TIMEOUT = 60

# SCTLR_EL1 as Linux sets it for user space (INIT_SCTLR_EL1_MMU_ON: M C SA SA0 SED EOS I DZE UCT
# nTWE TSCXT IESB EIS SPAN UCI nTLSMD LSMAOE ITFSB EPAN), the guest's own; TCR_EL1 as the guest
# sets it (T0SZ 16: 48-bit addresses, 4 KiB granule, write-back, TTBR1 walks off), TBI0 clear.
SCTLR_A, SCTLR_SA0, SCTLR_E0E = 1 << 1, 1 << 4, 1 << 24
LINUX_SCTLR = 0x0200002034f4d91d
KTCR = 0x80903510
TCR_TBI0 = 1 << 37

# name: (SCTLR_EL1, TCR_EL1, what differs from Linux, the assumption it is outside of)
CONFIGS = collections.OrderedDict([
    ("cal", (LINUX_SCTLR, KTCR | TCR_TBI0, "Linux's EL0 configuration (calibration)", None)),
    ("align", (LINUX_SCTLR | SCTLR_A, KTCR | TCR_TBI0, "SCTLR_EL1.A set (alignment checking)",
               "Inv.noAlignCheck (GAP-9)")),
    ("sa0", (LINUX_SCTLR & ~SCTLR_SA0, KTCR | TCR_TBI0,
             "SCTLR_EL1.SA0 clear (no SP alignment check at EL0)",
             "StackOK (completeness only; GAPS.md, stack alignment)")),
    ("e0e", (LINUX_SCTLR | SCTLR_E0E, KTCR | TCR_TBI0, "SCTLR_EL1.E0E set (big-endian EL0 data)",
             "Inv.littleEndian (GAP-11)")),
    ("tbi", (LINUX_SCTLR, KTCR, "TCR_EL1.TBI0 clear (no top-byte-ignore)",
             "Low and MemLow (GAP-2; Kraken issue #399)")),
])
CONFIG_BITS = SCTLR_A | SCTLR_SA0 | SCTLR_E0E

HDR_FIELDS = ["magic", "status", "current", "fatal ESR", "fatal ELR", "fatal FAR", "MIDR_EL1",
              "MPIDR_EL1", "REVIDR_EL1", "ID_AA64MMFR0_EL1", "ID_AA64MMFR1_EL1",
              "ID_AA64MMFR2_EL1", "ID_AA64PFR0_EL1", "ID_AA64PFR1_EL1", "ID_AA64ISAR0_EL1",
              "ID_AA64ISAR1_EL1", "ID_AA64ISAR2_EL1", "CTR_EL0", "guest SCTLR_EL1", "done",
              "version", "fatal vector"]


# ---------------------------------------------------------------------------------------------
# Building (on the target)

def section_bytes(obj):
    """The bytes of the code section of an ELF64 or Mach-O 64 relocatable object (little-endian),
    which must have no relocations: the guest image."""
    if obj[:4] == b"\x7fELF":
        if obj[4] != 2 or obj[5] != 1:
            raise ValueError("not a little-endian ELF64 object")
        shoff, = struct.unpack_from("<Q", obj, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", obj, 0x3A)
        secs = [struct.unpack_from("<IIQQQQIIQQ", obj, shoff + i * shentsize) for i in range(shnum)]
        stro = secs[shstrndx][4]

        def name(s):
            n = obj[stro + s[0]:]
            return n[:n.index(b"\0")].decode()
        text = [i for i, s in enumerate(secs) if name(s) == ".text"]
        if len(text) != 1:
            raise ValueError("no single .text section")
        for s in secs:
            if s[1] in (4, 9) and s[7] == text[0] and s[5]:  # SHT_RELA, SHT_REL against .text
                raise ValueError("the guest's .text has relocations")
        progbits = [s for s in secs if s[1] == 1 and s[5] and name(s) != ".text"
                    and s[2] & 2]  # SHF_ALLOC
        if progbits:
            raise ValueError("the guest has other allocated sections: "
                             + ", ".join(name(s) for s in progbits))
        t = secs[text[0]]
        return bytes(obj[t[4]:t[4] + t[5]])
    magic, = struct.unpack_from("<I", obj, 0)
    if magic == 0xFEEDFACF:
        ncmds, = struct.unpack_from("<I", obj, 16)
        off = 32
        found = []
        for _ in range(ncmds):
            cmd, size = struct.unpack_from("<II", obj, off)
            if cmd == 0x19:  # LC_SEGMENT_64
                nsects, = struct.unpack_from("<I", obj, off + 64)
                for j in range(nsects):
                    so = off + 72 + j * 80
                    sect = obj[so:so + 16].rstrip(b"\0").decode()
                    seg = obj[so + 16:so + 32].rstrip(b"\0").decode()
                    _, size_, offset, _, _, nreloc = struct.unpack_from("<QQIIII", obj, so + 32)
                    if size_:
                        found.append((seg, sect, offset, size_, nreloc))
            off += size
        text = [f for f in found if f[:2] == ("__TEXT", "__text")]
        if len(text) != 1 or len(found) != 1:
            raise ValueError(f"expected one __TEXT,__text section, found {found}")
        _, _, offset, size_, nreloc = text[0]
        if nreloc:
            raise ValueError("the guest's __text has relocations")
        return bytes(obj[offset:offset + size_])
    raise ValueError("neither an ELF64 nor a Mach-O 64 object")


def assemblers():
    """The ways to assemble the guest on this machine, best first: [(name, argv prefix)]."""
    out = []
    pre = os.environ.get("KRAKEN_AARCH64_PREFIX")
    if platform.system() == "Darwin":
        if shutil.which("clang"):
            out.append(("clang (Mach-O)", ["clang", "-arch", "arm64", "-c", "-x", "assembler"]))
        return out
    for p in ([pre] if pre else []) + ["aarch64-linux-gnu-", ""]:
        if p == "" and platform.machine() != "aarch64":
            continue
        if shutil.which(p + "as"):
            out.append((f"GNU as ({p}as)", [p + "as"]))
            break
    if shutil.which("clang"):
        out.append(("clang (ELF)", ["clang", "--target=aarch64-none-elf", "-c", "-x", "assembler"]))
    return out


def build_guest(tmp, prefer=None):
    """Assembles guest.S in `tmp`: (image bytes, a description of how)."""
    tmp = Path(tmp)
    errs = []
    for name, argv in assemblers():
        if prefer and prefer not in name:
            continue
        obj = tmp / "guest.o"
        r = subprocess.run(argv + ["-o", str(obj), str(HERE / "guest.S")], capture_output=True,
                           text=True)
        if r.returncode:
            errs.append(f"{name}: {r.stderr.strip()}")
            continue
        img = section_bytes(obj.read_bytes())
        if len(img) > IMAGE_MAX:
            raise ValueError("guest image too large")
        return img, name
    raise RuntimeError("cannot assemble the guest: " + ("; ".join(errs) or "no assembler"))


ENTITLEMENTS = """<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>com.apple.security.hypervisor</key>
    <true/>
</dict>
</plist>
"""


def build_vmm(tmp):
    """Compiles the monitor for this host in `tmp`: (path, a description, the build log)."""
    tmp = Path(tmp)
    if platform.system() == "Darwin":
        exe = tmp / "vmm-hvf"
        cmds = [["clang", "-O2", "-Wall", "-o", str(exe), str(HERE / "vmm-hvf.c"),
                 "-framework", "Hypervisor"]]
        (tmp / "entitlements.plist").write_text(ENTITLEMENTS)
        cmds.append(["codesign", "-s", "-", "-f", "--entitlements",
                     str(tmp / "entitlements.plist"), str(exe)])
        what = "vmm-hvf (Hypervisor.framework)"
    else:
        cc = next((c for c in ("cc", "gcc", "clang") if shutil.which(c)), None)
        if not cc:
            raise RuntimeError("no C compiler (cc, gcc or clang)")
        exe = tmp / "vmm-kvm"
        cmds = [[cc, "-O2", "-Wall", "-o", str(exe), str(HERE / "vmm-kvm.c")]]
        what = f"vmm-kvm (/dev/kvm; {cc})"
    log = []
    for c in cmds:
        r = subprocess.run(c, capture_output=True, text=True)
        log.append(f"$ {' '.join(c)}\n{r.stdout}{r.stderr}")
        if r.returncode:
            raise RuntimeError(f"building the monitor failed:\n{log[-1]}")
    return exe, what, "".join(log)


# ---------------------------------------------------------------------------------------------
# Input and output

def chunks_of(t):
    """The 64 KiB chunks a test maps at EL0, as the user-mode harness does: the code words'
    (read-only, executable), and the data memory's (read-write; bit 0 set)."""
    code = sorted({a & ~(H.CHUNK - 1) for a, _ in H.code_words(t)})
    data = H.membase(t) & ~(H.CHUNK - 1)
    assert data not in code and len(code) < 8, t["name"]
    assert not set(H.guards(t)) & set(code + [data]), t["name"]
    return code + [data | 1]


def encode_test(t, cfg):
    sctlr, tcr, _, _ = CONFIGS[cfg]
    init = t["init"]
    n, z, c, v = H.bools(init["nzcv"])
    words = H.code_words(t)
    assert len(words) <= 8, t["name"]
    chunks = chunks_of(t)
    rec = [0] * (REC_SIZE // 8)
    rec[0], rec[1], rec[2] = sctlr, tcr, t["pc"]
    rec[3] = int(init["sp"], 16)
    rec[4] = n << 31 | z << 30 | c << 29 | v << 28
    rec[5] = H.membase(t)
    rec[6], rec[7] = len(chunks), len(words)
    for i, ch in enumerate(chunks):
        rec[8 + i] = ch
    for i, (a, w) in enumerate(words):
        rec[16 + 2 * i], rec[17 + 2 * i] = a, w
    for i in range(H.NREG):
        rec[32 + i] = int(init[f"x{i}"], 16)
    mem = bytes(0 if init[f"mem[{i}]"] == "-" else int(init[f"mem[{i}]"])
                for i in range(H.MEM_SIZE))
    return struct.pack(f"<{64}Q", *rec[:64]) + mem + bytes(REC_SIZE - 512 - H.MEM_SIZE)


def encode_input(recs, start=0):
    """The input file for the records `recs` (from `encode_test`), from test `start`."""
    assert len(recs) <= MAX_TESTS
    hdr = struct.pack("<QQQ", IN_MAGIC, len(recs), start)
    return hdr + bytes(HDR_SIZE - len(hdr)) + b"".join(recs)


def out_size(n):
    return HDR_SIZE + n * REC_SIZE


Result = collections.namedtuple("Result", "status esr far elr spsr sp sctlr tcr regs mem")


def decode_header(out):
    vals = struct.unpack_from(f"<{len(HDR_FIELDS)}Q", out, 0)
    return dict(zip(HDR_FIELDS, vals))


def decode_result(out, i):
    o = HDR_SIZE + i * REC_SIZE
    v = struct.unpack_from("<40Q", out, o)
    return Result(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8:8 + H.NREG],
                  bytes(out[o + 320:o + 320 + H.MEM_SIZE]))


def result_bytes(out, i):
    o = HDR_SIZE + i * REC_SIZE
    return bytes(out[o:o + REC_SIZE])


# ---------------------------------------------------------------------------------------------
# Running

def run_batch(vmm, guest, recs, tmp, cpu=None, prefix=(), timeout=BATCH_TIMEOUT, log=None):
    """Runs the records under the monitor `vmm` (a command, e.g. [path]); restarts after a test
    that hangs or stops the guest. Returns (the output: header and one result record per test,
    a list of notes)."""
    tmp = Path(tmp)
    (tmp / "guest.bin").write_bytes(guest)
    n = len(recs)
    out = bytearray(out_size(n))
    notes = []
    start = 0
    header = None
    while start < n:
        (tmp / "input.bin").write_bytes(encode_input(recs, start))
        outp = tmp / "output.bin"
        if outp.exists():
            outp.unlink()
        cmd = list(prefix) + list(vmm) + [str(tmp / "guest.bin"), str(tmp / "input.bin"),
                                          str(outp), str(out_size(n)), str(timeout)]
        if cpu is not None:
            cmd.append(str(cpu))
        t0 = time.monotonic()
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 30)
            rc, so, se = r.returncode, r.stdout, r.stderr
        except subprocess.TimeoutExpired as e:
            rc, so, se = None, str(e.stdout or ""), str(e.stderr or "")
        if log is not None:
            log.append(f"$ {' '.join(cmd)}\n[exit {rc}, {time.monotonic() - t0:.1f}s]\n{so}{se}")
        if not outp.exists() or outp.stat().st_size != out_size(n):
            notes.append(f"monitor exit {rc} without output from test {start}: {so.strip()} "
                         f"{se.strip()[:500]}")
            break
        got = outp.read_bytes()
        hdr = decode_header(got)
        if hdr["magic"] != OUT_MAGIC:
            notes.append(f"monitor exit {rc}: the guest wrote no header (from test {start}): "
                         f"{so.strip()} {se.strip()[:500]}")
            break
        if header is None:
            header = got[:HDR_SIZE]
        cur = hdr["current"]
        for i in range(start, min(cur, n)):
            o = HDR_SIZE + i * REC_SIZE
            out[o:o + REC_SIZE] = got[o:o + REC_SIZE]
        if rc == 0 and hdr["status"] == 1 and cur == n:
            break
        # The test in progress hung, or stopped the guest: record what is known and go on.
        what = ("timeout" if rc == 3 else f"monitor exit {rc}" if hdr["status"] != 2 else
                f"guest exception: ESR 0x{hdr['fatal ESR']:x} ELR 0x{hdr['fatal ELR']:x} "
                f"FAR 0x{hdr['fatal FAR']:x} vector {hdr['fatal vector']}")
        notes.append(f"test {cur}: {what}: {so.strip()}")
        if cur >= n or cur < start:
            break
        o = HDR_SIZE + cur * REC_SIZE
        out[o:o + 8] = struct.pack("<Q", 0x100 + (3 if rc == 3 else 4))
        start = cur + 1
    if header is not None:
        out[:HDR_SIZE] = header
    return bytes(out), notes


def qemu_monitor(qemu):
    """A monitor command for development: QEMU's system emulator (TCG) standing in for KVM or
    Hypervisor.framework, via `qemu-vmm.py`. Not used on the targets."""
    return [sys.executable, str(HERE / "qemu-vmm.py"), qemu]
