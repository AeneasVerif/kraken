"""Temporary standalone fallback for shared W1 modules (common, vectors, harvest).

Provides `common`, `vectors`, and `harvest` namespaces when `test/kraken_isa/{common,vectors,harvest}.py`
from W1 are not yet present on the branch, plus AArch64-specific harness helpers that work
identically before and after W1 merges.
"""

from __future__ import annotations

import json
import os
import random
import re
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[3]
DEFAULT_PREBUILT_ROOT = Path("/usr/local/google/home/andreser/monorepo-work/builds/bee-4/wt")


def resolve_bin_root() -> Path:
    """Resolve the repository root whose `.lake/build/bin/` holds pre-built Kraken/LeanQbe binaries."""
    env_root = os.environ.get("KISA_BIN_ROOT")
    if env_root:
        return Path(env_root).resolve()
    local_bin = REPO_ROOT / ".lake/build/bin"
    if (local_bin / "krakenrunner_aarch64").exists() and (local_bin / "leanqbe-arm64").exists():
        return REPO_ROOT
    return DEFAULT_PREBUILT_ROOT


BIN_ROOT = resolve_bin_root()
BIN_DIR = BIN_ROOT / ".lake/build/bin"
KRAKEN_RUNNER_AARCH64 = BIN_DIR / "krakenrunner_aarch64"
LEANQBE_ARM64 = BIN_DIR / "leanqbe-arm64"

_CANARY_VERIFIED: set[Tuple[str, str]] = set()
_ARM64_MODULES: Optional[Tuple[Any, Any]] = None


def load_arm64_harness() -> Tuple[Any, Any]:
    """Import Kraken's shared `fuzz` and AArch64 `asm_tests` modules without modifying Kraken/."""
    global _ARM64_MODULES
    if _ARM64_MODULES is not None:
        return _ARM64_MODULES

    kraken_test = str(BIN_ROOT / "Kraken/Test")
    aarch64_test = str(BIN_ROOT / "Kraken/AArch64/Test")
    for p in (aarch64_test, kraken_test):
        if p not in sys.path:
            sys.path.insert(0, p)

    # Clear cached x64 asm_tests if W1's common.py previously loaded Kraken/X64/Test.
    loaded_asm = sys.modules.get("asm_tests")
    if loaded_asm is not None and "AArch64" not in str(getattr(loaded_asm, "__file__", "")):
        del sys.modules["asm_tests"]

    import asm_tests  # type: ignore
    import fuzz  # type: ignore

    if not Path(asm_tests.KRAKEN_RUNNER_AARCH64).exists():
        asm_tests.BIN_DIR = BIN_DIR
        asm_tests.KRAKEN_RUNNER_AARCH64 = KRAKEN_RUNNER_AARCH64
        asm_tests.KRAKEN_RUNNER = KRAKEN_RUNNER_AARCH64

    _ARM64_MODULES = (asm_tests, fuzz)
    return _ARM64_MODULES


def assert_canary_arm64(runner: Path = KRAKEN_RUNNER_AARCH64, cwd: Path = BIN_ROOT) -> None:
    """Assert `krakenrunner_aarch64 --batch` executes the canary with `cwd=BIN_ROOT`."""
    key = (str(runner), str(cwd))
    if key in _CANARY_VERIFIED:
        return
    asm_tests, _ = load_arm64_harness()
    if not runner.exists():
        raise FileNotFoundError(f"krakenrunner_aarch64 not found at {runner}")

    canary = ["movz x1, #5, lsl #0"]
    proc = subprocess.run(
        [str(runner), "--batch"],
        input=json.dumps(canary).encode(),
        capture_output=True,
        check=True,
        timeout=30,
        cwd=cwd,
    )
    res = json.loads(proc.stdout)
    if not isinstance(res, list) or len(res) != 1 or not res[0].get("ok"):
        raise RuntimeError(f"Canary failed for {runner} (cwd={cwd}): {res}")

    st = res[0]["state"]
    regs = st["regs"]
    flags = st["flags"]
    if regs.get("x1") != 5 or regs.get("sp") != asm_tests.STACK:
        raise RuntimeError(f"Canary state mismatch: {st}")
    if any(regs.get(f"x{i}") != 0 for i in range(31) if i != 1):
        raise RuntimeError(f"Canary clobbered unexpected GPR: {regs}")
    if any(bool(v) for v in flags.values()):
        raise RuntimeError(f"Canary modified flags: {flags}")
    _CANARY_VERIFIED.add(key)


def run_kraken_batch(
    seqs: Sequence[str],
    *,
    runner: Path = KRAKEN_RUNNER_AARCH64,
    cwd: Path = BIN_ROOT,
    chunk_size: int = 100,
    workers: int = 8,
    timeout_s: int = 300,
) -> List[Dict[str, Any]]:
    """Run `krakenrunner_aarch64 --batch` in parallel chunks with `cwd=BIN_ROOT`."""
    if not seqs:
        return []
    assert_canary_arm64(runner=runner, cwd=cwd)
    chunks = [list(seqs[i : i + chunk_size]) for i in range(0, len(seqs), chunk_size)]

    def _run_chunk(chunk: List[str]) -> List[Dict[str, Any]]:
        proc = subprocess.run(
            [str(runner), "--batch"],
            input=json.dumps(chunk).encode(),
            capture_output=True,
            check=True,
            timeout=timeout_s,
            cwd=cwd,
        )
        return json.loads(proc.stdout)

    if workers <= 1 or len(chunks) == 1:
        return [item for ch in chunks for item in _run_chunk(ch)]
    with ThreadPoolExecutor(max_workers=workers) as ex:
        return [item for res in ex.map(_run_chunk, chunks) for item in res]


def _run_hardware_chunk_with_bisect(
    asm_tests: Any,
    fuzz: Any,
    chunk: List[str],
    as_cmd: List[str],
    ld_cmd: List[str],
    emu_cmd: List[str],
) -> List[Any]:
    """Run one hardware batch via `fuzz.run_hardware`, bisecting on failure to pinpoint faults."""
    try:
        return fuzz.run_hardware(asm_tests, chunk, as_cmd, ld_cmd, emu_cmd)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
        if len(chunk) <= 1:
            seq = chunk[0] if chunk else "<empty>"
            stderr = getattr(exc, "stderr", b"")
            if isinstance(stderr, bytes):
                stderr = stderr.decode(errors="replace")
            raise RuntimeError(f"Hardware batch failed on seq:\n{seq}\nerr: {stderr}") from exc
        mid = len(chunk) // 2
        return (
            _run_hardware_chunk_with_bisect(asm_tests, fuzz, chunk[:mid], as_cmd, ld_cmd, emu_cmd)
            + _run_hardware_chunk_with_bisect(asm_tests, fuzz, chunk[mid:], as_cmd, ld_cmd, emu_cmd)
        )


def run_hardware_arm64(
    seqs: Sequence[str],
    *,
    chunk_size: int = 500,
    workers: int = 4,
) -> List[Any]:
    """Execute straight-line AArch64 sequences under `qemu-aarch64` via `Kraken/Test/fuzz.py`."""
    if not seqs:
        return []
    asm_tests, fuzz = load_arm64_harness()
    as_cmd = asm_tests.get_assembler()
    ld_cmd = asm_tests.get_linker()
    qemu_bin = asm_tests.find_tool(["qemu-aarch64", "qemu-aarch64-static"])
    if not as_cmd or not ld_cmd or not qemu_bin:
        raise RuntimeError(f"Missing AArch64 toolchain: as={as_cmd} ld={ld_cmd} qemu={qemu_bin}")
    emu_cmd = [qemu_bin]
    chunks = [list(seqs[i : i + chunk_size]) for i in range(0, len(seqs), chunk_size)]

    def _run(ch: List[str]) -> List[Any]:
        return _run_hardware_chunk_with_bisect(asm_tests, fuzz, ch, as_cmd, ld_cmd, emu_cmd)

    if workers <= 1 or len(chunks) == 1:
        return [item for ch in chunks for item in _run(ch)]
    with ThreadPoolExecutor(max_workers=workers) as ex:
        return [item for res in ex.map(_run, chunks) for item in res]


# ---------------------------------------------------------------------------
# Vectors: seeded boundary + uniform 64-bit value generators
# ---------------------------------------------------------------------------

B8 = [0, 1, 2, 0x7E, 0x7F, 0x80, 0x81, 0xFE, 0xFF]
B16 = B8 + [0x7FFF, 0x8000, 0x8001, 0xFFFE, 0xFFFF]
B32 = B16 + [0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFE, 0xFFFFFFFF]
B64 = B32 + [
    0x100000000,
    0x100000001,
    0x7FFFFFFFFFFFFFFF,
    0x8000000000000000,
    0x8000000000000001,
    0xFFFFFFFFFFFFFFFE,
    0xFFFFFFFFFFFFFFFF,
]
DIRTY_U32 = [
    0xDEADBEEF00000000,
    0xDEADBEEF00000001,
    0xDEADBEEF0000007F,
    0xDEADBEEF00000080,
    0xDEADBEEF000000FF,
    0xDEADBEEF00007FFF,
    0xDEADBEEF00008000,
    0xDEADBEEF0000FFFF,
    0xDEADBEEF7FFFFFFF,
    0xDEADBEEF80000000,
    0xDEADBEEFFFFFFFFF,
    0x1234567800000000,
    0xFFFFFFFF00000000,
]
SHIFT_COUNTS_32 = [0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 63, 64, 255, 0xDEADBEEF0000001F]
SHIFT_COUNTS_64 = [0, 1, 2, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 255, 0xFFFFFFFFFFFFFFFF]
BITCOUNT_VALS_32 = [
    0,
    1,
    2,
    0x80,
    0x8000,
    0x7FFFFFFF,
    0x80000000,
    0xFFFFFFFF,
    0xDEADBEEF00000000,
    0xDEADBEEF80000000,
    0x0102030405060708,
    0x5555555555555555,
    0xAAAAAAAAAAAAAAAA,
]
BITCOUNT_VALS_64 = [
    0,
    1,
    2,
    0x80000000,
    0x100000000,
    0x7FFFFFFFFFFFFFFF,
    0x8000000000000000,
    0xFFFFFFFFFFFFFFFF,
    0x0102030405060708,
    0x8040201008040201,
    0x5555555555555555,
    0xAAAAAAAAAAAAAAAA,
    0x00FF00FF00FF00FF,
]

# First 4 NZCV nibbles (bit3=N, bit2=Z, bit1=C, bit0=V) exercise both True and False
# for every single one of the 14 invertible AArch64 condition codes (`eq`..`le`).
NZCV_ORDERED = [0, 6, 10, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15]


def select_nzcv_states(count: int) -> List[int]:
    """Return `count` (1..16) NZCV flag states ordered for maximal condition coverage."""
    n = max(1, min(16, count))
    return NZCV_ORDERED[:n]


def _width_pool(width: int) -> List[int]:
    if width == 8:
        return B8 + [0xDEADBEEF00000080, 0xDEADBEEF0000007F]
    if width == 16:
        return B16 + [0xDEADBEEF00008000, 0xDEADBEEF00007FFF]
    if width == 32:
        return B32 + DIRTY_U32
    return B64


def sample_values(rng: random.Random, count: int, kind: str = "general", width: int = 64) -> List[int]:
    """Return `count` seeded values prioritizing boundary/dirty-upper patterns for `(kind, width)`."""
    if kind == "bitcount":
        core = BITCOUNT_VALS_32 if width == 32 else BITCOUNT_VALS_64
    elif kind == "shift_count":
        core = SHIFT_COUNTS_32 if width == 32 else SHIFT_COUNTS_64
    elif kind == "extend":
        core = [
            0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF,
            0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
            0xDEADBEEF00000080, 0xDEADBEEF00008000, 0xDEADBEEF80000000,
            0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF,
        ]
    else:
        core = _width_pool(width)

    out: List[int] = list(core[:count])
    while len(out) < count:
        if rng.random() < 0.6:
            out.append(rng.choice(core))
        else:
            v = rng.getrandbits(64)
            if width == 32 and rng.random() < 0.5:
                v = (0xDEADBEEF << 32) | (v & 0xFFFFFFFF)
            out.append(v)
    return out


def sample_pairs(rng: random.Random, count: int, kind: str = "general", width: int = 64) -> List[Tuple[int, int]]:
    """Return `count` seeded `(a, b)` pairs covering edge cases for `(kind, width)`."""
    if kind == "div":
        if width == 32:
            core: List[Tuple[int, int]] = [
                (0x80000000, 0xFFFFFFFF),
                (0xDEADBEEF80000000, 0xDEADBEEFFFFFFFFF),
                (42, 0),
                (0, 0),
                (0xFFFFFFFF, 2),
                (0x80000000, 2),
                (0x7FFFFFFF, 0xFFFFFFFF),
                (7, 0xFFFFFFFD),
                (0, 1),
                (0x1234567800000064, 0xDEADBEEF0000000A),
            ]
        else:
            core = [
                (0x8000000000000000, 0xFFFFFFFFFFFFFFFF),
                (42, 0),
                (0, 0),
                (0xFFFFFFFFFFFFFFFF, 2),
                (0x8000000000000000, 2),
                (0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF),
                (7, 0xFFFFFFFFFFFFFFFD),
                (0, 1),
                (0x8000000000000000, 0x8000000000000000),
                (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF),
            ]
    elif kind == "shift":
        vals = sample_values(rng, max(count, 8), "general", width)
        cnts = sample_values(rng, max(count, 16), "shift_count", width)
        core = [(vals[i % len(vals)], cnts[i % len(cnts)]) for i in range(max(len(cnts), 10))]
    elif kind == "cmp":
        if width == 32:
            core = [
                (0, 0), (1, 1), (0, 1), (1, 0),
                (0x7FFFFFFF, 0x80000000), (0x80000000, 0x7FFFFFFF),
                (0xFFFFFFFF, 0), (0xFFFFFFFF, 1),
                (0xDEADBEEF00000005, 0x1234567800000005),
                (0xDEADBEEF80000000, 0x7FFFFFFF),
            ]
        else:
            core = [
                (0, 0), (1, 1), (0, 1), (1, 0),
                (0x7FFFFFFFFFFFFFFF, 0x8000000000000000),
                (0x8000000000000000, 0x7FFFFFFFFFFFFFFF),
                (0xFFFFFFFFFFFFFFFF, 0), (0xFFFFFFFFFFFFFFFF, 1),
                (0x8000000000000000, 0x8000000000000000),
                (0xFFFFFFFF, 0x100000000),
            ]
    elif kind == "extend":
        xs = sample_values(rng, max(count, 16), "general", width)
        ys = sample_values(rng, max(count, 16), "extend", width)
        core = list(zip(xs, ys))
    else:
        xs = sample_values(rng, max(count, 16), "general", width)
        ys = list(xs)
        rng.shuffle(ys)
        core = list(zip(xs, ys))

    out = list(core[:count])
    pool = _width_pool(width)
    while len(out) < count:
        a = rng.choice(pool) if rng.random() < 0.6 else rng.getrandbits(64)
        if kind == "div" and rng.random() < 0.2:
            b = rng.choice([0, 1, 2, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFF])
        elif kind == "shift":
            b = rng.choice(SHIFT_COUNTS_32 if width == 32 else SHIFT_COUNTS_64)
        else:
            b = rng.choice(pool) if rng.random() < 0.6 else rng.getrandbits(64)
        out.append((a, b))
    return out


def sample_triples(rng: random.Random, count: int, kind: str = "general", width: int = 64) -> List[Tuple[int, int, int]]:
    """Return `count` seeded `(a, b, c)` triples for 3-source ops (`madd`, `csel`, etc.)."""
    pairs = sample_pairs(rng, count, kind, width)
    cs = sample_values(rng, count, "general", width)
    rng.shuffle(cs)
    return [(a, b, c) for (a, b), c in zip(pairs, cs)]


# ---------------------------------------------------------------------------
# Harvest: emit leanqbe-arm64 programs into $OUT and classify lines
# ---------------------------------------------------------------------------

BRANCH_MNEMONICS = {"b", "bl", "blr", "br", "ret", "cbz", "cbnz", "tbz", "tbnz"}
MEM_MNEMONICS = {
    "ldr", "str", "ldur", "stur", "ldp", "stp", "ldpsw",
    "ldrb", "strb", "ldurb", "sturb", "ldrsb", "ldursb",
    "ldrh", "strh", "ldurh", "sturh", "ldrsh", "ldursh",
    "ldrsw", "ldursw",
}
MEM_WRITE_MNEMONICS = {"str", "stur", "stp", "strb", "sturb", "strh", "sturh"}


@dataclass(frozen=True)
class HarvestedCorpus:
    programs: Dict[str, List[str]]
    reg_lines: List[str]
    mem_lines: List[str]
    lit_lines: List[str]
    branch_lines: List[str]
    mnemonic_counts: Counter


def is_branch_line(line: str) -> bool:
    mn = line.split(None, 1)[0].lower()
    return mn in BRANCH_MNEMONICS or mn.startswith("b.")


def is_mem_line(line: str) -> bool:
    mn = line.split(None, 1)[0].lower()
    return "[" in line or mn in MEM_MNEMONICS


def is_lit_or_adr_line(line: str) -> bool:
    mn = line.split(None, 1)[0].lower()
    return mn in {"adr", "adrp"} or "=" in line or ":lo12:" in line or ":pg_hi21:" in line


def harvest_arm64(out_dir: Optional[Path] = None, binary: Path = LEANQBE_ARM64) -> HarvestedCorpus:
    """Emit all `leanqbe-arm64 --list` programs (writing `.s` only into `out_dir`) and classify."""
    if not binary.exists():
        raise FileNotFoundError(f"leanqbe-arm64 not found at {binary}")
    progs = subprocess.check_output([str(binary), "--list"], text=True, timeout=30).strip().splitlines()

    if out_dir is not None:
        hdir = Path(out_dir) / "harvest"
        hdir.mkdir(parents=True, exist_ok=True)
    else:
        hdir = None

    programs: Dict[str, List[str]] = {}
    reg_set: set[str] = set()
    mem_set: set[str] = set()
    lit_set: set[str] = set()
    br_set: set[str] = set()
    counts: Counter = Counter()

    for prog in progs:
        asm = subprocess.check_output([str(binary), prog], text=True, timeout=30)
        if hdir is not None:
            (hdir / f"{prog}.s").write_text(asm)
        prog_lines: List[str] = []
        for raw in asm.splitlines():
            line = raw.strip()
            if not line or line.startswith("//") or line.startswith("#") or line.startswith("/*"):
                continue
            if line.endswith(":") or line.startswith("."):
                continue
            prog_lines.append(line)
            mn = line.split(None, 1)[0].lower()
            counts[mn] += 1
            if is_branch_line(line):
                br_set.add(line)
            elif is_lit_or_adr_line(line):
                lit_set.add(line)
            elif is_mem_line(line):
                mem_set.add(line)
            else:
                reg_set.add(line)
        programs[prog] = prog_lines

    return HarvestedCorpus(
        programs=programs,
        reg_lines=sorted(reg_set),
        mem_lines=sorted(mem_set),
        lit_lines=sorted(lit_set),
        branch_lines=sorted(br_set),
        mnemonic_counts=counts,
    )


common = SimpleNamespace(
    REPO_ROOT=REPO_ROOT,
    BIN_ROOT=BIN_ROOT,
    BIN_DIR=BIN_DIR,
    KRAKEN_RUNNER_AARCH64=KRAKEN_RUNNER_AARCH64,
    LEANQBE_ARM64=LEANQBE_ARM64,
    load_arm64_harness=load_arm64_harness,
    assert_canary_arm64=assert_canary_arm64,
    run_kraken_batch=run_kraken_batch,
    run_hardware_arm64=run_hardware_arm64,
)

vectors = SimpleNamespace(
    B8=B8,
    B16=B16,
    B32=B32,
    B64=B64,
    DIRTY_U32=DIRTY_U32,
    SHIFT_COUNTS_32=SHIFT_COUNTS_32,
    SHIFT_COUNTS_64=SHIFT_COUNTS_64,
    BITCOUNT_VALS_32=BITCOUNT_VALS_32,
    BITCOUNT_VALS_64=BITCOUNT_VALS_64,
    NZCV_ORDERED=NZCV_ORDERED,
    select_nzcv_states=select_nzcv_states,
    sample_values=sample_values,
    sample_pairs=sample_pairs,
    sample_triples=sample_triples,
)

harvest = SimpleNamespace(
    HarvestedCorpus=HarvestedCorpus,
    BRANCH_MNEMONICS=BRANCH_MNEMONICS,
    MEM_MNEMONICS=MEM_MNEMONICS,
    MEM_WRITE_MNEMONICS=MEM_WRITE_MNEMONICS,
    is_branch_line=is_branch_line,
    is_mem_line=is_mem_line,
    is_lit_or_adr_line=is_lit_or_adr_line,
    harvest_arm64=harvest_arm64,
)
