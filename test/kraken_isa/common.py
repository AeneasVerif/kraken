"""Shared harness utilities for Kraken ISA validation (W1 x64, W2 arm64, W3 tier2)."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import importlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parents[2]
FALLBACK_BIN_ROOT = Path(os.environ.get("KISA_BIN_ROOT") or ROOT).resolve()
LLVM_CROSSTOOL_BIN = Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm/bin"
)


def find_tool(names: Sequence[str]) -> Optional[str]:
    """Locate a tool on PATH or in the google3 crosstool LLVM bin directory."""
    for name in names:
        hit = shutil.which(name)
        if hit:
            return hit
        if LLVM_CROSSTOOL_BIN.is_dir():
            cand = LLVM_CROSSTOOL_BIN / name
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)
    return None

CANARY_SEQS: Dict[str, List[str]] = {
    "x64": ["movq $5, %rax"],
    "arm64": ["movz x1, #5, lsl #0"],
}

_CANARY_VERIFIED: set[Tuple[str, str, str]] = set()


def _fallback_bin_root() -> Path:
    env_root = os.environ.get("KISA_BIN_ROOT")
    if env_root:
        return Path(env_root).resolve()
    return FALLBACK_BIN_ROOT


def resolve_bin_root(binary: str = "krakenrunner_x64") -> Path:
    """Return ROOT if ROOT/.lake/build/bin/<binary> exists, else $KISA_BIN_ROOT."""
    if (ROOT / ".lake/build/bin" / binary).exists():
        return ROOT
    fallback = _fallback_bin_root()
    if (fallback / ".lake/build/bin" / binary).exists():
        return fallback
    checked = [str(ROOT / ".lake/build/bin")]
    if fallback != ROOT:
        checked.append(str(fallback / ".lake/build/bin"))
    raise FileNotFoundError(f"Binary {binary!r} not found in {' or '.join(checked)}")


def _try_bin_root(binary: str = "krakenrunner_x64") -> Path:
    try:
        return resolve_bin_root(binary)
    except FileNotFoundError:
        return _fallback_bin_root()


BIN_ROOT = _try_bin_root("krakenrunner_x64")
BIN_DIR = BIN_ROOT / ".lake/build/bin"


def get_bin(name: str) -> Path:
    """Resolve a pre-built binary under .lake/build/bin/ in ROOT or $KISA_BIN_ROOT."""
    return resolve_bin_root(name) / ".lake/build/bin" / name


def _arch_subdir(arch: str) -> str:
    if arch == "x64":
        return "X64"
    if arch == "arm64":
        return "AArch64"
    raise ValueError(f"Unsupported arch {arch!r}; expected 'x64' or 'arm64'")


def load_kraken_modules(arch: str) -> Tuple[Any, Any]:
    """Import (asm_tests, fuzz) from Kraken/{Test,<Arch>/Test} and patch binary paths."""
    arch_dir = ROOT / "Kraken" / _arch_subdir(arch) / "Test"
    test_dir = ROOT / "Kraken" / "Test"

    for p in (str(arch_dir), str(test_dir)):
        if p in sys.path:
            sys.path.remove(p)
    sys.path.insert(0, str(test_dir))
    sys.path.insert(0, str(arch_dir))

    # Both X64 and AArch64 define `asm_tests`; reload if switching architectures.
    existing = sys.modules.get("asm_tests")
    if existing is not None:
        existing_file = Path(getattr(existing, "__file__", "")).resolve()
        if existing_file.parent != arch_dir.resolve():
            sys.modules.pop("asm_tests", None)

    asm_tests = importlib.import_module("asm_tests")
    fuzz = importlib.import_module("fuzz")

    if arch == "x64":
        asm_tests.KRAKEN_RUNNER = get_bin("krakenrunner_x64")
        asm_tests.ATT2INTEL = get_bin("att2intel")
    else:
        runner = get_bin("krakenrunner_aarch64")
        asm_tests.KRAKEN_RUNNER_AARCH64 = runner
        asm_tests.KRAKEN_RUNNER = runner

    return asm_tests, fuzz


def runner_for_arch(arch: str) -> Tuple[Path, Path]:
    """Return (runner_bin, runner_cwd) for the given architecture."""
    bin_name = "krakenrunner_x64" if arch == "x64" else "krakenrunner_aarch64"
    bin_root = resolve_bin_root(bin_name)
    return bin_root / ".lake/build/bin" / bin_name, bin_root


def assert_canary(
    arch: str,
    runner: Optional[Path] = None,
    cwd: Optional[Path] = None,
    force: bool = False,
) -> None:
    """Assert krakenrunner --batch works on a trivial canary sequence before any batch.

    Running krakenrunner_* without cwd=BIN_ROOT causes every sequence to be rejected and
    large batches to stall at ~10 GB RSS.
    """
    if arch not in CANARY_SEQS:
        raise ValueError(f"Unsupported arch {arch!r}")
    default_runner, default_cwd = runner_for_arch(arch)
    runner_path = Path(runner) if runner is not None else default_runner
    cwd_path = Path(cwd) if cwd is not None else default_cwd
    key = (arch, str(runner_path), str(cwd_path))
    if not force and key in _CANARY_VERIFIED:
        return

    res = subprocess.run(
        [str(runner_path), "--batch"],
        input=json.dumps(CANARY_SEQS[arch]).encode(),
        capture_output=True,
        check=True,
        timeout=60,
        cwd=cwd_path,
    )
    data = json.loads(res.stdout)
    if not (isinstance(data, list) and len(data) == 1 and data[0].get("ok") is True):
        raise AssertionError(
            f"Kraken canary failed for {arch} (runner={runner_path}, cwd={cwd_path}): {data!r}"
        )
    regs = data[0].get("state", {}).get("regs", {})
    expected_reg, expected_val = ("rax", 5) if arch == "x64" else ("x1", 5)
    if regs.get(expected_reg) != expected_val:
        raise AssertionError(f"Kraken canary state mismatch for {arch}: {data[0]!r}")
    _CANARY_VERIFIED.add(key)


def run_batch(
    arch: str,
    seqs: Sequence[str],
    chunk_size: int = 100,
    workers: int = 8,
    timeout_s: int = 1200,
    runner: Optional[Path] = None,
    cwd: Optional[Path] = None,
) -> List[Dict[str, Any]]:
    """Run straight-line instruction sequences through krakenrunner_<arch> --batch."""
    seq_list = list(seqs)
    if not seq_list:
        return []
    default_runner, default_cwd = runner_for_arch(arch)
    runner_path = Path(runner) if runner is not None else default_runner
    cwd_path = Path(cwd) if cwd is not None else default_cwd
    assert_canary(arch, runner=runner_path, cwd=cwd_path)

    chunks = [seq_list[i : i + chunk_size] for i in range(0, len(seq_list), chunk_size)]

    def _run_chunk(chunk: List[str]) -> List[Dict[str, Any]]:
        res = subprocess.run(
            [str(runner_path), "--batch"],
            input=json.dumps(chunk).encode(),
            capture_output=True,
            check=True,
            timeout=timeout_s,
            cwd=cwd_path,
        )
        return json.loads(res.stdout)

    if workers <= 1 or len(chunks) <= 1:
        out: List[Dict[str, Any]] = []
        for chunk in chunks:
            out.extend(_run_chunk(chunk))
        return out

    out = []
    with ThreadPoolExecutor(max_workers=min(workers, len(chunks))) as ex:
        for res in ex.map(_run_chunk, chunks):
            out.extend(res)
    return out


def run_hardware_batch(
    asm_tests: Any,
    fuzz: Any,
    seqs: Sequence[str],
    as_cmd: Sequence[str],
    ld_cmd: Sequence[str],
    emu_cmd: Sequence[str] = (),
    chunk_size: int = 500,
    workers: int = 4,
) -> List[Any]:
    """Assemble, link, and execute straight-line sequences via fuzz.run_hardware in chunks."""
    if not seqs:
        return []
    chunks = [list(seqs[i : i + chunk_size]) for i in range(0, len(seqs), chunk_size)]

    def _run_hw(chunk: List[str]) -> List[Any]:
        return fuzz.run_hardware(asm_tests, chunk, list(as_cmd), list(ld_cmd), list(emu_cmd))

    if workers <= 1 or len(chunks) <= 1:
        out: List[Any] = []
        for chunk in chunks:
            out.extend(_run_hw(chunk))
        return out

    out = []
    with ThreadPoolExecutor(max_workers=min(workers, len(chunks))) as ex:
        for res in ex.map(_run_hw, chunks):
            out.extend(res)
    return out


def make_out_dir(out_arg: Optional[str], prefix: str = "kisa.") -> Tuple[Path, bool]:
    """Return (out_dir, created_temp). Only cleans up if created_temp is True."""
    if out_arg:
        p = Path(out_arg)
        p.mkdir(parents=True, exist_ok=True)
        return p, False
    p = Path(tempfile.mkdtemp(prefix=prefix, dir=os.environ.get("TMPDIR", "/tmp")))
    return p, True


def write_repro(out_dir: Path, name: str, seq: str, header_comment: str = "") -> Path:
    """Write a minimal .S repro strictly under out_dir."""
    out_dir.mkdir(parents=True, exist_ok=True)
    safe = "".join(c if c.isalnum() or c in "._-" else "_" for c in name)
    path = out_dir / f"{safe}.S"
    lines = []
    if header_comment:
        for hline in header_comment.splitlines():
            lines.append(f"# {hline}")
    lines.append(seq.rstrip())
    path.write_text("\n".join(lines) + "\n")
    return path
