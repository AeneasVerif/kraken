#!/usr/bin/env python3
import argparse
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

BIN_DIR = Path(__file__).resolve().parent.parent.parent.parent / ".lake/build/bin"
KRAKEN_RUNNER_RISCV = BIN_DIR / "krakenrunner_riscv"
KRAKEN_RUNNER = KRAKEN_RUNNER_RISCV

REGS = [f"x{i}" for i in range(32)]
TIMEOUT_SECONDS = 50
# Kraken's initial sp (x2) and its stack mapping [STACK - STACK_SIZE, STACK), filled with 0xff
# (`stackLocation` in KrakenRunnerRISCV.lean; `stackSize` and `initStack` in Kraken/Fuzzer.lean).
STACK = 0xcafe200
STACK_SIZE = 800
STATE_BYTES = len(REGS) * 8  # Default RV64 state size (used by Kraken/Test/fuzz.py)
STACK_SECTION = f""".section .stack, "aw", @nobits
.space {STACK_SIZE}"""
LD_STACK = f"--section-start=.stack={STACK - STACK_SIZE:#x}"


class Color:
    GREEN = "\033[92m"
    RED = "\033[91m"
    CYAN = "\033[96m"
    BOLD = "\033[1m"
    RESET = "\033[0m"


def word_bytes(rv32: bool = False) -> int:
    return 4 if rv32 else 8


def state_bytes(rv32: bool = False) -> int:
    return len(REGS) * word_bytes(rv32)


def generate_random_regs(rng: random.Random, rv32: bool = False) -> Dict[str, int]:
    bits = 32 if rv32 else 64
    init_regs = {}
    for r in REGS:
        if r == "x0":
            init_regs[r] = 0
        elif r == "x2":
            init_regs[r] = STACK
        else:
            init_regs[r] = rng.randint(0, (1 << bits) - 1)
    return init_regs


def reset_state(rv32: bool = False) -> str:
    """Assembly that sets up Kraken's initial state (`initData` in KrakenRunnerRISCV.lean):
    x2 (sp) = STACK, the stack filled with 0xff, and all other GPRs zero."""
    wb = word_bytes(rv32)
    store_op = "sw" if rv32 else "sd"
    zero_gprs = "\n    ".join(f"li x{i}, 0" for i in range(1, 32) if i != 2)
    return f"""
    .option norvc
    .option norelax
    li x2, {STACK}
    addi x5, x2, -{STACK_SIZE}
    li x6, -1
    li x7, {STACK_SIZE // wb}
1:  {store_op} x6, 0(x5)
    addi x5, x5, {wb}
    addi x7, x7, -1
    bne x7, x0, 1b
    {zero_gprs}
"""


def save_state(out: str, rv32: bool = False) -> str:
    """Assembly that stores the machine state (x0..x31) at `out`, in the layout
    `parse_raw_state` reads. Stashes x1 and x2 in f0/f1 so all 31 mutable GPRs
    are saved without clobbering any register value."""
    wb = word_bytes(rv32)
    store_op = "sw" if rv32 else "sd"
    to_fp = "fmv.w.x" if rv32 else "fmv.d.x"
    from_fp = "fmv.x.w" if rv32 else "fmv.x.d"

    if " + " in out:
        base, off_str = out.split(" + ", 1)
        off_val = off_str.strip()
        if off_val == "0":
            addr_setup = [f"lla x1, {base.strip()}"]
        else:
            addr_setup = [
                f"lla x1, {base.strip()}",
                f"li x2, {off_val}",
                "add x1, x1, x2",
            ]
    else:
        addr_setup = [f"lla x1, {out.strip()}"]

    saves = (
        [
            f"{to_fp} f0, x1",
            f"{to_fp} f1, x2",
        ]
        + addr_setup
        + [f"{store_op} x0, 0(x1)"]
        + [f"{store_op} x{i}, {i * wb}(x1)" for i in range(3, 32)]
        + [
            f"{from_fp} x2, f0",
            f"{store_op} x2, {wb}(x1)",
            f"{from_fp} x2, f1",
            f"{store_op} x2, {2 * wb}(x1)",
        ]
    )
    return "\n    " + "\n    ".join(saves) + "\n"


def write_and_exit(buf: str, nbytes: int) -> str:
    """Assembly that writes the `nbytes` bytes at label `buf` to stdout, then exits with status 0."""
    return f"""
    li a0, 1            # stdout (fd 1)
    lla a1, {buf}
    li a2, {nbytes}
    li a7, 64           # __NR_write on Linux RISC-V
    ecall
    li a0, 0
    li a7, 93           # __NR_exit on Linux RISC-V
    ecall
"""


def get_boilerplate(instruction_text: str, rv32: bool = False) -> str:
    wb = word_bytes(rv32)
    nbytes = state_bytes(rv32)
    load_op = "lw" if rv32 else "ld"
    load_gprs = "\n    ".join(f"{load_op} x{i}, {i * wb}(x1)" for i in range(2, 32))
    return f"""
.bss
.balign 8
_init_state: .space {nbytes}
_final_state: .space {nbytes}
{STACK_SECTION}

.text
.option norvc
.option norelax
.globl _start
_start:
{reset_state(rv32=rv32)}
    # Read {nbytes} bytes (32 x {wb} bytes) of initial register values from stdin
    li a0, 0            # stdin (fd 0)
    lla a1, _init_state
    li a2, {nbytes}
    li a7, 63           # __NR_read on Linux RISC-V
    ecall

    # Load initial register values into x2..x31, then x1 (x0 is hardwired to zero)
    lla x1, _init_state
    {load_gprs}
    {load_op} x1, {wb}(x1)

# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
{save_state("_final_state", rv32=rv32)}
{write_and_exit("_final_state", nbytes)}
"""


@dataclass
class ExecutionState:
    regs: Dict[str, int]
    flags: Optional[Dict[str, bool]] = None


def parse_raw_state(raw_bytes: bytes, rv32: bool = False) -> ExecutionState:
    expected = state_bytes(rv32)
    if len(raw_bytes) != expected:
        raise ValueError(f"Expected {expected} bytes from QEMU, got {len(raw_bytes)}")
    fmt = f"<{len(REGS)}{'I' if rv32 else 'Q'}"
    unpacked = struct.unpack(fmt, raw_bytes)
    return ExecutionState(regs=dict(zip(REGS, unpacked)))


def find_tool(names: List[str]) -> Optional[str]:
    for name in names:
        path = shutil.which(name)
        if path:
            return path
    return None


def find_elan_lld() -> Optional[str]:
    elan_dir = Path.home() / ".elan"
    if elan_dir.exists():
        for lld_path in elan_dir.rglob("ld.lld"):
            if lld_path.is_file() and os.access(lld_path, os.X_OK):
                return str(lld_path)
    return None


def get_assembler(rv32: bool = False) -> Optional[List[str]]:
    march = "rv32g" if rv32 else "rv64g"
    mabi = "ilp32d" if rv32 else "lp64d"
    target = "riscv32-linux-gnu" if rv32 else "riscv64-linux-gnu"
    as_candidates = (
        ["riscv32-linux-gnu-as", "riscv32-unknown-elf-as", "riscv64-linux-gnu-as", "riscv64-unknown-elf-as"]
        if rv32
        else ["riscv64-linux-gnu-as", "riscv64-unknown-elf-as", "riscv64-none-elf-as"]
    )
    as_bin = find_tool(as_candidates)
    if as_bin:
        return [as_bin, f"-march={march}", f"-mabi={mabi}"]
    clang_bin = find_tool(["clang", "clang-19", "clang-18", "clang-17", "clang-16"])
    if clang_bin:
        return [clang_bin, f"--target={target}", f"-march={march}", f"-mabi={mabi}", "-x", "assembler", "-c"]
    return None


def get_linker(rv32: bool = False) -> Optional[List[str]]:
    emul = "elf32lriscv" if rv32 else "elf64lriscv"
    ld_candidates = (
        ["riscv32-linux-gnu-ld", "riscv32-unknown-elf-ld", "riscv64-linux-gnu-ld", "riscv64-unknown-elf-ld", "ld.lld", "lld"]
        if rv32
        else ["riscv64-linux-gnu-ld", "riscv64-unknown-elf-ld", "riscv64-none-elf-ld", "ld.lld", "lld"]
    )
    ld_bin = find_tool(ld_candidates)
    if ld_bin:
        return [ld_bin, "-m", emul]
    elan_lld = find_elan_lld()
    if elan_lld:
        return [elan_lld, "-m", emul]
    return None


def get_qemu(rv32: bool = False) -> Optional[str]:
    if rv32:
        return find_tool(["qemu-riscv32", "qemu-riscv32-static"])
    return find_tool(["qemu-riscv64", "qemu-riscv64-static"])


def compile_test_binary(asm_path: Path, tmp_dir: Path, rv32: bool = False) -> Tuple[Optional[Path], Optional[str]]:
    as_cmd = get_assembler(rv32=rv32)
    ld_cmd = get_linker(rv32=rv32)

    if not as_cmd or not ld_cmd:
        return None, "Missing RISC-V assembler or linker tools."

    s_file = tmp_dir / asm_path.name
    obj_file = tmp_dir / f"{asm_path.stem}.o"
    bin_file = tmp_dir / f"{asm_path.stem}.bin"

    full_source = get_boilerplate(asm_path.read_text(), rv32=rv32)
    s_file.write_text(full_source)

    try:
        subprocess.run(as_cmd + ["-o", str(obj_file), str(s_file)], check=True, capture_output=True)
        subprocess.run(ld_cmd + [LD_STACK, "-o", str(bin_file), str(obj_file)], check=True, capture_output=True)
        return bin_file, None
    except subprocess.CalledProcessError as e:
        err = (e.stderr or b"").decode(errors="replace").replace(str(tmp_dir), "...").strip()
        prologue_len = full_source.split("# --- Test Code Start ---")[0].count("\n") + 1
        line_nr_adjusted_err = re.sub(r":(\d+):", lambda m: f":{int(m.group(1)) - prologue_len}:", err)
        return None, f"Compilation Error ({e.cmd[0]}):\n{line_nr_adjusted_err}"


def run_real_riscv_qemu(
    bin_file: Path,
    qemu_bin: str,
    init_regs: Dict[str, int],
    rv32: bool = False,
) -> Tuple[Optional[ExecutionState], Optional[str]]:
    fmt = f"<{len(REGS)}{'I' if rv32 else 'Q'}"
    raw_input = struct.pack(fmt, *[init_regs[r] for r in REGS])
    try:
        res = subprocess.run(
            [qemu_bin, str(bin_file)],
            input=raw_input,
            check=True,
            capture_output=True,
            timeout=TIMEOUT_SECONDS,
        )
        return parse_raw_state(res.stdout, rv32=rv32), None
    except subprocess.CalledProcessError as e:
        err = (e.stderr or b"").decode(errors="replace").strip()
        return None, f"QEMU RISC-V Error ({e.cmd[0]}):\n{err}"
    except subprocess.TimeoutExpired as e:
        err = (e.stderr or b"").decode(errors="replace").strip()
        return None, f"QEMU RISC-V Timeout: {e}\nStderr:\n{err}"
    except Exception as e:
        return None, f"QEMU RISC-V Error: {e}"


def run_kraken_riscv(
    path: Path,
    init_regs: Dict[str, int],
    tmp_dir: Path,
    rv32: bool = False,
) -> Tuple[Optional[ExecutionState], Optional[str]]:
    tmp_json = tmp_dir / f"init_{random.randint(0, 1000000)}.json"
    tmp_json.write_text(json.dumps(init_regs))

    cmd = [str(KRAKEN_RUNNER_RISCV)]
    if rv32:
        cmd.append("--rv32")
    cmd += [str(path), str(tmp_json)]

    try:
        res = subprocess.run(cmd, capture_output=True, check=True, timeout=TIMEOUT_SECONDS)
        data = json.loads(res.stdout)
        return ExecutionState(regs=data["regs"]), None
    except subprocess.CalledProcessError as e:
        return None, f"Kraken Error:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except subprocess.TimeoutExpired as e:
        return None, f"Kraken Error: {e}\nStderr:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except Exception as e:
        return None, f"Kraken Error: {e}"
    finally:
        if tmp_json.exists():
            tmp_json.unlink()


def compare_states(
    real: ExecutionState,
    kraken: ExecutionState,
    _undefined_flags: Optional[List[str]] = None,
) -> List[str]:
    diffs = []
    for r in REGS:
        rv = real.regs[r]
        kv = kraken.regs.get(r, 0) if r == "x0" else kraken.regs[r]
        if rv != kv:
            diffs.append(f"{r}: QEMU={rv:#x} ({rv}), kraken={kv:#x} ({kv})")
    return diffs


def requires_rv64(path: Path) -> bool:
    return "# Requires: rv64" in path.read_text().splitlines()


def test_file_fuzz(path: Path, iterations: int, base_seed: int, rv32: bool = False) -> Tuple[bool, str]:
    qemu_bin = get_qemu(rv32=rv32)
    if not qemu_bin:
        expected_qemu = "qemu-riscv32" if rv32 else "qemu-riscv64"
        return False, f"{expected_qemu} not found."

    with tempfile.TemporaryDirectory() as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        bin_file, compile_err = compile_test_binary(path, tmp_dir, rv32=rv32)
        if compile_err:
            print(f"{path.name:50} [{Color.RED}COMPILE ERROR{Color.RESET}]")
            return False, compile_err

        rng = random.Random(base_seed)

        start_time = time.time()
        for iter_idx in range(1, iterations + 1):
            init_regs = generate_random_regs(rng, rv32=rv32)

            real, real_err = run_real_riscv_qemu(bin_file, qemu_bin, init_regs, rv32=rv32)
            kraken, kraken_err = run_kraken_riscv(path, init_regs, tmp_dir, rv32=rv32)

            if real_err or kraken_err:
                if iterations == 1:
                    print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
                else:
                    print(f"\r{path.name:50} [{Color.RED}FAIL at iter {iter_idx}/{iterations}{Color.RESET}]")
                return False, f"Iteration {iter_idx} error:\n" + (real_err or kraken_err)

            diffs = compare_states(real, kraken)
            if diffs:
                if iterations == 1:
                    print(f"{path.name:50} [{Color.RED}FAIL{Color.RESET}]")
                else:
                    print(f"\r{path.name:50} [{Color.RED}MISMATCH at iter {iter_idx}/{iterations}{Color.RESET}]")
                report = [f"Fuzz failure at iteration {iter_idx}/{iterations}:"]
                report.append("Initial registers:")
                for r in REGS:
                    if r not in ("x0", "x2") and init_regs[r] != 0:
                        report.append(f"  {r}: {init_regs[r]:#x} ({init_regs[r]})")
                report.append("\nDifferences:")
                report.extend(f"  {d}" for d in diffs)
                return False, "\n".join(report)

            if iterations > 1:
                if iter_idx % 10 == 0 or iter_idx == iterations:
                    elapsed = time.time() - start_time
                    rate = iter_idx / elapsed if elapsed > 0 else 0
                    sys.stdout.write(
                        f"\r{path.name:50} [{Color.GREEN}FUZZING {iter_idx}/{iterations}{Color.RESET} ({rate:.1f} iters/s)]"
                    )
                    sys.stdout.flush()

        if iterations == 1:
            print(f"{path.name:50} [{Color.GREEN}PASS{Color.RESET}]")
        else:
            print()
        return True, ""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Kraken RISC-V Test & Fuzz Runner (QEMU vs Lean Semantics)")
    parser.add_argument("target", type=str, help="Target assembly file (.S) or directory containing test files")
    parser.add_argument(
        "--fuzz",
        type=int,
        default=1,
        help="Number of fuzz iterations with random initial registers (default: 1)",
    )
    parser.add_argument("--seed", type=int, default=42, help="Base random seed for fuzzing (default: 42)")
    parser.add_argument(
        "--rv32",
        action="store_true",
        help="Run tests in RV32IM mode (qemu-riscv32, 32-bit registers) instead of RV64IM",
    )

    args = parser.parse_args()

    if not KRAKEN_RUNNER_RISCV.exists():
        print(f"{Color.RED}Error: Kraken RISC-V runner not found at {KRAKEN_RUNNER_RISCV}{Color.RESET}")
        print("\nTo build it, run the following from the project root:")
        print(f"  {Color.GREEN}lake build krakenrunner_riscv{Color.RESET}\n")
        sys.exit(1)

    target_path = Path(args.target).resolve()
    files = sorted(target_path.rglob("*.S")) if target_path.is_dir() else ([target_path] if target_path.exists() else [])

    if not files:
        print(f"Error: No .S files found at {target_path}")
        sys.exit(1)

    arch_label = "RV32IM" if args.rv32 else "RV64IM"
    if args.fuzz > 1:
        print(
            f"{Color.BOLD}Running RISC-V ({arch_label}) Tests "
            f"(Fuzz iterations: {args.fuzz}, Seed: {args.seed}){Color.RESET}\n"
        )

    errors = []
    skipped = 0
    for idx, f in enumerate(files):
        if args.rv32 and requires_rv64(f):
            print(f"{f.name:50} [{Color.CYAN}SKIP (requires rv64){Color.RESET}]")
            skipped += 1
            continue
        file_seed = args.seed + idx * 1000
        success, report = test_file_fuzz(f, args.fuzz, file_seed, rv32=args.rv32)
        if not success:
            errors.append((f.name, report))

    ran = len(files) - skipped
    skip_note = f" ({skipped} skipped)" if skipped else ""
    print(f"\n{Color.BOLD}{'=' * 60}{Color.RESET}")
    print(f"Result: {ran - len(errors)}/{ran} passed{skip_note}")
    print(f"{Color.BOLD}{'=' * 60}{Color.RESET}")

    if errors:
        print(f"\n{Color.RED}Failures:{Color.RESET}")
        for name, report in errors:
            indented = "\n".join(f"    {line}" for line in report.splitlines())
            print(f"\n  {Color.BOLD}{name}{Color.RESET}:\n{indented}")
        sys.exit(1)
    sys.exit(0)
