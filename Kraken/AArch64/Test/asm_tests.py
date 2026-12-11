#!/usr/bin/env python3
import random, struct, sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
from asm_common import (  # noqa: E402
    BIN_DIR, CLANG_CANDIDATES, Color, STACK_SIZE, TIMEOUT_SECONDS, build_qemu_fuzz_argparser,
    collect_asm_files, compare_execution_states, compile_asm_binary, ensure_binary_exists,
    find_elan_lld, find_tool, get_undefined_flags, ld_stack_flag, report_results_and_exit,
    run_kraken_runner, run_qemu_binary, run_qemu_fuzz_file, stack_section,
)

KRAKEN_RUNNER_AARCH64 = BIN_DIR / "krakenrunner_aarch64"
KRAKEN_RUNNER = KRAKEN_RUNNER_AARCH64

REGS = [f"x{i}" for i in range(31)] + ["sp"]
FLAG_MAP = {"n": 31, "z": 30, "c": 29, "v": 28}
STACK = 0xcafe200
STATE_BYTES = (len(REGS) + 1) * 8
STACK_SECTION = stack_section(STACK_SIZE)
LD_STACK = ld_stack_flag(STACK, STACK_SIZE)


def generate_random_regs(rng: random.Random) -> Dict[str, int]:
    return {r: STACK if r == "sp" else rng.randint(0, (1 << 64) - 1) for r in REGS}


def reset_state() -> str:
    zero_gprs = "\n    ".join(f"mov x{i}, #0" for i in range(31))
    return f"""
    ldr x0, ={STACK}
    mov sp, x0
    sub x0, x0, #{STACK_SIZE}
    mov x1, #-1
    mov x2, #{STACK_SIZE // 16}
1:  stp x1, x1, [x0], #16
    subs x2, x2, #1
    b.ne 1b
    msr nzcv, xzr
    {zero_gprs}
"""


def save_state(out: str) -> str:
    saves = [
        "msr tpidr_el0, x0", f"ldr x0, ={out}", "str x1, [x0, #8]",
        *[f"stp x{i}, x{i + 1}, [x0, #{i * 8}]" for i in range(2, 30, 2)],
        "str x30, [x0, #240]", "mrs x1, tpidr_el0", "str x1, [x0, #0]",
        "mov x1, sp", "mrs x2, nzcv", "stp x1, x2, [x0, #248]",
    ]
    return "\n    " + "\n    ".join(saves) + "\n"


def write_and_exit(buf: str, nbytes: int) -> str:
    return f"""
    mov x0, #1
    ldr x1, ={buf}
    ldr x2, ={nbytes}
    mov x8, #64
    svc #0
    mov x0, #0
    mov x8, #93
    svc #0
"""


def get_boilerplate(instruction_text: str) -> str:
    load_gprs = "\n    ".join(f"ldr x{i}, [x0, #{i * 8}]" for i in range(1, 31))
    return f"""
.bss
.align 8
_init_state: .space 248
_final_state: .space {STATE_BYTES}
{STACK_SECTION}

.text
.globl _start
_start:
{reset_state()}
    mov x0, #0
    ldr x1, =_init_state
    mov x2, #248
    mov x8, #63
    svc #0
    ldr x0, =_init_state
    {load_gprs}
    ldr x0, [x0, #0]

# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
{save_state("_final_state")}
{write_and_exit("_final_state", STATE_BYTES)}
"""


@dataclass
class ExecutionState:
    regs: Dict[str, int]
    flags: Dict[str, bool]


def parse_raw_state(raw_bytes: bytes) -> ExecutionState:
    unpacked = struct.unpack(f"<{len(REGS)}Q Q", raw_bytes)
    nzcv = unpacked[-1]
    return ExecutionState(
        regs=dict(zip(REGS, unpacked[:-1])),
        flags={name: bool(nzcv & (1 << bit)) for name, bit in FLAG_MAP.items()},
    )


def get_assembler() -> Optional[List[str]]:
    as_bin = find_tool(["aarch64-linux-gnu-as", "aarch64-none-elf-as"])
    if as_bin:
        return [as_bin]
    clang_bin = find_tool(CLANG_CANDIDATES)
    return [clang_bin, "--target=aarch64-linux-gnu", "-c"] if clang_bin else None


def get_linker() -> Optional[List[str]]:
    ld_bin = find_tool(["aarch64-linux-gnu-ld", "aarch64-none-elf-ld", "ld.lld", "lld"]) or find_elan_lld()
    return [ld_bin] if ld_bin else None


def compile_test_binary(asm_path: Path, tmp_dir: Path) -> Tuple[Optional[Path], Optional[str]]:
    return compile_asm_binary(asm_path, tmp_dir, get_assembler(), get_linker(), LD_STACK, get_boilerplate)


def run_real_aarch64_qemu(bin_file: Path, qemu_bin: str, init_regs: Dict[str, int]) -> Tuple[Optional[ExecutionState], Optional[str]]:
    raw_input = struct.pack("<31Q", *[init_regs[f"x{i}"] for i in range(31)])
    return run_qemu_binary(bin_file, qemu_bin, raw_input, parse_raw_state, "AArch64", TIMEOUT_SECONDS)


def run_kraken_aarch64(path: Path, init_regs: Dict[str, int], tmp_dir: Path) -> Tuple[Optional[ExecutionState], Optional[str]]:
    return run_kraken_runner(
        [KRAKEN_RUNNER_AARCH64], path, lambda d: ExecutionState(regs=d["regs"], flags=d["flags"]),
        init_regs=init_regs, tmp_dir=tmp_dir, timeout=TIMEOUT_SECONDS,
    )


def compare_states(real: ExecutionState, kraken: ExecutionState, undefined_flags: List[str]) -> List[str]:
    return compare_execution_states(real, kraken, REGS, tuple(FLAG_MAP), undefined_flags)


def test_file_fuzz(path: Path, iterations: int, base_seed: int) -> Tuple[bool, str]:
    return run_qemu_fuzz_file(
        path, iterations, base_seed, find_tool(["qemu-aarch64", "qemu-aarch64-static"]),
        "qemu-aarch64 not found.", compile_test_binary, generate_random_regs,
        run_real_aarch64_qemu, run_kraken_aarch64, compare_states, REGS, fixed_regs=("sp",),
    )


if __name__ == "__main__":
    args = build_qemu_fuzz_argparser("Kraken AArch64 Test & Fuzz Runner (QEMU vs Lean Semantics)").parse_args()
    ensure_binary_exists(KRAKEN_RUNNER_AARCH64, "Kraken AArch64 runner", "krakenrunner_aarch64")
    files = collect_asm_files(args.target)
    if args.fuzz > 1:
        print(f"{Color.BOLD}Running AArch64 Tests (Fuzz iterations: {args.fuzz}, Seed: {args.seed}){Color.RESET}\n")
    errors = [(f.name, rep) for i, f in enumerate(files) for ok, rep in [test_file_fuzz(f, args.fuzz, args.seed + i * 1000)] if not ok]
    report_results_and_exit(len(files), errors)
