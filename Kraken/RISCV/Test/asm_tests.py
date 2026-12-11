#!/usr/bin/env python3
import random, struct, sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
from asm_common import (  # noqa: E402
    BIN_DIR, CLANG_CANDIDATES, Color, STACK_SIZE, TIMEOUT_SECONDS, build_qemu_fuzz_argparser,
    collect_asm_files, compare_execution_states, compile_asm_binary, ensure_binary_exists,
    find_elan_lld, find_tool, has_requires_tag, ld_stack_flag, report_results_and_exit,
    run_kraken_runner, run_qemu_binary, run_qemu_fuzz_file, stack_section,
)

KRAKEN_RUNNER_RISCV = BIN_DIR / "krakenrunner_riscv"
KRAKEN_RUNNER = KRAKEN_RUNNER_RISCV

REGS = [f"x{i}" for i in range(32)]
STACK = 0xcafe200
STATE_BYTES = len(REGS) * 8
STACK_SECTION = stack_section(STACK_SIZE)
LD_STACK = ld_stack_flag(STACK, STACK_SIZE)


def word_bytes(rv32: bool = False) -> int:
    return 4 if rv32 else 8


def state_bytes(rv32: bool = False) -> int:
    return len(REGS) * word_bytes(rv32)


def generate_random_regs(rng: random.Random, rv32: bool = False) -> Dict[str, int]:
    bits = 32 if rv32 else 64
    return {r: 0 if r == "x0" else (STACK if r == "x2" else rng.randint(0, (1 << bits) - 1)) for r in REGS}


def reset_state(rv32: bool = False) -> str:
    wb, store_op = word_bytes(rv32), ("sw" if rv32 else "sd")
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
    wb, store_op = word_bytes(rv32), ("sw" if rv32 else "sd")
    to_fp, from_fp = ("fmv.w.x", "fmv.x.w") if rv32 else ("fmv.d.x", "fmv.x.d")
    if " + " in out:
        base, off_str = out.split(" + ", 1)
        off_val = off_str.strip()
        addr_setup = [f"lla x1, {base.strip()}"] if off_val == "0" else [f"lla x1, {base.strip()}", f"li x2, {off_val}", "add x1, x1, x2"]
    else:
        addr_setup = [f"lla x1, {out.strip()}"]
    saves = [
        f"{to_fp} f0, x1", f"{to_fp} f1, x2", *addr_setup, f"{store_op} x0, 0(x1)",
        *[f"{store_op} x{i}, {i * wb}(x1)" for i in range(3, 32)],
        f"{from_fp} x2, f0", f"{store_op} x2, {wb}(x1)", f"{from_fp} x2, f1", f"{store_op} x2, {2 * wb}(x1)",
    ]
    return "\n    " + "\n    ".join(saves) + "\n"


def write_and_exit(buf: str, nbytes: int) -> str:
    return f"""
    li a0, 1
    lla a1, {buf}
    li a2, {nbytes}
    li a7, 64
    ecall
    li a0, 0
    li a7, 93
    ecall
"""


def get_boilerplate(instruction_text: str, rv32: bool = False) -> str:
    wb, nbytes, load_op = word_bytes(rv32), state_bytes(rv32), ("lw" if rv32 else "ld")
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
    li a0, 0
    lla a1, _init_state
    li a2, {nbytes}
    li a7, 63
    ecall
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
    return ExecutionState(regs=dict(zip(REGS, struct.unpack(f"<{len(REGS)}{'I' if rv32 else 'Q'}", raw_bytes))))


def get_assembler(rv32: bool = False) -> Optional[List[str]]:
    march, mabi, target = ("rv32g", "ilp32d", "riscv32-linux-gnu") if rv32 else ("rv64g", "lp64d", "riscv64-linux-gnu")
    as_cands = (
        ["riscv32-linux-gnu-as", "riscv32-unknown-elf-as", "riscv64-linux-gnu-as", "riscv64-unknown-elf-as"]
        if rv32 else ["riscv64-linux-gnu-as", "riscv64-unknown-elf-as", "riscv64-none-elf-as"]
    )
    if as_bin := find_tool(as_cands):
        return [as_bin, f"-march={march}", f"-mabi={mabi}"]
    if clang_bin := find_tool(CLANG_CANDIDATES):
        return [clang_bin, f"--target={target}", f"-march={march}", f"-mabi={mabi}", "-x", "assembler", "-c"]
    return None


def get_linker(rv32: bool = False) -> Optional[List[str]]:
    emul = "elf32lriscv" if rv32 else "elf64lriscv"
    ld_cands = (
        ["riscv32-linux-gnu-ld", "riscv32-unknown-elf-ld", "riscv64-linux-gnu-ld", "riscv64-unknown-elf-ld", "ld.lld", "lld"]
        if rv32 else ["riscv64-linux-gnu-ld", "riscv64-unknown-elf-ld", "riscv64-none-elf-ld", "ld.lld", "lld"]
    )
    ld_bin = find_tool(ld_cands) or find_elan_lld()
    return [ld_bin, "-m", emul] if ld_bin else None


def get_qemu(rv32: bool = False) -> Optional[str]:
    return find_tool(["qemu-riscv32", "qemu-riscv32-static"] if rv32 else ["qemu-riscv64", "qemu-riscv64-static"])


def compile_test_binary(asm_path: Path, tmp_dir: Path, rv32: bool = False) -> Tuple[Optional[Path], Optional[str]]:
    return compile_asm_binary(
        asm_path, tmp_dir, get_assembler(rv32=rv32), get_linker(rv32=rv32), LD_STACK,
        lambda src: get_boilerplate(src, rv32=rv32), missing_msg="Missing RISC-V assembler or linker tools.",
    )


def run_real_riscv_qemu(bin_file: Path, qemu_bin: str, init_regs: Dict[str, int], rv32: bool = False) -> Tuple[Optional[ExecutionState], Optional[str]]:
    raw_input = struct.pack(f"<{len(REGS)}{'I' if rv32 else 'Q'}", *[init_regs[r] for r in REGS])
    return run_qemu_binary(bin_file, qemu_bin, raw_input, lambda out: parse_raw_state(out, rv32=rv32), "RISC-V", TIMEOUT_SECONDS)


def run_kraken_riscv(path: Path, init_regs: Dict[str, int], tmp_dir: Path, rv32: bool = False) -> Tuple[Optional[ExecutionState], Optional[str]]:
    prefix = [KRAKEN_RUNNER_RISCV, "--rv32"] if rv32 else [KRAKEN_RUNNER_RISCV]
    return run_kraken_runner(prefix, path, lambda d: ExecutionState(regs=d["regs"]), init_regs=init_regs, tmp_dir=tmp_dir, timeout=TIMEOUT_SECONDS)


def compare_states(real: ExecutionState, kraken: ExecutionState, _undefined_flags: Optional[List[str]] = None) -> List[str]:
    return compare_execution_states(real, kraken, REGS)


def requires_rv64(path: Path) -> bool:
    return has_requires_tag(path, "rv64")


def test_file_fuzz(path: Path, iterations: int, base_seed: int, rv32: bool = False) -> Tuple[bool, str]:
    return run_qemu_fuzz_file(
        path, iterations, base_seed, get_qemu(rv32=rv32), f"{'qemu-riscv32' if rv32 else 'qemu-riscv64'} not found.",
        lambda p, td: compile_test_binary(p, td, rv32=rv32), lambda rng: generate_random_regs(rng, rv32=rv32),
        lambda bf, qb, ir: run_real_riscv_qemu(bf, qb, ir, rv32=rv32),
        lambda p, ir, td: run_kraken_riscv(p, ir, td, rv32=rv32), compare_states, REGS, fixed_regs=("x0", "x2"),
    )


if __name__ == "__main__":
    parser = build_qemu_fuzz_argparser("Kraken RISC-V Test & Fuzz Runner (QEMU vs Lean Semantics)")
    parser.add_argument("--rv32", action="store_true", help="Run tests in RV32IM mode instead of RV64IM")
    args = parser.parse_args()
    ensure_binary_exists(KRAKEN_RUNNER_RISCV, "Kraken RISC-V runner", "krakenrunner_riscv")
    files = collect_asm_files(args.target)
    if args.fuzz > 1:
        print(f"{Color.BOLD}Running RISC-V ({'RV32IM' if args.rv32 else 'RV64IM'}) Tests (Fuzz iterations: {args.fuzz}, Seed: {args.seed}){Color.RESET}\n")
    errors, skipped = [], 0
    for idx, f in enumerate(files):
        if args.rv32 and requires_rv64(f):
            print(f"{f.name:50} [{Color.CYAN}SKIP (requires rv64){Color.RESET}]")
            skipped += 1
            continue
        ok, rep = test_file_fuzz(f, args.fuzz, args.seed + idx * 1000, rv32=args.rv32)
        if not ok:
            errors.append((f.name, rep))
    report_results_and_exit(len(files) - skipped, errors, skipped=skipped)
