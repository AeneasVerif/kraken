#!/usr/bin/env python3
import argparse, difflib, platform, shutil, struct, subprocess, sys, tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Test"))
from asm_common import (  # noqa: E402
    BIN_DIR, Color, PROJECT_DIR, STACK_SIZE, TIMEOUT_SECONDS,
    collect_asm_files, colorize_unified_diff, compare_execution_states, compile_asm_binary,
    ensure_binary_exists, get_undefined_flags, ld_stack_flag,
    report_results_and_exit, run_kraken_runner, stack_section,
)

KRAKEN_RUNNER = BIN_DIR / "krakenrunner_x64"
ATT2INTEL = BIN_DIR / "att2intel"
SDE_RUNNER = shutil.which(str(PROJECT_DIR / "tool/sde/sde64")) or shutil.which("sde64")
NATIVE_X64 = platform.system() == "Linux" and platform.machine().lower() in ("x86_64", "amd64")

REGS = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
]
ZMMS = [f"zmm{i}" for i in range(32)]
CPU_FLAGS = set(Path("/proc/cpuinfo").read_text().split()) if NATIVE_X64 else set()
HAS_AVX512 = "avx512f" in CPU_FLAGS
HAS_AVX512BW = "avx512bw" in CPU_FLAGS
HAS_AVX512VBMI = "avx512vbmi" in CPU_FLAGS
HAS_VPCLMULQDQ = "vpclmulqdq" in CPU_FLAGS
REQUIRED_FEATURES = ("avx512f", "avx512bw", "avx512vbmi", "vpclmulqdq")
VECTOR_BYTES = 64
FLAG_MAP = {"cf": 0, "pf": 2, "af": 4, "zf": 6, "sf": 7, "df": 10, "of": 11}
STACK = 0x7ffecafee200
VECTOR_BASE = (len(REGS) + 1) * 8
STATE_BYTES = VECTOR_BASE + VECTOR_BYTES * len(ZMMS)
STACK_SECTION = stack_section(STACK_SIZE)
LD_STACK = ld_stack_flag(STACK, STACK_SIZE)


def if_avx512(then_insns: Sequence[str], else_insns: Sequence[str] = ()) -> List[str]:
    guard = [
        "xorl %eax, %eax", "cpuid", "cmpl $7, %eax", "jb 1f",
        "movl $1, %eax", "cpuid", "btl $27, %ecx", "jnc 1f",
        "xorl %ecx, %ecx", "xgetbv", "andl $0xe6, %eax", "cmpl $0xe6, %eax", "jne 1f",
        "movl $7, %eax", "xorl %ecx, %ecx", "cpuid", "btl $16, %ebx", "jnc 1f",
    ]
    return [*guard, *then_insns, "1:"] if not else_insns else [*guard, *then_insns, "jmp 2f", "1:", *else_insns, "2:"]


def reset_state() -> str:
    insns = [
        "vzeroall",
        *if_avx512([f"vpxord %zmm{i}, %zmm{i}, %zmm{i}" for i in range(16, 32)]),
        f"movq ${STACK}, %rsp", "pushq $0", "popfq",
        f"leaq -{STACK_SIZE}(%rsp), %rdi", "movb $0xff, %al", f"movq ${STACK_SIZE}, %rcx", "rep stosb",
        *[f"movq $0, %{r}" for r in REGS if r != "rsp"],
    ]
    return "\n    " + "\n    ".join(insns) + "\n"


def save_state(out: str) -> str:
    insns = [
        *[f"movq %{r}, {out} + {i * 8}(%rip)" for i, r in enumerate(REGS)],
        f"movq ${STACK}, %rsp", "pushfq", "popq %rax", f"movq %rax, {out} + {len(REGS) * 8}(%rip)",
        *if_avx512(
            [f"vmovups %zmm{i}, {out} + {VECTOR_BASE + i * VECTOR_BYTES}(%rip)" for i in range(32)],
            [f"vmovups %ymm{i}, {out} + {VECTOR_BASE + i * VECTOR_BYTES}(%rip)" for i in range(16)],
        ),
    ]
    return "\n    " + "\n    ".join(insns) + "\n"


def write_and_exit(buf: str, nbytes: int) -> str:
    return f"""
    movq $1, %rax
    movq $1, %rdi
    leaq {buf}(%rip), %rsi
    movq ${nbytes}, %rdx
    syscall
    movq $60, %rax
    xorq %rdi, %rdi
    syscall
"""


def get_boilerplate(instruction_text: str) -> str:
    return f"""
.bss
_final_state: .space {STATE_BYTES}
{STACK_SECTION}
.text
.globl _start
_start:
{reset_state()}
# --- Test Code Start ---
{instruction_text}
# --- Test Code End ---
{save_state("_final_state")}
{write_and_exit("_final_state", STATE_BYTES)}"""


@dataclass
class ExecutionState:
    regs: Dict[str, int]
    zmms: Dict[str, str]
    flags: Dict[str, bool]


def parse_raw_state(raw_bytes: bytes) -> ExecutionState:
    unpacked = struct.unpack(f"<{len(REGS)}Q Q" + f"{VECTOR_BYTES}s" * len(ZMMS), raw_bytes)
    rflags = unpacked[len(REGS)]
    vector_values = [f"{int.from_bytes(c, byteorder='little'):x}" for c in unpacked[len(REGS) + 1:]]
    return ExecutionState(
        regs=dict(zip(REGS, unpacked[:len(REGS)])),
        zmms=dict(zip(ZMMS, vector_values)),
        flags={name: bool(rflags & (1 << bit)) for name, bit in FLAG_MAP.items()},
    )


class AssembleAndLinkError(Exception):
    pass


def assemble_and_link(asm_path: Path, tmp: Path) -> Path:
    bin_file, err = compile_asm_binary(
        asm_path, tmp, ["as"], ["ld"], LD_STACK, get_boilerplate, timeout=TIMEOUT_SECONDS
    )
    if err or bin_file is None:
        raise AssembleAndLinkError(f"x86 toolchain error:\n{err}")
    return bin_file


def run_x86(bin_file: Path, runner: Tuple[str, ...], reference_name: str) -> Tuple[Optional[ExecutionState], Optional[str]]:
    try:
        res = subprocess.run([*runner, str(bin_file)], check=True, capture_output=True, timeout=TIMEOUT_SECONDS)
        return parse_raw_state(res.stdout), None
    except (OSError, subprocess.SubprocessError, struct.error) as e:
        stderr = (getattr(e, "stderr", None) or b"").decode(errors="replace").strip()
        return None, f"{reference_name} Error: {e}\nStderr:\n{stderr}"


def run_kraken(path: Path) -> Tuple[Optional[ExecutionState], Optional[str]]:
    return run_kraken_runner([KRAKEN_RUNNER], path, lambda d: ExecutionState(regs=d["regs"], zmms=d["zmms"], flags=d["flags"]))


def get_required_features(path: Path) -> List[str]:
    features = []
    for line in path.read_text().splitlines():
        if line.startswith("# Requires:"):
            for feat in (f.strip() for f in line.split(":", 1)[1].split(",")):
                if not feat:
                    continue
                if feat not in REQUIRED_FEATURES:
                    raise ValueError(f"{path}: unknown required feature {feat!r}")
                features.append(feat)
    return features


def compare_states(
    real: ExecutionState, kraken: ExecutionState, undefined_flags: List[str], reference_name: str = "native"
) -> List[str]:
    return compare_execution_states(
        real, kraken, REGS, tuple(FLAG_MAP), undefined_flags,
        zmms=ZMMS, reference_name=reference_name, default_zero_regs=True,
    )


def assembled_text(src_path: Path, tmp_dir: Path) -> Tuple[Path, bytes]:
    obj_path, bin_path = tmp_dir / f"{src_path.stem}.o", tmp_dir / f"{src_path.stem}.bin"
    subprocess.run(["as", "-o", str(obj_path), str(src_path)], capture_output=True, check=True)
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", str(obj_path), str(bin_path)], capture_output=True, check=True)
    return obj_path, bin_path.read_bytes()


def disassemble(obj_path: Path) -> List[str]:
    return subprocess.run(["objdump", "-d", str(obj_path)], capture_output=True, check=True, text=True).stdout.splitlines()


def test_roundtrip(asm_path: Path) -> Tuple[bool, str]:
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        intel_src = tmp_dir / f"{asm_path.stem}.intel.S"
        try:
            with open(intel_src, "w") as f:
                subprocess.run([ATT2INTEL, asm_path], stdout=f, stderr=subprocess.PIPE, check=True)
        except subprocess.CalledProcessError as e:
            err_msg = e.stderr.decode().strip() if isinstance(e.stderr, bytes) else (e.stderr or "")
            return False, f"att2intel failed: {' '.join(str(x) for x in e.cmd)}\n{err_msg}"
        try:
            orig_obj, orig_bytes = assembled_text(asm_path, tmp_dir)
            intel_obj, intel_bytes = assembled_text(intel_src, tmp_dir)
            if orig_bytes != intel_bytes:
                diff = difflib.unified_diff(disassemble(orig_obj), disassemble(intel_obj), fromfile="AT&T", tofile="Intel", lineterm="")
                return False, "Roundtrip mismatch:\n" + "\n".join(colorize_unified_diff(diff))
        except subprocess.CalledProcessError as e:
            err_msg = e.stderr.decode().strip() if isinstance(e.stderr, bytes) else (e.stderr or "")
            return False, f"assembler failed: {' '.join(str(x) for x in e.cmd)}\n{err_msg}"
    return True, ""


def test_file(path: Path) -> Tuple[bool, str]:
    print(f"{path.name:50}", end="", flush=True)
    missing = [f for f in get_required_features(path) if f not in CPU_FLAGS]
    references = []
    if not missing:
        references.append(("native", ()))
    if SDE_RUNNER:
        references.append(("SDE", (SDE_RUNNER, "-gnr", "--")))

    roundtrip_success, roundtrip_err = test_roundtrip(path)
    if not roundtrip_success:
        print(f"[{Color.RED}ROUNDTRIP FAIL{Color.RESET}]")
        return False, roundtrip_err

    kraken, kraken_err = run_kraken(path)
    if kraken_err:
        print(f"[{Color.RED}CRASH{Color.RESET}]")
        return False, kraken_err
    if not references:
        print(f"[{Color.CYAN}SKIP{Color.RESET}] (needs {', '.join(missing)} or SDE)")
        return True, ""

    undefined_flags = get_undefined_flags(path)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            bin_file = assemble_and_link(path, Path(tmp))
            for name, runner in references:
                real, real_err = run_x86(bin_file, runner, name)
                if real_err:
                    print(f"[{Color.RED}CRASH{Color.RESET}]")
                    return False, real_err
                diffs = compare_states(real, kraken, undefined_flags, name)
                if diffs:
                    print(f"[{Color.RED}FAIL{Color.RESET}]")
                    return False, "\n".join(diffs)
    except AssembleAndLinkError as e:
        print(f"[{Color.RED}INVALID{Color.RESET}]")
        return False, str(e)

    print(f"[{Color.GREEN}PASS{Color.RESET}] ({', '.join(name for name, _ in references)})")
    return True, ""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Compare Kraken with native x86_64 and Intel SDE.")
    parser.add_argument("target", type=Path, help="assembly file or directory")
    parser.add_argument("--skip-sde", action="store_true", help="skip Intel SDE execution")
    args = parser.parse_args()
    if not NATIVE_X64:
        parser.error("Incorrect architecture: please use qemu to run this script in an x64 environment")
    if args.skip_sde:
        SDE_RUNNER = None
    elif not SDE_RUNNER:
        parser.error("SDE is required; run bash tool/get-sde.sh or put sde64 on PATH.")

    ensure_binary_exists(KRAKEN_RUNNER, "Kraken runner", "krakenrunner_x64")
    ensure_binary_exists(ATT2INTEL, "att2intel", "att2intel")
    files = collect_asm_files(args.target)
    report_results_and_exit(len(files), [(f.name, rep) for f in files for ok, rep in [test_file(f)] if not ok])
