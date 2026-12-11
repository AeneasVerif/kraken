"""Shared differential assembly test and QEMU fuzzing harness for Kraken (X64, AArch64, RISC-V)."""

from __future__ import annotations

import argparse, json, os, random, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

PROJECT_DIR = Path(__file__).resolve().parents[2]
BIN_DIR = PROJECT_DIR / ".lake/build/bin"
TIMEOUT_SECONDS = 50
STACK_SIZE = 800
CLANG_CANDIDATES = ["clang", "clang-19", "clang-18", "clang-17", "clang-16"]


class Color:
    GREEN, RED, CYAN, BOLD, RESET = "\033[92m", "\033[91m", "\033[96m", "\033[1m", "\033[0m"


def stack_section(stack_size: int = STACK_SIZE) -> str:
    return f'.section .stack, "aw", @nobits\n.space {stack_size}'


def ld_stack_flag(stack: int, stack_size: int = STACK_SIZE) -> str:
    return f"--section-start=.stack={stack - stack_size:#x}"


def find_tool(names: Sequence[str]) -> Optional[str]:
    return next((p for n in names if (p := shutil.which(n))), None)


def find_elan_lld() -> Optional[str]:
    elan_dir = Path.home() / ".elan"
    if elan_dir.exists():
        for lld in elan_dir.rglob("ld.lld"):
            if lld.is_file() and os.access(lld, os.X_OK):
                return str(lld)
    return None


def get_undefined_flags(path: Path) -> List[str]:
    lines = path.read_text().splitlines()
    if lines and lines[0].startswith("# Undefined flags:"):
        return [f.strip() for f in lines[0].split(":", 1)[1].split(",") if f.strip()]
    return []


def has_requires_tag(path: Path, tag: str) -> bool:
    return f"# Requires: {tag}" in path.read_text().splitlines()


def adjust_asm_error_lines(err_text: str, tmp_dir: Path, full_source: str) -> str:
    cleaned = err_text.replace(str(tmp_dir), "...").strip()
    prologue_len = full_source.split("# --- Test Code Start ---")[0].count("\n") + 1
    return re.sub(r":(\d+):", lambda m: f":{int(m.group(1)) - prologue_len}:", cleaned)


def compile_asm_binary(
    asm_path: Path, tmp_dir: Path, as_cmd: Optional[Sequence[str]], ld_cmd: Optional[Sequence[str]],
    ld_stack: str, boilerplate_fn: Callable[[str], str],
    missing_msg: str = "Missing assembler or linker tools.", timeout: Optional[int] = None,
) -> Tuple[Optional[Path], Optional[str]]:
    if not as_cmd or not ld_cmd:
        return None, missing_msg
    s_file, obj_file, bin_file = (
        tmp_dir / asm_path.name, tmp_dir / f"{asm_path.stem}.o", tmp_dir / f"{asm_path.stem}.bin"
    )
    full_source = boilerplate_fn(asm_path.read_text())
    s_file.write_text(full_source)
    try:
        subprocess.run([*as_cmd, "-o", str(obj_file), str(s_file)], check=True, capture_output=True, timeout=timeout)
        subprocess.run([*ld_cmd, ld_stack, "-o", str(bin_file), str(obj_file)], check=True, capture_output=True, timeout=timeout)
        return bin_file, None
    except subprocess.CalledProcessError as e:
        raw = (e.stderr or b"").decode(errors="replace")
        return None, f"Compilation Error ({e.cmd[0]}):\n{adjust_asm_error_lines(raw, tmp_dir, full_source)}"
    except (OSError, subprocess.SubprocessError) as e:
        raw = (getattr(e, "stderr", None) or b"").decode(errors="replace").strip()
        return None, f"Compilation Error:\n{adjust_asm_error_lines(f'{e}\n{raw}', tmp_dir, full_source)}"


def run_qemu_binary(
    bin_file: Path, qemu_bin: str, raw_input: bytes, parse_fn: Callable[[bytes], Any],
    arch_label: str, timeout: int = TIMEOUT_SECONDS,
) -> Tuple[Optional[Any], Optional[str]]:
    try:
        res = subprocess.run([qemu_bin, str(bin_file)], input=raw_input, check=True, capture_output=True, timeout=timeout)
        return parse_fn(res.stdout), None
    except subprocess.CalledProcessError as e:
        return None, f"QEMU {arch_label} Error ({e.cmd[0]}):\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except subprocess.TimeoutExpired as e:
        return None, f"QEMU {arch_label} Timeout: {e}\nStderr:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except Exception as e:
        return None, f"QEMU {arch_label} Error: {e}"


def run_kraken_runner(
    cmd_prefix: Sequence[Any], asm_path: Path, build_state: Callable[[Dict[str, Any]], Any],
    init_regs: Optional[Dict[str, int]] = None, tmp_dir: Optional[Path] = None, timeout: int = TIMEOUT_SECONDS,
) -> Tuple[Optional[Any], Optional[str]]:
    tmp_json: Optional[Path] = None
    cmd = [str(x) for x in cmd_prefix] + [str(asm_path)]
    if init_regs is not None:
        assert tmp_dir is not None
        tmp_json = tmp_dir / f"init_{random.randint(0, 1000000)}.json"
        tmp_json.write_text(json.dumps(init_regs))
        cmd.append(str(tmp_json))
    try:
        res = subprocess.run(cmd, capture_output=True, check=True, timeout=timeout)
        return build_state(json.loads(res.stdout)), None
    except subprocess.CalledProcessError as e:
        return None, f"Kraken Error:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except subprocess.TimeoutExpired as e:
        return None, f"Kraken Error: {e}\nStderr:\n{(e.stderr or b'').decode(errors='replace').strip()}"
    except Exception as e:
        return None, f"Kraken Error: {e}"
    finally:
        if tmp_json is not None and tmp_json.exists():
            tmp_json.unlink()


def compare_execution_states(
    real: Any, kraken: Any, regs: Sequence[str], flag_names: Sequence[str] = (),
    undefined_flags: Iterable[str] = (), zmms: Sequence[str] = (),
    reference_name: str = "QEMU", default_zero_regs: bool = False,
) -> List[str]:
    undef = set(undefined_flags)
    diffs: List[str] = []
    for r in regs:
        rv = real.regs.get(r, 0) if default_zero_regs else real.regs[r]
        kv = kraken.regs.get(r, 0) if (default_zero_regs or r == "x0") else kraken.regs[r]
        if rv != kv:
            diffs.append(f"{r}: {reference_name}={rv:#x} ({rv}), kraken={kv:#x} ({kv})")
    for r in zmms:
        rv, kv = real.zmms.get(r, "0"), kraken.zmms.get(r, "0")
        if rv != kv:
            diffs.append(f"{r}: {reference_name}={rv}, kraken={kv}")
    for f in flag_names:
        if f not in undef and real.flags[f] != kraken.flags[f]:
            diffs.append(f"flag {f}: {reference_name}={real.flags[f]} | kraken={kraken.flags[f]}")
    return diffs


def colorize_unified_diff(diff_lines: Iterable[str]) -> List[str]:
    out: List[str] = []
    for ln in diff_lines:
        c = (
            Color.BOLD if ln.startswith(("---", "+++"))
            else Color.RED if ln.startswith("-")
            else Color.GREEN if ln.startswith("+")
            else Color.CYAN if ln.startswith("@@") else ""
        )
        out.append(f"{c}{ln}{Color.RESET}" if c else ln)
    return out


def run_qemu_fuzz_file(
    path: Path, iterations: int, base_seed: int, qemu_bin: Optional[str], missing_qemu_msg: str,
    compile_fn: Callable[[Path, Path], Tuple[Optional[Path], Optional[str]]],
    gen_regs_fn: Callable[[random.Random], Dict[str, int]],
    run_qemu_fn: Callable[[Path, str, Dict[str, int]], Tuple[Optional[Any], Optional[str]]],
    run_kraken_fn: Callable[[Path, Dict[str, int], Path], Tuple[Optional[Any], Optional[str]]],
    compare_fn: Callable[[Any, Any, List[str]], List[str]],
    regs: Sequence[str], fixed_regs: Sequence[str],
) -> Tuple[bool, str]:
    if not qemu_bin:
        return False, missing_qemu_msg
    with tempfile.TemporaryDirectory() as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        bin_file, compile_err = compile_fn(path, tmp_dir)
        if compile_err or bin_file is None:
            print(f"{path.name:50} [{Color.RED}COMPILE ERROR{Color.RESET}]")
            return False, compile_err or "Compilation failed."
        undefined_flags = get_undefined_flags(path)
        rng, fixed, start_time = random.Random(base_seed), set(fixed_regs), time.time()
        for iter_idx in range(1, iterations + 1):
            init_regs = gen_regs_fn(rng)
            real, real_err = run_qemu_fn(bin_file, qemu_bin, init_regs)
            kraken, kraken_err = run_kraken_fn(path, init_regs, tmp_dir)
            if real_err or kraken_err:
                tag = "FAIL" if iterations == 1 else f"FAIL at iter {iter_idx}/{iterations}"
                pfx = "" if iterations == 1 else "\r"
                print(f"{pfx}{path.name:50} [{Color.RED}{tag}{Color.RESET}]")
                return False, f"Iteration {iter_idx} error:\n" + (real_err or kraken_err or "")
            diffs = compare_fn(real, kraken, undefined_flags)
            if diffs:
                tag = "FAIL" if iterations == 1 else f"MISMATCH at iter {iter_idx}/{iterations}"
                pfx = "" if iterations == 1 else "\r"
                print(f"{pfx}{path.name:50} [{Color.RED}{tag}{Color.RESET}]")
                report = [f"Fuzz failure at iteration {iter_idx}/{iterations}:", "Initial registers:"]
                report.extend(f"  {r}: {init_regs[r]:#x} ({init_regs[r]})" for r in regs if r not in fixed and init_regs[r] != 0)
                report.append("\nDifferences:")
                report.extend(f"  {d}" for d in diffs)
                return False, "\n".join(report)
            if iterations > 1 and (iter_idx % 10 == 0 or iter_idx == iterations):
                elapsed = time.time() - start_time
                rate = iter_idx / elapsed if elapsed > 0 else 0
                sys.stdout.write(f"\r{path.name:50} [{Color.GREEN}FUZZING {iter_idx}/{iterations}{Color.RESET} ({rate:.1f} iters/s)]")
                sys.stdout.flush()
        print(f"{path.name:50} [{Color.GREEN}PASS{Color.RESET}]" if iterations == 1 else "")
        return True, ""


def ensure_binary_exists(bin_path: Path, label: str, lake_target: str) -> None:
    if not bin_path.exists():
        print(f"{Color.RED}Error: {label} not found at {bin_path}{Color.RESET}\n\nTo build it, run the following from the project root:\n  {Color.GREEN}lake build {lake_target}{Color.RESET}\n")
        sys.exit(1)


def collect_asm_files(target: Path) -> List[Path]:
    resolved = target.resolve()
    files = sorted(resolved.rglob("*.S")) if resolved.is_dir() else ([resolved] if resolved.exists() else [])
    if not files:
        print(f"Error: No .S files found at {resolved}")
        sys.exit(1)
    return files


def report_results_and_exit(total_ran: int, errors: Sequence[Tuple[str, str]], skipped: int = 0) -> None:
    skip_note = f" ({skipped} skipped)" if skipped else ""
    print(f"\n{Color.BOLD}{'=' * 60}{Color.RESET}\nResult: {total_ran - len(errors)}/{total_ran} passed{skip_note}\n{Color.BOLD}{'=' * 60}{Color.RESET}")
    if errors:
        print(f"\n{Color.RED}Failures:{Color.RESET}")
        for name, report in errors:
            indented = "\n".join(f"    {ln}" for ln in report.splitlines())
            print(f"\n  {Color.BOLD}{name}{Color.RESET}:\n{indented}")
        sys.exit(1)
    sys.exit(0)


def build_qemu_fuzz_argparser(description: str) -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=description)
    p.add_argument("target", type=Path, help="Target assembly file (.S) or directory containing test files")
    p.add_argument("--fuzz", type=int, default=1, help="Number of fuzz iterations with random initial registers")
    p.add_argument("--seed", type=int, default=42, help="Base random seed for fuzzing (default: 42)")
    return p
