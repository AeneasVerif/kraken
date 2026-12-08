#!/usr/bin/env python3
"""FI-ROAD-0: Raw unmodified-leanc FastInterp CI guard (build, link, parity, GM, dynamic kernel/COW)."""

from __future__ import annotations

import argparse
import datetime
import json
import math
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile
import time
from typing import Any


ROOT = pathlib.Path(__file__).resolve().parents[2]
PERF_DIR = pathlib.Path(__file__).resolve().parent
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import analyze_c0_8suite as ana  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402
import stage_fi_8suite_static as stg_fi  # noqa: E402


MAX_RUNNER_TIMEOUT_S = 180
EXPECTED_FULL_WORKLOADS = 29

# Observed FI-RAW-1a (unmodified leanc Raw + ThinLTO on x86_64) per-suite FI/clang-O3 internal GMs.
DEFAULT_SUITE_BASELINES_FI_VS_C: dict[str, float] = {
    "Collatz": 9.72,
    "LRAT": 40.03,
    "UnionFind": 13.25,
    "BigNum": 15.09,
    "Arisca": 30.68,
    "Bitblast": 16.15,
    "Cec": 16.35,
    "Kissat": 14.60,
}

DEFAULT_MAX_REGRESSION_PCT = 10.0
DEFAULT_MAX_WORKLOAD_RATIO = 60.0
DEFAULT_MAX_COW_CLONES_PER_CALL = 1.0

KERNEL_BYTECODE_COUNT_KEYS = (
    "limb_kernels",
    "std_kernels",
    "mem_kernels",
    "limb_add_kernels",
    "scan_kernels",
    "leb128_kernels",
    "mem_bit_kernels",
    "nat_gcd_kernels",
    "indirect_scan_kernels",
    "sort_shift_kernels",
    "float64_kernels",
)

WRAP_SPECS: tuple[tuple[str, str, str], ...] = (
    ("lean_copy_sarray_nonlinear", "HAS_COPY_NL", "copy_nonlinear"),
    ("lean_copy_sarray", "HAS_COPY_SA", "copy_sarray"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_stepPackLimb___redArg", "HAS_STEP_LIMB", "stepPackLimb"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_stepPackNatDiv___redArg", "HAS_STEP_NATDIV", "stepPackNatDiv"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_stepPackLimbStd___redArg", "HAS_STEP_LIMB_STD", "stepPackLimbStd"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_stepPackNatGcd___redArg", "HAS_STEP_NATGCD", "stepPackNatGcd"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg", "HAS_STEP_COLD", "stepPackCold"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execStdKernelHi___redArg", "HAS_EXEC_STD", "execStd"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execMemKernelHi___redArg", "HAS_EXEC_MEM", "execMem"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execScanKernelHiLin___redArg", "HAS_EXEC_SCAN", "execScan"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execLimbKernelHiLin___redArg", "HAS_EXEC_LIMB", "execLimb"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execLimbAddHi___redArg", "HAS_EXEC_LIMB_ADD", "execLimbAdd"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execLeb128KernelHiLin___redArg", "HAS_EXEC_LEB128", "execLeb128"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execMemBitKernelHi___redArg", "HAS_EXEC_MEM_BIT", "execMemBit"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execIndirectScanHi___redArg", "HAS_EXEC_IND_SCAN", "execIndirectScan"),
    ("lp_LeanQbe_LeanQbe_T_FastInterp_execSortShiftHi___redArg", "HAS_EXEC_SORT_SHIFT", "execSortShift"),
)

DYNAMIC_EXEC_KEYS: tuple[str, ...] = tuple(
    key for _, _, key in WRAP_SPECS if key.startswith("exec")
)

PROBE_WRAP_C = r"""
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static unsigned long long cnt_copy_nonlinear = 0;
static unsigned long long cnt_copy_sarray = 0;
static unsigned long long cnt_stepPackLimb = 0;
static unsigned long long cnt_stepPackNatDiv = 0;
static unsigned long long cnt_stepPackLimbStd = 0;
static unsigned long long cnt_stepPackNatGcd = 0;
static unsigned long long cnt_stepPackCold = 0;
static unsigned long long cnt_execStd = 0;
static unsigned long long cnt_execMem = 0;
static unsigned long long cnt_execScan = 0;
static unsigned long long cnt_execLimb = 0;
static unsigned long long cnt_execLimbAdd = 0;
static unsigned long long cnt_execLeb128 = 0;
static unsigned long long cnt_execMemBit = 0;
static unsigned long long cnt_execIndirectScan = 0;
static unsigned long long cnt_execSortShift = 0;

#ifdef HAS_COPY_NL
extern lean_obj_res __real_lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap);
lean_obj_res __wrap_lean_copy_sarray_nonlinear(lean_obj_arg a, size_t cap) {
  cnt_copy_nonlinear++;
  return __real_lean_copy_sarray_nonlinear(a, cap);
}
#endif

#ifdef HAS_COPY_SA
extern lean_obj_res __real_lean_copy_sarray(lean_obj_arg a, size_t cap);
lean_obj_res __wrap_lean_copy_sarray(lean_obj_arg a, size_t cap) {
  cnt_copy_sarray++;
  return __real_lean_copy_sarray(a, cap);
}
#endif

#define WRAP_STEP6(sym, key) \
  extern lean_object *__real_##sym(lean_object *, lean_object *, size_t, lean_object *, lean_object *, lean_object *); \
  lean_object *__wrap_##sym(lean_object *a, lean_object *b, size_t c, lean_object *d, lean_object *e, lean_object *f) { \
    cnt_##key++; \
    return __real_##sym(a, b, c, d, e, f); \
  }

#ifdef HAS_STEP_LIMB
WRAP_STEP6(lp_LeanQbe_LeanQbe_T_FastInterp_stepPackLimb___redArg, stepPackLimb)
#endif
#ifdef HAS_STEP_NATDIV
WRAP_STEP6(lp_LeanQbe_LeanQbe_T_FastInterp_stepPackNatDiv___redArg, stepPackNatDiv)
#endif
#ifdef HAS_STEP_LIMB_STD
WRAP_STEP6(lp_LeanQbe_LeanQbe_T_FastInterp_stepPackLimbStd___redArg, stepPackLimbStd)
#endif
#ifdef HAS_STEP_NATGCD
WRAP_STEP6(lp_LeanQbe_LeanQbe_T_FastInterp_stepPackNatGcd___redArg, stepPackNatGcd)
#endif

#ifdef HAS_STEP_COLD
extern lean_object *__real_lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg(
    lean_object *, size_t, lean_object *, lean_object *, lean_object *, uint32_t);
lean_object *__wrap_lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg(
    lean_object *a, size_t b, lean_object *c, lean_object *d, lean_object *e, uint32_t f) {
  cnt_stepPackCold++;
  return __real_lp_LeanQbe_LeanQbe_T_FastInterp_stepPackCold___redArg(a, b, c, d, e, f);
}
#endif

#define WRAP_EXEC3(sym, key) \
  extern lean_object *__real_##sym(lean_object *, lean_object *, lean_object *); \
  lean_object *__wrap_##sym(lean_object *a, lean_object *b, lean_object *c) { \
    cnt_##key++; \
    return __real_##sym(a, b, c); \
  }

#ifdef HAS_EXEC_STD
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execStdKernelHi___redArg, execStd)
#endif
#ifdef HAS_EXEC_MEM
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execMemKernelHi___redArg, execMem)
#endif
#ifdef HAS_EXEC_SCAN
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execScanKernelHiLin___redArg, execScan)
#endif
#ifdef HAS_EXEC_LIMB
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execLimbKernelHiLin___redArg, execLimb)
#endif
#ifdef HAS_EXEC_LIMB_ADD
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execLimbAddHi___redArg, execLimbAdd)
#endif
#ifdef HAS_EXEC_LEB128
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execLeb128KernelHiLin___redArg, execLeb128)
#endif
#ifdef HAS_EXEC_MEM_BIT
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execMemBitKernelHi___redArg, execMemBit)
#endif
#ifdef HAS_EXEC_IND_SCAN
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execIndirectScanHi___redArg, execIndirectScan)
#endif
#ifdef HAS_EXEC_SORT_SHIFT
WRAP_EXEC3(lp_LeanQbe_LeanQbe_T_FastInterp_execSortShiftHi___redArg, execSortShift)
#endif

__attribute__((destructor)) static void fi_road0_probe_report(void) {
  fprintf(stderr,
    "FI_PROBE_COUNTS copy_nonlinear=%llu copy_sarray=%llu "
    "stepPackLimb=%llu stepPackNatDiv=%llu stepPackLimbStd=%llu "
    "stepPackNatGcd=%llu stepPackCold=%llu "
    "execStd=%llu execMem=%llu execScan=%llu execLimb=%llu execLimbAdd=%llu "
    "execLeb128=%llu execMemBit=%llu execIndirectScan=%llu execSortShift=%llu\n",
    cnt_copy_nonlinear, cnt_copy_sarray,
    cnt_stepPackLimb, cnt_stepPackNatDiv, cnt_stepPackLimbStd,
    cnt_stepPackNatGcd, cnt_stepPackCold,
    cnt_execStd, cnt_execMem, cnt_execScan, cnt_execLimb, cnt_execLimbAdd,
    cnt_execLeb128, cnt_execMemBit, cnt_execIndirectScan, cnt_execSortShift);
}
"""


def validate_timeout_s(timeout_s: int) -> int:
    """Enforce FI-ROAD-0 invariant: timeout must satisfy 1 <= timeout_s <= 180."""
    if timeout_s <= 0 or timeout_s > MAX_RUNNER_TIMEOUT_S:
        raise ValueError(
            f"--timeout must be in [1, {MAX_RUNNER_TIMEOUT_S}], got {timeout_s}"
        )
    return timeout_s


def assert_no_gdb_in_cmd(cmd: list[str]) -> None:
    """Guard against ever spawning gdb from CI checks."""
    for tok in cmd:
        if pathlib.Path(tok).name.startswith("gdb"):
            raise RuntimeError(f"Refusing banned debugger invocation in CI gate: {cmd}")


def run_checked(
    cmd: list[str],
    *,
    cwd: pathlib.Path = ROOT,
    timeout: float = MAX_RUNNER_TIMEOUT_S,
) -> subprocess.CompletedProcess[str]:
    """Run a command synchronously with explicit timeout and gdb ban."""
    assert_no_gdb_in_cmd(cmd)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def compute_geomean(values: list[float]) -> float | None:
    """Return geometric mean of positive numbers, or None if empty."""
    if not values:
        return None
    if any(v <= 0.0 for v in values):
        raise ValueError(f"Geometric mean requires positive values, got {values}")
    return math.exp(sum(math.log(v) for v in values) / len(values))


def resolve_baseline_gm(
    suites: list[str],
    *,
    baseline_gm: float | None = None,
    baseline_json: pathlib.Path | None = None,
    metric: str = "internal",
) -> tuple[float, str]:
    """Resolve the comparison baseline GM and a human-readable source label."""
    if baseline_gm is not None:
        if baseline_gm <= 0.0:
            raise ValueError(f"--baseline-gm must be > 0, got {baseline_gm}")
        return baseline_gm, "cli(--baseline-gm)"
    if baseline_json is not None:
        doc = json.loads(baseline_json.read_text(encoding="utf-8"))
        summary_key = "summary_wall" if metric == "wall" else "summary_internal"
        cand = None
        if summary_key in doc:
            cand = doc[summary_key].get("overall", {}).get("geomean_8suite_fi_vs_clang")
        elif "overall" in doc:
            cand = doc["overall"].get("geomean_8suite_fi_vs_clang")
        if cand is None or float(cand) <= 0.0:
            raise ValueError(f"Missing valid geomean_8suite_fi_vs_clang in {baseline_json}")
        return float(cand), f"json({baseline_json})"

    weights = [
        DEFAULT_SUITE_BASELINES_FI_VS_C[s]
        for s in suites
        if s in DEFAULT_SUITE_BASELINES_FI_VS_C
    ]
    gm = compute_geomean(weights)
    if gm is None:
        raise ValueError(f"No built-in baseline values for suites={suites}")
    label = "builtin(FI-RAW-1a 8-suite)" if len(weights) == 8 else f"builtin(FI-RAW-1a {len(weights)}-suite)"
    return gm, label


def evaluate_raw_manifest(
    manifest: dict[str, Any],
    *,
    arch: str,
    suites: list[str],
    work_dir: pathlib.Path | None = None,
    vm_flags_mode: str = "auto",
) -> dict[str, Any]:
    """Verify unmodified-leanc raw codegen, selftest, and .p64 manifest invariants."""
    failures: list[str] = []
    if manifest.get("arch") != arch:
        failures.append(f"manifest arch={manifest.get('arch')!r}, expected {arch!r}")
    if manifest.get("pure_bytecode_only") is not True:
        failures.append("manifest pure_bytecode_only is not True")
    if manifest.get("unmodified_leanc_c") is not True:
        failures.append("manifest unmodified_leanc_c is not True")
    if manifest.get("opt_pack64_c_invoked") is not False:
        failures.append(f"manifest opt_pack64_c_invoked={manifest.get('opt_pack64_c_invoked')!r} (expected False)")

    vm_cg = manifest.get("pack64_vm_codegen", {})
    if vm_cg.get("vm_engine") != "raw" or vm_cg.get("vm_opt_mode") != "raw":
        failures.append(
            f"unexpected vm_engine={vm_cg.get('vm_engine')!r}, vm_opt_mode={vm_cg.get('vm_opt_mode')!r}"
        )
    if vm_cg.get("unmodified_leanc_c") is not True or vm_cg.get("opt_pack64_c_invoked") is not False:
        failures.append("pack64_vm_codegen failed raw unmodified_leanc_c check")
    if int(vm_cg.get("opt_pack64_arms", -1)) != 0:
        failures.append(f"pack64_vm_codegen opt_pack64_arms={vm_cg.get('opt_pack64_arms')!r} (expected 0)")

    selftest = str(manifest.get("host_selftest", ""))
    if "PASS" not in selftest:
        failures.append(f"host_selftest did not PASS: {selftest!r}")

    if work_dir is not None:
        opt_c = work_dir / f"fi_vm_obj_{arch}_raw_{vm_flags_mode}" / "Pack64VM.opt.c"
        if opt_c.exists():
            failures.append(f"forbidden Pack64VM.opt.c exists in raw work_dir: {opt_c}")

    workloads = manifest.get("workloads", [])
    expected_full = len(suites) == len(ana.SUITE_ORDER)
    if expected_full and len(workloads) != EXPECTED_FULL_WORKLOADS:
        failures.append(
            f"expected {EXPECTED_FULL_WORKLOADS} workloads for all 8 suites, got {len(workloads)}"
        )

    bc_progs = manifest.get("bytecode_programs", [])
    not_dirty_ok = [p.get("stem") for p in bc_progs if p.get("dirty_ok") is not True]
    if not_dirty_ok:
        failures.append(f"bytecode programs failed dirty_ok check: {not_dirty_ok}")

    static_kernel_totals = {
        key: sum(int(p.get(key, 0)) for p in bc_progs) for key in KERNEL_BYTECODE_COUNT_KEYS
    }
    static_total_kernels = sum(static_kernel_totals.values())
    if any(s in suites for s in ("LRAT", "BigNum", "Arisca", "Bitblast", "Cec", "Kissat")):
        if static_total_kernels <= 0:
            failures.append("expected static .p64 kernel tables > 0 across kernel suites, got 0")

    return {
        "ok": not failures,
        "failures": failures,
        "host_selftest": selftest,
        "runPackedLoop_text_bytes": vm_cg.get("runPackedLoop_text_bytes"),
        "runPackedLoop_indirect_br": vm_cg.get("runPackedLoop_indirect_br"),
        "static_kernel_totals": static_kernel_totals,
        "static_total_kernels": static_total_kernels,
        "workload_count": len(workloads),
    }


def evaluate_parity_and_regression(
    summary_primary: dict[str, Any],
    summary_wall: dict[str, Any],
    *,
    expected_workloads: int,
    baseline_gm: float | None,
    baseline_source: str,
    max_regression_pct: float,
    max_gm_ratio: float | None,
    max_workload_ratio: float,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Evaluate N/N parity and wall/internal GM + per-workload regression gates."""
    wls = summary_primary.get("workloads", [])
    passed_wls = [w for w in wls if w.get("parity_ok") is True]
    parity_failures: list[str] = []
    if not summary_primary.get("all_parity_ok"):
        bad = [f"{w.get('suite')}:{w.get('workload')}" for w in wls if not w.get("parity_ok")]
        parity_failures.append(f"parity_ok failed for workloads={bad}")
    if len(wls) != expected_workloads:
        parity_failures.append(
            f"expected {expected_workloads} workloads in runner output, saw {len(wls)}"
        )

    parity_doc = {
        "ok": not parity_failures,
        "passed_workloads": len(passed_wls),
        "total_workloads": len(wls),
        "expected_workloads": expected_workloads,
        "failures": parity_failures,
    }

    reg_failures: list[str] = []
    actual_gm = summary_primary.get("overall", {}).get("geomean_8suite_fi_vs_clang")
    wall_gm = summary_wall.get("overall", {}).get("geomean_8suite_fi_vs_clang")
    if actual_gm is None:
        reg_failures.append("missing geomean_8suite_fi_vs_clang in runner summary")

    allowed_ceiling = max_gm_ratio
    if allowed_ceiling is None and baseline_gm is not None:
        allowed_ceiling = baseline_gm * (1.0 + max_regression_pct / 100.0)

    regression_pct: float | None = None
    if actual_gm is not None and baseline_gm is not None and baseline_gm > 0.0:
        regression_pct = (actual_gm / baseline_gm - 1.0) * 100.0
    if actual_gm is not None and allowed_ceiling is not None and actual_gm > allowed_ceiling:
        reg_failures.append(
            f"FI/clang GM {actual_gm:.3f}x exceeded allowed ceiling {allowed_ceiling:.3f}x "
            f"(baseline={baseline_gm}, max_regression_pct={max_regression_pct:.1f}%)"
        )

    worst_wl: dict[str, Any] | None = None
    for w in wls:
        ratio = w.get("fi_vs_clang")
        if ratio is None:
            continue
        if worst_wl is None or float(ratio) > float(worst_wl["fi_vs_clang"]):
            worst_wl = {
                "suite": w["suite"],
                "workload": w["workload"],
                "fi_vs_clang": float(ratio),
            }
        if float(ratio) > max_workload_ratio:
            reg_failures.append(
                f"workload {w['suite']}:{w['workload']} FI/clang {float(ratio):.2f}x > cap {max_workload_ratio:.2f}x"
            )

    timing_doc = {
        "ok": not reg_failures,
        "metric": summary_primary.get("metric"),
        "actual_gm": actual_gm,
        "wall_gm": wall_gm,
        "baseline_gm": baseline_gm,
        "baseline_source": baseline_source,
        "max_regression_pct": max_regression_pct,
        "max_allowed_gm": allowed_ceiling,
        "regression_pct": regression_pct,
        "max_workload_ratio": max_workload_ratio,
        "worst_workload": worst_wl,
        "failures": reg_failures,
    }
    return parity_doc, timing_doc


def parse_probe_counts(stderr_text: str) -> dict[str, int]:
    """Parse the final `FI_PROBE_COUNTS ...` destructor summary line from stderr."""
    matches = [ln for ln in stderr_text.splitlines() if ln.startswith("FI_PROBE_COUNTS ")]
    if not matches:
        raise ValueError("Missing FI_PROBE_COUNTS line in dynamic probe stderr")
    counts: dict[str, int] = {}
    for tok in matches[-1].split()[1:]:
        key, val = tok.split("=", 1)
        counts[key] = int(val)
    return counts


def discover_pack64_symbols(pack64_bin: pathlib.Path) -> set[str]:
    """Return defined ELF symbol names in static `fi_pack64`."""
    res = run_checked(["nm", "--defined-only", str(pack64_bin)], timeout=30.0)
    if res.returncode != 0:
        raise RuntimeError(f"nm failed on {pack64_bin}: {res.stderr}")
    syms: set[str] = set()
    for line in res.stdout.splitlines():
        parts = line.split()
        if parts:
            syms.add(parts[-1])
    return syms


def build_wrap_probe_binary(
    *,
    arch: str,
    pack64_bin: pathlib.Path,
    obj_dir: pathlib.Path,
    out_probe_bin: pathlib.Path,
    vm_flags_mode: str = "auto",
) -> tuple[pathlib.Path, list[str]]:
    """Link an instrumented `-Wl,--wrap` clone of `fi_pack64` using existing unmodified .o files."""
    if arch != "x86_64":
        raise ValueError(f"Host -Wl,--wrap probe currently supports x86_64, got {arch}")
    if not obj_dir.is_dir():
        raise FileNotFoundError(f"Missing VM object dir for wrap probe: {obj_dir}")
    objs = sorted(obj_dir.glob("*.o"))
    if not objs:
        raise FileNotFoundError(f"No .o files found in {obj_dir}")

    defined_syms = discover_pack64_symbols(pack64_bin)
    tc_dir = stg_fi.find_lean_toolchain_dir(ROOT)
    clang23 = tc_dir / "bin/clang"

    wrap_macros: list[str] = []
    wrap_ldflags: list[str] = []
    wrapped_keys: list[str] = []
    for sym, macro, key in WRAP_SPECS:
        if sym in defined_syms:
            wrap_macros.append(f"-D{macro}=1")
            wrap_ldflags.append(f"-Wl,--wrap={sym}")
            wrapped_keys.append(key)

    probe_c = obj_dir.parent / "fi_road0_wrap_probe.c"
    probe_o = obj_dir.parent / "fi_road0_wrap_probe.o"
    probe_c.write_text(PROBE_WRAP_C, encoding="utf-8")

    compile_cmd = [
        str(clang23),
        "--target=x86_64-linux-gnu",
        "-isystem",
        str(tc_dir / "include/clang"),
        "-O2",
        "-DNDEBUG",
        "-DLEAN_EXPORTING",
        "-fPIC",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        str(tc_dir / "include"),
        *wrap_macros,
        "-c",
        str(probe_c),
        "-o",
        str(probe_o),
    ]
    c_res = run_checked(compile_cmd, timeout=60.0)
    if c_res.returncode != 0:
        raise RuntimeError(f"Failed compiling wrap probe C:\n{c_res.stderr or c_res.stdout}")

    vm_extra = stg_fi.resolve_vm_flags(arch, vm_flags_mode, vm_engine="raw")
    lto_mllvm: list[str] = []
    i_fl = 0
    while i_fl < len(vm_extra):
        if vm_extra[i_fl] == "-mllvm" and i_fl + 1 < len(vm_extra):
            lto_mllvm.append(f"-Wl,-mllvm,{vm_extra[i_fl + 1]}")
            i_fl += 2
        else:
            i_fl += 1

    link_cmd = [
        str(clang23),
        "--target=x86_64-linux-gnu",
        f"-B{tc_dir / 'bin'}",
        "-fuse-ld=lld",
        "-flto=thin",
        "-O3",
        "-fno-semantic-interposition",
        "-Wno-unused-command-line-argument",
        *lto_mllvm,
        "-static",
        "-rtlib=libgcc",
        "--unwindlib=libgcc",
        "-Wl,--gc-sections",
        *wrap_ldflags,
        str(probe_o),
        *[str(o) for o in objs],
        "-o",
        str(out_probe_bin),
    ]
    l_res = run_checked(link_cmd, timeout=120.0)
    if l_res.returncode != 0:
        raise RuntimeError(f"Failed linking wrap probe binary:\n{l_res.stderr or l_res.stdout}")
    return out_probe_bin, wrapped_keys


def build_probe_cases(manifest: dict[str, Any]) -> list[dict[str, Any]]:
    """Build fast non-timed probe invocations from staged manifest workloads."""
    workloads = manifest.get("workloads", [])
    by_suite: dict[str, list[dict[str, Any]]] = {}
    for w in workloads:
        by_suite.setdefault(str(w["suite"]), []).append(w)

    cases: list[dict[str, Any]] = []
    if "Collatz" in by_suite:
        cases.append({
            "name": "collatz_sweep",
            "suite": "Collatz",
            "subcmd": "collatz",
            "args": shlex.split(by_suite["Collatz"][0]["args"]),
            "expect_zero_cow": True,
            "outer_calls": 1,
            "require_exec_nonzero": False,
        })
    if "UnionFind" in by_suite:
        cases.append({
            "name": "uf_call",
            "suite": "UnionFind",
            "subcmd": "uf",
            "args": shlex.split(by_suite["UnionFind"][0]["args"]),
            "outer_calls": 1,
            "require_exec_nonzero": False,
        })
    if "LRAT" in by_suite:
        base_args = shlex.split(by_suite["LRAT"][0]["args"])
        cases.append({
            "name": "lrat_iters1",
            "suite": "LRAT",
            "subcmd": "lrat",
            "args": shlex.split(re.sub(r"--iters\s+\d+", "--iters 1", by_suite["LRAT"][0]["args"])),
            "outer_calls": 1,
            "require_exec_nonzero": True,
            "required_exec_keys": ["execStd", "execScan", "execLeb128", "execIndirectScan"],
        })
        cases.append({
            "name": "lrat_iters5",
            "suite": "LRAT",
            "subcmd": "lrat",
            "args": shlex.split(re.sub(r"--iters\s+\d+", "--iters 5", " ".join(base_args))),
            "outer_calls": 5,
            "require_exec_nonzero": True,
        })
    if "BigNum" in by_suite:
        cases.append({
            "name": "bignum_divmod_64_32",
            "suite": "BigNum",
            "subcmd": "bignum",
            "args": ["--reps", "1", "--case", "bn_divmod_64_32"],
            "outer_calls": 100,
            "require_exec_nonzero": True,
            "required_exec_keys": ["execStd", "execMem"],
        })
    if "Cec" in by_suite:
        cec_args = re.sub(r"--iters\s+\d+", "--iters 1", str(by_suite["Cec"][0]["args"]))
        cases.append({
            "name": "cec_iters1",
            "suite": "Cec",
            "subcmd": "cec",
            "args": shlex.split(cec_args),
            "outer_calls": 1,
            "require_exec_nonzero": True,
            "required_exec_keys": ["execStd", "execMem", "execScan", "execMemBit", "execIndirectScan", "execSortShift"],
        })
    for suite, subcmd in (("Arisca", "arisca"), ("Bitblast", "bv"), ("Kissat", "kissat")):
        if suite in by_suite:
            first_args = re.sub(r"--iters\s+\d+", "--iters 1", str(by_suite[suite][0]["args"]))
            cases.append({
                "name": f"{subcmd}_iters1",
                "suite": suite,
                "subcmd": subcmd,
                "args": shlex.split(first_args),
                "outer_calls": 1,
                "require_exec_nonzero": True,
                "required_exec_keys": ["execStd"],
            })
    return cases


def evaluate_probe_results(
    probe_outputs: dict[str, dict[str, Any]],
    cases: list[dict[str, Any]],
    *,
    max_cow_clones_per_call: float,
) -> dict[str, Any]:
    """Evaluate dynamic kernel fires and linear COW clone bounds across probe outputs."""
    failures: list[str] = []
    cow_checks: dict[str, Any] = {}
    exec_totals: dict[str, int] = {k: 0 for k in DYNAMIC_EXEC_KEYS}

    for case in cases:
        name = case["name"]
        res = probe_outputs.get(name)
        if res is None:
            failures.append(f"missing dynamic probe output for {name}")
            continue
        if int(res.get("returncode", -1)) != 0:
            failures.append(f"probe {name} exited with rc={res.get('returncode')}")
            continue
        counts = res["counts"]
        exec_sum = sum(int(counts.get(k, 0)) for k in DYNAMIC_EXEC_KEYS)
        for k in DYNAMIC_EXEC_KEYS:
            exec_totals[k] += int(counts.get(k, 0))

        if case.get("require_exec_nonzero") and exec_sum <= 0:
            failures.append(f"probe {name} fired 0 dynamic exec* kernels")
        for req_k in case.get("required_exec_keys", ()):
            if int(counts.get(req_k, 0)) <= 0:
                failures.append(f"probe {name} missing dynamic kernel fires for {req_k} (got {counts.get(req_k, 0)})")

        copy_nl = int(counts.get("copy_nonlinear", 0))
        if case.get("expect_zero_cow") and copy_nl != 0:
            failures.append(f"probe {name} expected 0 copy_nonlinear clones, got {copy_nl}")
        elif "outer_calls" in case:
            per_call = copy_nl / float(case["outer_calls"])
            cow_checks[name] = {"copy_nonlinear": copy_nl, "outer_calls": case["outer_calls"], "per_call": per_call}
            if per_call > max_cow_clones_per_call:
                failures.append(
                    f"probe {name} COW clone regression: {per_call:.2f}/call > max {max_cow_clones_per_call:.2f}"
                )
        elif exec_sum > 0:
            clones_per_exec = copy_nl / float(exec_sum)
            cow_checks[name] = {"copy_nonlinear": copy_nl, "exec_sum": exec_sum, "clones_per_exec": clones_per_exec}
            if clones_per_exec >= 0.01:
                failures.append(
                    f"probe {name} excessive COW clone ratio {copy_nl}/{exec_sum} ({clones_per_exec:.4f} >= 0.01)"
                )

    if "lrat_iters1" in probe_outputs and "lrat_iters5" in probe_outputs:
        c1 = int(probe_outputs["lrat_iters1"]["counts"].get("copy_nonlinear", 0))
        c5 = int(probe_outputs["lrat_iters5"]["counts"].get("copy_nonlinear", 0))
        delta_per_iter = (c5 - c1) / 4.0
        cow_checks["lrat_iters5_minus_1_per_iter"] = delta_per_iter
        if delta_per_iter > max_cow_clones_per_call:
            failures.append(
                f"LRAT per-iter COW clone regression: (c5-c1)/4 = {delta_per_iter:.2f} > max {max_cow_clones_per_call:.2f}"
            )

    total_exec_fires = sum(exec_totals.values())
    if cases and any(c.get("require_exec_nonzero") for c in cases) and total_exec_fires <= 0:
        failures.append("total dynamic kernel fires across all probed workloads is 0")

    return {
        "ok": not failures,
        "total_exec_fires": total_exec_fires,
        "exec_totals": exec_totals,
        "cow_clone_checks": cow_checks,
        "per_probe": {k: v["counts"] for k, v in probe_outputs.items()},
        "failures": failures,
    }


def run_dynamic_probe(
    *,
    arch: str,
    bundle_dir: pathlib.Path,
    work_dir: pathlib.Path,
    manifest: dict[str, Any],
    timeout_s: int,
    max_cow_clones_per_call: float,
    vm_flags_mode: str = "auto",
) -> dict[str, Any]:
    """Build wrapped probe binary and run dynamic kernel coverage + COW clone checks."""
    pack64_bin = bundle_dir / "bin/fi_pack64"
    obj_dir = work_dir / f"fi_vm_obj_{arch}_raw_{vm_flags_mode}"
    probe_bin = work_dir / "fi_pack64_road0_probe"
    built_probe, wrapped_keys = build_wrap_probe_binary(
        arch=arch,
        pack64_bin=pack64_bin,
        obj_dir=obj_dir,
        out_probe_bin=probe_bin,
        vm_flags_mode=vm_flags_mode,
    )
    cases = build_probe_cases(manifest)
    probe_outputs: dict[str, dict[str, Any]] = {}
    for case in cases:
        cmd = [str(built_probe), case["subcmd"], "--fi-bundle-dir", str(bundle_dir), *case["args"]]
        res = run_checked(cmd, cwd=bundle_dir, timeout=float(timeout_s))
        counts = parse_probe_counts(res.stderr) if "FI_PROBE_COUNTS " in res.stderr else {}
        probe_outputs[case["name"]] = {
            "returncode": res.returncode,
            "counts": counts,
            "stdout": res.stdout.strip(),
        }
    report = evaluate_probe_results(probe_outputs, cases, max_cow_clones_per_call=max_cow_clones_per_call)
    report["wrapped_symbols"] = wrapped_keys
    return report


def run_check_pack64_vm(require_built: bool = True) -> dict[str, Any]:
    """Run LeanQbe Pack64VM structural/disassembly guard without mutating repository files."""
    cmd = [sys.executable, "-B", str(ROOT / "scripts/check_pack64_vm.py"), "--root", str(ROOT)]
    if require_built:
        cmd.append("--require-built")
    res = run_checked(cmd, timeout=60.0)
    out = "\n".join(x for x in (res.stdout.strip(), res.stderr.strip()) if x)
    return {
        "ok": res.returncode == 0,
        "returncode": res.returncode,
        "output": out,
    }


def format_gate_markdown(report: dict[str, Any]) -> str:
    """Format a concise Markdown summary report from gate evaluation output."""
    chk = report["checks"]
    par = chk["parity"]
    reg = chk["timing_regression"]
    dyn = chk["kernel_coverage_and_cow"]
    raw_c = chk["raw_unmodified_leanc"]
    vm_c = chk["check_pack64_vm"]

    lines = [
        f"# FI-ROAD-0 Raw FastInterp Gate Report (`{report['status']}`)",
        "",
        f"- **Git Rev**: `{report['git_rev']}` | **Arch**: `{report['arch']}` | **Suites**: `{','.join(report['suites'])}`",
        f"- **Runner Budget**: `{report['rounds']}` round(s), `timeout={report['timeout_s']}s` (`<= 180s`, `no_gdb={chk['no_gdb_invoked']}`)",
        f"- **Unmodified leanc**: `{'PASS' if raw_c['ok'] else 'FAIL'}` (`text={raw_c.get('runPackedLoop_text_bytes')}B`, `ind_br={raw_c.get('runPackedLoop_indirect_br')}`, `static_kernels={raw_c.get('static_total_kernels')}`)",
        f"- **check_pack64_vm**: `{'PASS' if vm_c['ok'] else 'FAIL'}`",
        f"- **Parity**: `{'PASS' if par['ok'] else 'FAIL'}` (`{par['passed_workloads']}/{par['total_workloads']}` workloads OK)",
        f"- **GM Regression (`{reg['metric']}`)**: `{'PASS' if reg['ok'] else 'FAIL'}` (`actual={reg['actual_gm']:.3f}x` vs `baseline={reg['baseline_gm']:.3f}x` [{reg['baseline_source']}], `delta={reg['regression_pct']:+.2f}%`, `cap={reg['max_allowed_gm']:.3f}x`, `wall_gm={reg['wall_gm']:.3f}x`)"
        if reg.get("actual_gm") is not None and reg.get("baseline_gm") is not None and reg.get("max_allowed_gm") is not None and reg.get("regression_pct") is not None and reg.get("wall_gm") is not None
        else f"- **GM Regression**: `{'PASS' if reg['ok'] else 'FAIL'}`",
        f"- **Dynamic Kernels & COW**: `{'PASS' if dyn['ok'] else 'FAIL'}` (`exec_fires={dyn.get('total_exec_fires', 0)}`)",
    ]
    if report.get("summary_internal", {}).get("suites"):
        lines.extend(["", stg_fi.format_3lane_markdown(report["summary_internal"])])
    if dyn.get("per_probe"):
        lines.extend([
            "",
            "### Dynamic Kernel Coverage & Linear COW Probe",
            "",
            "| Probe | `copy_nonlinear` | `execStd` | `execMem` | `execScan` | `execLeb128` | `execMemBit` | `execIndScan` | `execSortShift` | `stepPackCold` |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for pname, counts in dyn["per_probe"].items():
            lines.append(
                "| {name} | {cnl} | {estd} | {emem} | {escn} | {eleb} | {embt} | {eind} | {ess} | {cold} |".format(
                    name=pname,
                    cnl=counts.get("copy_nonlinear", 0),
                    estd=counts.get("execStd", 0),
                    emem=counts.get("execMem", 0),
                    escn=counts.get("execScan", 0),
                    eleb=counts.get("execLeb128", 0),
                    embt=counts.get("execMemBit", 0),
                    eind=counts.get("execIndirectScan", 0),
                    ess=counts.get("execSortShift", 0),
                    cold=counts.get("stepPackCold", 0),
                )
            )
    if report["failures"]:
        lines.extend(["", "### Failures", ""])
        for msg in report["failures"]:
            lines.append(f"- {msg}")
    return "\n".join(lines) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="FI-ROAD-0 raw unmodified-leanc build, link, parity, GM, and dynamic kernel gate."
    )
    ap.add_argument("--arch", choices=("x86_64", "aarch64"), default="x86_64")
    ap.add_argument("--suites", default="all", help="Comma-separated suite list or 'all' (8 suites, 29 workloads)")
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Staging bundle directory")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Shared build working directory")
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=None, help="Existing bundle dir (with --skip-stage)")
    ap.add_argument("--skip-stage", action="store_true", help="Reuse existing --bundle-dir without re-staging")
    ap.add_argument("--skip-build", action="store_true", help="Pass --skip-build to stage_fi_8suite_static.py")
    ap.add_argument("--skip-dynamic-probe", action="store_true", help="Skip -Wl,--wrap dynamic kernel/COW probe")
    ap.add_argument("--rounds", type=int, default=1, help="fi_suite_runner palindrome rounds (default 1)")
    ap.add_argument("--timeout", type=int, default=180, help="Max timeout seconds (strictly 1..180, never gdb)")
    ap.add_argument("--per-run-timeout", type=int, default=60, help="Per-invocation timeout passed to fi_suite_runner (<= 180)")
    ap.add_argument("--jobs", type=int, default=0, help="Parallel build/compile jobs (0 = auto)")
    ap.add_argument("--no-pin", action="store_true", help="Pass --no-pin to fi_suite_runner")
    ap.add_argument("--metric", choices=("internal", "wall"), default="internal", help="Primary GM comparison metric")
    ap.add_argument("--baseline-gm", type=float, default=None, help="Explicit baseline FI/clang GM ceiling reference")
    ap.add_argument("--baseline-json", type=pathlib.Path, default=None, help="Previous check_fi_raw_gate JSON report baseline")
    ap.add_argument("--max-regression-pct", type=float, default=DEFAULT_MAX_REGRESSION_PCT)
    ap.add_argument("--max-gm-ratio", type=float, default=None, help="Explicit hard cap on FI/clang GM ratio")
    ap.add_argument("--max-workload-ratio", type=float, default=DEFAULT_MAX_WORKLOAD_RATIO)
    ap.add_argument("--max-cow-clones-per-call", type=float, default=DEFAULT_MAX_COW_CLONES_PER_CALL)
    ap.add_argument("--out-json", type=pathlib.Path, default=None, help="Write clean JSON gate report")
    ap.add_argument("--out-md", type=pathlib.Path, default=None, help="Write Markdown summary report")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    timeout_s = validate_timeout_s(args.timeout)
    per_run_s = validate_timeout_s(min(args.per_run_timeout, timeout_s))
    suites = prof.parse_suites(args.suites)

    tmp_ctx: tempfile.TemporaryDirectory[str] | None = None
    if args.bundle_dir is not None:
        bundle_dir = args.bundle_dir.resolve()
        work_dir = args.work_dir.resolve() if args.work_dir is not None else bundle_dir.parent / "work"
    elif args.out_dir is not None:
        bundle_dir = args.out_dir.resolve()
        work_dir = args.work_dir.resolve() if args.work_dir is not None else bundle_dir.parent / f"{bundle_dir.name}_work"
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="fi_road0_gate_")
        base_tmp = pathlib.Path(tmp_ctx.name)
        bundle_dir = base_tmp / "bundle"
        work_dir = args.work_dir.resolve() if args.work_dir is not None else base_tmp / "work"

    try:
        if not args.skip_stage:
            stage_cmd = [
                sys.executable,
                "-B",
                str(PERF_DIR / "stage_fi_8suite_static.py"),
                "--arch",
                args.arch,
                "--vm-engine",
                "raw",
                "--suites",
                ",".join(suites),
                "--out-dir",
                str(bundle_dir),
                "--work-dir",
                str(work_dir),
            ]
            if args.jobs > 0:
                stage_cmd.extend(["--jobs", str(args.jobs)])
            if args.skip_build:
                stage_cmd.append("--skip-build")
            st_res = run_checked(stage_cmd, timeout=900.0)
            if st_res.returncode != 0:
                err = "\n".join(x for x in (st_res.stdout[-2500:], st_res.stderr[-2500:]) if x)
                git_rev_res = run_checked(["git", "rev-parse", "--short=9", "HEAD"], timeout=10.0)
                fail_msg = f"stage_fi_8suite_static.py failed (rc={st_res.returncode}):\n{err}"
                fail_report: dict[str, Any] = {
                    "schema_version": 1,
                    "gate": "FI-ROAD-0",
                    "status": "FAIL",
                    "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "git_rev": git_rev_res.stdout.strip() if git_rev_res.returncode == 0 else "",
                    "arch": args.arch,
                    "suites": suites,
                    "rounds": args.rounds,
                    "timeout_s": timeout_s,
                    "metric": args.metric,
                    "checks": {
                        "no_gdb_invoked": True,
                        "timeout_within_180s": timeout_s <= MAX_RUNNER_TIMEOUT_S,
                        "raw_unmodified_leanc": {"ok": False, "failures": [fail_msg]},
                        "check_pack64_vm": {"ok": False},
                        "parity": {"ok": False, "passed_workloads": 0, "total_workloads": 0, "failures": []},
                        "timing_regression": {"ok": False, "metric": args.metric, "failures": []},
                        "kernel_coverage_and_cow": {"ok": False, "total_exec_fires": 0, "per_probe": {}, "failures": []},
                    },
                    "summary_internal": {},
                    "summary_wall": {},
                    "failures": [fail_msg],
                }
                md_text = format_gate_markdown(fail_report)
                if args.out_json is not None:
                    args.out_json.parent.mkdir(parents=True, exist_ok=True)
                    args.out_json.write_text(json.dumps(fail_report, indent=2) + "\n", encoding="utf-8")
                if args.out_md is not None:
                    args.out_md.parent.mkdir(parents=True, exist_ok=True)
                    args.out_md.write_text(md_text, encoding="utf-8")
                print(md_text, end="")
                return 1

        manifest_path = bundle_dir / "manifest.json"
        if not manifest_path.is_file():
            raise FileNotFoundError(f"Missing manifest.json at {manifest_path}")
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

        raw_check = evaluate_raw_manifest(manifest, arch=args.arch, suites=suites, work_dir=work_dir)
        vm_check = run_check_pack64_vm(require_built=not args.skip_build)

        runner_bin = bundle_dir / "bin/fi_suite_runner"
        jsonl_out = work_dir / "fi_road0_results.jsonl"
        runner_cmd = [
            str(runner_bin),
            "--manifest",
            str(bundle_dir / "workloads.tsv"),
            "--bundle-dir",
            str(bundle_dir),
            "--out",
            str(jsonl_out),
            "--lanes",
            "all",
            "--rounds",
            str(args.rounds),
            "--reps",
            "1",
            "--order",
            "palindrome",
            "--timeout",
            str(per_run_s),
        ]
        if args.no_pin:
            runner_cmd.append("--no-pin")
        t0 = time.monotonic()
        r_res = run_checked(runner_cmd, cwd=bundle_dir, timeout=float(timeout_s))
        runner_elapsed_s = time.monotonic() - t0
        if r_res.returncode != 0 and not jsonl_out.is_file():
            raise RuntimeError(f"fi_suite_runner failed (rc={r_res.returncode}):\n{r_res.stderr}")

        summary_internal = stg_fi.summarize_3lane_jsonl(jsonl_out, metric="internal")
        summary_wall = stg_fi.summarize_3lane_jsonl(jsonl_out, metric="wall")
        summary_primary = summary_wall if args.metric == "wall" else summary_internal

        base_gm, base_src = resolve_baseline_gm(
            suites,
            baseline_gm=args.baseline_gm,
            baseline_json=args.baseline_json,
            metric=args.metric,
        )
        parity_doc, timing_doc = evaluate_parity_and_regression(
            summary_primary,
            summary_wall,
            expected_workloads=len(manifest.get("workloads", [])),
            baseline_gm=base_gm,
            baseline_source=base_src,
            max_regression_pct=args.max_regression_pct,
            max_gm_ratio=args.max_gm_ratio,
            max_workload_ratio=args.max_workload_ratio,
        )
        if len(suites) == len(ana.SUITE_ORDER) and parity_doc["total_workloads"] != EXPECTED_FULL_WORKLOADS:
            parity_doc["ok"] = False
            parity_doc["failures"].append(
                f"full 8-suite gate requires {EXPECTED_FULL_WORKLOADS} workloads, got {parity_doc['total_workloads']}"
            )
        if r_res.returncode != 0:
            parity_doc["ok"] = False
            parity_doc["failures"].append(f"fi_suite_runner exited with non-zero rc={r_res.returncode}")

        if args.skip_dynamic_probe:
            dyn_doc: dict[str, Any] = {
                "ok": True,
                "skipped": True,
                "total_exec_fires": 0,
                "per_probe": {},
                "failures": [],
            }
        else:
            dyn_doc = run_dynamic_probe(
                arch=args.arch,
                bundle_dir=bundle_dir,
                work_dir=work_dir,
                manifest=manifest,
                timeout_s=timeout_s,
                max_cow_clones_per_call=args.max_cow_clones_per_call,
            )

        all_failures = [
            *raw_check["failures"],
            *([] if vm_check["ok"] else [f"check_pack64_vm failed: {vm_check['output']}"]),
            *parity_doc["failures"],
            *timing_doc["failures"],
            *dyn_doc["failures"],
        ]
        report = {
            "schema_version": 1,
            "gate": "FI-ROAD-0",
            "status": "PASS" if not all_failures else "FAIL",
            "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "git_rev": manifest.get("git_rev", ""),
            "arch": args.arch,
            "suites": suites,
            "rounds": args.rounds,
            "timeout_s": timeout_s,
            "runner_elapsed_s": round(runner_elapsed_s, 3),
            "metric": args.metric,
            "checks": {
                "no_gdb_invoked": True,
                "timeout_within_180s": timeout_s <= MAX_RUNNER_TIMEOUT_S,
                "raw_unmodified_leanc": raw_check,
                "check_pack64_vm": vm_check,
                "parity": parity_doc,
                "timing_regression": timing_doc,
                "kernel_coverage_and_cow": dyn_doc,
            },
            "summary_internal": summary_internal,
            "summary_wall": summary_wall,
            "failures": all_failures,
        }

        md_text = format_gate_markdown(report)
        if args.out_json is not None:
            args.out_json.parent.mkdir(parents=True, exist_ok=True)
            args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        if args.out_md is not None:
            args.out_md.parent.mkdir(parents=True, exist_ok=True)
            args.out_md.write_text(md_text, encoding="utf-8")
        print(md_text, end="")
        return 0 if report["status"] == "PASS" else 1
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    raise SystemExit(main())
