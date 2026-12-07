#!/usr/bin/env python3
"""Clang dispatch-flag & Generic Multi-Suite PGO sweep harness for Pack64VM.

Recompiles only `Pack64VM.c` (and `Pack64VMStep.c` when split) from a prebuilt
`fastinterp_bench` `.lake/build` directory, checks `scripts/check_pack64_vm.py`,
inspects `objdump -dr` indirect jump-table counts and `perf stat` (if permitted),
deduplicates identical `runPackedLoop` codegen classes, runs pinned interleaved
triage to pick the top 3 variants, and evaluates Baseline vs top 3 variants
across all 8 C0 suites + 18 Kissat CNFs with best-of-R pinned timing and
full `self-test` + `rc`/`chk` parity against native C (`clang -O3`).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import ctypes
import dataclasses
import hashlib
import json
import math
import os
import pathlib
import random
import re
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import time
from typing import Any

DEFAULT_P0A_BUILD_DIR = pathlib.Path(
    "/usr/local/google/home/andreser/kraken/leanqbe/wt/perf-fastinterp-p0a-bench-truth/.lake/build"
)
DEFAULT_SCRATCH_CLANG = pathlib.Path(
    "/usr/local/google/home/andreser/.gemini/jetski/brain/"
    "ad74adeb-c945-4c68-8e5a-2fcbac9e36e8/scratch/bin/clang"
)
CROSSTOOL_LLVM_ROOT = pathlib.Path(
    "/google/src/head/depot/google3/third_party/crosstool/v18/stable/installs/llvm"
)
KV_RE = re.compile(r"(\w+)=([^\s]+)")
LOOP_SYM_RE = re.compile(r"<lp_LeanQbe_LeanQbe_T_FastInterp_runPackedLoop___redArg>:")
STEP_SYM_RE = re.compile(r"<lp_LeanQbe_LeanQbe_T_FastInterp_stepPacked___redArg>:")
HDR_RE = re.compile(r"^[0-9a-fA-F]+\s+<[^>]+>:\s*$")
JMP_IND_RE = re.compile(r"\bjmpq?\s+\*%")

BASE_LEAN_CFLAGS = [
    "-fstack-clash-protection",
    "-ffp-contract=off",
    "-fdata-sections",
    "-ffunction-sections",
    "-fPIC",
    "-fvisibility=hidden",
    "-Wno-unused-command-line-argument",
    "-O3",
    "-DNDEBUG",
    "-DLEAN_EXPORTING",
]

PGO_UNSPLIT_CALLSITE_GUARD = [
    "-mllvm", "-hot-callsite-threshold=0",
    "-mllvm", "-locally-hot-callsite-threshold=0",
    "-mllvm", "-inline-cold-callsite-threshold=0",
]


@dataclasses.dataclass
class VariantSpec:
    name: str
    flags: list[str]
    is_pgo: bool = False
    group: str = "flag"


@dataclasses.dataclass
class CompileResult:
    name: str
    flags: list[str]
    is_pgo: bool
    group: str
    compile_sec: float
    vm_obj: str
    step_obj: str | None
    check_rc: int
    check_msg: str
    loop_jmp_count: int
    step_jmp_count: int
    loop_insn_lines: int
    loop_text_bytes: int
    loop_rodata_bytes: int
    loop_sha256: str


def resolve_repo_root(explicit_root: str | None) -> pathlib.Path:
    if explicit_root:
        return pathlib.Path(explicit_root).resolve()
    return pathlib.Path(__file__).resolve().parents[3]


def resolve_build_dir(root: pathlib.Path, explicit: str | None) -> pathlib.Path:
    cands = [pathlib.Path(explicit)] if explicit else [
        root / ".lake/build",
        DEFAULT_P0A_BUILD_DIR,
    ]
    for cand in cands:
        rsp = cand / "bin/fastinterp_bench.rsp"
        vm_c = cand / "ir/LeanQbe/T/FastInterp/Pack64VM.c"
        if rsp.is_file() and vm_c.is_file():
            return cand.resolve()
    raise SystemExit(
        f"ERROR: could not find prebuilt fastinterp_bench.rsp + Pack64VM.c in {cands}"
    )


def find_lean_toolchain_dir(root: pathlib.Path) -> pathlib.Path:
    tc_file = root / "lean-toolchain"
    if tc_file.is_file():
        tc_raw = tc_file.read_text(encoding="utf-8").strip()
        tail = tc_raw.split(":", 1)[-1]
        base = pathlib.Path.home() / ".elan/toolchains"
        if base.is_dir():
            for cand in [base / tc_raw.replace("/", "--").replace(":", "---"), *sorted(base.glob(f"*{tail}*"))]:
                if (cand / "include/lean/lean.h").is_file():
                    return cand
    elan = shutil.which("elan")
    if elan:
        res = subprocess.run([elan, "which", "lean"], cwd=str(root), capture_output=True, text=True)
        if res.returncode == 0 and res.stdout.strip():
            tc = pathlib.Path(res.stdout.strip()).resolve().parent.parent
            if (tc / "include/lean/lean.h").is_file():
                return tc
    raise SystemExit("ERROR: could not locate Lean toolchain directory containing include/lean/lean.h")


def resolve_compilers(cc_arg: str | None, tc_dir: pathlib.Path) -> tuple[str, str]:
    """Return `(c99_link_cc, lean_clang)` where `lean_clang` uses Lean's clang sysroot."""
    if cc_arg:
        c99_cc = cc_arg
    elif DEFAULT_SCRATCH_CLANG.is_file() and os.access(DEFAULT_SCRATCH_CLANG, os.X_OK):
        c99_cc = str(DEFAULT_SCRATCH_CLANG)
    else:
        c99_cc = shutil.which("clang") or "clang"

    tc_clang = tc_dir / "bin/clang"
    if tc_clang.is_file() and os.access(tc_clang, os.X_OK):
        lean_cc = str(tc_clang)
    else:
        lean_cc = c99_cc
    return c99_cc, lean_cc


def resolve_pgo_tools(tc_dir: pathlib.Path) -> tuple[str | None, str | None]:
    profdata = shutil.which("llvm-profdata")
    if not profdata and (CROSSTOOL_LLVM_ROOT / "bin/llvm-profdata").is_file():
        profdata = str(CROSSTOOL_LLVM_ROOT / "bin/llvm-profdata")

    prof_rt = None
    for cand in [
        *sorted((tc_dir / "lib/clang").glob("*/lib/*linux*/libclang_rt.profile.a")),
        CROSSTOOL_LLVM_ROOT / "lib/clang/google3-trunk/lib/x86_64-grtev4-linux-gnu/libclang_rt.profile.a",
    ]:
        if cand.is_file():
            prof_rt = str(cand)
            break
    return profdata, prof_rt


def probe_perf_availability() -> tuple[bool, str]:
    perf_bin = shutil.which("perf")
    if not perf_bin:
        return False, "no `perf` binary in PATH"
    res = subprocess.run([perf_bin, "stat", "-e", "cycles", "/bin/true"], capture_output=True, text=True)
    if res.returncode == 0:
        return True, perf_bin
    paranoid = pathlib.Path("/proc/sys/kernel/perf_event_paranoid").read_text().strip() if pathlib.Path("/proc/sys/kernel/perf_event_paranoid").is_file() else "?"
    return False, f"perf stat failed (perf_event_paranoid={paranoid})"


def maybe_run_perf_stat(
    perf_ok: bool,
    perf_info: str,
    eval_bins: list[tuple[str, pathlib.Path]],
    wk_dir: pathlib.Path,
    cnfs: list[pathlib.Path],
    cpu_override: int | None,
) -> dict[str, Any]:
    """Run `perf stat` HW counters across eval binaries when permitted, else record reason."""
    events = "cycles,instructions,branches,branch-misses,L1-dcache-loads,L1-dcache-load-misses"
    if not perf_ok:
        return {"available": False, "events": events, "reason": perf_info, "per_variant": {}}
    per_var: dict[str, str] = {}
    probe_args = ["--serial", "kissat", "--work-mib", "4", "--fuel", "1000000000", str(cnfs[9])]
    for nm, bp in eval_bins:
        cpu, _ = (cpu_override, 1.0) if cpu_override is not None else pick_idle_cpu()
        res = subprocess.run(
            ["taskset", "-c", str(cpu), perf_info, "stat", "-e", events, str(bp), *probe_args],
            capture_output=True, text=True,
        )
        per_var[nm] = res.stderr.strip()
    return {"available": True, "events": events, "reason": perf_info, "per_variant": per_var}


def pick_idle_cpu(sample_sec: float = 0.12) -> tuple[int, float]:
    allowed = sorted(os.sched_getaffinity(0))

    def read_stat() -> dict[int, tuple[int, int]]:
        out: dict[int, tuple[int, int]] = {}
        for ln in pathlib.Path("/proc/stat").read_text(encoding="utf-8").splitlines():
            if ln.startswith("cpu") and ln[3:4].isdigit():
                ps = ln.split()
                vals = [int(x) for x in ps[1:9]]
                idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
                out[int(ps[0][3:])] = (idle, sum(vals))
        return out

    s0 = read_stat()
    time.sleep(sample_sec)
    s1 = read_stat()
    idle_frac = {
        c: (s1[c][0] - s0[c][0]) / max(1, s1[c][1] - s0[c][1])
        for c in allowed
        if c in s0 and c in s1
    }
    best_cpu, best_sc = allowed[0], (-1.0, -1.0)
    for c in allowed:
        sib_p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
        sibs = [c]
        if sib_p.is_file():
            sibs = []
            for part in sib_p.read_text(encoding="utf-8").strip().split(","):
                if "-" in part:
                    a, b = part.split("-", 1)
                    sibs.extend(range(int(a), int(b) + 1))
                else:
                    sibs.append(int(part))
        sc = (min(idle_frac.get(x, 0.5) for x in sibs), idle_frac.get(c, 0.5))
        if sc > best_sc:
            best_sc, best_cpu = sc, c
    return best_cpu, idle_frac.get(best_cpu, 1.0)


def read_cpu_base_ghz() -> float:
    for p in [
        pathlib.Path("/sys/devices/system/cpu/cpu0/cpufreq/base_frequency"),
        pathlib.Path("/sys/devices/system/cpu/cpu0/cpufreq/scaling_max_freq"),
    ]:
        if p.is_file():
            return int(p.read_text().strip()) / 1e6
    for ln in pathlib.Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
        if ln.startswith("cpu MHz"):
            return float(ln.split(":", 1)[1].strip()) / 1e3
    return 2.0


def inspect_object(
    root: pathlib.Path, vm_obj: pathlib.Path, step_obj: pathlib.Path | None
) -> tuple[int, str, int, int, int, int, int, str]:
    chk_cmd = [sys.executable, "-B", str(root / "scripts/check_pack64_vm.py"), "--root", str(root)]
    if step_obj is not None:
        chk_cmd.extend(["--obj", str(step_obj)])
    chk_cmd.extend(["--obj", str(vm_obj)])
    chk = subprocess.run(chk_cmd, capture_output=True, text=True)
    chk_msg = (chk.stdout + "\n" + chk.stderr).strip()

    def scan_obj(path: pathlib.Path, sym_re: re.Pattern[str]) -> tuple[int, int, str]:
        od = subprocess.check_output(["objdump", "-dr", str(path)], text=True)
        in_fn = False
        lines: list[str] = []
        jmps = 0
        for ln in od.splitlines():
            if sym_re.search(ln):
                in_fn = True
                continue
            if in_fn:
                if HDR_RE.match(ln) or ln.startswith("Disassembly of section"):
                    break
                lines.append(ln)
                if JMP_IND_RE.search(ln):
                    jmps += 1
        h = hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()[:12]
        return jmps, len(lines), h

    loop_jmps, loop_insns, loop_sha = scan_obj(vm_obj, LOOP_SYM_RE)
    step_jmps, _, _ = scan_obj(step_obj if step_obj else vm_obj, STEP_SYM_RE)

    sz = subprocess.check_output(["size", "-A", str(vm_obj)], text=True)
    loop_text = 0
    loop_rodata = 0
    for ln in sz.splitlines():
        if "runPackedLoop___redArg" in ln:
            ps = ln.split()
            if ps[0].startswith(".text."):
                loop_text = int(ps[1])
            elif ps[0].startswith(".rodata."):
                loop_rodata = int(ps[1])

    return chk.returncode, chk_msg, loop_jmps, step_jmps, loop_insns, loop_text, loop_rodata, loop_sha


def compile_pack64_variant(
    root: pathlib.Path,
    lean_cc: str,
    tc_dir: pathlib.Path,
    vm_c: pathlib.Path,
    step_c: pathlib.Path | None,
    out_dir: pathlib.Path,
    spec: VariantSpec,
) -> CompileResult:
    vdir = out_dir / "objs"
    vdir.mkdir(parents=True, exist_ok=True)
    inc_flags = [
        "-I", str(tc_dir / "include"),
        "--sysroot", str(tc_dir),
        "-nostdinc",
        "-isystem", str(tc_dir / "include/clang"),
    ]
    vm_obj = vdir / f"{spec.name}_Pack64VM.o"
    step_obj = (vdir / f"{spec.name}_Pack64VMStep.o") if step_c else None

    t0 = time.time()
    subprocess.run(
        [lean_cc, "-c", "-o", str(vm_obj), str(vm_c), *inc_flags, *BASE_LEAN_CFLAGS, *spec.flags],
        check=True,
    )
    if step_c and step_obj:
        subprocess.run(
            [lean_cc, "-c", "-o", str(step_obj), str(step_c), *inc_flags, *BASE_LEAN_CFLAGS, *spec.flags],
            check=True,
        )
    dt = time.time() - t0

    chk_rc, chk_msg, loop_j, step_j, loop_ins, l_text, l_ro, l_sha = inspect_object(root, vm_obj, step_obj)
    return CompileResult(
        name=spec.name,
        flags=list(spec.flags),
        is_pgo=spec.is_pgo,
        group=spec.group,
        compile_sec=round(dt, 2),
        vm_obj=str(vm_obj),
        step_obj=str(step_obj) if step_obj else None,
        check_rc=chk_rc,
        check_msg=chk_msg,
        loop_jmp_count=loop_j,
        step_jmp_count=step_j,
        loop_insn_lines=loop_ins,
        loop_text_bytes=l_text,
        loop_rodata_bytes=l_ro,
        loop_sha256=l_sha,
    )


def relink_fastinterp_bench(
    c99_cc: str,
    build_dir: pathlib.Path,
    vm_obj: str,
    step_obj: str | None,
    out_bin: pathlib.Path,
    extra_link_args: list[str] | None = None,
) -> None:
    rsp_toks = shlex.split((build_dir / "bin/fastinterp_bench.rsp").read_text(encoding="utf-8"))
    new_toks: list[str] = []
    for t in rsp_toks:
        if t.endswith("/Pack64VM.c.o.export") or t.endswith("/Pack64VM.c.o"):
            new_toks.append(vm_obj)
        elif step_obj and (t.endswith("/Pack64VMStep.c.o.export") or t.endswith("/Pack64VMStep.c.o")):
            new_toks.append(step_obj)
        else:
            new_toks.append(t)
    if extra_link_args:
        new_toks.extend(extra_link_args)
    rsp_path = out_bin.with_suffix(".rsp")
    rsp_path.write_text("\n".join(f'"{t}"' for t in new_toks) + "\n", encoding="utf-8")
    subprocess.run([c99_cc, "-o", str(out_bin), f"@{rsp_path}"], check=True)


def generate_generic_pgo_profile(
    root: pathlib.Path,
    build_dir: pathlib.Path,
    c99_cc: str,
    lean_cc: str,
    tc_dir: pathlib.Path,
    profdata_bin: str,
    prof_rt: str,
    out_dir: pathlib.Path,
) -> pathlib.Path:
    """Train generic multi-suite PGO using tiny non-benchmark workloads (0 benchmark CNFs)."""
    pgo_dir = out_dir / "pgo"
    raw_dir = pgo_dir / "profraw"
    train_dir = pgo_dir / "train_inputs"
    for d in (pgo_dir, raw_dir, train_dir):
        d.mkdir(parents=True, exist_ok=True)
    for f in raw_dir.glob("*"):
        f.unlink()

    vm_c = build_dir / "ir/LeanQbe/T/FastInterp/Pack64VM.c"
    step_c_cand = build_dir / "ir/LeanQbe/T/FastInterp/Pack64VMStep.c"
    step_c = step_c_cand if step_c_cand.is_file() else None

    gen_spec = VariantSpec("pgo_gen", [f"-fprofile-generate={raw_dir}"], is_pgo=True, group="pgo_gen")
    gen_res = compile_pack64_variant(root, lean_cc, tc_dir, vm_c, step_c, pgo_dir, gen_spec)
    gen_bin = pgo_dir / "fastinterp_bench_pgo_gen"
    relink_fastinterp_bench(
        c99_cc, build_dir, gen_res.vm_obj, gen_res.step_obj, gen_bin,
        extra_link_args=["-Wl,-u,__llvm_profile_runtime", prof_rt],
    )

    # Synthetic tiny SAT/UNSAT training CNFs completely disjoint from the 18 benchmark CNFs.
    (train_dir / "sat3.cnf").write_text("p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n", encoding="utf-8")
    (train_dir / "php_3_2.cnf").write_text(
        "p cnf 6 9\n1 2 0\n3 4 0\n5 6 0\n-1 -3 0\n-1 -5 0\n-3 -5 0\n-2 -4 0\n-2 -6 0\n-4 -6 0\n",
        encoding="utf-8",
    )
    for n, m, seed in [(20, 85, 99), (25, 115, 101)]:
        rng = random.Random(seed)
        cls = [
            " ".join(str(v if rng.getrandbits(1) else -v) for v in rng.sample(range(1, n + 1), 3)) + " 0"
            for _ in range(m)
        ]
        (train_dir / f"train_r3_{n}_{m}.cnf").write_text(f"p cnf {n} {m}\n" + "\n".join(cls) + "\n", encoding="utf-8")

    train_cmds = [
        [str(gen_bin), "--serial", "collatz", "--n", "27", "--fuel", "200", "--iters", "500"],
        [str(gen_bin), "--serial", "collatz", "--sweep", "--n", "500", "--fuel", "200", "--iters", "1"],
        [str(gen_bin), "--serial", "uf", "--mode", "call", "--n", "256", "--rounds", "4", "--iters", "1"],
        [str(gen_bin), "--serial", "uf", "--mode", "inline", "--n", "256", "--rounds", "4", "--iters", "1"],
        [str(gen_bin), "--serial", "lrat", "--work-bytes", "512", "--iters", "100"],
        [str(gen_bin), "--serial", "bignum", "--case", "bn_mul_16", "--iters", "5"],
        [str(gen_bin), "--serial", "bignum", "--case", "bn_add_64", "--iters", "5"],
        [str(gen_bin), "--serial", "bignum", "--case", "bn_divmod_64_32", "--iters", "2"],
        [str(gen_bin), "--serial", "arisca", "--work-bytes", "16384", "--iters", "20"],
        [str(gen_bin), "--serial", "bv", "--fuel", "16", "--work-bytes", "4096", "--iters", "50"],
        [str(gen_bin), "--serial", "cec", "--work-bytes", "4096", "--iters", "50"],
        [
            str(gen_bin), "--serial", "kissat", "--work-mib", "1", "--fuel", "1000000", "--iters", "3",
            str(train_dir / "sat3.cnf"),
            str(train_dir / "php_3_2.cnf"),
            str(train_dir / "train_r3_20_85.cnf"),
            str(train_dir / "train_r3_25_115.cnf"),
        ],
    ]
    for cmd in train_cmds:
        subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)

    raws = sorted(str(p) for p in raw_dir.glob("*.profraw"))
    if not raws:
        raise RuntimeError(f"PGO training produced no .profraw files in {raw_dir}")
    profdata_path = pgo_dir / "vm_generic_multisuite.profdata"
    subprocess.run([profdata_bin, "merge", f"-output={profdata_path}", *raws], check=True)
    return profdata_path


def build_variant_grid(profdata_path: pathlib.Path | None, is_split: bool) -> list[VariantSpec]:
    grid: list[VariantSpec] = [
        VariantSpec("baseline", [], group="baseline"),
        *[VariantSpec(f"dfa_{r}", ["-mllvm", f"-dfa-max-cloned-rate={r}"], group="dfa") for r in (500, 1000, 2000, 5000, 10000)],
        *[
            VariantSpec(
                f"td_p{p}_i{i}",
                ["-mllvm", f"-tail-dup-placement-threshold={p}", "-mllvm", f"-tail-dup-indirect-size={i}"],
                group="tail_dup",
            )
            for p, i in ((12, 20), (20, 20), (20, 50), (40, 20), (40, 50))
        ],
        VariantSpec(
            "jt100_nat_nosem",
            ["-march=native", "-fno-semantic-interposition", "-mllvm", "-jump-threading-threshold=100"],
            group="jt_native",
        ),
        VariantSpec("nat_nosem", ["-march=native", "-fno-semantic-interposition"], group="native"),
        VariantSpec(
            "nat_nosem_td20_50",
            ["-march=native", "-fno-semantic-interposition", "-mllvm", "-tail-dup-placement-threshold=20", "-mllvm", "-tail-dup-indirect-size=50"],
            group="native_td",
        ),
        VariantSpec(
            "td12_20_al32",
            [
                "-fno-semantic-interposition",
                "-falign-functions=32", "-falign-loops=32",
                "-mllvm", "-tail-dup-placement-threshold=12", "-mllvm", "-tail-dup-indirect-size=20",
            ],
            group="portable_td_align",
        ),
        VariantSpec(
            "td20_50_al32",
            [
                "-fno-semantic-interposition",
                "-falign-functions=32", "-falign-loops=32",
                "-mllvm", "-tail-dup-placement-threshold=20", "-mllvm", "-tail-dup-indirect-size=50",
            ],
            group="portable_td_align",
        ),
        VariantSpec(
            "nat_align32_td20_50",
            [
                "-march=native", "-fno-semantic-interposition",
                "-falign-functions=32", "-falign-loops=32",
                "-mllvm", "-tail-dup-placement-threshold=20", "-mllvm", "-tail-dup-indirect-size=50",
            ],
            group="native_td_align",
        ),
    ]
    if profdata_path is not None:
        guard = [] if is_split else PGO_UNSPLIT_CALLSITE_GUARD
        pgo_f = [f"-fprofile-use={profdata_path}", *guard]
        grid.extend([
            VariantSpec("pgo_base", pgo_f, is_pgo=True, group="pgo"),
            VariantSpec("pgo_nat", [*pgo_f, "-march=native", "-fno-semantic-interposition"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_nat_al32", [*pgo_f, "-march=native", "-fno-semantic-interposition", "-falign-functions=32", "-falign-loops=32"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td12_20", [*pgo_f, "-mllvm", "-tail-dup-placement-threshold=12", "-mllvm", "-tail-dup-indirect-size=20"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td12_20_al32", [*pgo_f, "-falign-functions=32", "-falign-loops=32", "-mllvm", "-tail-dup-placement-threshold=12", "-mllvm", "-tail-dup-indirect-size=20"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td20_50", [*pgo_f, "-mllvm", "-tail-dup-placement-threshold=20", "-mllvm", "-tail-dup-indirect-size=50"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td40_50", [*pgo_f, "-mllvm", "-tail-dup-placement-threshold=40", "-mllvm", "-tail-dup-indirect-size=50"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td20_50_nat", [*pgo_f, "-march=native", "-fno-semantic-interposition", "-mllvm", "-tail-dup-placement-threshold=20", "-mllvm", "-tail-dup-indirect-size=50"], is_pgo=True, group="pgo"),
            VariantSpec("pgo_td40_50_nat_al32", [*pgo_f, "-march=native", "-fno-semantic-interposition", "-falign-functions=32", "-falign-loops=32", "-mllvm", "-tail-dup-placement-threshold=40", "-mllvm", "-tail-dup-indirect-size=50"], is_pgo=True, group="pgo"),
        ])
    return grid


def prepare_workloads(root: pathlib.Path, out_dir: pathlib.Path) -> tuple[pathlib.Path, list[pathlib.Path]]:
    wk_dir = out_dir / "workloads"
    cnf_dir = out_dir / "cnfs"
    can_dir = out_dir / "canaries"
    for d in (wk_dir, cnf_dir, can_dir):
        d.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, "-B", str(root / "bench/fastinterp/gen_c0_workloads.py"), "--root", str(root), "--out-dir", str(wk_dir)], check=True)
    subprocess.run([sys.executable, "-B", str(root / "bench/kissat/gen_canary_cnfs.py"), str(can_dir)], check=True, stdout=subprocess.DEVNULL)

    sys.path.insert(0, str(root / "bench/kissat"))
    from cnf_families import gen_php, gen_rand3sat, write_cnf  # noqa: E402

    for p in (4, 5, 6, 7):
        nv, cls = gen_php(p, p - 1)
        write_cnf(str(cnf_dir / f"php_{p}_{p-1}.cnf"), nv, cls)
    for n, m, seed, tag in [
        (50, 200, 1, "r3sat_50_200_sat"),
        (75, 320, 3, "r3sat_75_320_sat"),
        (50, 230, 2, "r3sat_50_230_unsat"),
        (100, 426, 7, "r3sat_100_426_unsat"),
    ]:
        nv, cls = gen_rand3sat(n, m, seed)
        write_cnf(str(cnf_dir / f"{tag}.cnf"), nv, cls)

    cnfs = [
        cnf_dir / "php_4_3.cnf",
        cnf_dir / "php_5_4.cnf",
        cnf_dir / "php_6_5.cnf",
        cnf_dir / "php_7_6.cnf",
        cnf_dir / "r3sat_50_200_sat.cnf",
        cnf_dir / "r3sat_75_320_sat.cnf",
        cnf_dir / "r3sat_50_230_unsat.cnf",
        cnf_dir / "r3sat_100_426_unsat.cnf",
        can_dir / "c01_bva_prod6_8x32.cnf",
        can_dir / "c02_miter_add16.cnf",
        can_dir / "c03_sweep_cone230.cnf",
        can_dir / "c04_xor3_sys_n60.cnf",
        can_dir / "c04_urquhart_u4.cnf",
        can_dir / "c06_deep_chrono_180.cnf",
        can_dir / "c08_pebbling_h8.cnf",
        can_dir / "c08_schur_3_14.cnf",
        can_dir / "c08_mycielski5_4col.cnf",
        can_dir / "c09_big_backbone_500.cnf",
    ]
    return wk_dir, cnfs


def build_native_c_baselines(root: pathlib.Path, c99_cc: str, out_dir: pathlib.Path) -> dict[str, pathlib.Path]:
    c_dir = out_dir / "native_c"
    c_ext = c_dir / "c0_ext"
    k_c0 = c_dir / "kissat_c0"
    c_dir.mkdir(parents=True, exist_ok=True)
    c_ext.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["CC"] = c99_cc

    subprocess.run(
        ["bash", str(root / "bench/kissat/build_c0_direct.sh"), "--out-dir", str(k_c0), "--out", str(c_dir / "kissat_c")],
        check=True, env=env,
    )
    subprocess.run(
        [sys.executable, "-B", str(root / "bench/fastinterp/extract_c0_prog.py"), "--root", str(root), "--out-dir", str(c_ext), "--target", "all"],
        check=True,
    )

    c0_flags = [
        "-std=c99", "-O3", "-fwrapv", "-fno-strict-aliasing", "-Wall", "-Wextra", "-Werror",
        "-Wno-unused-variable", "-Wno-unused-parameter", f"-I{root / 'LeanQbe/T/Frontend/C0'}",
    ]
    drv_flags = ["-std=c99", "-O3", "-Wall", "-Wextra", "-Werror"]
    drv = str(root / "bench/fastinterp/c0_bench_driver.c")

    for src in ("arisca_c0.c", "bignum_r0.c", "bignum_r1.c", "bitblast_c0.c", "cec_c0.c"):
        subprocess.run([c99_cc, *c0_flags, "-c", str(c_ext / src), "-o", str(c_ext / f"{pathlib.Path(src).stem}.o")], check=True)
    subprocess.run([c99_cc, *c0_flags, "-c", str(root / "bench/fastinterp/lrat_bytes_c.c"), "-o", str(c_ext / "lrat_bytes_c.o")], check=True)

    k_objs = sorted(str(p) for p in (k_c0 / "obj_fidelity").glob("src_*.o"))
    links = {
        "collatz_c": ["-DBENCH_COLLATZ", "-DCOLLATZ_IN_C", drv],
        "uf_c": ["-DBENCH_UF", "-DUF_IN_C", drv],
        "lrat_c": ["-DBENCH_LRAT", drv, str(c_ext / "lrat_bytes_c.o")],
        "bignum_c": ["-DBENCH_BIGNUM", drv, str(c_ext / "bignum_r0.o"), str(c_ext / "bignum_r1.o")],
        "arisca_c": ["-DBENCH_ARISCA", drv, str(c_ext / "arisca_c0.o")],
        "bv_c": ["-DBENCH_BV", drv, str(c_ext / "bitblast_c0.o"), *k_objs],
        "cec_c": ["-DBENCH_CEC", drv, str(c_ext / "cec_c0.o"), str(c_ext / "bitblast_c0.o"), *k_objs],
    }
    out_bins: dict[str, pathlib.Path] = {"kissat_c": c_dir / "kissat_c"}
    for name, args in links.items():
        b = c_dir / name
        subprocess.run([c99_cc, *drv_flags, *args, "-o", str(b)], check=True)
        out_bins[name] = b
    return out_bins


def parse_fi_rows(stdout: str) -> list[tuple[str, str, int, str, float]]:
    """Return `(suite, key, rc, chk, runSafe_ms)` rows from `fastinterp_bench` stdout."""
    rows: list[tuple[str, str, int, str, float]] = []
    for raw in stdout.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        kv = dict(KV_RE.findall(ln))
        if "bench" not in kv or "runSafe_ms" not in kv:
            continue
        b = kv["bench"]
        rc = int(kv["rc"])
        chk = kv.get("got_chk") or kv.get("chk", "")
        ms = float(kv["runSafe_ms"])
        if b == "collatz":
            key = "collatz_sweep" if kv.get("mode") == "sweep" else f"collatz_{kv['n']}"
            suite = "Collatz"
        elif b == "lrat":
            key = "lrat_nv" if int(kv["cnf_bytes"]) < 100 else "lrat_chain"
            suite = "LRAT"
        elif b == "uf":
            key = f"uf_{kv['mode']}"
            suite = "UnionFind"
        elif b == "bignum":
            key = f"bignum_{kv['case']}"
            suite = "BigNum"
        elif b == "arisca":
            key = "arisca_mul2" if int(kv["aig_bytes"]) < 100 else "arisca_u16"
            suite = "Arisca"
        elif b == "bv":
            key = "bv_triv" if int(kv["prog_bytes"]) < 100 else "bv_dist5"
            suite = "Bitblast"
        elif b == "cec":
            key = "cec_nv" if int(kv["prob_bytes"]) < 100 else "cec_mul5"
            suite = "Cec"
        elif b == "kissat":
            key = f"kissat:{pathlib.Path(kv['file']).name}"
            suite = "Kissat"
            if kv.get("model") == "FAIL":
                raise RuntimeError(f"Kissat model verification failed on {kv['file']}")
        else:
            continue
        rows.append((suite, key, rc, chk, ms))
    return rows


def parse_native_c_rows(tag: str, stdout: str) -> list[tuple[str, int, str, float]]:
    rows: list[tuple[str, int, str, float]] = []
    for raw in stdout.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        if "\t" in ln:
            parts = ln.split("\t")
            key = f"kissat:{pathlib.Path(parts[0]).name}"
            rows.append((key, int(parts[1]), "", float(parts[2])))
        else:
            kv = dict(KV_RE.findall(ln))
            key = f"bignum_{kv['case']}" if tag == "bignum" else tag
            rows.append((key, int(kv["rc"]), kv.get("chk", ""), float(kv["ms"])))
    return rows


def run_interleaved_fi_suite(
    bins: list[tuple[str, pathlib.Path]],
    fi_args: list[str],
    reps: int,
    rounds: int,
    cpu_override: int | None,
) -> dict[str, dict[str, tuple[int, str, list[float]]]]:
    """Run interleaved rounds of `[bin_0, ..., bin_{k-1}]` on freshly picked idle cores."""
    nb = len(bins)
    per_bin_samples: dict[str, dict[str, tuple[int, str, list[float]]]] = {name: {} for name, _ in bins}
    ref_parity: dict[str, tuple[int, str]] = {}

    for r_idx in range(rounds):
        cpu, _ = (cpu_override, 1.0) if cpu_override is not None else pick_idle_cpu()
        rot = r_idx % nb
        order = list(range(rot, nb)) + list(range(0, rot))
        for bi in order:
            bname, bpath = bins[bi]
            cmd = ["taskset", "-c", str(cpu), str(bpath), "--serial", "--reps", str(reps), *fi_args]
            res = subprocess.run(cmd, capture_output=True, text=True, check=True)
            rows = parse_fi_rows(res.stdout)
            for suite, key, rc, chk, ms in rows:
                if key in ref_parity:
                    erc, echk = ref_parity[key]
                    if rc != erc:
                        raise RuntimeError(f"rc mismatch on {key} ({bname}): {rc} != {erc}")
                    if echk and chk and chk.lower() != echk.lower():
                        raise RuntimeError(f"chk mismatch on {key} ({bname}): {chk} != {echk}")
                else:
                    ref_parity[key] = (rc, chk)
                prev = per_bin_samples[bname].get(key)
                if prev is None:
                    per_bin_samples[bname][key] = (rc, chk, [ms])
                else:
                    prev[2].append(ms)
        print(f"    round {r_idx + 1}/{rounds} on cpu={cpu} done", flush=True)
    return per_bin_samples


def geomean(xs: list[float]) -> float:
    pos = [x for x in xs if x > 0.0]
    return math.exp(sum(math.log(x) for x in pos) / len(pos)) if pos else float("nan")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", default=None)
    ap.add_argument("--build-dir", default=None)
    ap.add_argument("--out-dir", default="/tmp/fi6_sweep")
    ap.add_argument("--cc", default=None)
    ap.add_argument("--mode", choices=["compile-only", "triage", "full"], default="full")
    ap.add_argument("--triage-reps", type=int, default=3)
    ap.add_argument("--triage-rounds", type=int, default=3)
    ap.add_argument("--full-reps", type=int, default=5)
    ap.add_argument("--full-rounds", type=int, default=3)
    ap.add_argument("--cpu", type=int, default=None)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--skip-c", action="store_true")
    ap.add_argument("--json-out", default="/tmp/fi6_sweep/results.json")
    args = ap.parse_args(argv)

    root = resolve_repo_root(args.root)
    build_dir = resolve_build_dir(root, args.build_dir)
    out_dir = pathlib.Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    tc_dir = find_lean_toolchain_dir(root)
    c99_cc, lean_cc = resolve_compilers(args.cc, tc_dir)
    profdata_bin, prof_rt = resolve_pgo_tools(tc_dir)
    perf_ok, perf_info = probe_perf_availability()
    cpu_ghz = read_cpu_base_ghz()

    vm_c = build_dir / "ir/LeanQbe/T/FastInterp/Pack64VM.c"
    step_c_cand = build_dir / "ir/LeanQbe/T/FastInterp/Pack64VMStep.c"
    step_c = step_c_cand if step_c_cand.is_file() else None

    print(f"build_dir={build_dir} split_step={step_c is not None}")
    print(f"c99_cc={c99_cc} lean_cc={lean_cc}")
    print(f"perf_ok={perf_ok} ({perf_info}) cpu_base_ghz={cpu_ghz:.3f}")

    profdata_path: pathlib.Path | None = None
    if profdata_bin and prof_rt:
        print("== Step 1: Generating Generic Multi-Suite PGO profile (0 benchmark CNFs) ==")
        profdata_path = generate_generic_pgo_profile(
            root, build_dir, c99_cc, lean_cc, tc_dir, profdata_bin, prof_rt, out_dir
        )
        print(f"pgo_profdata={profdata_path}")
    else:
        print(f"WARNING: PGO tools unavailable (profdata={profdata_bin}, rt={prof_rt}); skipping PGO variants")

    specs = build_variant_grid(profdata_path, step_c is not None)
    print(f"== Step 2: Compiling & checking {len(specs)} Clang variants (jobs={args.jobs}) ==")
    compiled: list[CompileResult] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        futs = [
            ex.submit(compile_pack64_variant, root, lean_cc, tc_dir, vm_c, step_c, out_dir, sp)
            for sp in specs
        ]
        for fut in futs:
            compiled.append(fut.result())

    for cr in compiled:
        print(
            f"  {cr.name:22s} {cr.compile_sec:5.1f}s chk={cr.check_rc} "
            f"loop_jmp*={cr.loop_jmp_count} step_jmp*={cr.step_jmp_count} "
            f"ins~={cr.loop_insn_lines:4d} text={cr.loop_text_bytes:5d} "
            f"ro={cr.loop_rodata_bytes:4d} sha={cr.loop_sha256}"
        )

    valid = [cr for cr in compiled if cr.check_rc == 0]
    distinct: list[CompileResult] = []
    seen_sha: set[str] = set()
    for cr in valid:
        if cr.name == "baseline" or cr.loop_sha256 not in seen_sha:
            seen_sha.add(cr.loop_sha256)
            distinct.append(cr)
    print(f"Distinct check_pack64_vm-clean codegen classes: {[c.name for c in distinct]}")

    payload: dict[str, Any] = {
        "build_dir": str(build_dir),
        "split_step": step_c is not None,
        "perf_ok": perf_ok,
        "perf_info": perf_info,
        "cpu_base_ghz": cpu_ghz,
        "compiled": [dataclasses.asdict(c) for c in compiled],
        "distinct_classes": [c.name for c in distinct],
    }

    if args.mode == "compile-only":
        pathlib.Path(args.json_out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return 0

    wk_dir, cnfs = prepare_workloads(root, out_dir)
    bin_dir = out_dir / "bins"
    bin_dir.mkdir(parents=True, exist_ok=True)
    distinct_bins: list[tuple[str, pathlib.Path]] = []
    for cr in distinct:
        bp = bin_dir / f"fastinterp_bench_{cr.name}"
        relink_fastinterp_bench(c99_cc, build_dir, cr.vm_obj, cr.step_obj, bp)
        distinct_bins.append((cr.name, bp))

    print(f"== Step 3: Interleaved Stage-1 Triage ({len(distinct_bins)} distinct classes, reps={args.triage_reps}, rounds={args.triage_rounds}) ==", flush=True)
    triage_tasks = [
        ("collatz_sweep", ["collatz", "--sweep", "--n", "200000", "--fuel", "1000", "--iters", "1"]),
        ("lrat_chain", ["lrat", "--cnf", str(wk_dir / "lrat_chain.cnf"), "--lrat", str(wk_dir / "lrat_chain.lrat"), "--work-bytes", "2097152", "--iters", "50"]),
        ("arisca_u16", ["arisca", "--aig", str(wk_dir / "u_array_16.aig"), "--art", str(wk_dir / "u_array_16.art"), "--work-bytes", "4194304", "--iters", "20"]),
        ("kissat_4", ["kissat", "--work-mib", "4", "--fuel", "1000000000", str(cnfs[2]), str(cnfs[7]), str(cnfs[9]), str(cnfs[13])]),
    ]
    triage_mins: dict[str, dict[str, float]] = {name: {} for name, _ in distinct_bins}
    triage_samples: dict[str, dict[str, list[float]]] = {name: {} for name, _ in distinct_bins}
    for tname, targs in triage_tasks:
        print(f"  [triage] {tname}", flush=True)
        res = run_interleaved_fi_suite(distinct_bins, targs, args.triage_reps, args.triage_rounds, args.cpu)
        for name, km in res.items():
            for key, (_, _, samples) in km.items():
                triage_mins[name][key] = min(samples)
                triage_samples[name][key] = [round(x, 4) for x in samples]

    base_triage = triage_mins["baseline"]
    triage_scores: list[tuple[float, str]] = []
    for name in triage_mins:
        ratios = [triage_mins[name][k] / base_triage[k] for k in base_triage if triage_mins[name].get(k, 0) > 0]
        gm = geomean(ratios)
        triage_scores.append((gm, name))
        print(f"  triage {name:22s} geomean_vs_base={gm:.4f}x  per_key={{" + ", ".join(f"{k}:{triage_mins[name][k]:.2f}" for k in sorted(base_triage)) + "}}", flush=True)

    non_base_ranked = sorted((gm, nm) for gm, nm in triage_scores if nm != "baseline")
    top3_names = [nm for _, nm in non_base_ranked[:3]]
    payload["triage"] = {"mins": triage_mins, "samples": triage_samples, "scores": triage_scores, "top3": top3_names}
    print(f"Top 3 variants selected for Stage-2 full benchmark: {top3_names}", flush=True)

    if args.mode == "triage":
        pathlib.Path(args.json_out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return 0

    eval_names = ["baseline", *top3_names]
    eval_bins = [(nm, bin_dir / f"fastinterp_bench_{nm}") for nm in eval_names]

    print(f"== Step 4: Verifying self-test on Baseline + Top 3 ({eval_names}) ==", flush=True)
    for nm, bp in eval_bins:
        cpu, _ = (args.cpu, 1.0) if args.cpu is not None else pick_idle_cpu()
        subprocess.run(["taskset", "-c", str(cpu), str(bp), "--serial", "self-test"], check=True)
        print(f"  self-test PASSED: {nm}", flush=True)

    c_rows: dict[str, tuple[int, str, float]] = {}
    if not args.skip_c:
        print("== Step 5: Building & timing Native C (clang -O3) baselines (best-of-5) ==", flush=True)
        c_bins = build_native_c_baselines(root, c99_cc, out_dir)
        work_bytes = 4 * 1024 * 1024
        fuel = 1000000000
        c_invocations = [
            ("collatz_sweep", c_bins["collatz_c"], ["--reps", str(args.full_reps), "--sweep", "200000", "1000", "1"]),
            ("lrat_chain", c_bins["lrat_c"], ["--reps", str(args.full_reps), "--cnf", str(wk_dir / "lrat_chain.cnf"), "--lrat", str(wk_dir / "lrat_chain.lrat"), "--work-bytes", "2097152", "--iters", "50"]),
            ("uf_call", c_bins["uf_c"], ["--reps", str(args.full_reps), "call", "65536", "40"]),
            ("uf_inline", c_bins["uf_c"], ["--reps", str(args.full_reps), "inline", "65536", "40"]),
            ("bignum", c_bins["bignum_c"], ["--reps", str(args.full_reps)]),
            ("arisca_u16", c_bins["arisca_c"], ["--reps", str(args.full_reps), "--aig", str(wk_dir / "u_array_16.aig"), "--art", str(wk_dir / "u_array_16.art"), "--work-bytes", "4194304", "--iters", "20"]),
            ("bv_dist5", c_bins["bv_c"], ["--reps", str(args.full_reps), "--prog", str(wk_dir / "bv_mul_dist5.bvp"), "--fuel", "100000000", "--work-bytes", "4194304", "--iters", "1"]),
            ("cec_mul5", c_bins["cec_c"], ["--reps", str(args.full_reps), "--prob", str(wk_dir / "cec_mul5_fraig.prob"), "--hints", str(wk_dir / "cec_mul5_fraig.hints"), "--work-bytes", "4194304", "--iters", "5"]),
        ]
        for tag, cb, cargs in c_invocations:
            cpu, _ = (args.cpu, 1.0) if args.cpu is not None else pick_idle_cpu()
            out_txt = subprocess.check_output(["taskset", "-c", str(cpu), str(cb), *cargs], text=True)
            for key, rc, chk, ms in parse_native_c_rows(tag, out_txt):
                c_rows[key] = (rc, chk, ms)
        k_best: dict[str, tuple[int, str, float]] = {}
        for _ in range(args.full_reps):
            cpu, _ = (args.cpu, 1.0) if args.cpu is not None else pick_idle_cpu()
            out_txt = subprocess.check_output(["taskset", "-c", str(cpu), str(c_bins["kissat_c"]), str(work_bytes), str(fuel), *[str(p) for p in cnfs]], text=True)
            for key, rc, chk, ms in parse_native_c_rows("kissat", out_txt):
                if key not in k_best or ms < k_best[key][2]:
                    k_best[key] = (rc, chk, ms)
        c_rows.update(k_best)

    print(f"== Step 6: Pinned 8-Suite + 18-CNF Full Evaluation (reps={args.full_reps}, rounds={args.full_rounds}) ==", flush=True)
    full_tasks = [
        ["collatz", "--sweep", "--n", "200000", "--fuel", "1000", "--iters", "1"],
        ["lrat", "--cnf", str(wk_dir / "lrat_chain.cnf"), "--lrat", str(wk_dir / "lrat_chain.lrat"), "--work-bytes", "2097152", "--iters", "50"],
        ["uf", "--mode", "call", "--n", "65536", "--rounds", "40", "--iters", "1"],
        ["uf", "--mode", "inline", "--n", "65536", "--rounds", "40", "--iters", "1"],
        ["bignum"],
        ["arisca", "--aig", str(wk_dir / "u_array_16.aig"), "--art", str(wk_dir / "u_array_16.art"), "--work-bytes", "4194304", "--iters", "20"],
        ["bv", "--prog", str(wk_dir / "bv_mul_dist5.bvp"), "--fuel", "100000000", "--work-bytes", "4194304", "--iters", "1"],
        ["cec", "--prob", str(wk_dir / "cec_mul5_fraig.prob"), "--hints", str(wk_dir / "cec_mul5_fraig.hints"), "--work-bytes", "4194304", "--iters", "5"],
        ["kissat", "--work-mib", "4", "--fuel", "1000000000", "--check-model", *[str(p) for p in cnfs]],
    ]
    full_data: dict[str, dict[str, dict[str, Any]]] = {nm: {} for nm in eval_names}
    for targs in full_tasks:
        print(f"  [full] {targs[0]}", flush=True)
        res = run_interleaved_fi_suite(eval_bins, targs, args.full_reps, args.full_rounds, args.cpu)
        for nm, km in res.items():
            for key, (rc, chk, samples) in km.items():
                if key in c_rows:
                    crc, cchk, _ = c_rows[key]
                    if rc != crc:
                        raise RuntimeError(f"Parity FAIL on {key} ({nm}): FI rc={rc} vs C rc={crc}")
                    if chk and cchk and chk.lower() != cchk.lower():
                        raise RuntimeError(f"Parity FAIL on {key} ({nm}): FI chk={chk} vs C chk={cchk}")
                full_data[nm][key] = {
                    "rc": rc,
                    "chk": chk,
                    "min_ms": round(min(samples), 4),
                    "med_ms": round(statistics.median(samples), 4),
                    "samples_ms": [round(x, 4) for x in samples],
                }

    payload["perf_stat"] = maybe_run_perf_stat(perf_ok, perf_info, eval_bins, wk_dir, cnfs, args.cpu)
    payload["c_rows"] = {k: {"rc": v[0], "chk": v[1], "min_ms": v[2]} for k, v in c_rows.items()}
    payload["full_eval"] = full_data
    pathlib.Path(args.json_out).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote full results JSON to {args.json_out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
