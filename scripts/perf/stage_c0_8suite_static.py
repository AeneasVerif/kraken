#!/usr/bin/env python3
"""Stage dual-arch (x86_64 / aarch64) static 8-suite C0 benchmark bundles.

Compiles standalone static executables for BOTH `clang -O3` (`*_c`) AND
`LeanQbe` (`*_qbe`) across all 8 verified C0 suites:
  Collatz, LRAT, UnionFind, BigNum, Arisca, Bitblast, Cec, Kissat
along with the static zero-dependency C runner `bin/c0_suite_runner`, deterministic
external input fixtures (`wk/`, `cnfs/`, `canaries/`), and relocatable
`workloads.tsv` + `manifest.json` manifests.

Every staged binary is verified to be a valid static 64-bit ELF executable for the
target ISA with zero dynamic library dependencies (`file` + `readelf -d` + ELF phdrs).

Pure Python 3 stdlib only (reuses `asm_census.py` and `c0_8suite_profile.py`).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import datetime
import hashlib
import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import asm_census as ac  # noqa: E402
import c0_8suite_profile as prof  # noqa: E402

SUITE_BIN_PREFIX: dict[str, str] = {
    "Collatz": "collatz",
    "LRAT": "lrat",
    "UnionFind": "uf",
    "BigNum": "bignum",
    "Arisca": "arisca",
    "Bitblast": "bv",
    "Cec": "cec",
    "Kissat": "kissat",
}

SUITE_DRIVER_DEFINE: dict[str, str] = {
    "Collatz": "BENCH_COLLATZ",
    "LRAT": "BENCH_LRAT",
    "UnionFind": "BENCH_UF",
    "BigNum": "BENCH_BIGNUM",
    "Arisca": "BENCH_ARISCA",
    "Bitblast": "BENCH_BV",
    "Cec": "BENCH_CEC",
}

KISSAT_CNFS_REL: list[str] = [
    "cnfs/php_4_3.cnf",
    "cnfs/php_5_4.cnf",
    "cnfs/php_6_5.cnf",
    "cnfs/php_7_6.cnf",
    "cnfs/r3sat_50_200_sat.cnf",
    "cnfs/r3sat_75_320_sat.cnf",
    "cnfs/r3sat_50_230_unsat.cnf",
    "cnfs/r3sat_100_426_unsat.cnf",
    "canaries/c01_bva_prod6_8x32.cnf",
    "canaries/c02_miter_add16.cnf",
    "canaries/c03_sweep_cone230.cnf",
    "canaries/c04_xor3_sys_n60.cnf",
    "canaries/c04_urquhart_u4.cnf",
    "canaries/c06_deep_chrono_180.cnf",
    "canaries/c08_pebbling_h8.cnf",
    "canaries/c08_schur_3_14.cnf",
    "canaries/c08_mycielski5_4col.cnf",
    "canaries/c09_big_backbone_500.cnf",
]

WK_FILES_REL: list[str] = [
    "wk/lrat_chain.cnf",
    "wk/lrat_chain.lrat",
    "wk/u_array_16.aig",
    "wk/u_array_16.art",
    "wk/bv_mul_dist5.bvp",
    "wk/cec_mul5_fraig.prob",
    "wk/cec_mul5_fraig.hints",
]

KISSAT_WORK_BYTES = 4 * 1024 * 1024
KISSAT_FUEL = 1_000_000_000


def expand_build_suites(suites: list[str]) -> list[str]:
    """Expand selected suites to include object-level link dependencies (e.g. Kissat for BV/Cec)."""
    needed = set(suites)
    if "Cec" in needed:
        needed.add("Bitblast")
        needed.add("Kissat")
    if "Bitblast" in needed:
        needed.add("Kissat")
    return [s for s in prof.SUITES_ALL if s in needed]


def build_workload_specs(suites: list[str]) -> list[dict[str, str]]:
    """Build ordered relocatable workload specifications for the selected suites."""
    specs: list[dict[str, str]] = []
    if "Collatz" in suites:
        specs.append({
            "suite": "Collatz",
            "workload": "collatz_sweep",
            "kind": "driver",
            "clang_bin": "bin/collatz_c",
            "leanqbe_bin": "bin/collatz_qbe",
            "args": "--reps 1 --sweep 200000 1000 1",
        })
    if "LRAT" in suites:
        specs.append({
            "suite": "LRAT",
            "workload": "lrat_chain",
            "kind": "driver",
            "clang_bin": "bin/lrat_c",
            "leanqbe_bin": "bin/lrat_qbe",
            "args": "--reps 1 --cnf wk/lrat_chain.cnf --lrat wk/lrat_chain.lrat "
                    "--work-bytes 2097152 --iters 50",
        })
    if "UnionFind" in suites:
        for mode in ("call", "inline"):
            specs.append({
                "suite": "UnionFind",
                "workload": f"uf_{mode}",
                "kind": "driver",
                "clang_bin": "bin/uf_c",
                "leanqbe_bin": "bin/uf_qbe",
                "args": f"--reps 1 {mode} 65536 40",
            })
    if "BigNum" in suites:
        for case_name in ("bn_mul_16", "bn_mul_64", "bn_add_64", "bn_divmod_64_32"):
            specs.append({
                "suite": "BigNum",
                "workload": f"bignum_{case_name}",
                "kind": "driver",
                "clang_bin": "bin/bignum_c",
                "leanqbe_bin": "bin/bignum_qbe",
                "args": f"--reps 1 --case {case_name}",
            })
    if "Arisca" in suites:
        specs.append({
            "suite": "Arisca",
            "workload": "arisca_u16",
            "kind": "driver",
            "clang_bin": "bin/arisca_c",
            "leanqbe_bin": "bin/arisca_qbe",
            "args": "--reps 1 --aig wk/u_array_16.aig --art wk/u_array_16.art "
                    "--work-bytes 4194304 --iters 20",
        })
    if "Bitblast" in suites:
        specs.append({
            "suite": "Bitblast",
            "workload": "bv_dist5",
            "kind": "driver",
            "clang_bin": "bin/bv_c",
            "leanqbe_bin": "bin/bv_qbe",
            "args": "--reps 1 --prog wk/bv_mul_dist5.bvp --fuel 100000000 "
                    "--work-bytes 4194304 --iters 1",
        })
    if "Cec" in suites:
        specs.append({
            "suite": "Cec",
            "workload": "cec_mul5",
            "kind": "driver",
            "clang_bin": "bin/cec_c",
            "leanqbe_bin": "bin/cec_qbe",
            "args": "--reps 1 --prob wk/cec_mul5_fraig.prob --hints wk/cec_mul5_fraig.hints "
                    "--work-bytes 4194304 --iters 5",
        })
    if "Kissat" in suites:
        for rel in KISSAT_CNFS_REL:
            name = os.path.basename(rel)
            specs.append({
                "suite": "Kissat",
                "workload": f"kissat:{name}",
                "kind": "kissat",
                "clang_bin": "bin/kissat_c",
                "leanqbe_bin": "bin/kissat_qbe",
                "args": f"{KISSAT_WORK_BYTES} {KISSAT_FUEL} {rel}",
            })
    return specs


def format_workloads_tsv(specs: list[dict[str, str]]) -> str:
    lines = ["#suite\tworkload\tkind\tclang_bin\tleanqbe_bin\targs"]
    for sp in specs:
        lines.append(
            f"{sp['suite']}\t{sp['workload']}\t{sp['kind']}\t"
            f"{sp['clang_bin']}\t{sp['leanqbe_bin']}\t{sp['args']}"
        )
    return "\n".join(lines) + "\n"


def inspect_elf_static(path: pathlib.Path) -> dict[str, Any]:
    """Inspect ELF64 header and program headers for arch and static linkage."""
    with path.open("rb") as f:
        ehdr = f.read(64)
        if len(ehdr) < 64 or ehdr[:4] != b"\x7fELF":
            raise RuntimeError(f"{path}: not an ELF file")
        if ehdr[4] != 2 or ehdr[5] != 1:
            raise RuntimeError(
                f"{path}: expected 64-bit little-endian ELF (class={ehdr[4]}, data={ehdr[5]})"
            )
        e_machine = struct.unpack("<H", ehdr[18:20])[0]
        e_phoff = struct.unpack("<Q", ehdr[32:40])[0]
        e_phentsize = struct.unpack("<H", ehdr[54:56])[0]
        e_phnum = struct.unpack("<H", ehdr[56:58])[0]
        has_interp = False
        has_dynamic = False
        if e_phoff and e_phnum and e_phentsize >= 4:
            f.seek(e_phoff)
            for _ in range(e_phnum):
                phdr = f.read(e_phentsize)
                if len(phdr) < 4:
                    break
                p_type = struct.unpack("<I", phdr[:4])[0]
                if p_type == 3:  # PT_INTERP
                    has_interp = True
                elif p_type == 2:  # PT_DYNAMIC
                    has_dynamic = True
    elf_arch = {0x3E: "x86_64", 0xB7: "aarch64"}.get(e_machine, f"unknown(0x{e_machine:x})")
    return {
        "elf_arch": elf_arch,
        "e_machine": e_machine,
        "has_pt_interp": has_interp,
        "has_pt_dynamic": has_dynamic,
    }


def verify_static_binary(path: pathlib.Path, target_arch: str) -> dict[str, Any]:
    """Verify binary is an executable static ELF matching `target_arch` with zero dynamic deps."""
    if not path.is_file() or not os.access(path, os.X_OK):
        raise RuntimeError(f"Missing or non-executable binary: {path}")
    info = inspect_elf_static(path)
    if info["elf_arch"] != target_arch:
        raise RuntimeError(
            f"{path}: ELF arch '{info['elf_arch']}' != target '{target_arch}'"
        )
    if info["has_pt_interp"] or info["has_pt_dynamic"]:
        raise RuntimeError(
            f"{path}: binary is dynamically linked (PT_INTERP={info['has_pt_interp']}, "
            f"PT_DYNAMIC={info['has_pt_dynamic']})"
        )

    file_desc = ""
    if shutil.which("file"):
        file_desc = subprocess.check_output(["file", "-L", "-b", str(path)], text=True).strip()
        if "ELF 64-bit" not in file_desc or "statically linked" not in file_desc:
            raise RuntimeError(f"{path}: failed static `file` check: {file_desc}")
        arch_pat = r"x86-64|x86_64" if target_arch == "x86_64" else r"ARM aarch64|aarch64"
        if not re.search(arch_pat, file_desc):
            raise RuntimeError(f"{path}: `file` arch mismatch ({target_arch}): {file_desc}")

    readelf_machine = ""
    if shutil.which("readelf"):
        rd_h = subprocess.check_output(["readelf", "-h", str(path)], text=True)
        m = re.search(r"^\s*Machine:\s*(.+)$", rd_h, re.MULTILINE)
        readelf_machine = m.group(1).strip() if m else ""
        expected_mach = "X86-64" if target_arch == "x86_64" else "AArch64"
        if expected_mach not in readelf_machine:
            raise RuntimeError(
                f"{path}: `readelf -h` Machine '{readelf_machine}' does not contain '{expected_mach}'"
            )
        rd_d = subprocess.check_output(["readelf", "-d", str(path)], text=True, stderr=subprocess.STDOUT)
        needed = [ln.strip() for ln in rd_d.splitlines() if "NEEDED" in ln]
        if needed:
            raise RuntimeError(f"{path}: unexpected NEEDED dynamic deps in `readelf -d`: {needed}")
        if "There is no dynamic section" not in rd_d and rd_d.strip():
            raise RuntimeError(f"{path}: unexpected `readelf -d` dynamic section:\n{rd_d}")

    data = path.read_bytes()
    return {
        "relpath": f"bin/{path.name}",
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "elf_arch": info["elf_arch"],
        "readelf_machine": readelf_machine,
        "file": file_desc,
        "dynamic_deps": [],
    }


def resolve_cc_for_arch(arch: str, cc_override: str | None = None) -> str:
    """Resolve C99/asm compiler for `arch`, consulting PATH and `$SCRATCH/bin`."""
    if cc_override:
        hit = shutil.which(cc_override) or (cc_override if os.access(cc_override, os.X_OK) else None)
        if not hit:
            raise FileNotFoundError(f"Compiler '{cc_override}' not found/executable")
        return hit
    scratch = os.environ.get("SCRATCH")
    if scratch:
        sbin = str(pathlib.Path(scratch) / "bin")
        parts = os.environ.get("PATH", "").split(os.pathsep)
        if sbin not in parts and pathlib.Path(sbin).is_dir():
            os.environ["PATH"] = f"{sbin}{os.pathsep}{os.environ.get('PATH', '')}"
    return ac.find_cc(arch)


def probe_static_linker(cc_bin: str, arch: str, work_dir: pathlib.Path) -> tuple[list[str], list[str]]:
    """Find working static linker prefixes `(base_link_cmd, qbe_link_cmd)` for `arch`."""
    probe_dir = work_dir / f"link_probe_{arch}"
    probe_dir.mkdir(parents=True, exist_ok=True)
    probe_c = probe_dir / "probe.c"
    probe_o = probe_dir / "probe.o"
    probe_c.write_text("int main(void) { return 0; }\n", encoding="utf-8")
    subprocess.run(
        [cc_bin, "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror",
         "-Wno-unused-command-line-argument", "-c", str(probe_c), "-o", str(probe_o)],
        check=True,
        capture_output=True,
        text=True,
    )

    candidates: list[list[str]] = []
    if arch == "x86_64":
        candidates.append([cc_bin, "-static"])
        candidates.append([cc_bin, "-static", "-rtlib=libgcc", "-unwindlib=libgcc"])
        gcc_hit = shutil.which("gcc")
        if gcc_hit:
            candidates.append([gcc_hit, "-static"])
    else:
        candidates.append([cc_bin, "-static"])
        candidates.append([cc_bin, "-static", "-unwindlib=libgcc"])
        candidates.append([cc_bin, "-static", "-rtlib=libgcc", "-unwindlib=libgcc"])
        agcc_hit = shutil.which("aarch64-linux-gnu-gcc")
        if agcc_hit:
            candidates.append([agcc_hit, "-static"])

    chosen_base: list[str] | None = None
    for idx, cmd in enumerate(candidates):
        out_bin = probe_dir / f"probe_{idx}"
        res = subprocess.run(
            [*cmd, str(probe_o), "-o", str(out_bin)],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            continue
        try:
            verify_static_binary(out_bin, arch)
            chosen_base = cmd
            break
        except RuntimeError:
            continue

    if chosen_base is None:
        raise RuntimeError(
            f"Could not find a working static linker for {arch} (cc={cc_bin}, tried {candidates})"
        )

    qbe_cmd = list(chosen_base)
    if arch == "x86_64":
        nopie_bin = probe_dir / "probe_nopie"
        res = subprocess.run(
            [*chosen_base, "-no-pie", str(probe_o), "-o", str(nopie_bin)],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            try:
                verify_static_binary(nopie_bin, arch)
                qbe_cmd = [*chosen_base, "-no-pie"]
            except RuntimeError:
                pass
    return chosen_base, qbe_cmd


def compile_static_runner(
    arch: str,
    cc_bin: str,
    base_link_cmd: list[str],
    out_bin: pathlib.Path,
    runner_cc_override: str | None = None,
) -> dict[str, Any]:
    """Compile `scripts/perf/c0_suite_runner.c` statically for `arch`."""
    runner_src = PERF_DIR / "c0_suite_runner.c"
    if not runner_src.is_file():
        raise FileNotFoundError(f"Missing {runner_src}")

    c_flags = ["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-command-line-argument"]
    attempts: list[list[str]] = []
    if runner_cc_override:
        attempts.append([runner_cc_override, *c_flags, "-static"])
    elif arch == "x86_64":
        gcc_hit = shutil.which("gcc")
        if gcc_hit:
            attempts.append([gcc_hit, "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-static"])
        attempts.append([*base_link_cmd, *c_flags])
    else:
        attempts.append([cc_bin, *c_flags, "-static"])
        attempts.append([*base_link_cmd, *c_flags])

    last_err = ""
    for cmd in attempts:
        res = subprocess.run(
            [*cmd, str(runner_src), "-o", str(out_bin)],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            return verify_static_binary(out_bin, arch)
        last_err = res.stderr or res.stdout
    raise RuntimeError(f"Failed compiling static c0_suite_runner for {arch}: {last_err}")


def stage_fixtures(root: pathlib.Path, suites: list[str], out_dir: pathlib.Path) -> list[str]:
    """Generate deterministic workload input fixtures required by `suites`."""
    staged: list[str] = []
    if any(s in suites for s in ("LRAT", "Arisca", "Bitblast", "Cec")):
        wk_dir = out_dir / "wk"
        wk_dir.mkdir(parents=True, exist_ok=True)
        prof._run([
            sys.executable, "-B", str(root / "bench/fastinterp/gen_c0_workloads.py"),
            "--root", str(root), "--out-dir", str(wk_dir),
        ], timeout=60.0)
        for rel in WK_FILES_REL:
            if not (out_dir / rel).is_file():
                raise RuntimeError(f"Missing expected generated fixture: {out_dir / rel}")
        staged.extend(WK_FILES_REL)

    if "Kissat" in suites:
        cnfs_dir = out_dir / "cnfs"
        can_dir = out_dir / "canaries"
        cnfs_dir.mkdir(parents=True, exist_ok=True)
        can_dir.mkdir(parents=True, exist_ok=True)
        prof._run([
            sys.executable, "-B", str(root / "bench/kissat/gen_canary_cnfs.py"), str(can_dir),
        ], timeout=30.0)
        sys.path.insert(0, str(root / "bench/kissat"))
        try:
            import cnf_families as cf  # type: ignore
            for p in (4, 5, 6, 7):
                nv, cls = cf.gen_php(p, p - 1)
                cf.write_cnf(str(cnfs_dir / f"php_{p}_{p-1}.cnf"), nv, cls)
            for n, m, seed, tag in (
                (50, 200, 1, "r3sat_50_200_sat"),
                (75, 320, 3, "r3sat_75_320_sat"),
                (50, 230, 2, "r3sat_50_230_unsat"),
                (100, 426, 7, "r3sat_100_426_unsat"),
            ):
                nv, cls = cf.gen_rand3sat(n, m, seed)
                cf.write_cnf(str(cnfs_dir / f"{tag}.cnf"), nv, cls)
        finally:
            if str(root / "bench/kissat") in sys.path:
                sys.path.remove(str(root / "bench/kissat"))
        for rel in KISSAT_CNFS_REL:
            if not (out_dir / rel).is_file():
                raise RuntimeError(f"Missing expected Kissat CNF fixture: {out_dir / rel}")
        staged.extend(KISSAT_CNFS_REL)
    return staged


def ensure_export_objs(root: pathlib.Path, arches: list[str], work_dir: pathlib.Path, jobs: int) -> None:
    """Restore/build missing `.c.o.export` IR objects via `build_bounded.sh` (hits Lake cache)."""
    imports = [
        "import Lean",
        "import LeanQbe.T.MainInline",
        "import LeanQbe.T.Driver",
    ]
    for arch in arches:
        if arch == "x86_64":
            imports.extend(["import LeanQbe.T.Amd64.Isa", "import LeanQbe.T.Amd64.PrintATTAlign"])
        else:
            imports.extend(["import LeanQbe.T.Arm64.Isa", "import LeanQbe.T.Arm64.PrintAlign"])
    imports.extend([
        "import LeanQbe.T.Examples.Native.Collatz",
        "import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module",
        "import LeanQbe.T.Examples.UnionFindProg",
        "import LeanQbe.T.LeanLCNF.LcnfC0Full",
        "import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass",
        "import LeanQbe.T.Examples.Arisca.Src.Module",
        "import LeanQbe.T.Examples.FastInterp.AriscaFi",
        "import LeanQbe.T.Examples.Bitblast.Src.Full",
        "import LeanQbe.T.Examples.FastInterp.BvFi",
        "import LeanQbe.T.Examples.Cec.Src.Module",
        "import LeanQbe.T.Examples.FastInterp.CecFi",
        "import LeanQbe.T.Examples.Kissat.Src.Full",
        "import LeanQbe.T.Examples.Kissat.Src.InlPolicy",
    ])
    probe = work_dir / "ExportObjProbe.lean"
    probe.write_text(
        "\n".join([
            *dict.fromkeys(imports),
            "open Lean in",
            "#eval show CoreM Unit from do",
            '  for n in (← getEnv).header.moduleNames do IO.println s!"MOD {n}"',
            "",
        ]),
        encoding="utf-8",
    )
    res = subprocess.run(
        ["lake", "env", "lean", str(probe)],
        cwd=str(root),
        capture_output=True,
        text=True,
        timeout=180.0,
        check=False,
    )
    if res.returncode != 0:
        return
    kir = root / ".lake/build/ir"
    mods = [ln[4:].strip() for ln in res.stdout.splitlines() if ln.startswith("MOD ")]
    missing = [
        f"+{m}:o"
        for m in mods
        if m.startswith(("LeanQbe", "Kraken"))
        and not (kir / f"{m.replace('.', '/')}.c.o.export").is_file()
    ]
    if not missing:
        return
    subprocess.run(
        ["bash", str(root / "scripts/beam_bounded.sh"), "stop"],
        cwd=str(root),
        capture_output=True,
        check=False,
    )
    prof._run(
        [
            "env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
            "bash", str(root / "scripts/build_bounded.sh"),
            "-j", str(min(8, max(1, jobs))), "-m", "24G", "-t", "1200", "--wfail",
            *missing,
        ],
        cwd=root,
        timeout=1200.0,
    )


def stage_arch_bundle(
    arch: str,
    suites: list[str],
    out_dir: pathlib.Path,
    jobs: int,
    cc_override: str | None = None,
    runner_cc_override: str | None = None,
    opt_flags: str = "",
    no_loop_align: bool = False,
    lrat_policy: str = "b5",
    emit_bin_cache: pathlib.Path | None = None,
    build_runner: bool = True,
    keep_intermediates: bool = False,
    work_dir: pathlib.Path | None = None,
) -> dict[str, Any]:
    """Emit, compile, statically link, verify, and manifest one arch bundle into `out_dir`."""
    cc_bin = resolve_cc_for_arch(arch, cc_override)
    if arch == "aarch64":
        os.environ["AARCH64_CC"] = cc_bin
    else:
        os.environ["CC"] = cc_bin

    out_dir = out_dir.resolve()
    bin_dir = out_dir / "bin"
    bin_dir.mkdir(parents=True, exist_ok=True)

    build_suites = expand_build_suites(suites)

    if work_dir is not None:
        work_dir.mkdir(parents=True, exist_ok=True)
        ctx = contextlib.nullcontext(str(work_dir))
    else:
        ctx = tempfile.TemporaryDirectory(prefix=f"stage_c0_{arch}_")

    with ctx as td_str:
        wdir = pathlib.Path(td_str)
        base_link_cmd, qbe_link_cmd = probe_static_linker(cc_bin, arch, wdir)

        qbe_asms = prof._emit_leanqbe_sources(
            ROOT, [arch], build_suites, wdir, jobs=jobs,
            opt_flags=opt_flags, no_loop_align=no_loop_align,
            lrat_policy=lrat_policy, emit_bin_cache=emit_bin_cache,
        )
        clang_specs = prof._build_clang_suite_objs(ROOT, arch, build_suites, wdir, jobs=jobs)
        qbe_objs = prof.assemble_qbe_objs(arch, qbe_asms[arch], wdir, jobs=jobs)

        drv_c = ROOT / "bench/fastinterp/c0_bench_driver.c"
        drv_dir = wdir / f"drv_obj_{arch}"
        drv_dir.mkdir(parents=True, exist_ok=True)
        drv_flags = [
            "-std=c99", "-O3", "-Wall", "-Wextra", "-Werror",
            "-Wno-unused-command-line-argument",
        ]

        compile_tasks: list[tuple[list[str], pathlib.Path]] = []
        drv_objs: dict[str, pathlib.Path] = {}
        for s in suites:
            if s in SUITE_DRIVER_DEFINE:
                d_obj = drv_dir / f"drv_{s.lower()}.o"
                drv_objs[s] = d_obj
                compile_tasks.append((
                    [cc_bin, *drv_flags, f"-D{SUITE_DRIVER_DEFINE[s]}",
                     "-c", str(drv_c), "-o", str(d_obj)],
                    d_obj,
                ))

        bench_main_o = drv_dir / "bench_main.o"
        if "Kissat" in suites:
            compile_tasks.append((
                [cc_bin, *drv_flags, "-D_GNU_SOURCE", f"-I{ROOT / 'test/kissat'}",
                 "-c", str(ROOT / "bench/kissat/bench_main.c"), "-o", str(bench_main_o)],
                bench_main_o,
            ))

        panic_stub_o = drv_dir / "lcnf_panic_stub.o"
        if "BigNum" in suites:
            panic_c = drv_dir / "lcnf_panic_stub.c"
            panic_c.write_text(
                "#include <stdint.h>\n"
                "void lcnf_panic(uint64_t rt, uint64_t code) { (void)rt; (void)code; __builtin_trap(); }\n",
                encoding="utf-8",
            )
            compile_tasks.append((
                [cc_bin, "-std=c99", "-O3", "-Wno-unused-command-line-argument",
                 "-c", str(panic_c), "-o", str(panic_stub_o)],
                panic_stub_o,
            ))

        with ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(prof._run, cmd) for cmd, _ in compile_tasks]
            for fut in futs:
                fut.result()

        link_tasks: list[tuple[str, list[str], pathlib.Path]] = []
        for s in suites:
            pfx = SUITE_BIN_PREFIX[s]
            c_out = bin_dir / f"{pfx}_c"
            q_out = bin_dir / f"{pfx}_qbe"

            if s == "Collatz":
                c_objs = list(clang_specs["Collatz"]["objs"])
                q_objs = [drv_objs[s], qbe_objs["Collatz"]]
            elif s == "UnionFind":
                c_objs = list(clang_specs["UnionFind"]["objs"])
                q_objs = [drv_objs[s], qbe_objs["UnionFind"]]
            elif s == "LRAT":
                c_objs = [drv_objs[s], *clang_specs["LRAT"]["objs"]]
                q_objs = [drv_objs[s], qbe_objs["LRAT"]]
            elif s == "BigNum":
                c_objs = [drv_objs[s], *clang_specs["BigNum"]["objs"]]
                q_objs = [drv_objs[s], qbe_objs["BigNum"], panic_stub_o]
            elif s == "Arisca":
                c_objs = [drv_objs[s], *clang_specs["Arisca"]["objs"]]
                q_objs = [drv_objs[s], qbe_objs["Arisca"]]
            elif s == "Bitblast":
                c_objs = [drv_objs[s], *clang_specs["Bitblast"]["objs"], *clang_specs["Kissat"]["objs"]]
                q_objs = [drv_objs[s], qbe_objs["Bitblast"], qbe_objs["Kissat"]]
            elif s == "Cec":
                c_objs = [
                    drv_objs[s],
                    *clang_specs["Cec"]["objs"],
                    *clang_specs["Bitblast"]["objs"],
                    *clang_specs["Kissat"]["objs"],
                ]
                q_objs = [drv_objs[s], qbe_objs["Cec"], qbe_objs["Bitblast"], qbe_objs["Kissat"]]
            elif s == "Kissat":
                c_objs = [*clang_specs["Kissat"]["objs"], bench_main_o]
                q_objs = [bench_main_o, qbe_objs["Kissat"]]
            else:
                raise ValueError(f"Unsupported suite {s}")

            link_tasks.append((c_out.name, [*base_link_cmd, *(str(p) for p in c_objs), "-o", str(c_out)], c_out))
            link_tasks.append((q_out.name, [*qbe_link_cmd, *(str(p) for p in q_objs), "-o", str(q_out)], q_out))

        with ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = [ex.submit(prof._run, cmd) for _, cmd, _ in link_tasks]
            for fut in futs:
                fut.result()

        binaries: dict[str, dict[str, Any]] = {}
        for name, _, bpath in link_tasks:
            binaries[name] = verify_static_binary(bpath, arch)

        if build_runner:
            runner_out = bin_dir / "c0_suite_runner"
            binaries["c0_suite_runner"] = compile_static_runner(
                arch, cc_bin, base_link_cmd, runner_out, runner_cc_override=runner_cc_override
            )

        if keep_intermediates:
            inter = out_dir / "intermediates"
            inter.mkdir(parents=True, exist_ok=True)
            for sfile in (wdir / "qbe_asm" / arch).glob("*.s"):
                shutil.copy2(sfile, inter / sfile.name)

    fixtures = stage_fixtures(ROOT, suites, out_dir)
    workload_specs = build_workload_specs(suites)
    (out_dir / "workloads.tsv").write_text(format_workloads_tsv(workload_specs), encoding="utf-8")

    git_rev = prof._run(["git", "-C", str(ROOT), "rev-parse", "--short=9", "HEAD"]).stdout.strip()
    cc_ver = prof._run([cc_bin, "--version"]).stdout.splitlines()[0].strip()
    manifest = {
        "schema_version": 1,
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "arch": arch,
        "git_rev": git_rev,
        "cc": cc_bin,
        "cc_version": cc_ver,
        "static_link_cmd": base_link_cmd,
        "qbe_static_link_cmd": qbe_link_cmd,
        "opt_flags": opt_flags or "default",
        "no_loop_align": no_loop_align,
        "lrat_policy": lrat_policy,
        "suites": suites,
        "workloads_tsv": "workloads.tsv",
        "workloads": workload_specs,
        "fixtures": fixtures,
        "binaries": binaries,
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    return manifest


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Stage static dual-arch 8-suite C0 benchmark bundles (clang -O3 vs LeanQbe)."
    )
    ap.add_argument("--arch", default="x86_64", help="Target arch: x86_64|aarch64|both (default: x86_64)")
    ap.add_argument("--suites", default="all", help="Comma-separated suite list or 'all'")
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output bundle directory")
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8), help="Parallel workers")
    ap.add_argument("--cc", default=None, help="Optional C compiler override for target arch")
    ap.add_argument("--runner-cc", default=None, help="Optional C compiler override for c0_suite_runner.c")
    ap.add_argument("--opt-flags", default="", help="Optional LeanQbe --opt-flags spec")
    ap.add_argument("--no-loop-align", action="store_true", help="Disable LeanQbe loop-header alignment")
    ap.add_argument("--lrat-policy", choices=["b5", "const40"], default="b5", help="LRAT inline policy")
    ap.add_argument("--emit-bin-cache", type=pathlib.Path, default=None, help="Reusable Lean emitter cache prefix")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Shared scratch/emit_obj dir for fast reuse")
    ap.add_argument("--skip-build", action="store_true", help="Skip pre-restoring Lean :o artifacts via build_bounded.sh")
    ap.add_argument("--no-build-runner", action="store_true", help="Skip compiling c0_suite_runner into bin/")
    ap.add_argument("--keep-intermediates", action="store_true", help="Save .s files in <out-dir>/intermediates")
    ap.add_argument("--dry-run", action="store_true", help="Print staging plan without compiling")
    args = ap.parse_args(argv)

    arches = prof.parse_arches(args.arch)
    suites = prof.parse_suites(args.suites)

    if args.dry_run:
        plan: dict[str, Any] = {
            "mode": "dry_run",
            "arches": arches,
            "suites": suites,
            "build_suites": expand_build_suites(suites),
            "workloads_count": len(build_workload_specs(suites)),
            "lrat_policy": args.lrat_policy,
            "opt_flags": args.opt_flags or "default",
            "no_loop_align": args.no_loop_align,
        }
        print(json.dumps(plan, indent=2))
        return 0

    wdir_ctx = (
        contextlib.nullcontext(str(args.work_dir.resolve()))
        if args.work_dir is not None
        else tempfile.TemporaryDirectory(prefix="stage_c0_shared_")
    )
    with wdir_ctx as shared_wdir:
        shared_path = pathlib.Path(shared_wdir)
        if not args.skip_build:
            ensure_export_objs(ROOT, arches, shared_path, jobs=args.jobs)
        for arch in arches:
            if args.out_dir is None:
                dest = pathlib.Path(f"/tmp/c0_8suite_{arch}")
            elif len(arches) > 1:
                dest = args.out_dir / arch
            else:
                dest = args.out_dir
            manifest = stage_arch_bundle(
                arch=arch,
                suites=suites,
                out_dir=dest,
                jobs=args.jobs,
                cc_override=args.cc,
                runner_cc_override=args.runner_cc,
                opt_flags=args.opt_flags,
                no_loop_align=args.no_loop_align,
                lrat_policy=args.lrat_policy,
                emit_bin_cache=args.emit_bin_cache,
                build_runner=not args.no_build_runner,
                keep_intermediates=args.keep_intermediates,
                work_dir=shared_path,
            )
            print(
                f"[staged {arch}] dir={dest} suites={len(manifest['suites'])} "
                f"workloads={len(manifest['workloads'])} binaries={len(manifest['binaries'])}"
            )
            for bname, binfo in manifest["binaries"].items():
                print(
                    f"  [static ok] {bname:18s} {binfo['bytes']:10,d} B | "
                    f"{binfo['readelf_machine'] or binfo['elf_arch']} | dyn_deps=0"
                )
    return 0


if __name__ == "__main__":
    sys.exit(main())
