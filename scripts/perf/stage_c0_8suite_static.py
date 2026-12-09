#!/usr/bin/env python3
"""Stage dual-arch (x86_64 / aarch64) static 8-suite C0 benchmark bundles.

Compiles standalone static executables for BOTH `clang -O3` (`*_c`) AND
`LeanQbe` (`*_qbe`) across all 8 verified C0 suites:
  Collatz, LRAT, UnionFind, BigNum, Arisca, Bitblast, Cec, Kissat
along with the static zero-dependency C runner `bin/fi_suite_runner`, deterministic
external input fixtures (`wk/`, `cnfs/`, `canaries/`), and relocatable
`workloads.tsv` + `manifest.json` manifests.

Every staged binary is verified to be a valid static 64-bit ELF executable for the
target ISA with zero dynamic library dependencies (`file` + `readelf -d` + ELF phdrs).

Pure Python 3 stdlib only (reuses `asm_census.py`, `bench_util.py`, and `c0_8suite_profile.py`).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import datetime
import json
import os
import pathlib
import shutil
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
from bench_util import (  # noqa: E402
    KISSAT_CNFS_REL,
    inspect_elf_static,
    stage_kissat_18_cnfs,
    verify_static_binary,
)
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
    "SundanceCheck": "sundance_chk",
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

WK_FILES_REL: list[str] = [
    "wk/lrat_chain.cnf",
    "wk/lrat_chain.lrat",
    "wk/u_array_16.aig",
    "wk/u_array_16.art",
    "wk/bv_mul_dist5.bvp",
    "wk/cec_mul5_fraig.prob",
    "wk/cec_mul5_fraig.hints",
]

SUNDANCE_WK_FILES_REL: list[str] = [
    "wk/sundance_chk_lrat64.prob",
    "wk/sundance_chk_lrat64.cert",
    "wk/sundance_chk_lrat512.prob",
    "wk/sundance_chk_lrat512.cert",
]

SUNDANCE_CHK_BENCH_DRV_C = r"""#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern uint64_t cpc_check_sundance_core_bytes(uint64_t prob_ptr, uint64_t prob_len,
                                              uint64_t cert_ptr, uint64_t cert_len,
                                              uint64_t work_ptr, uint64_t work_len);

static uint8_t *read_bin(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) { fprintf(stderr, "ERROR: cannot open '%s'\n", path); exit(2); }
  if (fseek(f, 0, SEEK_END) != 0) exit(2);
  long sz = ftell(f);
  if (sz < 0) exit(2);
  rewind(f);
  size_t n = (size_t)sz;
  uint8_t *b = (uint8_t *)malloc(n == 0 ? 1u : n);
  if (!b) exit(2);
  if (n > 0 && fread(b, 1, n, f) != n) exit(2);
  fclose(f);
  *out_len = n;
  return b;
}

int main(int argc, char **argv) {
  uint64_t reps = 1ULL, iters = 1ULL, work_bytes = 4194304ULL;
  const char *prob_p = NULL, *cert_p = NULL;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--reps") == 0 && i + 1 < argc) reps = strtoull(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) iters = strtoull(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--work-bytes") == 0 && i + 1 < argc) work_bytes = strtoull(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--prob") == 0 && i + 1 < argc) prob_p = argv[++i];
    else if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) cert_p = argv[++i];
    else { fprintf(stderr, "ERROR: unknown arg '%s'\n", argv[i]); return 2; }
  }
  if (!prob_p || !cert_p) { fprintf(stderr, "ERROR: missing --prob/--cert\n"); return 2; }
  if (reps == 0ULL) reps = 1ULL;
  if (iters == 0ULL) iters = 1ULL;
  size_t plen = 0, clen = 0;
  uint8_t *pb = read_bin(prob_p, &plen), *cb = read_bin(cert_p, &clen);
  void *raw_w = NULL;
  size_t wcap = (size_t)((work_bytes + 63ULL) & ~63ULL);
  if (posix_memalign(&raw_w, 64u, wcap ? wcap : 64u) != 0 || !raw_w) return 2;
  uint64_t rc_ref = 0ULL;
  double best_ms = 1e30;
  for (uint64_t r = 0ULL; r < reps; r++) {
    memset(raw_w, 0, wcap);
    struct timespec t0, t1;
    uint64_t rc = 0ULL;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t k = 0ULL; k < iters; k++) {
      rc = cpc_check_sundance_core_bytes((uint64_t)(uintptr_t)pb, (uint64_t)plen,
                                         (uint64_t)(uintptr_t)cb, (uint64_t)clen,
                                         (uint64_t)(uintptr_t)raw_w, (uint64_t)work_bytes);
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    if (r == 0ULL) rc_ref = rc;
    else if (rc != rc_ref) { fprintf(stderr, "ERROR: non-deterministic rc\n"); return 1; }
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1000.0 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    if (ms < best_ms) best_ms = ms;
  }
  uint64_t chk = (0xcbf29ce484222325ULL ^ rc_ref ^ ((uint64_t)plen << 16) ^ ((uint64_t)clen << 32));
  printf("rc=%" PRIu64 " chk=0x%016" PRIx64 " ms=%.3f\n", rc_ref, chk, best_ms);
  free(raw_w); free(pb); free(cb);
  return 0;
}
"""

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
    return [s for s in prof.SUITES_WITH_SUNDANCE if s in needed]


_DRIVER_WORKLOADS: dict[str, list[tuple[str, str]]] = {
    "Collatz": [("collatz_sweep", "--reps 1 --sweep 200000 1000 1")],
    "LRAT": [("lrat_chain", "--reps 1 --cnf wk/lrat_chain.cnf --lrat wk/lrat_chain.lrat --work-bytes 2097152 --iters 50")],
    "UnionFind": [(f"uf_{m}", f"--reps 1 {m} 65536 40") for m in ("call", "inline")],
    "BigNum": [(f"bignum_{c}", f"--reps 1 --case {c}") for c in ("bn_mul_16", "bn_mul_64", "bn_add_64", "bn_divmod_64_32")],
    "Arisca": [("arisca_u16", "--reps 1 --aig wk/u_array_16.aig --art wk/u_array_16.art --work-bytes 4194304 --iters 20")],
    "Bitblast": [("bv_dist5", "--reps 1 --prog wk/bv_mul_dist5.bvp --fuel 100000000 --work-bytes 4194304 --iters 1")],
    "Cec": [("cec_mul5", "--reps 1 --prob wk/cec_mul5_fraig.prob --hints wk/cec_mul5_fraig.hints --work-bytes 4194304 --iters 5")],
    "SundanceCheck": [
        ("sundance_chk_lrat64", "--reps 1 --prob wk/sundance_chk_lrat64.prob --cert wk/sundance_chk_lrat64.cert --work-bytes 4194304 --iters 50"),
        ("sundance_chk_lrat512", "--reps 1 --prob wk/sundance_chk_lrat512.prob --cert wk/sundance_chk_lrat512.cert --work-bytes 4194304 --iters 1"),
    ],
}


def build_workload_specs(suites: list[str]) -> list[dict[str, str]]:
    """Build ordered relocatable workload specifications for the selected suites."""
    specs: list[dict[str, str]] = []
    for s in suites:
        pfx = SUITE_BIN_PREFIX[s]
        for wl, args in _DRIVER_WORKLOADS.get(s, []):
            specs.append({
                "suite": s, "workload": wl, "kind": "driver",
                "clang_bin": f"bin/{pfx}_c", "leanqbe_bin": f"bin/{pfx}_qbe", "args": args,
            })
        if s == "Kissat":
            for rel in KISSAT_CNFS_REL:
                specs.append({
                    "suite": "Kissat", "workload": f"kissat:{os.path.basename(rel)}", "kind": "kissat",
                    "clang_bin": "bin/kissat_c", "leanqbe_bin": "bin/kissat_qbe",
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
    """Compile `scripts/perf/fi_suite_runner.c` statically for `arch`."""
    runner_src = PERF_DIR / "fi_suite_runner.c"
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
    raise RuntimeError(f"Failed compiling static fi_suite_runner for {arch}: {last_err}")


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
        staged.extend(stage_kissat_18_cnfs(root, out_dir))

    if "SundanceCheck" in suites:
        wk_dir = out_dir / "wk"
        wk_dir.mkdir(parents=True, exist_ok=True)
        sun_dir = str(root / "bench/sundance")
        added = sun_dir not in sys.path
        if added:
            sys.path.insert(0, sun_dir)
        try:
            import gen_micro_suite as gms  # type: ignore
            by_id = {c.case_id: c for c in gms.generate_micro_suite()}
            for cid, stem in (("micro_chk_lrat_64", "sundance_chk_lrat64"), ("micro_chk_lrat_512", "sundance_chk_lrat512")):
                mc = by_id[cid]
                assert mc.prob_bytes is not None and mc.cert_bytes is not None
                (wk_dir / f"{stem}.prob").write_bytes(mc.prob_bytes)
                (wk_dir / f"{stem}.cert").write_bytes(mc.cert_bytes)
        finally:
            if added and sun_dir in sys.path:
                sys.path.remove(sun_dir)
        staged.extend(SUNDANCE_WK_FILES_REL)
    return staged


def ensure_export_objs(
    root: pathlib.Path,
    arches: list[str],
    work_dir: pathlib.Path,
    jobs: int,
    suites: list[str] | None = None,
) -> None:
    """Ensure fresh `.olean` and `.c` IR artifacts for all target modules via `build_bounded.sh`."""
    del work_dir
    target_universe = (
        prof.SUITES_WITH_SUNDANCE
        if (suites is not None and prof.SUNDANCE_CHECK_SUITE in suites)
        else prof.SUITES_ALL
    )
    unique_targets = prof.suite_build_targets(arches, target_universe)
    subprocess.run(
        ["bash", str(root / "scripts/beam_bounded.sh"), "stop"],
        cwd=str(root), stdin=subprocess.DEVNULL, capture_output=True, check=False,
    )
    prof._run(
        [
            "env", "-u", "C_INCLUDE_PATH", "-u", "CPATH",
            "bash", str(root / "scripts/build_bounded.sh"),
            "-j", str(min(8, max(1, jobs))), "-m", "24G", "-t", "1200", "--wfail",
            *unique_targets,
        ],
        cwd=root, timeout=1200.0,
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
            elif s == "SundanceCheck":
                sc_drv_c = drv_dir / "sundance_chk_bench_drv.c"
                sc_drv_c.write_text(SUNDANCE_CHK_BENCH_DRV_C, encoding="utf-8")
                d_obj = drv_dir / "drv_sundancecheck.o"
                drv_objs[s] = d_obj
                compile_tasks.append((
                    [cc_bin, *drv_flags, "-c", str(sc_drv_c), "-o", str(d_obj)],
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

        suite_deps: dict[str, list[str]] = {
            "Collatz": ["Collatz"], "UnionFind": ["UnionFind"], "LRAT": ["LRAT"],
            "BigNum": ["BigNum"], "Arisca": ["Arisca"],
            "Bitblast": ["Bitblast", "Kissat"], "Cec": ["Cec", "Bitblast", "Kissat"],
            "Kissat": ["Kissat"], "SundanceCheck": ["SundanceCheck"],
        }
        link_tasks: list[tuple[str, list[str], pathlib.Path]] = []
        for s in suites:
            if s not in suite_deps:
                raise ValueError(f"Unsupported suite {s}")
            pfx = SUITE_BIN_PREFIX[s]
            c_out, q_out = bin_dir / f"{pfx}_c", bin_dir / f"{pfx}_qbe"
            deps = suite_deps[s]
            c_core = [o for d in deps for o in clang_specs[d]["objs"]]
            q_core = [qbe_objs[d] for d in deps]
            if s == "Kissat":
                c_objs, q_objs = [*c_core, bench_main_o], [bench_main_o, *q_core]
            elif s in ("Collatz", "UnionFind"):
                c_objs, q_objs = c_core, [drv_objs[s], *q_core]
            else:
                c_objs = [drv_objs[s], *c_core]
                q_objs = [drv_objs[s], *q_core, *([panic_stub_o] if s == "BigNum" else [])]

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
            runner_out = bin_dir / "fi_suite_runner"
            binaries["fi_suite_runner"] = compile_static_runner(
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
    ap.add_argument(
        "--include-sundance-check",
        action="store_true",
        help="Include optional 9th C0 suite SundanceCheck (default: off)",
    )
    ap.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output bundle directory")
    ap.add_argument("-j", "--jobs", type=int, default=min(16, os.cpu_count() or 8), help="Parallel workers")
    ap.add_argument("--cc", default=None, help="Optional C compiler override for target arch")
    ap.add_argument("--runner-cc", default=None, help="Optional C compiler override for fi_suite_runner.c")
    ap.add_argument("--opt-flags", default="", help="Optional LeanQbe --opt-flags spec")
    ap.add_argument("--no-loop-align", action="store_true", help="Disable LeanQbe loop-header alignment")
    ap.add_argument("--lrat-policy", choices=["b5", "const40"], default="b5", help="LRAT inline policy")
    ap.add_argument("--emit-bin-cache", type=pathlib.Path, default=None, help="Reusable Lean emitter cache prefix")
    ap.add_argument("--work-dir", type=pathlib.Path, default=None, help="Shared scratch/emit_obj dir for fast reuse")
    ap.add_argument("--skip-build", action="store_true", help="Skip pre-restoring Lean :o artifacts via build_bounded.sh")
    ap.add_argument("--no-build-runner", action="store_true", help="Skip compiling fi_suite_runner into bin/")
    ap.add_argument("--keep-intermediates", action="store_true", help="Save .s files in <out-dir>/intermediates")
    ap.add_argument("--dry-run", action="store_true", help="Print staging plan without compiling")
    args = ap.parse_args(argv)

    arches = prof.parse_arches(args.arch)
    suites = prof.parse_suites(args.suites, include_sundance_check=args.include_sundance_check)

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
            ensure_export_objs(ROOT, arches, shared_path, jobs=args.jobs, suites=suites)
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
