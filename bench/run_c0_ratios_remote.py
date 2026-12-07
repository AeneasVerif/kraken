#!/usr/bin/env python3
"""Standalone bare-metal dual-arch C0 ratio benchmark runner (pure Python 3 stdlib).

Runs all 8 static C0 benchmark pairs (`clang -O3 -static` vs `LeanQbe`) emitted by
`bench/emit_c0_ratios_static.sh`:
  1. Collatz   (`collatz_sweep(1..200000, 1000)`)
  2. LRAT      (`lrat_check_bytes` on 2000-step RUP+del chain x50)
  3. UnionFind (`uf_bench` N=65536, rounds=40: `call` and `inline`)
  4. BigNum    (`81`-fn `LcnfC0BigNum`: `bn_mul_16`, `bn_mul_64`, `bn_add_64`, `bn_divmod_64_32`)
  5. Arisca    (`46`-fn `ariscaFiMod`: `u_array_16` x20)
  6. Bitblast  (`519`-fn `bvFiMod`: `bv_mul_dist5` x1)
  7. Cec       (`557`-fn `cecFiMod`: `cec_mul5_fraig` x5)
  8. Kissat    (`455`-fn `kissatFiMod`: 18 SAT/UNSAT + canary CNFs)

Zero third-party dependencies: copies cleanly onto bare-metal x86-64 and ARM64 DevRez nodes.
Pins processes to a single idle physical core (`taskset`), runs interleaved best-of-R
(`--reps 5` default, alternating C/LeanQbe order across reps), asserts 100% return-code and
checksum parity across every workload, and outputs Markdown + JSON summaries with per-suite
ratios and 8-suite geomean.
"""

from __future__ import annotations

import argparse
import datetime
import json
import math
import os
import pathlib
import platform
import re
import shutil
import socket
import statistics
import struct
import subprocess
import sys
import time
from typing import Any

sys.dont_write_bytecode = True

SUITE_SPECS: list[tuple[str, str]] = [
    ("collatz", "Collatz"),
    ("lrat", "LRAT"),
    ("uf", "UnionFind"),
    ("bignum", "BigNum"),
    ("arisca", "Arisca"),
    ("bv", "Bitblast"),
    ("cec", "Cec"),
    ("kissat", "Kissat"),
]

DEFAULT_KISSAT_CNFS: list[str] = [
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


def geomean(xs: list[float]) -> float:
    valid = [x for x in xs if x > 0.0]
    if not valid:
        return float("nan")
    return math.exp(sum(math.log(x) for x in valid) / len(valid))


def parse_kv(line: str) -> dict[str, str]:
    return dict(re.findall(r"(\w+)=([^\s]+)", line))


def normalize_arch(raw: str) -> str:
    low = raw.strip().lower()
    if low in ("x86_64", "x64", "amd64"):
        return "x86_64"
    if low in ("aarch64", "arm64"):
        return "aarch64"
    return low


def inspect_static_elf(path: pathlib.Path) -> tuple[str, bool]:
    """Return `(elf_arch, has_pt_interp)` by reading the ELF64 header & program headers."""
    with path.open("rb") as f:
        ehdr = f.read(64)
        if len(ehdr) < 64 or ehdr[:4] != b"\x7fELF":
            raise RuntimeError(f"{path}: not an ELF binary")
        ei_class = ehdr[4]
        ei_data = ehdr[5]
        if ei_class != 2 or ei_data != 1:
            raise RuntimeError(f"{path}: expected 64-bit little-endian ELF (class={ei_class}, data={ei_data})")
        e_machine = struct.unpack("<H", ehdr[18:20])[0]
        e_phoff = struct.unpack("<Q", ehdr[32:40])[0]
        e_phentsize = struct.unpack("<H", ehdr[54:56])[0]
        e_phnum = struct.unpack("<H", ehdr[56:58])[0]
        has_interp = False
        if e_phoff and e_phnum and e_phentsize >= 4:
            f.seek(e_phoff)
            for _ in range(e_phnum):
                phdr = f.read(e_phentsize)
                if len(phdr) < 4:
                    break
                p_type = struct.unpack("<I", phdr[:4])[0]
                if p_type == 3:  # PT_INTERP
                    has_interp = True
                    break
    arch_name = {0x3E: "x86_64", 0xB7: "aarch64"}.get(e_machine, f"unknown(0x{e_machine:x})")
    return arch_name, has_interp


def pick_idle_cpu() -> tuple[int, float]:
    """Pick the logical CPU whose entire physical core (SMT sibling set) is most idle."""
    try:
        allowed = sorted(os.sched_getaffinity(0))
    except AttributeError:
        allowed = list(range(os.cpu_count() or 1))
    if not allowed:
        allowed = [0]

    proc_stat = pathlib.Path("/proc/stat")
    if not proc_stat.is_file():
        return allowed[0], 100.0

    def read_stat() -> dict[int, tuple[int, int]]:
        out: dict[int, tuple[int, int]] = {}
        for ln in proc_stat.read_text(encoding="utf-8", errors="replace").splitlines():
            if ln.startswith("cpu") and ln[3:4].isdigit():
                ps = ln.split()
                cid = int(ps[0][3:])
                vals = [int(x) for x in ps[1:9]]
                idle = vals[3] + (vals[4] if len(vals) > 4 else 0)
                out[cid] = (idle, sum(vals))
        return out

    s0 = read_stat()
    time.sleep(0.10)
    s1 = read_stat()
    idle_frac = {
        c: ((s1[c][0] - s0[c][0]) / (s1[c][1] - s0[c][1]) if (s1[c][1] - s0[c][1]) > 0 else 1.0)
        for c in allowed
        if c in s0 and c in s1
    }
    best_cpu = allowed[0]
    best_score = (-1.0, -1.0)
    for c in allowed:
        sib_p = pathlib.Path(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")
        sibs = [c]
        if sib_p.is_file():
            sibs = []
            for part in sib_p.read_text(encoding="utf-8").strip().split(","):
                if not part:
                    continue
                if "-" in part:
                    a, b = part.split("-", 1)
                    sibs.extend(range(int(a), int(b) + 1))
                else:
                    sibs.append(int(part))
            if not sibs:
                sibs = [c]
        sc = (min(idle_frac.get(x, 0.5) for x in sibs), idle_frac.get(c, 0.5))
        if sc > best_score:
            best_score = sc
            best_cpu = c
    return best_cpu, idle_frac.get(best_cpu, 1.0) * 100.0


def detect_cpu_model() -> str:
    cpuinfo = pathlib.Path("/proc/cpuinfo")
    if cpuinfo.is_file():
        txt = cpuinfo.read_text(encoding="utf-8", errors="replace")
        for prefix in ("model name", "Hardware", "Processor"):
            for ln in txt.splitlines():
                if ln.startswith(prefix) and ":" in ln:
                    val = ln.split(":", 1)[1].strip()
                    if val:
                        return val
    lscpu = shutil.which("lscpu")
    if lscpu:
        try:
            out = subprocess.check_output([lscpu], text=True, stderr=subprocess.DEVNULL)
            for ln in out.splitlines():
                if ln.startswith("Model name:"):
                    return ln.split(":", 1)[1].strip()
        except Exception:
            pass
    return platform.processor() or platform.machine() or "unknown"


def resolve_bundle_dir(cli_dir: str | None) -> pathlib.Path:
    if cli_dir:
        p = pathlib.Path(cli_dir).resolve()
        if not (p / "bin").is_dir():
            raise SystemExit(f"ERROR: --bundle-dir '{p}' does not contain a 'bin/' directory")
        return p
    cwd = pathlib.Path.cwd()
    if (cwd / "bin").is_dir():
        return cwd.resolve()
    here = pathlib.Path(__file__).resolve().parent
    if (here / "bin").is_dir():
        return here
    raise SystemExit(
        "ERROR: could not find benchmark bundle directory; pass --bundle-dir <dir> "
        "(expected <dir>/bin/ + fixtures)"
    )


def build_pin_prefix(pin_enable: bool, cpu_spec: str) -> tuple[list[str], int | None]:
    if not pin_enable:
        return [], None
    taskset_bin = shutil.which("taskset")
    if not taskset_bin:
        return [], None
    if cpu_spec == "auto":
        cid, _ = pick_idle_cpu()
    else:
        cid = int(cpu_spec)
    return [taskset_bin, "-c", str(cid)], cid


def run_one_cmd(cmd: list[str], timeout_s: float) -> str:
    try:
        res = subprocess.run(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"command timed out after {timeout_s}s: {' '.join(cmd)}") from exc
    if res.returncode != 0:
        raise RuntimeError(
            f"command failed (rc={res.returncode}): {' '.join(cmd)}\n"
            f"stdout:\n{res.stdout}\nstderr:\n{res.stderr}"
        )
    return res.stdout


def parse_single_driver_out(out: str, cmd_desc: str) -> tuple[int, float, str]:
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise RuntimeError(f"{cmd_desc}: expected 1 output line, got {len(lines)}: {out!r}")
    kv = parse_kv(lines[0])
    if "rc" not in kv or "ms" not in kv:
        raise RuntimeError(f"{cmd_desc}: malformed driver output line {lines[0]!r}")
    return int(kv["rc"]), float(kv["ms"]), kv.get("chk", "")


def parse_bignum_out(out: str, cmd_desc: str) -> dict[str, tuple[int, float, str]]:
    rows: dict[str, tuple[int, float, str]] = {}
    for raw in out.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        kv = parse_kv(ln)
        if "case" not in kv or "rc" not in kv or "ms" not in kv:
            raise RuntimeError(f"{cmd_desc}: malformed bignum line {ln!r}")
        rows[kv["case"]] = (int(kv["rc"]), float(kv["ms"]), kv.get("chk", ""))
    expected = ("bn_mul_16", "bn_mul_64", "bn_add_64", "bn_divmod_64_32")
    missing = [c for c in expected if c not in rows]
    if missing:
        raise RuntimeError(f"{cmd_desc}: missing bignum cases {missing}")
    return rows


def parse_kissat_out(
    out: str, expected_cnfs: list[str], cmd_desc: str
) -> dict[str, tuple[int, float, str]]:
    rows: dict[str, tuple[int, float, str]] = {}
    for raw in out.splitlines():
        ln = raw.strip()
        if not ln:
            continue
        parts = ln.split("\t")
        if len(parts) < 3:
            raise RuntimeError(f"{cmd_desc}: malformed kissat line {ln!r}")
        fnm = os.path.basename(parts[0])
        rc = int(parts[1])
        ms = float(parts[2])
        if rc not in (10, 20):
            raise RuntimeError(f"{cmd_desc}: {fnm} returned non-verdict rc={rc} (expected 10 or 20)")
        telem = f"confl={parts[3]}" if len(parts) >= 4 else ""
        rows[fnm] = (rc, ms, telem)
    expected_names = [os.path.basename(p) for p in expected_cnfs]
    missing = [n for n in expected_names if n not in rows]
    if missing:
        raise RuntimeError(f"{cmd_desc}: missing kissat output rows for {missing}")
    return rows


def validate_bundle(
    bundle_dir: pathlib.Path,
    suites_selected: list[str],
    kissat_cnfs: list[str],
    c_only: bool,
    verify_elf: bool,
) -> list[str]:
    host_arch = normalize_arch(platform.machine())
    errs: list[str] = []
    for s in suites_selected:
        lanes = ("c",) if c_only else ("c", "qbe")
        for lane in lanes:
            bp = bundle_dir / "bin" / f"{s}_{lane}"
            if not bp.is_file() or not os.access(bp, os.X_OK):
                errs.append(f"missing or non-executable binary: {bp}")
                continue
            if verify_elf:
                try:
                    elf_arch, has_interp = inspect_static_elf(bp)
                    if elf_arch != host_arch:
                        errs.append(f"{bp}: ELF arch '{elf_arch}' != host arch '{host_arch}'")
                    if has_interp:
                        errs.append(f"{bp}: has PT_INTERP (not statically linked)")
                except Exception as exc:
                    errs.append(str(exc))

    needed_fixtures: list[str] = []
    if "lrat" in suites_selected:
        needed_fixtures.extend(["wk/lrat_chain.cnf", "wk/lrat_chain.lrat"])
    if "arisca" in suites_selected:
        needed_fixtures.extend(["wk/u_array_16.aig", "wk/u_array_16.art"])
    if "bv" in suites_selected:
        needed_fixtures.append("wk/bv_mul_dist5.bvp")
    if "cec" in suites_selected:
        needed_fixtures.extend(["wk/cec_mul5_fraig.prob", "wk/cec_mul5_fraig.hints"])
    if "kissat" in suites_selected:
        needed_fixtures.extend(kissat_cnfs)
    for rel in needed_fixtures:
        if not (bundle_dir / rel).is_file():
            errs.append(f"missing fixture: {bundle_dir / rel}")
    return errs


def format_markdown(payload: dict[str, Any]) -> str:
    meta = payload["meta"]
    arch = meta["arch"]
    c_only = meta["c_only"]
    arch_disp = "x86-64" if arch == "x86_64" else ("ARM64" if arch == "aarch64" else arch)

    lines: list[str] = [
        f"## Dual-Arch Static C0 Ratio Summary (`clang -O3 -static` vs `LeanQbe {arch_disp}`)",
        "",
        f"- **Host / Arch:** `{meta['hostname']}` (`{arch}`, `{meta['cpu_model']}`, `{meta['cpu_count']}` CPUs)",
        f"- **Execution:** `reps={meta['reps']}` interleaved best-of-R, floor=`{meta['floor_ms']:.3f} ms`, `taskset`={meta['pin_summary']}",
        f"- **Git / Compiler:** `{meta['git_rev']}` | `{meta['cc_version']}`",
        f"- **Parity:** `{meta['parity_status']}` ({len(payload['per_workload'])} workloads verified)",
        "",
        f"### Per-Workload Comparison (clang -O3 -static vs LeanQbe {arch_disp})",
        "",
    ]

    if c_only:
        lines.append("| Program | Workload | Check | clang -O3 (ms) |")
        lines.append("|---|---|---|---:|")
        for r in payload["per_workload"]:
            chk_s = f"rc={r['rc']}" + (f" ({r['chk']})" if r["chk"] else "")
            lines.append(f"| {r['program']} | {r['label']} | {chk_s} | {r['c_ms']:.3f} |")
    else:
        lines.append(f"| Program | Workload | Check | clang -O3 (ms) | LeanQbe {arch_disp} (ms) | LeanQbe / C |")
        lines.append("|---|---|---|---:|---:|---:|")
        for r in payload["per_workload"]:
            chk_s = f"rc={r['rc']}" + (f" ({r['chk']})" if r["chk"] else "")
            ratio_s = f"{r['ratio']:.2f}x" if r["ratio"] is not None else "-"
            lines.append(
                f"| {r['program']} | {r['label']} | {chk_s} | "
                f"{r['c_ms']:.3f} | {r['qbe_ms']:.3f} | {ratio_s} |"
            )

    lines.extend([
        "",
        f"### Per-Program Summary Across All 8 C0 Suites ({arch_disp})",
        "",
    ])

    if c_only:
        lines.append("| C0 Program | Workloads | Total C -O3 (ms) |")
        lines.append("|---|---:|---:|")
        for _, prog in SUITE_SPECS:
            st = payload["per_suite"].get(prog)
            if not st:
                continue
            lines.append(f"| **{prog}** | {st['workloads_geomean']} | {st['total_c_ms']:.3f} |")
    else:
        lines.append("| C0 Program | Workloads | Total C -O3 (ms) | Total LeanQbe (ms) | LeanQbe / C (geomean) |")
        lines.append("|---|---:|---:|---:|---:|")
        for _, prog in SUITE_SPECS:
            st = payload["per_suite"].get(prog)
            if not st:
                continue
            rg = f"{st['ratio_geomean']:.2f}x" if st["ratio_geomean"] is not None else "-"
            lines.append(
                f"| **{prog}** | {st['workloads_geomean']} | {st['total_c_ms']:.3f} | "
                f"{st['total_qbe_ms']:.3f} | {rg} |"
            )
        ov = payload["overall"]
        if ov["suite_geomean"] is not None:
            lines.append(
                f"| **8-Suite Geomean** | {ov['suites_count']} suites | "
                f"{ov['total_c_ms']:.3f} | {ov['total_qbe_ms']:.3f} | **{ov['suite_geomean']:.2f}x** |"
            )

    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Run bare-metal interleaved best-of-R benchmarks for all 8 static C0 suites."
    )
    ap.add_argument(
        "--bundle-dir", "--dir", dest="bundle_dir", default=None,
        help="Path to bundle directory produced by emit_c0_ratios_static.sh",
    )
    ap.add_argument("--reps", type=int, default=5, help="Interleaved reps per workload (default: 5)")
    ap.add_argument("--cpu", default="auto", help="Physical CPU core id or 'auto' (default: auto)")
    ap.add_argument("--no-pin", action="store_true", help="Disable taskset CPU pinning")
    ap.add_argument(
        "--floor-ms", type=float, default=0.05,
        help="Minimum ms floor for per-workload geomean inclusion (default: 0.05)",
    )
    ap.add_argument("--timeout", type=float, default=120.0, help="Per-invocation timeout in seconds")
    ap.add_argument(
        "--suites", default="all",
        help="Comma-separated suite filter (collatz,lrat,uf,bignum,arisca,bv,cec,kissat)",
    )
    ap.add_argument(
        "--format", choices=["both", "md", "json"], default="both",
        help="Stdout report format (default: both)",
    )
    ap.add_argument("--out-json", default=None, help="Optional path to write pure JSON report")
    ap.add_argument("--out-md", default=None, help="Optional path to write pure Markdown report")
    ap.add_argument("--c-only", action="store_true", help="Run only *_c binaries (skip *_qbe)")
    ap.add_argument("--check-only", action="store_true", help="Validate bundle & fixtures without running")
    ap.add_argument("--no-verify-elf", action="store_true", help="Skip ELF arch/static check")
    args = ap.parse_args(argv)

    if args.reps < 1:
        raise SystemExit("ERROR: --reps must be >= 1")

    bundle_dir = resolve_bundle_dir(args.bundle_dir)
    manifest_path = bundle_dir / "manifest.json"
    manifest: dict[str, Any] = {}
    if manifest_path.is_file():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    c_only = bool(args.c_only or manifest.get("c_only", False))
    kissat_cnfs = list(manifest.get("kissat_cnfs", DEFAULT_KISSAT_CNFS))
    work_bytes = int(manifest.get("kissat_work_bytes", 4 * 1024 * 1024))
    fuel = int(manifest.get("kissat_fuel", 1000000000))

    suite_alias_map: dict[str, str] = {}
    for sid, sname in SUITE_SPECS:
        suite_alias_map[sid.lower()] = sid
        suite_alias_map[sname.lower()] = sid
    suite_alias_map["bitblast"] = "bv"

    if args.suites.strip().lower() == "all":
        selected_suites = [sid for sid, _ in SUITE_SPECS]
    else:
        selected_suites = []
        for raw_tok in args.suites.split(","):
            tok = raw_tok.strip().lower()
            if not tok:
                continue
            if tok not in suite_alias_map:
                raise SystemExit(
                    f"ERROR: unknown suite '{raw_tok}' "
                    f"(expected {', '.join(s for s, _ in SUITE_SPECS)})"
                )
            sid = suite_alias_map[tok]
            if sid not in selected_suites:
                selected_suites.append(sid)

    val_errs = validate_bundle(
        bundle_dir,
        selected_suites,
        kissat_cnfs,
        c_only=c_only,
        verify_elf=not args.no_verify_elf,
    )
    if val_errs:
        for e in val_errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    if args.check_only:
        print(
            f"Bundle OK: {bundle_dir} (suites={','.join(selected_suites)}, "
            f"c_only={c_only}, host_arch={normalize_arch(platform.machine())})"
        )
        return 0

    pin_enable = not args.no_pin
    lanes = ("c",) if c_only else ("c", "qbe")

    workload_records: list[dict[str, Any]] = []
    pinned_cpus: dict[str, int | None] = {}
    failures: list[str] = []

    def bin_of(suite_id: str, lane: str) -> pathlib.Path:
        return bundle_dir / "bin" / f"{suite_id}_{lane}"

    def run_single_pair(
        prog: str,
        key: str,
        label: str,
        suite_id: str,
        cli_args: list[str],
        pin_prefix: list[str],
        require_chk: bool = False,
    ) -> None:
        samples: dict[str, list[float]] = {ln: [] for ln in lanes}
        refs: dict[str, tuple[int, str]] = {}
        for rep in range(args.reps):
            order = lanes if (rep % 2 == 0 or len(lanes) == 1) else ("qbe", "c")
            for ln in order:
                cmd = [*pin_prefix, str(bin_of(suite_id, ln)), *cli_args]
                out = run_one_cmd(cmd, args.timeout)
                rc, ms, chk = parse_single_driver_out(out, f"{key}[{ln},rep={rep}]")
                if require_chk and not chk:
                    raise RuntimeError(f"{key}[{ln}]: expected chk field in driver output")
                if ln in refs:
                    if refs[ln] != (rc, chk):
                        failures.append(
                            f"{label} [{ln}]: non-deterministic across reps: {refs[ln]} vs {(rc, chk)}"
                        )
                else:
                    refs[ln] = (rc, chk)
                samples[ln].append(ms)

        if not c_only and refs["c"] != refs["qbe"]:
            failures.append(
                f"{label}: parity mismatch (C={refs['c']} vs LeanQbe={refs['qbe']})"
            )
        rc_ref, chk_ref = refs["c"]
        c_ms = min(samples["c"])
        qbe_ms = min(samples["qbe"]) if not c_only else None
        ratio = (qbe_ms / c_ms) if (qbe_ms is not None and c_ms > 0.0) else None
        workload_records.append({
            "program": prog,
            "key": key,
            "label": label,
            "rc": rc_ref,
            "chk": chk_ref,
            "c_ms": c_ms,
            "qbe_ms": qbe_ms,
            "ratio": ratio,
            "c_median_ms": statistics.median(samples["c"]),
            "qbe_median_ms": statistics.median(samples["qbe"]) if not c_only else None,
            "c_samples_ms": samples["c"],
            "qbe_samples_ms": samples["qbe"] if not c_only else [],
        })

    # 1. Collatz
    if "collatz" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["Collatz"] = cid
        run_single_pair(
            "Collatz",
            "collatz_sweep",
            "collatz_sweep(1..200000,1000)",
            "collatz",
            ["--reps", "1", "--sweep", "200000", "1000", "1"],
            pfx,
        )

    # 2. LRAT
    if "lrat" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["LRAT"] = cid
        run_single_pair(
            "LRAT",
            "lrat_chain",
            "lrat(chain2000) x50",
            "lrat",
            [
                "--reps", "1",
                "--cnf", str(bundle_dir / "wk/lrat_chain.cnf"),
                "--lrat", str(bundle_dir / "wk/lrat_chain.lrat"),
                "--work-bytes", "2097152",
                "--iters", "50",
            ],
            pfx,
        )

    # 3. UnionFind (call + inline)
    if "uf" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["UnionFind"] = cid
        for mode in ("call", "inline"):
            run_single_pair(
                "UnionFind",
                f"uf_{mode}",
                f"uf({mode}, N=65536, R=40)",
                "uf",
                ["--reps", "1", mode, "65536", "40"],
                pfx,
                require_chk=True,
            )

    # 4. BigNum (4 kernels)
    if "bignum" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["BigNum"] = cid
        bn_cases = [
            ("bn_mul_16", 1000),
            ("bn_mul_64", 100),
            ("bn_add_64", 2000),
            ("bn_divmod_64_32", 100),
        ]
        bn_samples: dict[str, dict[str, list[float]]] = {
            c: {ln: [] for ln in lanes} for c, _ in bn_cases
        }
        bn_refs: dict[str, dict[str, tuple[int, str]]] = {c: {} for c, _ in bn_cases}
        for rep in range(args.reps):
            order = lanes if (rep % 2 == 0 or len(lanes) == 1) else ("qbe", "c")
            for ln in order:
                out = run_one_cmd([*pfx, str(bin_of("bignum", ln)), "--reps", "1"], args.timeout)
                parsed = parse_bignum_out(out, f"bignum[{ln},rep={rep}]")
                for cnm, _ in bn_cases:
                    rc, ms, chk = parsed[cnm]
                    if not chk:
                        raise RuntimeError(f"bignum:{cnm}[{ln}]: missing chk")
                    if ln in bn_refs[cnm]:
                        if bn_refs[cnm][ln] != (rc, chk):
                            failures.append(
                                f"bignum:{cnm} [{ln}]: non-deterministic across reps: "
                                f"{bn_refs[cnm][ln]} vs {(rc, chk)}"
                            )
                    else:
                        bn_refs[cnm][ln] = (rc, chk)
                    bn_samples[cnm][ln].append(ms)
        for cnm, iters in bn_cases:
            lbl = f"bignum:{cnm} x{iters}"
            if not c_only and bn_refs[cnm]["c"] != bn_refs[cnm]["qbe"]:
                failures.append(
                    f"{lbl}: parity mismatch (C={bn_refs[cnm]['c']} vs LeanQbe={bn_refs[cnm]['qbe']})"
                )
            rc_ref, chk_ref = bn_refs[cnm]["c"]
            c_ms = min(bn_samples[cnm]["c"])
            qbe_ms = min(bn_samples[cnm]["qbe"]) if not c_only else None
            ratio = (qbe_ms / c_ms) if (qbe_ms is not None and c_ms > 0.0) else None
            workload_records.append({
                "program": "BigNum",
                "key": f"bignum_{cnm}",
                "label": lbl,
                "rc": rc_ref,
                "chk": chk_ref,
                "c_ms": c_ms,
                "qbe_ms": qbe_ms,
                "ratio": ratio,
                "c_median_ms": statistics.median(bn_samples[cnm]["c"]),
                "qbe_median_ms": statistics.median(bn_samples[cnm]["qbe"]) if not c_only else None,
                "c_samples_ms": bn_samples[cnm]["c"],
                "qbe_samples_ms": bn_samples[cnm]["qbe"] if not c_only else [],
            })

    # 5. Arisca
    if "arisca" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["Arisca"] = cid
        run_single_pair(
            "Arisca",
            "arisca_u16",
            "arisca(u_array_16) x20",
            "arisca",
            [
                "--reps", "1",
                "--aig", str(bundle_dir / "wk/u_array_16.aig"),
                "--art", str(bundle_dir / "wk/u_array_16.art"),
                "--work-bytes", "4194304",
                "--iters", "20",
            ],
            pfx,
        )

    # 6. Bitblast
    if "bv" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["Bitblast"] = cid
        run_single_pair(
            "Bitblast",
            "bv_dist5",
            "bv(mul_dist5, 519-fn) x1",
            "bv",
            [
                "--reps", "1",
                "--prog", str(bundle_dir / "wk/bv_mul_dist5.bvp"),
                "--fuel", "100000000",
                "--work-bytes", "4194304",
                "--iters", "1",
            ],
            pfx,
        )

    # 7. CEC v2
    if "cec" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["Cec"] = cid
        run_single_pair(
            "Cec",
            "cec_mul5",
            "cec(mul5_fraig, 557-fn) x5",
            "cec",
            [
                "--reps", "1",
                "--prob", str(bundle_dir / "wk/cec_mul5_fraig.prob"),
                "--hints", str(bundle_dir / "wk/cec_mul5_fraig.hints"),
                "--work-bytes", "4194304",
                "--iters", "5",
            ],
            pfx,
        )

    # 8. Kissat (18 SAT/UNSAT + canary CNFs)
    if "kissat" in selected_suites:
        pfx, cid = build_pin_prefix(pin_enable, args.cpu)
        pinned_cpus["Kissat"] = cid
        cnf_abs = [str(bundle_dir / rel) for rel in kissat_cnfs]
        cnf_names = [os.path.basename(rel) for rel in kissat_cnfs]
        k_samples: dict[str, dict[str, list[float]]] = {
            fnm: {ln: [] for ln in lanes} for fnm in cnf_names
        }
        k_refs: dict[str, dict[str, tuple[int, str]]] = {fnm: {} for fnm in cnf_names}
        for rep in range(args.reps):
            order = lanes if (rep % 2 == 0 or len(lanes) == 1) else ("qbe", "c")
            for ln in order:
                out = run_one_cmd(
                    [*pfx, str(bin_of("kissat", ln)), str(work_bytes), str(fuel), *cnf_abs],
                    args.timeout,
                )
                parsed = parse_kissat_out(out, kissat_cnfs, f"kissat[{ln},rep={rep}]")
                for fnm in cnf_names:
                    rc, ms, telem = parsed[fnm]
                    if ln in k_refs[fnm]:
                        if k_refs[fnm][ln] != (rc, telem):
                            failures.append(
                                f"kissat:{fnm} [{ln}]: non-deterministic across reps: "
                                f"{k_refs[fnm][ln]} vs {(rc, telem)}"
                            )
                    else:
                        k_refs[fnm][ln] = (rc, telem)
                    k_samples[fnm][ln].append(ms)
        for fnm in cnf_names:
            lbl = f"kissat:{fnm}"
            if not c_only and k_refs[fnm]["c"] != k_refs[fnm]["qbe"]:
                failures.append(
                    f"{lbl}: parity mismatch (C={k_refs[fnm]['c']} vs LeanQbe={k_refs[fnm]['qbe']})"
                )
            rc_ref, telem_ref = k_refs[fnm]["c"]
            c_ms = min(k_samples[fnm]["c"])
            qbe_ms = min(k_samples[fnm]["qbe"]) if not c_only else None
            ratio = (qbe_ms / c_ms) if (qbe_ms is not None and c_ms > 0.0) else None
            workload_records.append({
                "program": "Kissat",
                "key": f"kissat:{fnm}",
                "label": lbl,
                "rc": rc_ref,
                "chk": telem_ref,
                "c_ms": c_ms,
                "qbe_ms": qbe_ms,
                "ratio": ratio,
                "c_median_ms": statistics.median(k_samples[fnm]["c"]),
                "qbe_median_ms": statistics.median(k_samples[fnm]["qbe"]) if not c_only else None,
                "c_samples_ms": k_samples[fnm]["c"],
                "qbe_samples_ms": k_samples[fnm]["qbe"] if not c_only else [],
            })

    # Compute per-suite and 8-suite geomean summaries
    by_prog: dict[str, list[dict[str, Any]]] = {}
    for rec in workload_records:
        by_prog.setdefault(rec["program"], []).append(rec)

    per_suite: dict[str, dict[str, Any]] = {}
    suite_geomeans: list[float] = []
    all_floor_ratios: list[float] = []
    total_c_all = 0.0
    total_q_all = 0.0

    for _, prog in SUITE_SPECS:
        recs = by_prog.get(prog)
        if not recs:
            continue
        if c_only:
            gm_recs = [r for r in recs if r["c_ms"] >= args.floor_ms] or recs
        else:
            gm_recs = [
                r for r in recs
                if r["c_ms"] >= args.floor_ms and (r["qbe_ms"] is not None and r["qbe_ms"] >= args.floor_ms)
            ]
            if not gm_recs:
                gm_recs = [r for r in recs if r["c_ms"] > 0.0 and r["qbe_ms"] and r["qbe_ms"] > 0.0]

        gm_keys = {r["key"] for r in gm_recs}
        for r in recs:
            r["included_in_geomean"] = r["key"] in gm_keys

        tc = sum(r["c_ms"] for r in gm_recs)
        total_c_all += tc
        tq = sum(r["qbe_ms"] for r in gm_recs if r["qbe_ms"] is not None) if not c_only else None
        if tq is not None:
            total_q_all += tq
        ratios = [r["ratio"] for r in gm_recs if r["ratio"] is not None]
        g_qc = geomean(ratios) if ratios else None
        if g_qc is not None and not math.isnan(g_qc):
            suite_geomeans.append(g_qc)
            all_floor_ratios.extend(ratios)
        per_suite[prog] = {
            "workloads_total": len(recs),
            "workloads_geomean": len(gm_recs),
            "total_c_ms": tc,
            "total_qbe_ms": tq,
            "ratio_geomean": g_qc,
            "ratio_total": (tq / tc) if (tq is not None and tc > 0.0) else None,
        }

    unique_cpus = sorted({c for c in pinned_cpus.values() if c is not None})
    if not pin_enable or not shutil.which("taskset"):
        pin_summary = "unpinned"
    elif args.cpu != "auto":
        pin_summary = f"taskset -c {args.cpu}"
    else:
        pin_summary = f"auto single-core (CPUs {','.join(str(c) for c in unique_cpus)})"

    host_arch = normalize_arch(platform.machine())
    payload: dict[str, Any] = {
        "meta": {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "bundle_dir": str(bundle_dir),
            "arch": manifest.get("arch", host_arch),
            "host_arch": host_arch,
            "hostname": socket.gethostname(),
            "cpu_model": detect_cpu_model(),
            "cpu_count": os.cpu_count() or 1,
            "pinned_cpus": pinned_cpus,
            "pin_summary": pin_summary,
            "reps": args.reps,
            "floor_ms": args.floor_ms,
            "c_only": c_only,
            "git_rev": manifest.get("git_rev", "unknown"),
            "cc_version": manifest.get("cc_version", "unknown"),
            "parity_status": "PASS" if not failures else f"FAIL ({len(failures)} error(s))",
        },
        "per_workload": workload_records,
        "per_suite": per_suite,
        "overall": {
            "suites_count": len(per_suite),
            "total_c_ms": total_c_all,
            "total_qbe_ms": total_q_all if not c_only else None,
            "suite_geomean": geomean(suite_geomeans) if suite_geomeans else None,
            "workload_geomean": geomean(all_floor_ratios) if all_floor_ratios else None,
            "parity_ok": len(failures) == 0,
            "failures": failures,
        },
    }

    md_text = format_markdown(payload)
    json_text = json.dumps(payload, indent=2)

    if args.out_json:
        out_jp = pathlib.Path(args.out_json)
        out_jp.parent.mkdir(parents=True, exist_ok=True)
        out_jp.write_text(json_text + "\n", encoding="utf-8")
    if args.out_md:
        out_mp = pathlib.Path(args.out_md)
        out_mp.parent.mkdir(parents=True, exist_ok=True)
        out_mp.write_text(md_text + "\n", encoding="utf-8")

    if args.format == "json":
        print(json_text)
    elif args.format == "md":
        print(md_text)
    else:
        print(md_text)
        print("\n### JSON Summary\n")
        print("```json")
        print(json_text)
        print("```")

    if failures:
        for f in failures:
            print(f"FAIL: {f}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
