#!/usr/bin/env python3
"""
Portable Unified 3-Corner MTM `$sdf_annotate` Post-P&R GLS Orchestrator (`unified_gls_driver.py`).
Supports BOTH `ihp-sg13cmos5l` (`TTIHP27a`) AND `ihp-sg13g2` (`TT4x2`).

Enforces zero-tolerance signoff rules:
  1. Removes stale `.vvp` before every compile (`iverilog` rc == 0 required).
  2. Runs `vvp ... < /dev/null` under bounded `systemd-run --user --scope` when available.
  3. Sanitizes each corner's SDF once via sibling `sanitize_sdf_for_iverilog_v2.py` (hard-fails on
     any unfolded `A_DOUT` receiver, unfolded non-tie driver, or non-zero skipped multi-fanout
     `u_sram` driver) and patches each corner's SRAM wrapper once via `patch_sram_tacc.py`
     (`5.44 / 3.25 / 1.84 ns` + SDF-safe `#1.0`/`$fatal` `A_DLY` assertion).
  4. Hard-fails (`exit 1`) on any non-zero rc, `SDF ERROR > 0`, unexpected `SDF WARNING > 0`,
     `VVP Stop`, `FATAL:`, `[FAIL`, or missing PASS sentinel.
  5. Writes machine-readable `gls_summary.json` and `gls_summary.md` reports.
"""
import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import time
from dataclasses import dataclass, asdict
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
TOOLS_DIR = VERIFY_DIR.parent
DEFAULT_EDA_SHELL = os.environ.get(
    "LIBRELANE_APPIMAGE",
    os.path.expanduser("~/.local/eda/librelane-devshell-x86_64.AppImage"),
)
DEFAULT_PDK_ROOT = os.environ.get("PDK_ROOT", os.path.expanduser("~/.local/eda/pdks"))

PDK_CFG = {
    "sg13cmos5l": {
        "pdk_subdir": "ihp-sg13cmos5l",
        "stdcells": [
            "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_udp.v",
            "libs.ref/sg13cmos5l_stdcell/verilog/sg13cmos5l_stdcell.v",
        ],
        "sram_core": "libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v",
        "sram_wrap": "libs.ref/sg13cmos5l_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v",
        "default_clks": {"slow": 20.0, "typ": 18.0, "fast": 14.0},
    },
    "sg13g2": {
        "pdk_subdir": "ihp-sg13g2",
        "stdcells": [
            "libs.ref/sg13g2_stdcell/verilog/sg13g2_stdcell.v",
        ],
        "sram_core": "libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_core_behavioral_bm_bist.v",
        "sram_wrap": "libs.ref/sg13g2_sram/verilog/RM_IHPSG13_1P_256x32_c2_bm_bist.v",
        "default_clks": {"slow": 20.0, "typ": 18.0, "fast": 14.0},
    },
}

CORNERS = {
    "slow": {"dir": "nom_slow_1p08V_125C", "mtm": "-Tmax", "tacc": "5.44", "r2_dlys": [14.0]},
    "typ":  {"dir": "nom_typ_1p20V_25C",   "mtm": "-Ttyp", "tacc": "3.25", "r2_dlys": [9.0]},
    "fast": {"dir": "nom_fast_1p32V_m40C", "mtm": "-Tmin", "tacc": "1.84", "r2_dlys": [4.0, 11.0]},
}

PASS_SENTINELS = {
    "quartz":      "ALL_QUARTZ_SIGNOFF_TESTS_PASSED",
    "straddle7e":  "ALL_STRADDLE7E_TESTS_PASSED",
    "hardened_r2": "ALL_HARDENED_REVIEW2_TESTS_PASSED",
    "mixedsig":    "ALL_MIXEDSIG_TESTS_PASSED",
    "biopio_exti": "PASS5C_BIOPIO_EXTI_ALL_SCENARIOS_PASSED",
    "pass5d":      "ALL_PASS5D_TESTS_PASSED",
}

ALLOWED_SDF_WARN_RE = re.compile(r"SDF WARNING:.*:\s*TIMINGCHECK not supported\.")
MF_MAX_NS_RE = re.compile(r"max=([0-9.]+)ns")
TIMING_CHECK_MODE = "delay_only_iverilog_plus_opensta_spef"
SRAM_TACC_POLICY = {
    "slow_ns": 5.44,
    "typ_ns": 3.25,
    "fast_ns": 1.84,
    "note": (
        "5.44ns conservative ceiling for slow setup (.lib cell_rise max 5.4353ns); "
        "3.25ns typ ceiling (.lib cell_rise max 3.2500ns); "
        "1.84ns conservative floor for fast hold (.lib cell_fall min 1.8415ns)."
    ),
}


def has_systemd_scope() -> bool:
    if not shutil.which("systemd-run"):
        return False
    p = subprocess.run(
        ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "true"],
        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    return p.returncode == 0


USE_SYSTEMD = has_systemd_scope()


def bounded_cmd(cmd: list[str]) -> list[str]:
    if USE_SYSTEMD:
        return [
            "systemd-run", "--user", "--scope", "--quiet",
            "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0",
            "--", *cmd,
        ]
    return cmd


@dataclass
class JobSpec:
    job_id: str
    corner: str
    tb_name: str
    clk_ns: float
    board_dly_ns: float
    vvp_path: Path
    log_path: Path
    plusargs: list[str]
    pass_sentinel: str


@dataclass
class JobResult:
    job_id: str
    corner: str
    tb_name: str
    clk_ns: float
    board_dly_ns: float
    passed: bool
    rc: int
    wall_s: float
    sdf_errors: int
    unexpected_sdf_warnings: int
    timingcheck_warnings: int
    unexpected_sorry: int
    vvp_stops: int
    fatal_hits: int
    fail_lines: int
    sentinel_found: bool
    summary_line: str
    log_path: str


def resolve_tb_file(tb_name: str, tb_dir: Path | None) -> Path:
    candidates = {
        "quartz":      ["tb_quartz_signoff_gls.sv", "tb_tv0bio_harvard.sv"],
        "straddle7e":  ["tb_straddle7e_gls.sv"],
        "hardened_r2": ["tb_hardened_r2_gls.sv"],
        "mixedsig":    ["tb_mixedsig_gls.sv"],
        "biopio_exti": ["tb_biopio_exti_gls.sv", "tb_biopio_exti_hard.sv"],
        "pass5d":      ["tb_pass5d_verify.sv"],
    }[tb_name]
    search_dirs = [d for d in (tb_dir, VERIFY_DIR, TOOLS_DIR) if d is not None]
    for d in search_dirs:
        for nm in candidates:
            p = d / nm
            if p.exists():
                return p
    raise FileNotFoundError(f"Missing testbench for '{tb_name}' (searched {candidates} in {[str(x) for x in search_dirs]})")


def ensure_hexes(selected_tbs: list[str], hex_dir: Path) -> dict[str, Path]:
    hex_dir.mkdir(parents=True, exist_ok=True)
    hex_map = {
        "quartz_full":   hex_dir / "quartz_full_soc.hex",
        "strap_probe":   hex_dir / "strap_probe.hex",
        "rst360_wfe":    hex_dir / "rst360_wfe.hex",
        "rst360_psram":  hex_dir / "rst360_pwm_psram.hex",
        "straddle7e":    hex_dir / "straddle7e.hex",
        "r2_full":       hex_dir / "r2_full_hardened.hex",
        "r2_halt":       hex_dir / "r2_halt_psram.hex",
        "mixedsig_full": hex_dir / "mixedsig_hard.hex",
        "mixedsig_fast": hex_dir / "mixedsig_gls_fast.hex",
        "biopio":        hex_dir / "biopio_exti_hard.hex",
        "pass5d_stock":  hex_dir / "pass5d_stock.hex",
        "pass5d_safe":   hex_dir / "pass5d_safeboot.hex",
        "pass5d_biopio": hex_dir / "pass5d_biopio.hex",
    }
    if "quartz" in selected_tbs and not all(hex_map[k].exists() for k in ("quartz_full", "strap_probe", "rst360_wfe", "rst360_psram")):
        subprocess.run(["python3", str(TOOLS_DIR / "gen_firmware_harvard.py"), "--out-dir", str(hex_dir)], check=True, stdin=subprocess.DEVNULL)
    if "biopio_exti" in selected_tbs and not hex_map["biopio"].exists():
        subprocess.run(["python3", str(VERIFY_DIR / "gen_biopio_hard_fw.py"), "--out", str(hex_map["biopio"])], check=True, stdin=subprocess.DEVNULL)
    if "pass5d" in selected_tbs and not all(hex_map[k].exists() for k in ("pass5d_stock", "pass5d_safe", "pass5d_biopio")):
        subprocess.run(["python3", str(VERIFY_DIR / "gen_pass5d_fw.py"), "--out-dir", str(hex_dir)], check=True, stdin=subprocess.DEVNULL)

    needed = {
        "quartz":      ["quartz_full", "strap_probe", "rst360_wfe", "rst360_psram"],
        "straddle7e":  ["straddle7e"],
        "hardened_r2": ["r2_full", "r2_halt", "strap_probe"],
        "mixedsig":    ["mixedsig_fast", "mixedsig_full"],
        "biopio_exti": ["biopio"],
        "pass5d":      ["pass5d_stock", "pass5d_safe", "pass5d_biopio"],
    }
    for tb in selected_tbs:
        for k in needed[tb]:
            if not hex_map[k].exists():
                raise FileNotFoundError(f"Required hex missing for '{tb}': {hex_map[k]} (pass --hex-dir to locate external hex assets)")
    return hex_map


def compile_tb(
    pdk: str,
    pdk_root: Path,
    eda_shell: str,
    nl_path: Path,
    tb_file: Path,
    vvp_path: Path,
    compile_log: Path,
    sram_wrap: Path,
    sdf_mtm_flag: str | None,
    tt_ci_mode: bool = False,
) -> None:
    cfg = PDK_CFG[pdk]
    stdcells = [str(pdk_root / f) for f in cfg["stdcells"]]
    sram_core = str(pdk_root / cfg["sram_core"])

    if vvp_path.exists():
        vvp_path.unlink()

    flags = ["-g2012"]
    if tt_ci_mode or sdf_mtm_flag is None:
        flags += ["-DFUNCTIONAL", "-DSIM", "-DGL_TEST"]
    else:
        flags += ["-gspecify", "-ginterconnect", sdf_mtm_flag, "-DUSE_SDF"]

    eda_prefix = [eda_shell, "--"] if eda_shell else []
    cmd = [*eda_prefix, "iverilog", *flags, "-o", str(vvp_path), *stdcells, sram_core, str(sram_wrap), str(nl_path), str(tb_file)]
    t0 = time.monotonic()
    p = subprocess.run(bounded_cmd(cmd), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = time.monotonic() - t0
    compile_log.write_text(p.stdout)
    bad_sorry = [l for l in p.stdout.splitlines() if "sorry:" in l and "ifnone with an edge-sensitive" not in l]
    if p.returncode != 0 or not vvp_path.exists() or bad_sorry:
        tail = "\n".join(p.stdout.splitlines()[-40:])
        raise RuntimeError(f"COMPILE FAILED ({vvp_path.name}, rc={p.returncode}, bad_sorry={len(bad_sorry)}, {dt:.1f}s):\n{tail}")
    print(f"  [COMPILE OK] {vvp_path.name} ({dt:.1f}s)", flush=True)


def run_job(spec: JobSpec, eda_shell: str) -> JobResult:
    eda_prefix = [eda_shell, "--"] if eda_shell else []
    cmd = [*eda_prefix, "vvp", str(spec.vvp_path), *spec.plusargs]
    t0 = time.monotonic()
    p = subprocess.run(bounded_cmd(cmd), stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = round(time.monotonic() - t0, 2)
    out = p.stdout
    spec.log_path.write_text(out)

    lines = out.splitlines()
    sdf_errors = sum(1 for l in lines if "SDF ERROR" in l)
    timingcheck_warnings = sum(1 for l in lines if "SDF WARNING" in l and ALLOWED_SDF_WARN_RE.search(l))
    unexpected_sdf_warnings = sum(1 for l in lines if "SDF WARNING" in l and not ALLOWED_SDF_WARN_RE.search(l))
    unexpected_sorry = sum(1 for l in lines if "sorry:" in l)
    vvp_stops = sum(1 for l in lines if ("VVP Stop" in l or "$stop called" in l))
    fatal_hits = sum(1 for l in lines if ("FATAL:" in l or "$fatal" in l))
    fail_lines = sum(1 for l in lines if ("[FAIL" in l or "_TESTS_FAILED" in l or "_FAILED (" in l))
    sentinel_found = any(spec.pass_sentinel in l for l in lines)

    passed = (
        p.returncode == 0
        and sdf_errors == 0
        and unexpected_sdf_warnings == 0
        and unexpected_sorry == 0
        and vvp_stops == 0
        and fatal_hits == 0
        and fail_lines == 0
        and sentinel_found
    )

    summary = ""
    for l in reversed(lines):
        if (
            spec.pass_sentinel in l or "STATS]" in l or "[FAIL" in l
            or "FATAL:" in l or "SDF ERROR" in l
            or ("SDF WARNING" in l and not ALLOWED_SDF_WARN_RE.search(l))
        ):
            summary = l.strip()
            break
    if not summary and lines:
        summary = lines[-1].strip()

    status = "PASS" if passed else "FAIL"
    print(
        f"  [{status}] {spec.job_id:28s} | clk={spec.clk_ns:4.1f}ns dly={spec.board_dly_ns:4.1f}ns | "
        f"t={dt:6.1f}s | sdf_err={sdf_errors} sdf_wbad={unexpected_sdf_warnings} stop={vvp_stops} fail={fail_lines} | {summary[:85]}",
        flush=True,
    )
    return JobResult(
        job_id=spec.job_id, corner=spec.corner, tb_name=spec.tb_name,
        clk_ns=spec.clk_ns, board_dly_ns=spec.board_dly_ns, passed=passed, rc=p.returncode,
        wall_s=dt, sdf_errors=sdf_errors, unexpected_sdf_warnings=unexpected_sdf_warnings,
        timingcheck_warnings=timingcheck_warnings, unexpected_sorry=unexpected_sorry,
        vvp_stops=vvp_stops, fatal_hits=fatal_hits, fail_lines=fail_lines,
        sentinel_found=sentinel_found, summary_line=summary, log_path=str(spec.log_path),
    )


def make_plusargs(
    tb_name: str,
    hex_map: dict[str, Path],
    clk_ns: float,
    board_dly_ns: float,
    mode: str,
    sdf_path: Path | None,
    is_tt_ci: bool,
    mixedsig_full_sdf: bool = False,
    corner: str = "",
):
    pa = [f"+CLK_PERIOD_NS={clk_ns:.2f}"]
    if sdf_path is not None:
        pa.append(f"+SDF_FILE={sdf_path}")
    if tb_name == "quartz":
        phases = 16 if (mode == "fast" and not is_tt_ci) else (8 if is_tt_ci else 32)
        pa += [
            f"+HEX_FILE={hex_map['quartz_full']}",
            f"+STRAP_HEX={hex_map['strap_probe']}",
            f"+WFE_HEX={hex_map['rst360_wfe']}",
            f"+PWM_PSRAM_HEX={hex_map['rst360_psram']}",
            f"+QSPI_BOARD_DELAY_NS={board_dly_ns:.2f}",
            f"+RST360_PHASES={phases}",
            "+RUN_FUNC=1", "+RUN_RST360=1", "+RUN_RST360_EXT=1", "+RUN_STRAPS=1", "+MAX_CYC=120000",
        ]
    elif tb_name == "straddle7e":
        pa += [f"+HEX_FILE={hex_map['straddle7e']}", f"+BOARD_DLY_NS={board_dly_ns:.2f}", "+MAX_CYC=30000"]
    elif tb_name == "hardened_r2":
        pa += [
            f"+HEX_FULL={hex_map['r2_full']}", f"+HEX_HALT={hex_map['r2_halt']}",
            f"+HEX_STRAP={hex_map['strap_probe']}", f"+BOARD_DLY_NS={board_dly_ns:.2f}",
        ]
    elif tb_name == "mixedsig":
        use_fast = 0 if ((is_tt_ci and mode == "signoff") or (mixedsig_full_sdf and corner in ("slow", "fast"))) else 1
        hx = hex_map["mixedsig_fast"] if use_fast else hex_map["mixedsig_full"]
        pa += [f"+HEX_FILE={hx}", f"+BOARD_DLY_NS={board_dly_ns:.2f}", f"+GLS_FAST={use_fast}"]
    elif tb_name == "biopio_exti":
        pa += [f"+HEX_FILE={hex_map['biopio']}", f"+BOARD_DLY_NS={board_dly_ns:.2f}", "+MAX_CYC=150000"]
    elif tb_name == "pass5d":
        pa += [
            f"+HEX_STOCK={hex_map['pass5d_stock']}",
            f"+HEX_SAFE={hex_map['pass5d_safe']}",
            f"+HEX_BIOPIO={hex_map['pass5d_biopio']}",
        ]
    return pa


def write_reports(out_dir: Path, meta: dict, results: list[JobResult], all_pass: bool):
    payload = {
        "verdict": "PASS" if all_pass else "FAIL",
        "timing_check_mode": TIMING_CHECK_MODE,
        "sram_tacc_policy": SRAM_TACC_POLICY,
        "meta": meta,
        "totals": {
            "jobs": len(results),
            "passed": sum(1 for r in results if r.passed),
            "failed": sum(1 for r in results if not r.passed),
            "sdf_errors": sum(r.sdf_errors for r in results),
            "unexpected_sdf_warnings": sum(r.unexpected_sdf_warnings for r in results),
            "timingcheck_warnings_whitelisted": sum(r.timingcheck_warnings for r in results),
            "unexpected_sorry": sum(r.unexpected_sorry for r in results),
            "vvp_stops": sum(r.vvp_stops for r in results),
            "fatal_hits": sum(r.fatal_hits for r in results),
        },
        "results": [asdict(r) for r in results],
    }
    json_path = out_dir / "gls_summary.json"
    json_path.write_text(json.dumps(payload, indent=2) + "\n")

    md = [
        f"# Unified 3-Corner GLS Summary (`{meta['pdk']}`, suite=`{meta['suite']}`, mode=`{meta['mode']}`)",
        "",
        f"- **Verdict:** **{'ALL PASS' if all_pass else 'FAILED'}** "
        f"({payload['totals']['passed']}/{payload['totals']['jobs']} passed, "
        f"`SDF ERROR={payload['totals']['sdf_errors']}`, `VVP Stop={payload['totals']['vvp_stops']}`, `FATAL={payload['totals']['fatal_hits']}`)",
        f"- **Netlist:** `{meta['nl']}`",
        f"- **Clocks (slow/typ/fast):** `{meta['clks']['slow']} / {meta['clks']['typ']} / {meta['clks']['fast']} ns`",
        f"- **Total Walltime:** `{meta['total_wall_s']:.1f} s`",
        "",
        "| Job | Corner | TB | CLK (ns) | Board Dly (ns) | Wall (s) | SDF Err | VVP Stop | Status |",
        "| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for r in results:
        md.append(
            f"| `{r.job_id}` | `{r.corner}` | `{r.tb_name}` | {r.clk_ns:.1f} | {r.board_dly_ns:.1f} | "
            f"{r.wall_s:.1f} | {r.sdf_errors} | {r.vvp_stops} | **{'PASS' if r.passed else 'FAIL'}** |"
        )
    (out_dir / "gls_summary.md").write_text("\n".join(md) + "\n")


def main():
    ap = argparse.ArgumentParser(description="Portable Unified 3-Corner MTM SDF Post-P&R GLS Runner.")
    ap.add_argument("--pdk", required=True, choices=["sg13cmos5l", "sg13g2"])
    ap.add_argument("--run-dir", help="LibreLane run dir containing final/nl and final/sdf/<corner>/")
    ap.add_argument("--nl", help="Explicit gate-level netlist .nl.v path")
    ap.add_argument("--mode", default="signoff", choices=["fast", "signoff"])
    ap.add_argument("--suite", default="all", choices=["all", "core", "p5bc", "pass5d", "biopio_exti", "quartz"])
    ap.add_argument("--slow-ns", type=float)
    ap.add_argument("--typ-ns", type=float)
    ap.add_argument("--fast-ns", type=float)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--out-dir", help="Output directory for logs/vvp/reports")
    ap.add_argument("--tb-dir", default="", help="Optional directory containing external GLS testbenches")
    ap.add_argument("--hex-dir", default="", help="Optional directory containing prebuilt firmware hexes")
    ap.add_argument("--pdk-root", default=DEFAULT_PDK_ROOT)
    ap.add_argument("--eda-shell", default=DEFAULT_EDA_SHELL)
    ap.add_argument("--tt-ci-only", action="store_true")
    ap.add_argument("--skip-tt-ci", action="store_true")
    ap.add_argument("--mixedsig-full-sdf", action="store_true")
    ap.add_argument("--top", default="tt_um_tv0bio_harvard")
    args = ap.parse_args()

    t_start = time.monotonic()
    cfg = PDK_CFG[args.pdk]
    pdk_root = Path(args.pdk_root).expanduser().resolve() / cfg["pdk_subdir"]
    if not pdk_root.exists():
        raise FileNotFoundError(f"PDK root not found: {pdk_root}")

    run_dir = Path(args.run_dir).resolve() if args.run_dir else None
    nl_path = Path(args.nl).resolve() if args.nl else (run_dir / f"final/nl/{args.top}.nl.v" if run_dir else None)
    if nl_path is None or not nl_path.exists():
        raise FileNotFoundError(f"Gate-level netlist (.nl.v) not found: {nl_path}")

    out_dir = Path(args.out_dir).resolve() if args.out_dir else (
        (run_dir / f"unified_gls_{args.pdk}_{args.suite}") if run_dir else Path.cwd() / f"out_gls_{args.pdk}_{args.suite}"
    )
    out_dir.mkdir(parents=True, exist_ok=True)
    tb_dir = Path(args.tb_dir).resolve() if args.tb_dir else None
    hex_dir = Path(args.hex_dir).resolve() if args.hex_dir else (out_dir / "hex")

    clks = {
        "slow": args.slow_ns if args.slow_ns is not None else cfg["default_clks"]["slow"],
        "typ":  args.typ_ns  if args.typ_ns  is not None else cfg["default_clks"]["typ"],
        "fast": args.fast_ns if args.fast_ns is not None else cfg["default_clks"]["fast"],
    }
    suite_map = {
        "core":        ["quartz", "straddle7e"],
        "p5bc":        ["hardened_r2", "mixedsig", "biopio_exti"],
        "all":         ["quartz", "straddle7e", "hardened_r2", "mixedsig", "biopio_exti"],
        "pass5d":      ["pass5d"],
        "biopio_exti": ["biopio_exti"],
        "quartz":      ["quartz"],
    }
    selected_tbs = suite_map[args.suite]
    tb_files = {tb: resolve_tb_file(tb, tb_dir) for tb in selected_tbs}
    hex_map = ensure_hexes(selected_tbs, hex_dir)

    all_results: list[JobResult] = []
    pdk_sram_orig = pdk_root / cfg["sram_wrap"]

    if not args.skip_tt_ci:
        ci_dir = out_dir / "tt_ci"
        ci_dir.mkdir(parents=True, exist_ok=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.jobs, len(selected_tbs))) as ex:
            futs = [
                ex.submit(compile_tb, args.pdk, pdk_root, args.eda_shell, nl_path, tb_files[tb],
                          ci_dir / f"ttci_{tb}.vvp", ci_dir / f"ttci_{tb}.compile.log", pdk_sram_orig, None, True)
                for tb in selected_tbs
            ]
            for f in concurrent.futures.as_completed(futs):
                f.result()
        ci_jobs = [
            JobSpec(
                job_id=f"tt_ci/{tb}", corner="tt_ci", tb_name=tb, clk_ns=clks["typ"], board_dly_ns=0.0,
                vvp_path=ci_dir / f"ttci_{tb}.vvp", log_path=ci_dir / f"ttci_{tb}.log",
                plusargs=make_plusargs(tb, hex_map, clks["typ"], 0.0, args.mode, None, True),
                pass_sentinel=PASS_SENTINELS[tb],
            )
            for tb in selected_tbs
        ]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            for res in ex.map(lambda s: run_job(s, args.eda_shell), ci_jobs):
                all_results.append(res)
        if any(not r.passed for r in all_results):
            meta = {"pdk": args.pdk, "suite": args.suite, "mode": args.mode, "nl": str(nl_path), "clks": clks, "jobs": args.jobs, "systemd_scope": USE_SYSTEMD, "total_wall_s": time.monotonic() - t_start}
            write_reports(out_dir, meta, all_results, False)
            sys.exit(1)

    if args.tt_ci_only:
        meta = {"pdk": args.pdk, "suite": args.suite, "mode": args.mode, "nl": str(nl_path), "clks": clks, "jobs": args.jobs, "systemd_scope": USE_SYSTEMD, "total_wall_s": time.monotonic() - t_start}
        all_pass = all(r.passed for r in all_results)
        write_reports(out_dir, meta, all_results, all_pass)
        sys.exit(0 if all_pass else 1)

    if run_dir is None:
        raise RuntimeError("--run-dir is required for 3-corner SDF GLS (needs final/sdf/<corner>/)")

    corner_assets = {}
    for cname, cinfo in CORNERS.items():
        cdir = out_dir / cname
        cdir.mkdir(parents=True, exist_ok=True)
        raw_sdf = run_dir / "final/sdf" / cinfo["dir"] / f"{args.top}__{cinfo['dir']}.sdf"
        if not raw_sdf.exists():
            raise FileNotFoundError(f"Missing corner SDF ({cname}): {raw_sdf}")
        clean_sdf = cdir / f"clean_{cname}.sdf"
        rep_json = cdir / f"sanitize_{cname}.json"
        patched_sram = cdir / f"sram_{args.pdk}_{cname}.v"

        subprocess.run(
            ["python3", str(VERIFY_DIR / "sanitize_sdf_for_iverilog_v2.py"),
             "--in", str(raw_sdf), "--out", str(clean_sdf), "--nl", str(nl_path), "--report-json", str(rep_json)],
            check=True, stdin=subprocess.DEVNULL,
        )
        srep = json.loads(rep_json.read_text())
        if srep.get("unfolded_receivers"):
            raise RuntimeError(f"FATAL: {cname} SDF has unfolded A_DOUT receivers: {srep['unfolded_receivers'][:5]}")
        if srep.get("unfolded_non_tie_drivers"):
            raise RuntimeError(f"FATAL: {cname} SDF has unfolded non-tie drivers: {srep['unfolded_non_tie_drivers'][:5]}")
        nz_mf = [e for e in srep.get("skipped_multifanout_drivers", []) if (m := MF_MAX_NS_RE.search(e)) and float(m.group(1)) > 0.0]
        if nz_mf:
            raise RuntimeError(f"FATAL: {cname} SDF has non-zero skipped multi-fanout u_sram drivers: {nz_mf[:5]}")

        subprocess.run(
            ["python3", str(VERIFY_DIR / "patch_sram_tacc.py"),
             "--pdk", args.pdk, "--in", str(pdk_sram_orig), "--out", str(patched_sram), "--tacc-ns", cinfo["tacc"]],
            check=True, stdin=subprocess.DEVNULL,
        )
        corner_assets[cname] = {"dir": cdir, "sdf": clean_sdf, "sram": patched_sram, "mtm": cinfo["mtm"]}

    compile_tasks = [
        (cname, tb, corner_assets[cname]["dir"] / f"{cname}_{tb}.vvp",
         corner_assets[cname]["dir"] / f"{cname}_{tb}.compile.log",
         corner_assets[cname]["sram"], corner_assets[cname]["mtm"])
        for cname in ("slow", "typ", "fast") for tb in selected_tbs
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        futs = [
            ex.submit(compile_tb, args.pdk, pdk_root, args.eda_shell, nl_path, tb_files[tb], vvp, clog, sram, mtm, False)
            for (_cname, tb, vvp, clog, sram, mtm) in compile_tasks
        ]
        for f in concurrent.futures.as_completed(futs):
            f.result()

    sim_jobs: list[JobSpec] = []
    for cname in ("slow", "typ", "fast"):
        ca = corner_assets[cname]
        clk_ns = clks[cname]
        for tb in selected_tbs:
            vvp = ca["dir"] / f"{cname}_{tb}.vvp"
            if tb == "hardened_r2":
                dlys = list(CORNERS[cname]["r2_dlys"])
                if cname == "fast" and clk_ns < 14.0:
                    dlys = [4.0, round(min(11.0, clk_ns * 0.78), 1)]
                for dly in dlys:
                    tag = f"{int(round(dly))}ns"
                    pa = make_plusargs(tb, hex_map, clk_ns, dly, args.mode, ca["sdf"], False, args.mixedsig_full_sdf, cname)
                    sim_jobs.append(JobSpec(f"{cname}/{tb}_{tag}", cname, tb, clk_ns, dly, vvp, ca["dir"] / f"{cname}_{tb}_{tag}.log", pa, PASS_SENTINELS[tb]))
            else:
                if args.mode == "signoff":
                    if cname == "slow":
                        dly = 14.0 if (tb == "biopio_exti" or clk_ns >= 22.0) else round(max(4.0, clk_ns - 8.5), 1)
                    elif cname == "typ":
                        dly = 9.0 if (tb == "biopio_exti" or clk_ns >= 16.0) else round(max(4.0, clk_ns - 6.5), 1)
                    else:
                        dly = 4.0
                else:
                    dly = 0.0
                pa = make_plusargs(tb, hex_map, clk_ns, dly, args.mode, ca["sdf"], False, args.mixedsig_full_sdf, cname)
                sim_jobs.append(JobSpec(f"{cname}/{tb}", cname, tb, clk_ns, dly, vvp, ca["dir"] / f"{cname}_{tb}.log", pa, PASS_SENTINELS[tb]))

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for res in ex.map(lambda s: run_job(s, args.eda_shell), sim_jobs):
            all_results.append(res)

    all_pass = all(r.passed for r in all_results)
    meta = {
        "pdk": args.pdk, "suite": args.suite, "mode": args.mode,
        "nl": str(nl_path), "run_dir": str(run_dir), "clks": clks,
        "jobs": args.jobs, "systemd_scope": USE_SYSTEMD,
        "total_wall_s": round(time.monotonic() - t_start, 2),
    }
    write_reports(out_dir, meta, all_results, all_pass)
    sys.exit(0 if all_pass else 1)


if __name__ == "__main__":
    main()
