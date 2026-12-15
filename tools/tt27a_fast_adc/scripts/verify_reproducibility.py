#!/usr/bin/env python3
"""TT27a Fast ADC (IHP SG13CMOS5L Rev4) Reproducibility & Repository Hygiene Audit.

Verifies:
  1. Every file in STAGING_FILES exists, is a regular non-symlink UTF-8 text file,
     and is <= 102,400 B (100 KiB), matching leanqbe preflight & _bio_guard rules.
  2. Every staged .py script passes ast.parse and executable scripts carry line-1 shebangs.
  3. Every staged .sh script passes `bash -n` and carries a line-1 shebang.
  4. All primary signoff JSON files parse with 0 NaN/Infinity and every pass flag is True.
  5. Every primary JSON file maps to a staged generator script.
  6. Every staged file has 0 hardcoded user home paths and 0 conversation UUIDs.
  7. Owned documentation files contain 0 banned hype/boasting phrases.
  8. Live portability smoke test (`./scripts/reproduce_all.sh --quick`) in-place passes (rc=0).
  9. Isolated STAGING_FILES-only clone smoke gate passes (`./scripts/reproduce_all.sh --quick`
     inside a brand-new empty directory with a fresh empty TMPDIR, asserting rc=0 and
     `doc_rtl_cdl_consistency.json` `all_checks_pass == True`).

Outputs: sim/results/reproducibility_audit.json
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "sim/results/reproducibility_audit.json"
MAX_FILE_BYTES = 100 * 1024  # 102,400 B

PRIMARY_JSON_GENERATORS: dict[str, list[str]] = {
    "sim/results/m1a_block_char.json": ["sim/m1_char_blocks.py"],
    "sim/results/m1_sar_slice_signoff.json": ["sim/m1_verify_sar_slice.py"],
    "sim/results/m2_slice_rcpex_signoff.json": ["sim/m2_rev2_signoff.py"],
    "sim/results/m2_rcpex_highfin_signoff.json": ["sim/m2_rcpex_highfin_sweep.py"],
    "sim/results/m3_ti_bank_edge_signoff.json": ["sim/m3_verify_ti_and_edge.py"],
    "sim/results/m3_analog_support_rcpex_signoff.json": ["sim/m3_verify_analog_support_rcpex.py"],
    "sim/results/m3_ets_rcpex_32code.json": ["sim/m3_ets_rcpex_32code.py"],
    "sim/results/m3_4x_rcpex_bank_signoff.json": ["sim/m3_verify_4x_rcpex_bank.py"],
    "sim/results/m4_rtl_pnr_gls_signoff.json": ["sim/run_rtl_and_gls_signoff.py"],
    "sim/results/m5_bringup_cosim_signoff.json": ["scripts/tt27a_adc_bringup.py"],
    "sim/results/doc_rtl_cdl_consistency.json": ["sim/verify_doc_rtl_cdl_consistency.py"],
    "layout/sar_slice_build_summary.json": [
        "layout/build_sar_slice_hybrid.py",
        "layout/cmos5l_layout_utils.py",
    ],
    "layout/analog_support_build_summary.json": [
        "layout/build_analog_support_hybrid.py",
        "layout/cmos5l_layout_utils.py",
    ],
    "layout/tt27a_top_summary.json": [
        "layout/build_tt27a_top.py",
        "layout/cmos5l_layout_utils.py",
    ],
    "layout/tt27a_top_connectivity.json": ["layout/verify_tt27a_top_connectivity.py"],
    "eval_pcb/tt27a_eval_carrier/tt27a_eval_erc_report.json": ["eval_pcb/gen_tt27a_eval_kicad.py"],
    "eval_pcb/tt27a_eval_carrier/tt27a_eval_stackup.json": ["eval_pcb/gen_tt27a_eval_kicad.py"],
    "eval_pcb/tt27a_eval_carrier/tt27a_eval_drc_report.json": [
        "eval_pcb/gen_tt27a_eval_pcb.py",
        "eval_pcb/pcb_footprints.py",
        "eval_pcb/pcb_drc_verifier.py",
        "eval_pcb/gen_tt27a_eval_kicad.py",
    ],
    "sim/results/tt27a_eval_pcb_sim.json": ["eval_pcb/verify_tt27a_pcb_sim.py"],
    "eval_pcb/tt27a_eval_carrier/azonenberg_checklist_audit.json": [
        "eval_pcb/audit_azonenberg_checklist.py",
    ],
}

STAGING_FILES: list[str] = sorted(
    set(
        [
            # Root & automation
            "README.md",
            "docs/tt27a_fast_adc_signoff_report.md",
            "docs/tt27a_eval_pcb_design.md",
            "scripts/reproduce_all.sh",
            "scripts/verify_reproducibility.py",
            "scripts/tt27a_adc_bringup.py",
            # SPICE libraries
            "spice/tt27a_sar_slice.sp",
            "spice/tt27a_analog_macro.sp",
            # Digital RTL & testbenches
            "rtl/tt_um_tt27a_fast_adc_dig.v",
            "rtl/tb_dig_backend.v",
            # LibreLane PnR configs, SDCs, sub-macro RTLs & vendored TT27a templates
            "pnr/pdk_overlay/sg13cmos5l_stdcell_config.tcl",
            "pnr/dig_backend/config.json",
            "pnr/dig_backend/macro.sdc",
            "pnr/dig_backend/pin_order.cfg",
            "pnr/dig_backend/RM_IHPSG13_1P_256x16_c2_bm_bist_bb.v",
            "pnr/sar_logic_slice/config.json",
            "pnr/sar_logic_slice/pin_order.cfg",
            "pnr/sar_logic_slice/sar_logic_slice.v",
            "pnr/analog_support_dig/config.json",
            "pnr/analog_support_dig/macro.sdc",
            "pnr/analog_support_dig/pin_order.cfg",
            "pnr/analog_support_dig/analog_support_dig.v",
            "pnr/tt_templates/ihp_tt_block_4x2_pgvdd.def",
            "pnr/tt_templates/precheck_failure.py",
            "pnr/tt_templates/precheck_pin_check.py",
            "pnr/tt_templates/precheck_tech_data.py",
            "pnr/tt_templates/tile_sizes_ihp.yaml",
            # Active layout builders, top LEF, small CDLs & render script
            "layout/tt_um_tt27a_fast_adc.lef",
            "layout/tt27a_analog_support_hybrid.cdl",
            "layout/render_layouts.py",
            # PEX engine, extra sim & figure generator
            "sim/sg13cmos5l_pex.py",
            "sim/m3b_verify_vref_damp_and_idle.py",
            "sim/generate_report_figures.py",
            "sim/results/reproducibility_audit.json",
            # Companion 4-layer KiCad 8 evaluation PCB (<= 100 KiB per file, text-only)
            "eval_pcb/generate_pcb_fig.py",
            "eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pro",
            "eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_sch",
            "eval_pcb/tt27a_eval_carrier/sheet_power_vref.kicad_sch",
            "eval_pcb/tt27a_eval_carrier/sheet_vdpwr_vref.kicad_sch",
            "eval_pcb/tt27a_eval_carrier/sheet_analog_afe.kicad_sch",
            "eval_pcb/tt27a_eval_carrier/sheet_clocks_host_dut.kicad_sch",
            "eval_pcb/tt27a_eval_carrier/tt27a_eval_carrier.kicad_pcb",
            "eval_pcb/tt27a_eval_carrier/tt27a_eval_bom.csv",
        ]
        + list(PRIMARY_JSON_GENERATORS.keys())
        + [g for gens in PRIMARY_JSON_GENERATORS.values() for g in gens]
    )
)

NON_EXEC_LIBRARY_PY = {
    "pnr/tt_templates/precheck_failure.py",
    "pnr/tt_templates/precheck_pin_check.py",
    "pnr/tt_templates/precheck_tech_data.py",
    "layout/cmos5l_layout_utils.py",
    "sim/sg13cmos5l_pex.py",
}

PASS_FLAG_KEYS = {
    "all_pass",
    "pass",
    "overall_signoff_pass",
    "all_checks_pass",
    "all_pnr_gates_pass",
    "verilator_lint_pass",
    "rtl_regression_pass",
    "opensta_all_gates_pass",
    "analog_support_dig_sta_pass",
    "postpnr_sdf_gls_all_pass",
    "connectivity_pass",
    "lvs_strict_flat_match",
    "lv_under_1p32V_pass",
    "hv_under_3p30V_pass",
    "ena0_total_under_1uA_pass",
    "zero_phase_overlap_4x",
    "all_4_eoc_pass",
    "all_4_slices_warmed_accuracy_pass",
    "idle_under_1uA_pass",
    "vernier_monotonic_100pct",
    "v_hold_monotonic_100pct",
    "all_automated_applicable_pass",
}

_HOME_PREFIX = "/" + "usr/local/google/" + "home/"
HOME_PATH_RE = re.compile(re.escape(_HOME_PREFIX) + r"[^\s\"'`\)]+")
UUID_RE = re.compile(
    r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b", re.I
)
UUID_V4_RE = re.compile(
    r"\b[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[0-9a-f]{4}-[0-9a-f]{12}\b", re.I
)
NAN_INF_RE = re.compile(r"(?<![A-Za-z0-9_\"])(-?Infinity|NaN)(?![A-Za-z0-9_\"])")
BANNED_BOAST_RE = re.compile(
    r"\b(mask-ready|zero-exception|100%\s+silicon-proven|world-class|"
    r"breakthrough|unprecedented|flawless|bulletproof|zero-risk|"
    r"crushes|production-ready)\b",
    re.I,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_json_tree(obj, path_prefix: str = "") -> tuple[list[str], list[str], int]:
    nan_paths: list[str] = []
    false_flags: list[str] = []
    true_flags = 0
    if isinstance(obj, float):
        if math.isnan(obj) or math.isinf(obj):
            nan_paths.append(path_prefix or "<root>")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            sub = f"{path_prefix}.{k}" if path_prefix else k
            if k in PASS_FLAG_KEYS and isinstance(v, bool):
                if v:
                    true_flags += 1
                else:
                    false_flags.append(sub)
            n, f, t = check_json_tree(v, sub)
            nan_paths.extend(n)
            false_flags.extend(f)
            true_flags += t
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            n, f, t = check_json_tree(item, f"{path_prefix}[{idx}]")
            nan_paths.extend(n)
            false_flags.extend(f)
            true_flags += t
    return nan_paths, false_flags, true_flags


def main() -> int:
    t0 = time.monotonic()
    checks: dict[str, dict] = {}

    # 1. File existence, <= 100 KiB, no symlinks, strictly UTF-8 text (no NUL/binary)
    missing: list[str] = []
    oversize: list[dict] = []
    symlinks: list[str] = []
    non_utf8: list[str] = []
    max_staged = {"file": "", "bytes": 0}
    for rel in STAGING_FILES:
        p = ROOT / rel
        if p.is_symlink():
            symlinks.append(rel)
            continue
        if not p.is_file():
            missing.append(rel)
            continue
        raw = p.read_bytes()
        sz = len(raw)
        if sz > max_staged["bytes"]:
            max_staged = {"file": rel, "bytes": sz}
        if sz > MAX_FILE_BYTES:
            oversize.append({"file": rel, "bytes": sz})
        if b"\x00" in raw:
            non_utf8.append(rel)
        else:
            try:
                raw.decode("utf-8")
            except UnicodeDecodeError:
                non_utf8.append(rel)
    checks["staging_files_text_only_and_under_100kib"] = {
        "pass": (not missing and not oversize and not symlinks and not non_utf8),
        "staged_file_count": len(STAGING_FILES),
        "limit_bytes": MAX_FILE_BYTES,
        "largest_file": max_staged,
        "missing": missing,
        "oversize": oversize,
        "symlinks": symlinks,
        "non_utf8_or_binary": non_utf8,
    }

    # 2. Python syntax & line-1 shebang
    py_files = [r for r in STAGING_FILES if r.endswith(".py")]
    py_errs, py_no_sb = [], []
    for rel in py_files:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text()
        try:
            ast.parse(txt, filename=rel)
        except SyntaxError as exc:
            py_errs.append({"file": rel, "error": str(exc)})
        first = txt.splitlines()[0] if txt else ""
        if rel not in NON_EXEC_LIBRARY_PY and not first.startswith("#!"):
            py_no_sb.append(rel)
    checks["python_ast_parse_and_shebang"] = {
        "pass": (not py_errs and not py_no_sb),
        "checked_count": len(py_files),
        "syntax_errors": py_errs,
        "missing_shebang": py_no_sb,
    }

    # 3. Shell syntax & shebang
    sh_files = [r for r in STAGING_FILES if r.endswith(".sh")]
    sh_errs, sh_no_sb = [], []
    for rel in sh_files:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text()
        if not (txt.splitlines()[0] if txt else "").startswith("#!"):
            sh_no_sb.append(rel)
        res = subprocess.run(["bash", "-n", str(p)], capture_output=True, text=True)
        if res.returncode != 0:
            sh_errs.append({"file": rel, "stderr": res.stderr.strip()})
    checks["shell_bash_n_and_shebang"] = {
        "pass": (not sh_errs and not sh_no_sb),
        "checked_count": len(sh_files),
        "syntax_errors": sh_errs,
        "missing_shebang": sh_no_sb,
    }

    # 4. Primary JSONs: 0 NaN/Inf, all pass flags True
    json_errs, json_nans, json_falses = [], [], []
    tot_trues = 0
    manifest = {}
    for jrel in sorted(PRIMARY_JSON_GENERATORS.keys()):
        p = ROOT / jrel
        if not p.is_file():
            json_errs.append({"file": jrel, "error": "missing"})
            continue
        raw = p.read_text()
        if NAN_INF_RE.search(raw):
            json_nans.append({"file": jrel, "path": "<raw>"})
        try:
            data = json.loads(raw)
        except json.JSONDecodeError as exc:
            json_errs.append({"file": jrel, "error": str(exc)})
            continue
        ns, fs, ts = check_json_tree(data)
        json_nans.extend({"file": jrel, "path": x} for x in ns)
        json_falses.extend({"file": jrel, "path": x} for x in fs)
        tot_trues += ts
        manifest[jrel] = {
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "true_pass_flags": ts,
            "false_pass_flags": len(fs),
            "nan_inf_count": len(ns),
        }
    checks["primary_jsons_zero_nan_and_all_pass_true"] = {
        "pass": (not json_errs and not json_nans and not json_falses),
        "primary_json_count": len(PRIMARY_JSON_GENERATORS),
        "total_true_pass_flags_verified": tot_trues,
        "parse_errors": json_errs,
        "nan_inf_hits": json_nans,
        "false_pass_flags": json_falses,
    }

    # 5. Generator lineage
    staged_set = set(STAGING_FILES)
    miss_gen = [
        {"json": j, "generator": g}
        for j, gs in PRIMARY_JSON_GENERATORS.items()
        for g in gs
        if not (ROOT / g).is_file() or g not in staged_set
    ]
    checks["primary_json_generator_lineage"] = {
        "pass": not miss_gen,
        "mapped_primary_jsons": len(PRIMARY_JSON_GENERATORS),
        "missing_or_unstaged_generators": miss_gen,
    }

    # 6. Zero hardcoded home paths & UUIDs
    home_hits, uuid_hits = [], []
    for rel in STAGING_FILES:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text(errors="replace")
        hs = HOME_PATH_RE.findall(txt)
        # KiCad 8 .kicad_sch/.kicad_pcb files require deterministic UUIDv5 tokens; forbid any UUIDv4 everywhere and all UUIDs elsewhere.
        us = UUID_V4_RE.findall(txt) if rel.endswith((".kicad_sch", ".kicad_pcb")) else UUID_RE.findall(txt)
        if hs:
            home_hits.append({"file": rel, "count": len(hs)})
        if us:
            uuid_hits.append({"file": rel, "count": len(us)})
    checks["zero_hardcoded_home_paths_and_uuids"] = {
        "pass": (not home_hits and not uuid_hits),
        "scanned_staged_files": len(STAGING_FILES),
        "home_path_hits": home_hits,
        "uuid_hits": uuid_hits,
    }

    # 7. Boasting-free tone gate
    tone_docs = ["README.md", "docs/tt27a_fast_adc_signoff_report.md", "docs/tt27a_eval_pcb_design.md"]
    boasts = []
    for rel in tone_docs:
        p = ROOT / rel
        if p.is_file():
            found = sorted({m.group(0) for m in BANNED_BOAST_RE.finditer(p.read_text())})
            if found:
                boasts.append({"file": rel, "matches": found})
    checks["boasting_free_docs_tone"] = {
        "pass": not boasts,
        "checked_docs": tone_docs,
        "banned_hits": boasts,
    }

    # 8. Live in-place smoke test
    s0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="tt27a_smoke_") as tmp1:
        env1 = dict(os.environ)
        env1["TMPDIR"] = tmp1
        p1 = subprocess.run(
            ["bash", str(ROOT / "scripts/reproduce_all.sh"), "--quick"],
            cwd=str(ROOT), env=env1, capture_output=True, text=True, timeout=120,
        )
    s_el = round(time.monotonic() - s0, 2)
    checks["live_portability_smoke_quick"] = {
        "pass": p1.returncode == 0,
        "exit_code": p1.returncode,
        "elapsed_s": s_el,
        "output_tail": [
            HOME_PATH_RE.sub("<HOME>", UUID_RE.sub("<UUID>", l))
            for l in (p1.stdout + "\n" + p1.stderr).splitlines() if l.strip()
        ][-10:],
    }

    # 9. Isolated STAGING_FILES-only clone smoke gate
    c0 = time.monotonic()
    c_pass = False
    with tempfile.TemporaryDirectory(prefix="tt27a_clone_") as cl_s, tempfile.TemporaryDirectory(prefix="tt27a_ctmp_") as ctmp:
        cl_root = Path(cl_s)
        copied = 0
        for rel in STAGING_FILES:
            src = ROOT / rel
            if src.is_file():
                dst = cl_root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst)
                copied += 1
        cenv = dict(os.environ)
        cenv["TMPDIR"] = ctmp
        p2 = subprocess.run(
            ["bash", str(cl_root / "scripts/reproduce_all.sh"), "--quick"],
            cwd=str(cl_root), env=cenv, capture_output=True, text=True, timeout=120,
        )
        c_pass = (
            p2.returncode == 0
            and "[CONSISTENCY] all_checks_pass=True" in (p2.stdout + "\n" + p2.stderr)
            and "ALL PORTABILITY SMOKE CHECKS PASSED" in (p2.stdout + "\n" + p2.stderr)
        )
        ctail = [
            HOME_PATH_RE.sub("<HOME>", UUID_RE.sub("<UUID>", l.replace(cl_s, "<CLONE>").replace(ctmp, "<TMP>")))
            for l in (p2.stdout + "\n" + p2.stderr).splitlines() if l.strip()
        ][-10:]
        # Gate 10: Run --pcb inside the same isolated STAGING_FILES-only clone with PDK_ROOT=/nonexistent
        # to prove 100% offline PDK-free PCB schematic/layout/ERC/DRC/ngspice/checklist reproducibility!
        p0_pcb = time.monotonic()
        cenv_pcb = dict(cenv)
        cenv_pcb["PDK_ROOT"] = str(Path(ctmp) / "no_pdk_here")
        p3 = subprocess.run(
            ["bash", str(cl_root / "scripts/reproduce_all.sh"), "--pcb"],
            cwd=str(cl_root), env=cenv_pcb, capture_output=True, text=True, timeout=180,
        )
        p3_out = p3.stdout + "\n" + p3.stderr
        pcb_clone_pass = (
            p3.returncode == 0
            and "[TT27A-EVAL-SCH]" in p3_out and "all_pass=True" in p3_out
            and "[TT27A-EVAL-PCB]" in p3_out and "muts=8/8 all_pass=True" in p3_out
            and "[PCB-SIM]" in p3_out and "blocks=7/7" in p3_out
            and "[AZONENBERG-AUDIT]" in p3_out and "FAIL=0" in p3_out
        )
        pcb_el = round(time.monotonic() - p0_pcb, 2)
        pcb_tail = [
            HOME_PATH_RE.sub("<HOME>", UUID_RE.sub("<UUID>", l.replace(cl_s, "<CLONE>").replace(ctmp, "<TMP>")))
            for l in p3_out.splitlines() if l.strip()
        ][-8:]
    c_el = round(time.monotonic() - c0, 2)
    checks["isolated_staging_clone_smoke_quick"] = {
        "pass": (p2.returncode == 0 and c_pass),
        "copied_staged_files": copied,
        "consistency_all_checks_pass": c_pass,
        "exit_code": p2.returncode,
        "elapsed_s": c_el,
        "output_tail": ctail,
    }
    checks["isolated_staging_clone_smoke_pcb_no_pdk"] = {
        "pass": (p3.returncode == 0 and pcb_clone_pass),
        "pdk_root_disabled": True,
        "exit_code": p3.returncode,
        "elapsed_s": pcb_el,
        "output_tail": pcb_tail,
    }

    all_pass = all(c["pass"] for c in checks.values())
    audit = {
        "schema_version": "1.0-rev4-reproducibility-audit",
        "generator_script": "scripts/verify_reproducibility.py",
        "elapsed_s": round(time.monotonic() - t0, 2),
        "summary": {
            "total_checks": len(checks),
            "passed_checks": sum(1 for c in checks.values() if c["pass"]),
            "failed_checks": [k for k, c in checks.items() if not c["pass"]],
        },
        "checks": checks,
        "primary_json_manifest": manifest,
        "all_checks_pass": all_pass,
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(audit, indent=2) + "\n"
    assert not HOME_PATH_RE.search(rendered), "Audit JSON leaked home path!"
    assert not UUID_RE.search(rendered), "Audit JSON leaked UUID!"
    assert len(rendered.encode("utf-8")) <= MAX_FILE_BYTES, "Audit JSON exceeds 100 KiB!"
    OUT_JSON.write_text(rendered)

    print(
        f"[REPRO-AUDIT] {audit['summary']['passed_checks']}/{audit['summary']['total_checks']} passed | "
        f"all_checks_pass={all_pass} | staged={len(STAGING_FILES)} max={max_staged['bytes']}B | "
        f"smoke={s_el}s rc={p1.returncode} | clone={c_el}s rc={p2.returncode}"
    )
    if not all_pass:
        for k in audit["summary"]["failed_checks"]:
            print(f"  FAIL {k}: {json.dumps(checks[k])[:300]}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
