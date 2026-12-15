#!/usr/bin/env python3
"""SiGeLink-Ultra (IHP SG13G2 4-Site OpenMPW Combo Die) Reproducibility & Repository Hygiene Audit.

Verifies:
  1. Every staged .py script passes ast.parse and executable scripts carry line-1 shebangs.
  2. Every staged .sh script passes `bash -n` and carries a line-1 shebang.
  3. All 32 authoritative primary signoff JSON files (+ 4 staged reference JSONs) parse with
     0 NaN/Infinity and every signoff pass flag evaluates to True.
  4. Every staged text/script/doc/JSON/CDL/RTL/SPICE file has 0 hardcoded home paths and
     0 conversation UUIDs.
  5. Every file in the curated repository staging list is <= 102,400 B (100 KiB).
  6. Every primary JSON result file maps to an existing committed generator script
     (0 unmapped primary JSONs), and any legacy/orphan files outside the staging list
     are inventoried for clean exclusion.
  7. Owned documentation files contain 0 banned hype/boasting phrases.
  8. Live end-to-end portability smoke test (`./scripts/reproduce_all.sh --quick`)
     in the populated workspace passes with exit code 0 using a fresh empty TMPDIR.
  9. Isolated `STAGING_FILES`-only clone smoke gate: copies ONLY `STAGING_FILES`
     into a brand-new empty temporary directory (zero `> 100 KiB` generated top CDLs)
     with a fresh empty TMPDIR and runs `./scripts/reproduce_all.sh --quick`,
     asserting `rc == 0` and `doc_rtl_cdl_consistency.json` `all_checks_pass == True`.

Outputs:
  sim/results/reproducibility_audit.json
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

# Authoritative 32 primary signoff JSONs -> committed generator script(s)
PRIMARY_JSON_GENERATORS: dict[str, list[str]] = {
    "layout/openmpw_combo/openmpw_combo_signoff.json": [
        "layout/openmpw_combo/build_openmpw_combo_2x2mm.py",
        "layout/openmpw_combo/combo_router_utils.py",
    ],
    "layout/openmpw_combo/combo_site3_signoff.json": [
        "layout/openmpw_combo/site3_unchained_analog.py",
    ],
    "layout/openmpw_combo/site4_coupons_signoff.json": [
        "layout/openmpw_combo/site4_cal_coupons.py",
    ],
    "sim/results/site3_unchained_signoff.json": [
        "sim/verify_site3_unchained_rcpex.py",
    ],
    "eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json": [
        "eval_pcb/gen_eval_pcb_layout.py",
        "eval_pcb/eval_carrier_pcb_drc.py",
        "eval_pcb/eval_carrier_bom_spec.py",
        "eval_pcb/pcb_dock_spec.py",
    ],
    "eval_pcb/sigelink_combo_adapter/combo_adapter_erc_report.json": [
        "eval_pcb/gen_combo_adapter_kicad.py",
        "eval_pcb/pcb_dock_spec.py",
    ],
    "eval_pcb/sigelink_combo_adapter/combo_pcb_drc_report.json": [
        "eval_pcb/gen_combo_pcb_layout.py",
        "eval_pcb/combo_pcb_drc.py",
        "eval_pcb/pcb_dock_spec.py",
    ],
    "sim/results/eval_pcb_sim_power_pdn.json": [
        "eval_pcb/sim/verify_pcb_power_afe_pdn.py",
        "eval_pcb/sim/pcb_checklist_spice.py",
    ],
    "sim/results/eval_pcb_openems_launch.json": [
        "eval_pcb/sim/run_openems_pcb_launch.py",
    ],
    "sim/results/azonenberg_pcb_checklist_signoff.json": [
        "eval_pcb/verify_azonenberg_checklist.py",
        "eval_pcb/azonenberg_pcb_parser.py",
        "eval_pcb/pcb_dock_spec.py",
    ],
    "sim/results/post_em_signoff.json": ["sim/verify_post_em_signoff.py"],
    "sim/results/tx_ffe_dac_signoff.json": ["sim/verify_tx_ffe_dac_signoff.py"],
    "sim/results/rev63_si_polish.json": ["sim/verify_rev63_si_polish.py"],
    "sim/results/rev53_esd_div16_closure.json": ["sim/verify_esd_and_div16.py"],
    "sim/results/rev4_canary_fixes.json": ["sim/verify_rev4_canary_fixes.py"],
    "sim/results/optb_1v2_pvt.json": ["sim/verify_optb_1v2_pvt.py"],
    "sim/results/rev3_physical_realism.json": ["sim/verify_rev3_physical_realism.py"],
    "sim/results/statistical_pda_mc.json": ["sim/verify_post_em_signoff.py"],
    "sim/results/openems_3d_em_signoff.json": [
        "sim/gen_em_gds.py",
        "sim/run_openems_3d_em.py",
    ],
    "sim/results/openems_coil_coupling.json": ["sim/run_openems_crosstalk.py"],
    "sim/results/rtl_gls_pnr_signoff.json": ["sim/run_rtl_and_gls_signoff.py"],
    "sim/results/si_characterization_summary.json": [
        "sim/si_char_common.py",
        "sim/si_char_fig1_tdr_sparam.py",
        "sim/si_char_fig2_3_eyes_jitter.py",
        "sim/si_char_fig4_tx_ffe.py",
        "sim/si_char_fig5_pulse_vco_pi_jtol.py",
        "sim/si_char_fig6_shmoo_overload_xtalk.py",
        "sim/si_char_fig7_acq_psrr_mc_fec_esd.py",
        "sim/si_char_assemble.py",
    ],
    "sim/results/tt_asbuilt_cdl_pex_ams_signoff.json": [
        "sim/verify_tt_asbuilt_cdl_and_pex.py"
    ],
    "sim/results/optb_hardened_corners.json": [
        "sim/verify_optb_hardened_corners.py"
    ],
    "sim/results/opta_asbuilt_ldo_and_corners.json": [
        "sim/verify_opta_asbuilt_ldo_and_corners.py"
    ],
    "sim/results/eval_pcb_and_bringup_signoff.json": [
        "eval_pcb/gen_eval_kicad.py",
        "eval_pcb/eval_carrier_bom_spec.py",
        "eval_pcb/pcb_dock_spec.py",
        "eval_pcb/gen_eval_bringup_signoff.py",
        "scripts/sigelink_bringup.py",
    ],
    "sim/results/mpw_asbuilt_cdl_pex_ams_signoff.json": [
        "sim/verify_mpw_asbuilt_cdl_and_pex.py"
    ],
    "sim/results/doc_rtl_cdl_consistency.json": [
        "sim/verify_doc_rtl_cdl_consistency.py"
    ],
    "layout/tt_canary_analog/tt_canary_analog_signoff.json": [
        "layout/tt_canary_analog/build_tt_canary_analog_strips.py",
        "layout/tt_canary_analog/tt_canary_builder.py",
        "layout/tt_canary_analog/optA_strip.py",
        "layout/tt_canary_analog/optB_strip.py",
    ],
    "layout/top_assemblies/tt_top_assemblies_signoff.json": [
        "layout/top_assemblies/build_tt_top_assemblies.py"
    ],
    "layout/analog_core/analog_core_signoff.json": [
        "layout/analog_core/build_analog_core_gds.py",
        "layout/analog_core/analog_engine.py",
        "layout/analog_core/analog_primitives.py",
        "layout/analog_core/analog_subsystems.py",
        "layout/analog_core/c4_padring_builder.py",
        "layout/analog_core/pcell_utils.py",
        "layout/analog_core/serdes_tree_builder.py",
    ],
    "layout/top_assemblies/mpw_top_signoff.json": [
        "layout/top_assemblies/build_mpw_top_assembly.py"
    ],
}

# Staged reference JSON datasets cited by documentation (verified 0 NaN/Inf, <= 100 KiB)
REFERENCE_JSONS: list[str] = [
    "sim/results/tt2x2_process_canaries.json",
    "eval_pcb/sigelink_eval_carrier/pcb_stackup_and_drc.json",
    "eval_pcb/sigelink_eval_carrier/kicad_erc_report.json",
    "eval_pcb/sigelink_combo_adapter/combo_adapter_stackup.json",
]

# Curated text/script/doc/JSON/CDL/RTL/SPICE/PCB staging manifest (all <= 100 KiB)
STAGING_FILES: list[str] = sorted(
    set(
        [
            # Root & automation
            "README.md",
            "scripts/reproduce_all.sh",
            "scripts/verify_reproducibility.py",
            "scripts/sigelink_bringup.py",
            # KiCad 8 eval carrier PCB project, generator & BOM (Rev 7.1; >100 KiB .kicad_pcb built via --pcb)
            "eval_pcb/pcb_dock_spec.py",
            "eval_pcb/eval_carrier_bom_spec.py",
            "eval_pcb/gen_eval_kicad.py",
            "eval_pcb/eval_carrier_pcb_drc.py",
            "eval_pcb/gen_eval_pcb_layout.py",
            "eval_pcb/gen_eval_bringup_signoff.py",
            "eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_pro",
            "eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sheet_power_inlet_ldos.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sheet_power_monitors_psrr.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sheet_analog_frontend.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sheet_dut_interlock_thermal.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sheet_usb_ft232h_host.kicad_sch",
            "eval_pcb/sigelink_eval_carrier/sigelink_eval_bom.csv",
            # KiCad 8 4-Site OpenMPW Combo Die COB/RF adapter mezzanine + PCB-SIM-1..4 & 132-item Checklist
            "eval_pcb/gen_combo_adapter_kicad.py",
            "eval_pcb/combo_pcb_drc.py",
            "eval_pcb/gen_combo_pcb_layout.py",
            "eval_pcb/azonenberg_pcb_parser.py",
            "eval_pcb/verify_azonenberg_checklist.py",
            "eval_pcb/sim/verify_pcb_power_afe_pdn.py",
            "eval_pcb/sim/pcb_checklist_spice.py",
            "eval_pcb/sim/run_openems_pcb_launch.py",
            "eval_pcb/sim/generate_pcb_fig8.py",
            "eval_pcb/sim/generate_carrier_pcb_fig9.py",
            "eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_pro",
            "eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter.kicad_sch",
            "eval_pcb/sigelink_combo_adapter/sheet_combo_die_and_rf.kicad_sch",
            "eval_pcb/sigelink_combo_adapter/sheet_combo_pdn_testpoints.kicad_sch",
            "eval_pcb/sigelink_combo_adapter/sheet_combo_site3_power.kicad_sch",
            "eval_pcb/sigelink_combo_adapter/sigelink_combo_adapter_bom.csv",
            # Portable docs
            "docs/sigelink_ultra_signoff_report.md",
            "docs/sigelink_ultra_si_characterization_report.md",
            "docs/tt_2x2_eval_board_design.md",
            "docs/pcb_checklist_audit.md",
            "docs/open_pdk_serdes_catalog.md",
            # SPICE libraries & canonical manifest
            "spice/canonical_params.json",
            "spice/diff_channels.sp",
            "spice/sg13g2_serdes_v5_ultra.sp",
            "spice/tt_2x2_canary_analog.sp",
            # Active RTL & signoff testbenches
            "rtl/sg13g2_serdes_digital_v3_1.v",
            "rtl/sg13g2_fracn_mash_pll.v",
            "rtl/sg13g2_prbs128_gf2.v",
            "rtl/tt_um_sigelink_canary_2x2_compact.v",
            "rtl/tt_um_sigelink_2x2_canary.v",
            "rtl/tt_um_sigelink_unchained_dig.v",
            "rtl/tb_v3_1_signoff.sv",
            "rtl/tb_optA_compact_signoff.sv",
            "rtl/tb_optB_canary_signoff.sv",
            "rtl/tb_site3_unchained_signoff.sv",
            # Active LibreLane PnR configs, SDCs, templates
            "pnr/dig_v3_1_signoff/config.json",
            "pnr/dig_v3_1_signoff/macro.sdc",
            "pnr/dig_v3_1_signoff/pnr_exclude_icg.cells",
            "pnr/dig_v3_1_signoff/synth_exclude_icg.cells",
            "pnr/tt_2x2_compact_dig/config.json",
            "pnr/tt_2x2_compact_dig/macro.sdc",
            "pnr/tt_2x2_compact_dig/pin_order.cfg",
            "pnr/tt_2x2_compact_dig/pnr_exclude_icg.cells",
            "pnr/tt_2x2_compact_dig/synth_exclude_icg.cells",
            "pnr/tt_2x2_canary_dig/config.json",
            "pnr/tt_2x2_canary_dig/macro.sdc",
            "pnr/tt_2x2_canary_dig/pin_order.cfg",
            "pnr/tt_2x2_canary_dig/pnr_exclude_icg.cells",
            "pnr/tt_2x2_canary_dig/synth_exclude_icg.cells",
            "pnr/tt_2x2_canary_dig/tt_4x2_dig_template.def",
            "pnr/combo_site3_dig/config.json",
            "pnr/combo_site3_dig/macro.sdc",
            "pnr/combo_site3_dig/pin_order.cfg",
            "pnr/combo_site3_dig/pnr_exclude_icg.cells",
            "pnr/combo_site3_dig/synth_exclude_icg.cells",
            "pnr/tt_templates/ihp_tt_analog_2x2.def",
            "pnr/tt_templates/ihp_tt_block_2x2_pgvdd.def",
            "pnr/tt_templates/ihp_tt_block_4x2_pgvdd.def",
            "pnr/tt_templates/precheck_pin_check.py",
            "pnr/tt_templates/precheck_tech_data.py",
            "pnr/tt_templates/tile_sizes_ihp.yaml",
            # Active layout builders, signoff scripts, small CDLs & LEFs
            "layout/build_rev4_padring_suite.py",
            "layout/run_rev4_signoff.sh",
            "layout/sg13g2_hsio_tx_pad_macro.cdl",
            "layout/sg13g2_hsio_rx_pad_tile.cdl",
            "layout/sg13g2_hsio_extclk_pad_tile.cdl",
            "layout/sg13g2_hsio_gssg_padring_tile.cdl",
            "layout/analog_core/sg13g2_hsio_c4_tx_pad_tile.cdl",
            "layout/analog_core/sg13g2_hsio_c4_rx_pad_tile.cdl",
            "layout/analog_core/sg13g2_hsio_c4_extclk_pad_tile.cdl",
            "layout/analog_core/sg13g2_hsio_c4_padring_tile.cdl",
            "layout/tt_canary_analog/tt_canary_optA_2x2_analog.cdl",
            "layout/tt_canary_analog/tt_canary_optB_4x2_analog.cdl",
            "layout/top_assemblies/tt_um_sigelink_analog_2x2_top.lef",
            "layout/top_assemblies/tt_um_sigelink_digital_4x2_top.lef",
            "layout/openmpw_combo/combo_site3_unchained_analog.cdl",
            "layout/openmpw_combo/combo_site4_coupons.cdl",
            # Fast device char script, portable BiCMOS RC PEX engine & figure generators
            "sim/char_devices.py",
            "sim/sg13g2_bicmos_pex.py",
            "sim/generate_rev64_figures.py",
            "sim/generate_combo_figure.py",
            "sim/render_combo_die_layers.py",
        ]
        + REFERENCE_JSONS
        + list(PRIMARY_JSON_GENERATORS.keys())
        + [g for gens in PRIMARY_JSON_GENERATORS.values() for g in gens]
    )
)

# Vendored library modules that are imported, not invoked directly
NON_EXEC_LIBRARY_PY = {
    "pnr/tt_templates/precheck_pin_check.py",
    "pnr/tt_templates/precheck_tech_data.py",
}

PASS_FLAG_KEYS = {
    "all_pass",
    "pass",
    "overall_signoff_pass",
    "all_gates_pass",
    "all_checks_pass",
    "all_deliverables_signoff_pass",
    "all_tt_top_assemblies_pass",
    "all_ams_smoke_pass",
    "all_optb_gates_pass",
    "all_opta_gates_pass",
    "all_pnr_gates_pass",
    "all_drc_zero",
    "all_antenna_zero",
    "all_strict_lvs_match",
    "all_allow_unmatched_ports_false",
    "verilator_rtl_all_pass",
    "librelane_pnr_all_gates_pass",
    "postpnr_gls_all_pass",
    "zero_shuttle_voltage_exception_proven",
    "erc_all_pass",
}

_HOME_PREFIX = "/" + "usr/local/google/" + "home/"
HOME_PATH_RE = re.compile(re.escape(_HOME_PREFIX) + r"[^\s\"'`\)]+")
UUID_RE = re.compile(
    r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b", re.I
)
KICAD_ELEM_UUID_RE = re.compile(
    r'\(uuid\s+"[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"\)', re.I
)
KICAD_NS_UUID_RE = re.compile(
    r'NS_UUID\s*=\s*uuid\.UUID\("[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}"\)',
    re.I,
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
    """Return (nan_inf_paths, false_pass_flag_paths, true_pass_flag_count)."""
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


def find_legacy_orphans() -> dict[str, list[str]]:
    """Inventory non-staged legacy JSONs in results/layout dirs for clean exclusion."""
    staged_set = set(STAGING_FILES) | {"sim/results/reproducibility_audit.json"}
    orphan_jsons: list[str] = []
    for scan_dir in [
        ROOT / "sim/results",
        ROOT / "layout/tt_canary_analog",
        ROOT / "layout/top_assemblies",
        ROOT / "layout/analog_core",
        ROOT / "layout/openmpw_combo",
        ROOT / "eval_pcb/sigelink_eval_carrier",
        ROOT / "eval_pcb/sigelink_combo_adapter",
    ]:
        if not scan_dir.is_dir():
            continue
        for p in sorted(scan_dir.glob("*.json")):
            rel = p.relative_to(ROOT).as_posix()
            if rel not in staged_set:
                orphan_jsons.append(rel)
    return {"orphan_legacy_jsons_outside_staging": orphan_jsons}


def main() -> int:
    t0 = time.monotonic()
    checks: dict[str, dict] = {}

    # 1. Staging file existence & <= 100 KiB size gate
    missing_staged: list[str] = []
    oversize_staged: list[dict] = []
    max_staged = {"file": "", "bytes": 0}
    for rel in STAGING_FILES:
        p = ROOT / rel
        if not p.is_file():
            missing_staged.append(rel)
            continue
        sz = p.stat().st_size
        if sz > max_staged["bytes"]:
            max_staged = {"file": rel, "bytes": sz}
        if sz > MAX_FILE_BYTES:
            oversize_staged.append({"file": rel, "bytes": sz})
    checks["staging_files_exist_and_under_100kib"] = {
        "pass": (len(missing_staged) == 0 and len(oversize_staged) == 0),
        "staged_file_count": len(STAGING_FILES),
        "limit_bytes": MAX_FILE_BYTES,
        "largest_file": max_staged,
        "missing": missing_staged,
        "oversize": oversize_staged,
    }

    # 2. Python syntax & line-1 shebang audit
    py_files = [rel for rel in STAGING_FILES if rel.endswith(".py")]
    py_syntax_errs: list[dict] = []
    py_shebang_missing: list[str] = []
    for rel in py_files:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text()
        try:
            ast.parse(txt, filename=rel)
        except SyntaxError as exc:
            py_syntax_errs.append({"file": rel, "error": str(exc)})
        first_line = txt.splitlines()[0] if txt else ""
        if rel not in NON_EXEC_LIBRARY_PY and not first_line.startswith("#!"):
            py_shebang_missing.append(rel)
        elif os.access(p, os.X_OK) and not first_line.startswith("#!"):
            py_shebang_missing.append(rel)
    checks["python_ast_parse_and_shebang"] = {
        "pass": (len(py_syntax_errs) == 0 and len(py_shebang_missing) == 0),
        "checked_count": len(py_files),
        "syntax_errors": py_syntax_errs,
        "missing_shebang": py_shebang_missing,
    }

    # 3. Shell script bash -n & shebang audit
    sh_files = [rel for rel in STAGING_FILES if rel.endswith(".sh")]
    sh_errs: list[dict] = []
    sh_shebang_missing: list[str] = []
    for rel in sh_files:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text()
        first_line = txt.splitlines()[0] if txt else ""
        if not first_line.startswith("#!"):
            sh_shebang_missing.append(rel)
        res = subprocess.run(["bash", "-n", str(p)], capture_output=True, text=True)
        if res.returncode != 0:
            sh_errs.append({"file": rel, "stderr": res.stderr.strip()})
    checks["shell_bash_n_and_shebang"] = {
        "pass": (len(sh_errs) == 0 and len(sh_shebang_missing) == 0),
        "checked_count": len(sh_files),
        "syntax_errors": sh_errs,
        "missing_shebang": sh_shebang_missing,
    }

    # 4. Authoritative 32 primary JSONs + 4 staged reference JSONs: 0 NaN/Inf, all pass flags True
    json_parse_errs: list[dict] = []
    json_nan_hits: list[dict] = []
    json_false_flags: list[dict] = []
    total_true_flags = 0
    per_json_summary: dict[str, dict] = {}
    for jrel in sorted(list(PRIMARY_JSON_GENERATORS.keys()) + REFERENCE_JSONS):
        p = ROOT / jrel
        if not p.is_file():
            json_parse_errs.append({"file": jrel, "error": "missing"})
            continue
        raw = p.read_text()
        if NAN_INF_RE.search(raw):
            json_nan_hits.append({"file": jrel, "path": "<raw_text_match>"})
        try:
            data = json.loads(raw)
        except json.JSONDecodeError as exc:
            json_parse_errs.append({"file": jrel, "error": str(exc)})
            continue
        nans, falses, trues = check_json_tree(data)
        for np_ in nans:
            json_nan_hits.append({"file": jrel, "path": np_})
        for fp_ in falses:
            json_false_flags.append({"file": jrel, "path": fp_})
        total_true_flags += trues
        per_json_summary[jrel] = {
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
            "true_pass_flags": trues,
            "false_pass_flags": len(falses),
            "nan_inf_count": len(nans),
        }
    checks["primary_jsons_zero_nan_and_all_pass_true"] = {
        "pass": (
            len(json_parse_errs) == 0
            and len(json_nan_hits) == 0
            and len(json_false_flags) == 0
        ),
        "primary_json_count": len(PRIMARY_JSON_GENERATORS),
        "reference_json_count": len(REFERENCE_JSONS),
        "total_true_pass_flags_verified": total_true_flags,
        "parse_errors": json_parse_errs,
        "nan_inf_hits": json_nan_hits,
        "false_pass_flags": json_false_flags,
    }

    # 5. Primary JSON -> committed generator script lineage
    missing_generators: list[dict] = []
    staged_set = set(STAGING_FILES)
    for jrel, gens in PRIMARY_JSON_GENERATORS.items():
        if not gens:
            missing_generators.append({"json": jrel, "generator": "<none>"})
            continue
        for g in gens:
            if not (ROOT / g).is_file() or g not in staged_set:
                missing_generators.append({"json": jrel, "generator": g})
    checks["primary_json_generator_lineage"] = {
        "pass": len(missing_generators) == 0,
        "mapped_primary_jsons": len(PRIMARY_JSON_GENERATORS),
        "missing_or_unstaged_generators": missing_generators,
        **find_legacy_orphans(),
    }

    # 6. Portability hygiene: 0 hardcoded home paths & 0 UUIDs in all staged files
    home_hits: list[dict] = []
    uuid_hits: list[dict] = []
    for rel in STAGING_FILES:
        p = ROOT / rel
        if not p.is_file():
            continue
        txt = p.read_text(errors="replace")
        hs = HOME_PATH_RE.findall(txt)
        uuid_scan_txt = txt
        if rel.endswith((".kicad_sch", ".kicad_pro", ".kicad_pcb")):
            uuid_scan_txt = KICAD_ELEM_UUID_RE.sub("", uuid_scan_txt)
        elif rel in (
            "eval_pcb/gen_eval_kicad.py",
            "eval_pcb/gen_combo_adapter_kicad.py",
            "eval_pcb/gen_combo_pcb_layout.py",
        ):
            uuid_scan_txt = KICAD_NS_UUID_RE.sub("", uuid_scan_txt)
            uuid_scan_txt = KICAD_ELEM_UUID_RE.sub("", uuid_scan_txt)
        us = UUID_RE.findall(uuid_scan_txt)
        if hs:
            home_hits.append({"file": rel, "count": len(hs)})
        if us:
            uuid_hits.append({"file": rel, "count": len(us)})
    checks["zero_hardcoded_home_paths_and_uuids"] = {
        "pass": (len(home_hits) == 0 and len(uuid_hits) == 0),
        "scanned_staged_files": len(STAGING_FILES),
        "home_path_hits": home_hits,
        "uuid_hits": uuid_hits,
    }

    # 7. Boasting-free tone gate on owned & SI docs
    tone_docs = [
        "README.md",
        "docs/sigelink_ultra_signoff_report.md",
        "docs/open_pdk_serdes_catalog.md",
        "docs/sigelink_ultra_si_characterization_report.md",
        "docs/tt_2x2_eval_board_design.md",
        "docs/pcb_checklist_audit.md",
    ]
    boast_hits: list[dict] = []
    for rel in tone_docs:
        p = ROOT / rel
        if not p.is_file():
            continue
        found = sorted({m.group(0) for m in BANNED_BOAST_RE.finditer(p.read_text())})
        if found:
            boast_hits.append({"file": rel, "matches": found})
    checks["boasting_free_docs_tone"] = {
        "pass": len(boast_hits) == 0,
        "checked_docs": tone_docs,
        "banned_hits": boast_hits,
    }

    # 8. Live portability smoke test (`./scripts/reproduce_all.sh --quick`) with clean TMPDIR
    smoke_t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="sigelink_portability_") as fresh_tmp:
        smoke_env = dict(os.environ)
        smoke_env["TMPDIR"] = fresh_tmp
        proc = subprocess.run(
            ["bash", str(ROOT / "scripts/reproduce_all.sh"), "--quick"],
            cwd=str(ROOT),
            env=smoke_env,
            capture_output=True,
            text=True,
            timeout=120,
        )
    smoke_elapsed = round(time.monotonic() - smoke_t0, 2)
    tail_lines = [
        HOME_PATH_RE.sub("<HOME>", UUID_RE.sub("<UUID>", ln))
        for ln in (proc.stdout + "\n" + proc.stderr).splitlines()
        if ln.strip()
    ][-12:]
    checks["live_portability_smoke_quick"] = {
        "pass": proc.returncode == 0,
        "command": "./scripts/reproduce_all.sh --quick",
        "exit_code": proc.returncode,
        "elapsed_s": smoke_elapsed,
        "fresh_tmpdir_isolated": True,
        "output_tail": tail_lines,
    }

    # 9. Isolated STAGING_FILES-only clone smoke gate (closes V3-P1-3)
    clone_t0 = time.monotonic()
    clone_consistency_mode = ""
    clone_consistency_pass = False
    excluded_top_cdls = [
        "layout/top_assemblies/tt_um_sigelink_analog_2x2_top.cdl",
        "layout/top_assemblies/tt_um_sigelink_digital_4x2_top.cdl",
        "layout/top_assemblies/sigelink_ultra_mpw_top.cdl",
        "layout/openmpw_combo/sigelink_openmpw_combo_2x2mm.cdl",
    ]
    clone_top_cdls_absent = False
    with tempfile.TemporaryDirectory(
        prefix="sigelink_staging_clone_"
    ) as clone_root_s, tempfile.TemporaryDirectory(
        prefix="sigelink_staging_tmp_"
    ) as clone_tmp:
        clone_root = Path(clone_root_s)
        copied_count = 0
        for rel in STAGING_FILES:
            src = ROOT / rel
            if not src.is_file():
                continue
            dst = clone_root / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
            copied_count += 1
        clone_top_cdls_absent = all(
            not (clone_root / rel).exists() for rel in excluded_top_cdls
        )
        clone_env = dict(os.environ)
        clone_env["TMPDIR"] = clone_tmp
        clone_proc = subprocess.run(
            ["bash", str(clone_root / "scripts/reproduce_all.sh"), "--quick"],
            cwd=str(clone_root),
            env=clone_env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        clone_report_p = clone_root / "sim/results/doc_rtl_cdl_consistency.json"
        if clone_report_p.is_file():
            clone_rep = json.loads(clone_report_p.read_text())
            clone_consistency_mode = str(clone_rep.get("verification_mode", ""))
            clone_consistency_pass = bool(clone_rep.get("all_checks_pass"))
        clone_tail = [
            HOME_PATH_RE.sub(
                "<HOME>",
                UUID_RE.sub(
                    "<UUID>",
                    ln.replace(clone_root_s, "<CLONE_ROOT>").replace(
                        clone_tmp, "<TMPDIR>"
                    ),
                ),
            )
            for ln in (clone_proc.stdout + "\n" + clone_proc.stderr).splitlines()
            if ln.strip()
        ][-12:]
    clone_elapsed = round(time.monotonic() - clone_t0, 2)
    checks["isolated_staging_clone_smoke_quick"] = {
        "pass": (
            clone_proc.returncode == 0
            and clone_top_cdls_absent
            and clone_consistency_pass
            and clone_consistency_mode == "staged_signoff_manifest"
        ),
        "command": "./scripts/reproduce_all.sh --quick (inside isolated STAGING_FILES-only clone)",
        "copied_staged_files": copied_count,
        "large_generated_top_cdls_absent": clone_top_cdls_absent,
        "consistency_verification_mode": clone_consistency_mode,
        "consistency_all_checks_pass": clone_consistency_pass,
        "exit_code": clone_proc.returncode,
        "elapsed_s": clone_elapsed,
        "fresh_tmpdir_isolated": True,
        "output_tail": clone_tail,
    }

    all_pass = all(c["pass"] for c in checks.values())
    audit = {
        "schema_version": "1.1-rev64-reproducibility-audit",
        "generator_script": "scripts/verify_reproducibility.py",
        "elapsed_s": round(time.monotonic() - t0, 2),
        "summary": {
            "total_checks": len(checks),
            "passed_checks": sum(1 for c in checks.values() if c["pass"]),
            "failed_checks": [k for k, c in checks.items() if not c["pass"]],
        },
        "checks": checks,
        "primary_json_manifest": per_json_summary,
        "all_checks_pass": all_pass,
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    rendered = json.dumps(audit, indent=2) + "\n"
    assert not HOME_PATH_RE.search(rendered), "Audit JSON leaked home path!"
    assert not UUID_RE.search(rendered), "Audit JSON leaked UUID!"
    assert len(rendered.encode("utf-8")) <= MAX_FILE_BYTES, "Audit JSON exceeds 100 KiB!"
    OUT_JSON.write_text(rendered)

    print(
        f"[REPRO-AUDIT] {audit['summary']['passed_checks']}/{audit['summary']['total_checks']} "
        f"checks passed | all_checks_pass={all_pass} | "
        f"staged={len(STAGING_FILES)} max={max_staged['bytes']}B | "
        f"smoke={smoke_elapsed}s rc={proc.returncode} | "
        f"clone_smoke={clone_elapsed}s rc={clone_proc.returncode} | "
        f"out={OUT_JSON.relative_to(ROOT)}"
    )
    if not all_pass:
        for k in audit["summary"]["failed_checks"]:
            print(f"  FAIL {k}: {json.dumps(checks[k])[:400]}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
