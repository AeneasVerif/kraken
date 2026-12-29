#!/usr/bin/env python3
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from _parity_checks_core import *
from _parity_checks_board2 import *

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Rev K Pure Read-Only Cross-Contract Parity Checker (0 disk writes by default; pass --write-report to refresh rev_e_contract_parity_report.json)"
    )
    ap.add_argument(
        "--write-report",
        action="store_true",
        help="Explicitly write docs/rev_e_contract_parity_report.json (default: 100%% pure read-only, 0 files written)",
    )
    args = ap.parse_args()

    contract = json.loads((DOCS / "rev_e_pin_contracts.json").read_text())

    b1_dir = ROOT / "pcb_bao1x_c5"
    b1_nl_bytes = (b1_dir / "netlist.json").read_bytes()
    b1_nl_sha = hashlib.sha256(b1_nl_bytes).hexdigest()
    b1_nl = json.loads(b1_nl_bytes)
    b1_th = json.loads((b1_dir / "thermal_power_budget.json").read_text())
    b1_drc = json.loads((b1_dir / "drc_audit_report.json").read_text())
    bao_ver = json.loads((ROOT / "fw/baochip1x/firmware_verification.json").read_text())
    bao_drv_ver = json.loads((ROOT / "fw/baochip1x/bao_driver_verification.json").read_text())

    b2_dir = ROOT / "pcb_tt27a_c5"
    b2_nl_bytes = (b2_dir / "netlist.json").read_bytes()
    b2_nl_sha = hashlib.sha256(b2_nl_bytes).hexdigest()
    b2_nl = json.loads(b2_nl_bytes)
    b2_th = json.loads((b2_dir / "thermal_power_budget.json").read_text())
    b2_drc = json.loads((b2_dir / "drc_audit_report.json").read_text())
    c5_ver = json.loads((ROOT / "fw/esp32c5_boot/c5_boot_verification.json").read_text())
    cosim = json.loads((ROOT / "sim/ttihp27a/ttink_reve_cosim_results.json").read_text())

    cw_h = (ROOT / "fw/common_cw2017_regs.h").read_text()
    bao_h = (ROOT / "fw/baochip1x/bao_x4p_board.h").read_text()
    boot0_h = (ROOT / "fw/baochip1x/bao_boot0_rom.h").read_text()
    boot_stage_h = (ROOT / "fw/baochip1x/bao_boot_stage.h").read_text()
    c5_h = (ROOT / "fw/esp32c5_boot/c5_tt_boot_mux.h").read_text()
    _tt_prod_p = ROOT / "fw/ttihp27a/ttink_x4p_reve_prod_fw.c"
    _tt_prod_p2 = ROOT / "fw/ttihp27a/ttink_x4p_reve_prod_fw_part2.inc"
    tt_prod_fw = _tt_prod_p.read_text() + ("\n" + _tt_prod_p2.read_text() if _tt_prod_p2.exists() else "")
    tt_cosim_fw = (ROOT / "fw/ttihp27a/ttink_x4p_reve_fw.c").read_text()
    plan_md = "\n".join(
        (DOCS / n).read_text()
        for n in ("TESTING_PLAN.md", "TESTING_PLAN_PART2.md", "TESTING_PLAN_PART3.md")
        if (DOCS / n).exists()
    )

    b1_check = check_board1_contract_vs_netlist(contract, b1_nl, b1_nl_sha, b1_th, b1_drc, bao_ver, b1_dir)
    if bao_ver != bao_drv_ver:
        b1_check["pass"] = False
        b1_check["mismatches"].append("fw/baochip1x/firmware_verification.json != bao_driver_verification.json")

    checks = [
        verify_rev_c_contract_deprecated_readonly(),
        b1_check,
        check_board1_contract_vs_header(contract, bao_h, boot0_h, boot_stage_h, cw_h),
        check_board2_contract_vs_netlist(contract, b2_nl, b2_nl_sha, b2_th, b2_drc, c5_ver, cosim, b2_dir),
        check_board2_contract_vs_c5_header(contract, c5_h),
        check_board2_contract_vs_tt_fw(contract, tt_prod_fw, "ttink_x4p_reve_prod_fw.c", is_prod=True),
        check_board2_contract_vs_tt_fw(contract, tt_cosim_fw, "ttink_x4p_reve_fw.c", is_prod=False),
        check_testing_plan_vs_netlists(plan_md, b1_nl, b2_nl),
    ]

    total_mismatches = sum(len(c["mismatches"]) for c in checks)
    overall_pass = all(c["pass"] for c in checks) and total_mismatches == 0

    report = {
        "project": "BaoInk-X4P & TTInk-X4P Rev K Zero-Defect Production-Signoff Pure Read-Only Cross-Contract Parity Audit",
        "revision": contract.get("revision"),
        "read_only_default_r1_l24": True,
        "read_only_checker_r1_m25": True,
        "writes_in_default_mode": 0,
        "writes_outside_report_json": 0,
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "overall_pass": overall_pass,
        "checks_total": len(checks),
        "checks_passed": sum(1 for c in checks if c["pass"]),
        "total_mismatches": total_mismatches,
        "artifacts_audited": [
            "docs/master_pin_and_arch_contract.json",
            "docs/rev_e_pin_contracts.json",
            "pcb_bao1x_c5/netlist.json",
            "pcb_bao1x_c5/thermal_power_budget.json",
            "pcb_bao1x_c5/drc_audit_report.json",
            "pcb_bao1x_c5/bom.csv",
            "pcb_bao1x_c5/bom_pcba.csv",
            "pcb_bao1x_c5/cam_panel/panel_manifest.json",
            "pcb_bao1x_c5/cam/bao1x_c5-IPC-D-356.ipc",
            "pcb_tt27a_c5/netlist.json",
            "pcb_tt27a_c5/thermal_power_budget.json",
            "pcb_tt27a_c5/drc_audit_report.json",
            "pcb_tt27a_c5/bom.csv",
            "pcb_tt27a_c5/bom_pcba.csv",
            "pcb_tt27a_c5/cam_panel/panel_manifest.json",
            "pcb_tt27a_c5/cam/ttink_x4p_reve-IPC-D-356.ipc",
            "fw/common_cw2017_regs.h",
            "fw/baochip1x/bao_x4p_board.h",
            "fw/baochip1x/bao_sd_spi_bio_dma.c",
            "fw/baochip1x/bao_boot0_rom.h",
            "fw/baochip1x/bao_boot_stage.h",
            "fw/baochip1x/firmware_verification.json",
            "fw/baochip1x/bao_driver_verification.json",
            "fw/baochip1x/bao_boot0_rom.bin",
            "fw/baochip1x/bao_boot0_rom.elf",
            "fw/baochip1x/bao_x4p_firmware.bin",
            "fw/baochip1x/bao_x4p_firmware.elf",
            "fw/esp32c5_boot/c5_tt_boot_mux.h",
            "fw/esp32c5_boot/c5_boot_verification.json",
            "fw/esp32c5_boot/build/c5_2nd_stage_bootloader.bin",
            "fw/esp32c5_boot/build/partition_table.bin",
            "fw/esp32c5_boot/build/c5_companion_firmware.bin",
            "fw/esp32c5_boot/build/c5_companion_b2_ttink.bin",
            "fw/esp32c5_boot/build/c5_companion_firmware.elf",
            "fw/esp32c5_boot/build/c5_companion_b1_baoink.bin",
            "fw/esp32c5_boot/build/c5_companion_b1_baoink.elf",
            "fw/esp32c5_boot/build/flash_args",
            "fw/esp32c5_boot/build/flash_args.json",
            "fw/esp32c5_boot/build/flash_args_b1",
            "fw/esp32c5_boot/build/flash_args_b1.json",
            "fw/ttihp27a/ttink_x4p_reve_prod_fw.c",
            "fw/ttihp27a/ttink_x4p_reve_fw.c",
            "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.bin",
            "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf",
            "sim/ttihp27a/ttink_reve_cosim_results.json",
            "docs/TESTING_PLAN.md",
        ],
        "checks": checks,
    }

    out_path = DOCS / "rev_e_contract_parity_report.json"
    if args.write_report:
        out_path.write_text(json.dumps(report, indent=2) + "\n")

    print(f"=== Rev K Pure Read-Only Cross-Contract Parity Audit: {'PASS' if overall_pass else 'FAIL'} ({report['checks_passed']}/{report['checks_total']} checks, {total_mismatches} mismatches) ===")
    for c in checks:
        status = "PASS" if c["pass"] else "FAIL"
        print(f"  [{status}] {c['check']} (mismatches={len(c['mismatches'])})")
        for mm in c["mismatches"]:
            print(f"       - {mm}")
    if args.write_report:
        print(f"Report written to: {out_path} (--write-report requested; 0 writes to any other file)")
    else:
        print("Pure read-only mode (0 files written on disk; pass --write-report to refresh report JSON)")
    return 0 if overall_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
