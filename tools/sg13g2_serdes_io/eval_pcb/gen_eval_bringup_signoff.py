#!/usr/bin/env python3
"""Generate unified Eval Carrier ERC + Live 3-Site Bring-Up CLI Signoff JSON.

Combines:
  1. Live KiCad 8 S-expression netlist ERC report (`eval_pcb/sigelink_eval_carrier/kicad_erc_report.json`)
     and its 4/4 ERC mutation self-tests (optional `--regen-kicad` runs `gen_eval_kicad.py` first).
  2. Live Python-drives-RTL pipe co-simulation via `scripts/sigelink_bringup.py --verify-rtlsim --rtlsim-target all`
     across Site 1 OptB (`0x22C4`), Site 2 OptA (`0x22C2`), and Site 3 Unchained (`0x22C8`), plus a live
     subprocess check confirming `--spi-hz 12000000` is rejected without `--unsafe-override-spi-hz`.
  3. Live SHA-256 & `<= 100 KiB` staging manifest of all Carrier schematic, BOM, ERC/DRC, and generator files.

Outputs:
  sim/results/eval_pcb_and_bringup_signoff.json (`all_pass: true`, `0 NaN`, `<= 100 KiB`)

Zero hardcoded user home paths or raw UUIDs.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List

ROOT = Path(__file__).resolve().parent.parent
CARRIER_DIR = ROOT / "eval_pcb" / "sigelink_eval_carrier"
ERC_JSON = CARRIER_DIR / "kicad_erc_report.json"
OUT_JSON = ROOT / "sim" / "results" / "eval_pcb_and_bringup_signoff.json"
MAX_FILE_BYTES = 100 * 1024

OWNED_FILES: List[str] = [
    "eval_pcb/pcb_dock_spec.py",
    "eval_pcb/eval_carrier_bom_spec.py",
    "eval_pcb/gen_eval_kicad.py",
    "eval_pcb/gen_eval_bringup_signoff.py",
    "scripts/sigelink_bringup.py",
    "eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_pro",
    "eval_pcb/sigelink_eval_carrier/sigelink_eval_carrier.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sheet_power_inlet_ldos.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sheet_power_monitors_psrr.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sheet_analog_frontend.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sheet_dut_interlock_thermal.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sheet_usb_ft232h_host.kicad_sch",
    "eval_pcb/sigelink_eval_carrier/sigelink_eval_bom.csv",
    "eval_pcb/sigelink_eval_carrier/pcb_stackup_and_drc.json",
    "eval_pcb/sigelink_eval_carrier/kicad_erc_report.json",
    "eval_pcb/sigelink_eval_carrier/carrier_pcb_drc_report.json",
]

_HOME_PREFIX = "/" + "usr/local/google/" + "home/"
HOME_PATH_RE = re.compile(re.escape(_HOME_PREFIX) + r"[^\s\"'`\)]+")
UUID_RE = re.compile(
    r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b", re.I
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def count_non_finite(obj: Any) -> int:
    if isinstance(obj, float):
        return 0 if math.isfinite(obj) else 1
    if isinstance(obj, dict):
        return sum(count_non_finite(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(count_non_finite(v) for v in obj)
    return 0


def run_live_bringup_rtlsim(target: str) -> Dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="sigelink_bringup_signoff_") as td:
        tmp_json = Path(td) / "rtlsim.json"
        cmd = [
            sys.executable,
            str(ROOT / "scripts" / "sigelink_bringup.py"),
            "--verify-rtlsim",
            "--rtlsim-target",
            target,
            "--out-json",
            str(tmp_json),
        ]
        proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, timeout=300)
        if proc.returncode != 0 or not tmp_json.is_file():
            raise RuntimeError(
                f"sigelink_bringup.py --verify-rtlsim failed (rc={proc.returncode}):\n"
                f"{proc.stdout[-800:]}\n{proc.stderr[-800:]}"
            )
        return json.loads(tmp_json.read_text())


def check_12mhz_subprocess_rejected() -> bool:
    cmd = [
        sys.executable,
        str(ROOT / "scripts" / "sigelink_bringup.py"),
        "--backend",
        "mock",
        "--mock-id",
        "0x22C4",
        "--spi-hz",
        "12000000",
        "probe",
    ]
    proc = subprocess.run(cmd, cwd=str(ROOT), capture_output=True, text=True, timeout=60)
    return proc.returncode != 0


def build_manifest() -> tuple[Dict[str, Dict[str, Any]], bool, List[str]]:
    manifest: Dict[str, Dict[str, Any]] = {}
    missing: List[str] = []
    all_le_100kib = True
    for rel in OWNED_FILES:
        p = ROOT / rel
        if not p.is_file():
            missing.append(rel)
            all_le_100kib = False
            continue
        sz = p.stat().st_size
        ok_sz = sz <= MAX_FILE_BYTES
        if not ok_sz:
            all_le_100kib = False
        manifest[rel] = {
            "bytes": sz,
            "le_100kib": ok_sz,
            "sha256": sha256_file(p),
        }
    return manifest, all_le_100kib, missing


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Regenerate sim/results/eval_pcb_and_bringup_signoff.json from live ERC + 3-site bring-up co-sim."
    )
    ap.add_argument(
        "--regen-kicad",
        action="store_true",
        help="Run eval_pcb/gen_eval_kicad.py before assembling signoff JSON",
    )
    ap.add_argument(
        "--rtlsim-target",
        choices=("all", "optB", "optA", "site3"),
        default="all",
        help="Target(s) for scripts/sigelink_bringup.py --verify-rtlsim (default: all)",
    )
    ap.add_argument("--out", type=Path, default=OUT_JSON)
    args = ap.parse_args()

    if args.regen_kicad:
        proc = subprocess.run(
            [sys.executable, str(ROOT / "eval_pcb" / "gen_eval_kicad.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"gen_eval_kicad.py failed:\n{proc.stdout}\n{proc.stderr}")

    if not ERC_JSON.is_file():
        raise FileNotFoundError(f"Missing live ERC report: {ERC_JSON}")

    erc_report = json.loads(ERC_JSON.read_text())
    erc_muts = dict(erc_report.get("erc_mutation_tests", {}))
    bringup_res = run_live_bringup_rtlsim(args.rtlsim_target)
    rejected_12mhz = check_12mhz_subprocess_rejected()

    total_live_xfers = sum(
        int(bringup_res[t]["total_live_spi_xfers"])
        for t in ("optB", "optA", "site3")
        if t in bringup_res and isinstance(bringup_res[t], dict)
    )
    bringup_res["total_live_spi_xfers_all_sites"] = total_live_xfers

    manifest, all_le_100kib, missing_files = build_manifest()

    all_pass = bool(
        erc_report.get("erc_all_pass")
        and erc_muts.get("pass")
        and bringup_res.get("pass")
        and rejected_12mhz
        and all_le_100kib
        and len(missing_files) == 0
    )

    payload: Dict[str, Any] = {
        "schema_version": "2.0-eval-pcb-and-bringup-signoff",
        "generators": [
            "eval_pcb/gen_eval_kicad.py",
            "eval_pcb/gen_eval_bringup_signoff.py",
            "scripts/sigelink_bringup.py",
        ],
        "eval_pcb_kicad_erc": erc_report,
        "eval_pcb_erc_mutation_checks": erc_muts,
        "bringup_cli_rtlsim_verification": bringup_res,
        "bringup_cli_12mhz_subprocess_rejected": rejected_12mhz,
        "owned_files_manifest": manifest,
        "missing_owned_files": missing_files,
        "all_owned_files_le_100kib": all_le_100kib,
        "nan_count": 0,
        "all_pass": all_pass,
    }
    payload["nan_count"] = count_non_finite(payload)
    if payload["nan_count"] != 0:
        raise RuntimeError(f"Non-finite values detected ({payload['nan_count']})")

    rendered = json.dumps(payload, indent=2, allow_nan=False) + "\n"
    if HOME_PATH_RE.search(rendered):
        raise RuntimeError("Hardcoded home path detected in signoff JSON")
    if UUID_RE.search(rendered):
        raise RuntimeError("Raw UUID detected in signoff JSON")
    out_bytes = len(rendered.encode("utf-8"))
    if out_bytes > MAX_FILE_BYTES:
        raise RuntimeError(f"Output JSON exceeds 100 KiB ({out_bytes} B)")

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(rendered)
    try:
        out_label = str(args.out.resolve().relative_to(ROOT))
    except ValueError:
        out_label = str(args.out)
    print(
        f"[EVAL-BRINGUP-SIGNOFF] carrier={erc_report['bom_line_items']}BOM/"
        f"{erc_report['parsed_pins_total']}pins/"
        f"{erc_report['single_pin_nets_count']}/{erc_report['parsed_nets_total']}nets | "
        f"rtlsim={total_live_xfers} live SPI xfers (12MHz_rej={rejected_12mhz}) | "
        f"manifest={len(manifest)} files (<=100KiB={all_le_100kib}) | "
        f"all_pass={all_pass} | out={out_label} ({out_bytes:,} B)"
    )
    return 0 if all_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
