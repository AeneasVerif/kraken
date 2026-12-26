#!/usr/bin/env python3
"""
Milestone M6: Unified Whole-Product Provenance & Audit Manifest Generator.

Audits ALL verified Lean 4 proof suites across Baochip-1x, TTIHP27a, Whole-Board PCB
Netlists (M4), and Secure Boot & Cross-MCU Bridge (M7), verifies strict `<= std3`
axioms (`propext`, `Classical.choice`, `Quot.sound`), 0 warnings, 0 errors, and
static source hygiene (`0` sorry/admit/native_decide/bv_decide/axiom/unsafe),
runs `verify_c_to_lean_parity.py --strict`, and emits:
  1. `proofs/TopSpecProvenanceData.lean` (pinned SHA-256 digests + suite metrics)
  2. `proofs/master_verification_manifest.json` (machine-readable audit report)
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
PROOFS = ROOT / "proofs"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Canonical suite registry (order preserved in TopSpecProvenanceData.lean)
SUITE_SPECS: list[dict[str, Any]] = [
    {
        "id": "BAO-W2-DRIVERS",
        "platform": "baochip1x",
        "milestone": "Wave-2",
        "lean_file": "proofs/baochip1x/BaoX4ProDriversProof.lean",
        "log_file": "proofs/baochip1x/bao_proof_check.log",
        "runner": "proofs/baochip1x/check_bao_proofs.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-W3-FIVECORE",
        "platform": "baochip1x",
        "milestone": "Wave-3",
        "lean_file": "proofs/baochip1x/BaoX4ProFiveCoreAndPeriphsProof.lean",
        "log_file": "proofs/baochip1x/bao_fivecore_periphs.log",
        "runner": "proofs/baochip1x/check_bao_fivecore_periphs.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-W3-DMA-RTL",
        "platform": "baochip1x",
        "milestone": "Wave-3",
        "lean_file": "proofs/baochip1x/BaoX4ProBioClosureProof.lean",
        "log_file": "proofs/baochip1x/bao_bio_closure.log",
        "runner": "proofs/baochip1x/check_bao_bio_closure.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-W3-TOP-IMEM",
        "platform": "baochip1x",
        "milestone": "Wave-3",
        "lean_file": "proofs/baochip1x/BaoX4ProBioTopImemLoadProof.lean",
        "log_file": "proofs/baochip1x/bao_bio_top_imem_load.log",
        "runner": "proofs/baochip1x/check_bao_bio_closure.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-W3-WIFI-RTL",
        "platform": "baochip1x",
        "milestone": "Wave-3",
        "lean_file": "proofs/baochip1x/BaoX4ProBioWifiSpiProof.lean",
        "log_file": "proofs/baochip1x/bao_bio_wifi_spi.log",
        "runner": "proofs/baochip1x/check_bao_bio_wifi_spi.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-M1-SILICON-KERNELS",
        "platform": "baochip1x",
        "milestone": "M1",
        "lean_file": "proofs/baochip1x/BaoX4ProSiliconKernelsProof.lean",
        "log_file": "proofs/baochip1x/bao_silicon_kernels.log",
        "runner": "proofs/baochip1x/check_bao_silicon_kernels.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": True,
    },
    {
        "id": "BAO-M5-NONINTERFERENCE",
        "platform": "baochip1x",
        "milestone": "M5",
        "lean_file": "proofs/baochip1x/BaoX4ProNoninterferenceProof.lean",
        "log_file": "proofs/baochip1x/bao_noninterference.log",
        "runner": "proofs/baochip1x/check_bao_noninterference.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "TT-W2-DRIVERS",
        "platform": "ttihp27a",
        "milestone": "Wave-2",
        "lean_file": "proofs/ttihp27a/Ttihp27aX4ProDriversProof.lean",
        "log_file": "proofs/ttihp27a/tt_proof_check.log",
        "runner": "proofs/ttihp27a/check_tt_proofs.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (feat-tv0bio-harvard-pass5d-l438)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "TT-W3-FW-CLOSURE",
        "platform": "ttihp27a",
        "milestone": "Wave-3",
        "lean_file": "proofs/ttihp27a/Ttihp27aX4ProFwClosure.lean",
        "log_file": "proofs/ttihp27a/tt_closure_check.log",
        "runner": "proofs/ttihp27a/check_tt_closure.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (feat-tv0bio-harvard-pass5d-l438)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "TT-M2-SILICON-TRACE",
        "platform": "ttihp27a",
        "milestone": "M2",
        "lean_file": "proofs/ttihp27a/Ttihp27aSiliconTraceClosure.lean",
        "log_file": "proofs/ttihp27a/tt_m2_check.log",
        "runner": "proofs/ttihp27a/check_tt_m2.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (feat-tv0bio-harvard-pass5d-l438)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "TT-M3-HOTLOOP-EXEC",
        "platform": "ttihp27a",
        "milestone": "M3",
        "lean_file": "proofs/ttihp27a/Ttihp27aHotLoopExecProof.lean",
        "log_file": "proofs/ttihp27a/tt_m3_check.log",
        "runner": "proofs/ttihp27a/check_tt_m3.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "TT-M3B-PROD-ELF-HOT",
        "platform": "ttihp27a",
        "milestone": "M3b",
        "lean_file": "proofs/ttihp27a/Ttihp27aProdElfHotProof.lean",
        "log_file": "proofs/ttihp27a/tt_prod_elf_hot_check.log",
        "runner": "proofs/ttihp27a/check_tt_prod_elf_hot.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BOARD-M4-NETLIST",
        "platform": "board",
        "milestone": "M4",
        "lean_file": "proofs/board/BoardNetlistClosureProof.lean",
        "log_file": "proofs/board/board_netlist_proof.log",
        "runner": "proofs/board/check_board_netlist_proof.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BOOT-M7-SECURE-BRIDGE",
        "platform": "boot_bridge",
        "milestone": "M7",
        "lean_file": "proofs/boot/BootAndBridgeProof.lean",
        "log_file": "proofs/boot/boot_bridge.log",
        "runner": "proofs/boot/check_boot_bridge.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
    {
        "id": "BAO-M8-BOOT-SILICON-KERNELS",
        "platform": "baochip1x",
        "milestone": "M8",
        "lean_file": "proofs/baochip1x/BaoX4ProBootSiliconKernelsProof.lean",
        "log_file": "proofs/baochip1x/bao_boot_silicon_kernels.log",
        "runner": "proofs/baochip1x/check_bao_boot_silicon_kernels.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": True,
    },
    {
        "id": "EREADER-M9-DRIVER-SPECS",
        "platform": "ereader",
        "milestone": "M9",
        "lean_file": "proofs/ereader/EReaderDriverSpecsProof.lean",
        "log_file": "proofs/ereader/ereader_specs_check.log",
        "runner": "proofs/ereader/check_ereader_specs.sh",
        "toolchain": "Lean 4.38.0-nightly-2026-12-07 (audit-fix-branch)",
        "required": True,
        "tcb_firewall": False,
    },
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_lean_hygiene(path: Path) -> list[str]:
    clean = strip_lean_comments(path.read_text(encoding="utf-8"))
    violations: list[str] = []
    for lineno, line in enumerate(clean.splitlines(), 1):
        if re.search(r"^\s*#print\s+axioms\b", line):
            continue
        # Strip string literals so diagnostic messages mentioning forbidden tokens don't false-positive
        stripped = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
        for bad in ("sorry", "admit", "native_decide", "bv_decide", "axiom", "unsafe"):
            if re.search(r"\b" + bad + r"\b", stripped):
                violations.append(f"{path.name}:{lineno}: forbidden '{bad}'")
    return violations


def audit_log(log_path: Path, expect_tcb_firewall: bool) -> dict[str, Any]:
    txt = log_path.read_text(encoding="utf-8")
    warns = len(re.findall(r"(^|\n).*: warning:", txt))
    errs = len(re.findall(r"(^|\n).*: error", txt))
    lines = txt.splitlines()
    theorems: list[str] = []
    bad_axioms: list[str] = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("'") and (
            "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ):
            buf = ln
            while ("depends on axioms:" in buf and "]" not in buf) and i + 1 < len(lines):
                i += 1
                buf += " " + lines[i].strip()
            m_name = re.match(r"^'([^']+)'", buf)
            if m_name:
                theorems.append(m_name.group(1))
            if "depends on axioms:" in buf:
                m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", buf)
                if not m_ax:
                    bad_axioms.append(f"malformed: {buf}")
                else:
                    axs = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
                    extra = sorted(axs - ALLOWED_AXIOMS)
                    if extra:
                        bad_axioms.append(f"{m_name.group(1) if m_name else '?'}: {extra}")
        i += 1
    tcb_ok = (not expect_tcb_firewall) or ("TCB_FIREWALL_OK:" in txt)
    return {
        "theorem_count": len(theorems),
        "theorems": theorems,
        "warnings": warns,
        "errors": errs,
        "bad_axioms": bad_axioms,
        "tcb_firewall_ok": tcb_ok,
        "std3_clean": warns == 0 and errs == 0 and len(bad_axioms) == 0 and len(theorems) > 0 and tcb_ok,
    }


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_bool(b: bool) -> str:
    return "true" if b else "false"


def main() -> int:
    # 1. Run mechanical C-to-Lean parity verifier under --strict --write-report
    parity_proc = subprocess.run(
        [sys.executable, str(PROOFS / "verify_c_to_lean_parity.py"), "--strict", "--write-report"],
        capture_output=True,
        text=True,
    )
    if parity_proc.returncode != 0:
        print(parity_proc.stdout)
        print(parity_proc.stderr, file=sys.stderr)
        print("ERROR: verify_c_to_lean_parity.py --strict failed!", file=sys.stderr)
        return 1
    parity_report = json.loads(
        (PROOFS / "c_to_lean_parity_report.json").read_text(encoding="utf-8")
    )

    # 2. Audit every registered Lean proof suite
    audited_suites: list[dict[str, Any]] = []
    all_clean = True
    for spec in SUITE_SPECS:
        lean_p = ROOT / spec["lean_file"]
        log_p = ROOT / spec["log_file"]
        if not lean_p.exists() or not log_p.exists():
            if spec["required"]:
                print(
                    f"ERROR: required suite {spec['id']} missing {lean_p} or {log_p}",
                    file=sys.stderr,
                )
                return 1
            print(f"[gen_top_spec_manifest] Optional suite {spec['id']} not yet present, skipping")
            continue
        hygiene_viols = check_lean_hygiene(lean_p)
        log_audit = audit_log(log_p, spec["tcb_firewall"])
        suite_ok = log_audit["std3_clean"] and len(hygiene_viols) == 0
        if not suite_ok:
            all_clean = False
            print(
                f"ERROR: suite {spec['id']} failed audit! hygiene={hygiene_viols}, log={log_audit}",
                file=sys.stderr,
            )
        audited_suites.append(
            {
                "id": spec["id"],
                "platform": spec["platform"],
                "milestone": spec["milestone"],
                "lean_file": spec["lean_file"],
                "lean_sha256": sha256_file(lean_p),
                "log_file": spec["log_file"],
                "log_sha256": sha256_file(log_p),
                "runner": spec["runner"],
                "toolchain": spec["toolchain"],
                "theorem_count": log_audit["theorem_count"],
                "warnings": log_audit["warnings"],
                "errors": log_audit["errors"],
                "hygiene_violations": hygiene_viols,
                "tcb_firewall_required": spec["tcb_firewall"],
                "tcb_firewall_ok": log_audit["tcb_firewall_ok"],
                "std3_clean": suite_ok,
                "theorems": log_audit["theorems"],
            }
        )

    if not all_clean:
        return 1

    # 3. Pin ALL shipped firmware, binaries, BOMs, ELFs & PCB netlist artifacts (R1-M24)
    pinned_artifacts_paths = [
        "fw/common_cw2017_regs.h",
        "fw/baochip1x/bao_sd_spi_bio_dma.c",
        "fw/baochip1x/bao_frontlight_wifi_companion.c",
        "fw/baochip1x/bao_epd_driver.h",
        "fw/baochip1x/bao_epd_driver.c",
        "fw/baochip1x/bao_ed25519.c",
        "fw/baochip1x/bao_boot_stage.h",
        "fw/baochip1x/bao_boot_stage.c",
        "fw/baochip1x/bao_verified_kernels.h",
        "fw/baochip1x/bao_verified_kernels.S",
        "fw/baochip1x/bao_fat32.h",
        "fw/baochip1x/bao_fat32.c",
        "fw/baochip1x/bao_ereader_policy.h",
        "fw/baochip1x/bao_ereader_policy.c",
        "fw/baochip1x/bao_boot0_rom.bin",
        "fw/baochip1x/bao_boot0_rom.elf",
        "fw/baochip1x/bao_x4p_firmware.bin",
        "fw/baochip1x/bao_x4p_firmware.elf",
        "fw/ttihp27a/x4pro_companion_fw.c",
        "fw/ttihp27a/build/x4pro_companion_fw.elf",
        "fw/ttihp27a/ttink_x4p_reve_fw.c",
        "fw/ttihp27a/build_reve/ttink_x4p_reve_fw.elf",
        "fw/ttihp27a/ttink_x4p_reve_prod_fw.c",
        "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf",
        "fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.bin",
        "fw/esp32c5_boot/c5_tt_boot_mux.h",
        "fw/esp32c5_boot/c5_tt_boot_mux.c",
        "fw/esp32c5_boot/build/c5_2nd_stage_bootloader.bin",
        "fw/esp32c5_boot/build/partition_table.bin",
        "fw/esp32c5_boot/build/c5_companion_firmware.bin",
        "fw/esp32c5_boot/build/c5_companion_b1_baoink.bin",
        "fw/esp32c5_boot/build/c5_companion_b2_ttink.bin",
        "sim/ttihp27a/ttink_reve_cosim_results.json",
        "pcb/netlist.json",
        "pcb_bao1x_c5/netlist.json",
        "pcb_bao1x_c5/bom.csv",
        "pcb_bao1x_c5/bom_pcba.csv",
        "pcb_bao1x_c5/drc_audit_report.json",
        "pcb_bao1x_c5/cam/bao1x_c5-IPC-D-356.ipc",
        "pcb_tt27a_c5/netlist.json",
        "pcb_tt27a_c5/bom.csv",
        "pcb_tt27a_c5/bom_pcba.csv",
        "pcb_tt27a_c5/drc_audit_report.json",
        "pcb_tt27a_c5/cam/ttink_x4p_reve-IPC-D-356.ipc",
    ]
    pinned_artifacts: list[dict[str, str]] = []
    for rel in pinned_artifacts_paths:
        p = ROOT / rel
        if p.exists():
            pinned_artifacts.append({"path": rel, "sha256": sha256_file(p)})

    # 3b. Record exact external LeanQbe worktree provenance (R1-M23 / R2-H6)
    def _wt_info(wt_path: Path) -> dict[str, Any]:
        commit = subprocess.run(
            ["git", "-C", str(wt_path), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=False,
        ).stdout.strip()
        tracked_dirty = len(
            subprocess.run(
                ["git", "-C", str(wt_path), "diff", "--name-only", "HEAD"],
                capture_output=True, text=True, check=False,
            ).stdout.splitlines()
        )
        std3_ol = wt_path / ".lake/build/lib/lean/LeanQbe/T/Native/Std3Guard.olean"
        return {
            "worktree": str(wt_path),
            "lean_toolchain": (wt_path / "lean-toolchain").read_text(encoding="utf-8").strip() if (wt_path / "lean-toolchain").exists() else "unknown",
            "git_commit": commit,
            "git_tracked_dirty_files": tracked_dirty,
            "std3_guard_olean_sha256": sha256_file(std3_ol) if std3_ol.exists() else "",
        }

    trusted_base = {
        "unified_lean_toolchain": "leanprover/lean4:nightly-2026-12-07",
        "baochip1x_m1_m8_fivecore_m3_m3b_m4_m6_m7_m9": _wt_info(
            Path(os.environ.get("LEANQBE_AUDIT_WT", str(Path.home() / "kraken/leanqbe/wt/audit-fix-branch")))
        ),
        "ttihp27a_w2_w3_m2_socharvard": _wt_info(
            Path(os.environ.get("LEANQBE_TT_WT", str(Path.home() / "kraken/leanqbe/wt/feat-tv0bio-harvard-pass5d-l438")))
        ),
    }

    # 4. Aggregate totals
    total_suite_theorems = sum(s["theorem_count"] for s in audited_suites)
    by_platform: dict[str, int] = {}
    for s in audited_suites:
        by_platform[s["platform"]] = by_platform.get(s["platform"], 0) + s["theorem_count"]

    manifest = {
        "project": "BaoInk-X4P & TTInk-X4P Rev K — Unified Machine-Checked Formal Verification Manifest (M6)",
        "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "trusted_base": trusted_base,
        "axiom_ceiling": sorted(ALLOWED_AXIOMS),
        "all_suites_std3_clean": all_clean,
        "suite_count": len(audited_suites),
        "total_suite_theorems": total_suite_theorems,
        "theorems_by_platform": by_platform,
        "c_to_lean_parity": parity_report["summary"],
        "c_to_lean_parity_status": parity_report["overall_status"],
        "suites": audited_suites,
        "pinned_artifacts": pinned_artifacts,
    }
    manifest_path = PROOFS / "master_verification_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    # 5. Emit TopSpecProvenanceData.lean
    lines: list[str] = [
        "/-",
        "AUTO-GENERATED by `proofs/gen_top_spec_manifest.py` — DO NOT HAND-EDIT.",
        "Cryptographically pinned whole-product verification provenance data (`<= std3`).",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        "namespace TopSpecProvenanceData",
        "",
        "structure SuiteRecord where",
        "  id               : String",
        "  platform         : String",
        "  milestone        : String",
        "  leanFile         : String",
        "  leanSha256       : String",
        "  theoremCount     : Nat",
        "  warnings         : Nat",
        "  errors           : Nat",
        "  hygieneClean     : Bool",
        "  std3Clean        : Bool",
        "  tcbFirewallOk    : Bool",
        "  deriving DecidableEq, Repr",
        "",
        "structure ArtifactDigest where",
        "  path   : String",
        "  sha256 : String",
        "  deriving DecidableEq, Repr",
        "",
        "def verifiedSuites : List SuiteRecord := [",
    ]
    for idx, s in enumerate(audited_suites):
        comma = "," if idx + 1 < len(audited_suites) else ""
        lines.append(
            f"  ⟨{lean_str(s['id'])}, {lean_str(s['platform'])}, {lean_str(s['milestone'])}, "
            f"{lean_str(s['lean_file'])}, {lean_str(s['lean_sha256'])}, "
            f"{s['theorem_count']}, {s['warnings']}, {s['errors']}, "
            f"{lean_bool(len(s['hygiene_violations']) == 0)}, "
            f"{lean_bool(s['std3_clean'])}, {lean_bool(s['tcb_firewall_ok'])}⟩{comma}"
        )
    lines.append("]")
    lines.append("")
    lines.append("def pinnedArtifacts : List ArtifactDigest := [")
    for idx, a in enumerate(pinned_artifacts):
        comma = "," if idx + 1 < len(pinned_artifacts) else ""
        lines.append(f"  ⟨{lean_str(a['path'])}, {lean_str(a['sha256'])}⟩{comma}")
    lines.append("]")
    lines.append("")
    ps = parity_report["summary"]
    lines.extend(
        [
            f"def parityChecksTotal   : Nat := {ps['total']}",
            f"def parityChecksPassed  : Nat := {ps['passed']}",
            f"def parityChecksDrift   : Nat := {ps['drift_detected']}",
            f"def parityChecksFailed  : Nat := {ps['failed']}",
            f"def parityChecksSkipped : Nat := {ps['skipped_not_yet_present']}",
            "",
            "def totalVerifiedTheorems (suites : List SuiteRecord) : Nat :=",
            "  suites.foldl (fun acc s => acc + s.theoremCount) 0",
            "",
            "def platformTheorems (suites : List SuiteRecord) (plat : String) : Nat :=",
            "  (suites.filter fun s => s.platform == plat).foldl (fun acc s => acc + s.theoremCount) 0",
            "",
            "def allSuitesClean (suites : List SuiteRecord) : Bool :=",
            "  suites.all fun s =>",
            "    s.theoremCount > 0 && s.warnings == 0 && s.errors == 0 &&",
            "    s.hygieneClean && s.std3Clean && s.tcbFirewallOk && s.leanSha256.length == 64",
            "",
            "def hasSuiteId (suites : List SuiteRecord) (sid : String) : Bool :=",
            "  suites.any fun s => s.id == sid && s.std3Clean",
            "",
            "end TopSpecProvenanceData",
            "",
        ]
    )
    out_lean = PROOFS / "TopSpecProvenanceData.lean"
    out_lean.write_text("\n".join(lines), encoding="utf-8")

    print(
        f"[gen_top_spec_manifest] Audited {len(audited_suites)} suites | "
        f"{total_suite_theorems} verified <= std3 theorems | "
        f"parity {ps['passed']}/{ps['total']} (drift={ps['drift_detected']}, fail={ps['failed']}, skip={ps['skipped_not_yet_present']})"
    )
    print(f"[gen_top_spec_manifest] Wrote {manifest_path} and {out_lean}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
