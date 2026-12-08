#!/usr/bin/env python3
"""Unit tests for BLD-3 DevRez A/B Gate and Kissat Lockstep Ledger Checker.

Zero live DevRez leases are acquired: all DevRez CLI / SSH / Stubby calls are mocked.
"""
from __future__ import annotations

import json
import math
import os
import pathlib
import stat
import struct
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

PERF_DIR = pathlib.Path(__file__).resolve().parent
ROOT = PERF_DIR.parents[1]
sys.path.insert(0, str(PERF_DIR))
sys.path.insert(0, str(ROOT / "bench/kissat"))

import check_lockstep_table as lockstep  # noqa: E402
import devrez_ab_gate as gate  # noqa: E402


def make_elf64_bytes(e_machine: int, with_pt_interp: bool = False) -> bytes:
    """Construct a minimal valid 64-bit LE ELF header + optional PT_INTERP phdr."""
    ehdr = bytearray(64)
    ehdr[0:4] = b"\x7fELF"
    ehdr[4] = 2  # ELFCLASS64
    ehdr[5] = 1  # ELFDATA2LSB
    ehdr[6] = 1  # EV_CURRENT
    struct.pack_into("<H", ehdr, 16, 2)          # ET_EXEC
    struct.pack_into("<H", ehdr, 18, e_machine)  # 0x3E x86_64, 0xB7 aarch64
    struct.pack_into("<I", ehdr, 20, 1)
    struct.pack_into("<Q", ehdr, 32, 64)         # e_phoff
    struct.pack_into("<H", ehdr, 52, 64)         # e_ehsize
    struct.pack_into("<H", ehdr, 54, 56)         # e_phentsize
    struct.pack_into("<H", ehdr, 56, 1)          # e_phnum
    phdr = bytearray(56)
    struct.pack_into("<I", phdr, 0, 3 if with_pt_interp else 1)  # PT_INTERP=3, PT_LOAD=1
    return bytes(ehdr) + bytes(phdr)


def make_suite_doc(scale_qbe: float = 1.0, per_suite_scales: dict[str, float] | None = None,
                   parity_ok: bool = True, override_chk: dict[str, str] | None = None) -> dict:
    """Build synthetic A/B gate suite JSON across all 8 suites + 2 Kissat CNFs."""
    scales = per_suite_scales or {}
    specs = [
        ("Collatz", "collatz_sweep", "collatz_sweep(1..200000,1000)", 100.0, 120.0),
        ("LRAT", "lrat_chain", "lrat(chain2000) x50", 80.0, 96.0),
        ("UnionFind", "uf_call", "uf(call, N=65536, R=40)", 50.0, 60.0),
        ("BigNum", "bignum_bn_mul_64", "bignum:bn_mul_64 x100", 40.0, 44.0),
        ("Arisca", "arisca_u16", "arisca(u_array_16) x20", 60.0, 72.0),
        ("Bitblast", "bv_dist5", "bv(mul_dist5, 519-fn) x1", 90.0, 108.0),
        ("Cec", "cec_mul5", "cec(mul5_fraig, 557-fn) x5", 110.0, 132.0),
        ("Kissat", "kissat:php_6_5.cnf", "kissat:php_6_5.cnf", 150.0, 165.0),
        ("Kissat", "kissat:c02_miter_add16.cnf", "kissat:c02_miter_add16.cnf", 70.0, 77.0),
    ]
    workloads = []
    for prog, key, label, c_base, q_base in specs:
        mult = scales.get(prog, scale_qbe)
        q_val = q_base * mult
        c_samples = [c_base * (1.0 + d) for d in (-0.004, 0.0, 0.002, -0.002, 0.004)]
        q_samples = [q_val * (1.0 + d) for d in (-0.004, 0.0, 0.002, -0.002, 0.004)]
        chk = (override_chk or {}).get(key, "deadbeef")
        workloads.append({
            "program": prog,
            "key": key,
            "label": label,
            "rc": 20 if prog == "Kissat" else 0,
            "chk": chk,
            "c_ms": min(c_samples),
            "qbe_ms": min(q_samples),
            "c_median_ms": sorted(c_samples)[2],
            "qbe_median_ms": sorted(q_samples)[2],
            "ratio": sorted(q_samples)[2] / sorted(c_samples)[2],
            "c_samples_ms": c_samples,
            "qbe_samples_ms": q_samples,
        })
    return {
        "meta": {"reps": 5, "arch": "x86_64", "parity_status": "PASS" if parity_ok else "FAIL"},
        "per_workload": workloads,
        "overall": {"parity_ok": parity_ok, "failures": [] if parity_ok else ["injected failure"]},
    }


class TestDevRezABGate(unittest.TestCase):
    def test_dry_run_dual_arch_speculative_manifest_and_script(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_json = pathlib.Path(td) / "dry_run.json"
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(PERF_DIR / "devrez_ab_gate.py"),
                    "--base-sha", "85e13ad97",
                    "--cand-sha", "HEAD",
                    "--arch", "both",
                    "--speculative",
                    "--include-kissat-cli",
                    "--reps", "5",
                    "--dry-run",
                    "--out-json", str(out_json),
                ],
                capture_output=True, text=True, check=True,
            )
            self.assertIn("4-Layer Zero-Leak Guard", proc.stdout)
            self.assertIn("--allow-uncertified", proc.stdout)
            self.assertIn("trap cleanup EXIT INT TERM HUP QUIT", proc.stdout)
            self.assertIn("--duration=1h", proc.stdout)
            doc = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(doc["arches"], ["x86_64", "aarch64"])
            self.assertTrue(doc["speculative"])
            self.assertTrue(doc["allow_uncertified"])
            self.assertIn(
                "stage_c0_8suite_static.py",
                " ".join(doc["per_arch"]["x86_64"]["build_commands"]["cand"][1]),
            )
            self.assertIn("--allow-uncertified", doc["per_arch"]["x86_64"]["build_commands"]["cand"][2])
            self.assertIn("fi_suite_runner", doc["per_arch"]["x86_64"]["devrez_script"])
            self.assertIn("reservation.par", doc["per_arch"]["aarch64"]["devrez_script"])

    def test_static_elf_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = pathlib.Path(td) / "bundle"
            bindir = bdir / "bin"
            bindir.mkdir(parents=True)
            x64_bin = bindir / "kissat_qbe"
            x64_bin.write_bytes(make_elf64_bytes(0x3E, with_pt_interp=False))
            x64_bin.chmod(0o755)
            self.assertEqual(gate.validate_static_bundle(bdir, "x86_64"), [])
            errs_arm = gate.validate_static_bundle(bdir, "aarch64")
            self.assertTrue(any("ELF arch 'x86_64' != target 'aarch64'" in e for e in errs_arm))

            dyn_bin = bindir / "dyn_bin"
            dyn_bin.write_bytes(make_elf64_bytes(0x3E, with_pt_interp=True))
            dyn_bin.chmod(0o755)
            errs_dyn = gate.validate_static_bundle(bdir, "x86_64")
            self.assertTrue(any("PT_INTERP" in e for e in errs_dyn))

    def test_zero_leak_pre_audit_blocks_reservation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = pathlib.Path(td) / "bundle"
            (bdir / "bin").mkdir(parents=True)
            binp = bdir / "bin" / "collatz_qbe"
            binp.write_bytes(make_elf64_bytes(0x3E))
            binp.chmod(0o755)

            calls: list[list[str]] = []

            def fake_runner(cmd: list[str], timeout_s: float) -> subprocess.CompletedProcess[str]:
                calls.append(cmd)
                if cmd[0] == "gcertstatus":
                    return subprocess.CompletedProcess(cmd, 0, "ok", "")
                if cmd[:2] == ["ssh-add", "-L"]:
                    return subprocess.CompletedProcess(cmd, 0, "ecdsa-sha2-nistp256 AAA id_ecdsa_google\n", "")
                if cmd[0] == gate.RES_BIN and "list" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, json.dumps([{"reservation_id": "leaked-123"}]), "")
                raise AssertionError(f"Unexpected call after pre-audit leak: {cmd}")

            guard = gate.DevRezLeaseGuard("x86_64", runner=fake_runner)
            with self.assertRaises(gate.LeaseLeakError):
                guard.layer1_preflight([bdir])
            self.assertFalse(any("request" in c for c in calls))

    def test_zero_leak_cleanup_stubby_fallback_and_post_audit(self) -> None:
        calls: list[list[str]] = []
        state = {"list_calls": 0, "stubby_called": False}

        def fake_runner(cmd: list[str], timeout_s: float) -> subprocess.CompletedProcess[str]:
            calls.append(cmd)
            if cmd[0] == "gcertstatus":
                return subprocess.CompletedProcess(cmd, 0, "ok", "")
            if cmd[:2] == ["ssh-add", "-L"]:
                return subprocess.CompletedProcess(cmd, 0, "id_ecdsa_google\n", "")
            if cmd[0] == gate.RES_BIN and "list" in cmd:
                state["list_calls"] += 1
                if state["list_calls"] == 1:
                    return subprocess.CompletedProcess(cmd, 0, "[]", "")
                if state["list_calls"] == 2:
                    # Simulate lease still listed after release failed -> triggers stubby fallback
                    return subprocess.CompletedProcess(cmd, 0, json.dumps([{"reservation_id": "res-999"}]), "")
                return subprocess.CompletedProcess(cmd, 0, "[]" if state["stubby_called"] else json.dumps([{"reservation_id": "res-999"}]), "")
            if cmd[0] == gate.RES_BIN and "request" in cmd:
                return subprocess.CompletedProcess(
                    cmd, 0, json.dumps({"reservation_id": "res-999", "hostnames": ["host42"]}), ""
                )
            if cmd[0] == gate.NE_BIN:
                return subprocess.CompletedProcess(cmd, 0, "Entity host42\n  arch: ARM64\n  name: host42-n1\n", "")
            if cmd[0] == "ssh" and "uname -a; lscpu" in cmd[-1]:
                return subprocess.CompletedProcess(cmd, 0, "Linux aarch64\nCPU(s): 64\nModel name: Neoverse-V2\n", "")
            if cmd[0] == "ssh" and "rm -rf" in cmd[-1]:
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if cmd[0] == gate.RES_BIN and "release" in cmd:
                return subprocess.CompletedProcess(cmd, 1, "", "transient release failure")
            if cmd[0] == "stubby":
                state["stubby_called"] = True
                return subprocess.CompletedProcess(cmd, 0, "ok", "")
            raise AssertionError(f"Unexpected cmd: {cmd}")

        with tempfile.TemporaryDirectory() as td:
            bdir = pathlib.Path(td) / "b"
            (bdir / "bin").mkdir(parents=True)
            bp = bdir / "bin" / "collatz_qbe"
            bp.write_bytes(make_elf64_bytes(0xB7))
            bp.chmod(0o755)

            guard = gate.DevRezLeaseGuard("aarch64", runner=fake_runner)
            guard.layer1_preflight([bdir])
            lid, bhost = guard.layer2_acquire_lease()
            self.assertEqual((lid, bhost), ("res-999", "host42"))
            fqdn = guard.layer3_smartnic_guard(bhost, "/export/hda3/tmp/test")
            self.assertEqual(fqdn, "host42-n1.prod.google.com")
            guard.layer4_cleanup()
            self.assertTrue(state["stubby_called"])
            self.assertEqual(guard.audit_log[-1]["active_count"], 0)

            # Duration > 1h must be refused
            with self.assertRaises(ValueError):
                gate.DevRezLeaseGuard("aarch64", duration="2h", runner=fake_runner)

    def test_smartnic_guard_rejects_diorite(self) -> None:
        ne_diorite = "Entity host99\n  DIORITE_ACC\n  ARM64\n  hostname: host99\n"
        with self.assertRaises(gate.SmartNICError):
            gate.resolve_compute_host("host99", "aarch64", ne_diorite)

        with self.assertRaises(gate.SmartNICError):
            gate.check_remote_lscpu("Linux aarch64\nCPU(s): 16\nCPU part: 0xd0c\n", "aarch64")

        with self.assertRaises(gate.SmartNICError):
            gate.check_remote_lscpu("Linux aarch64\nCPU(s): 64\n", "x86_64")

    def test_ab_gate_verdicts_keep_drop_inconclusive_and_parity(self) -> None:
        base = make_suite_doc(scale_qbe=1.0)
        cand_fast = make_suite_doc(scale_qbe=0.94)
        rep_keep = gate.compute_ab_gate(base, cand_fast, arch="x86_64")
        self.assertEqual(rep_keep["verdict"], "KEEP")
        self.assertLess(rep_keep["summary"]["suite_geomean_cand_over_base"], 0.95)
        self.assertLess(rep_keep["stats"]["bootstrap_95ci"]["ci_high"], 1.0)
        self.assertLessEqual(rep_keep["stats"]["wilcoxon"]["p_value"], 0.05)

        cand_slow = make_suite_doc(scale_qbe=1.06)
        rep_drop = gate.compute_ab_gate(base, cand_slow, arch="aarch64")
        self.assertEqual(rep_drop["verdict"], "DROP")
        self.assertGreater(rep_drop["stats"]["bootstrap_95ci"]["ci_low"], 1.0)

        # Mixed/noisy across suites -> INCONCLUSIVE
        cand_noisy = make_suite_doc(per_suite_scales={
            "Collatz": 0.97, "LRAT": 1.03, "UnionFind": 0.98, "BigNum": 1.02,
            "Arisca": 0.99, "Bitblast": 1.01, "Cec": 0.98, "Kissat": 1.02,
        })
        rep_inc = gate.compute_ab_gate(base, cand_noisy, arch="x86_64")
        self.assertEqual(rep_inc["verdict"], "INCONCLUSIVE")

        # Parity failure overrides speedup -> DROP
        cand_bad_chk = make_suite_doc(scale_qbe=0.80, override_chk={"collatz_sweep": "badc0de"})
        rep_parity = gate.compute_ab_gate(base, cand_bad_chk, arch="x86_64")
        self.assertEqual(rep_parity["verdict"], "DROP")
        self.assertFalse(rep_parity["parity_ok"])

        # Dual-arch verdict combiner
        self.assertEqual(gate.combine_arch_verdicts({"x86_64": rep_keep, "aarch64": rep_drop})[0], "DROP")
        self.assertEqual(gate.combine_arch_verdicts({"x86_64": rep_keep, "aarch64": rep_inc})[0], "INCONCLUSIVE")
        self.assertEqual(gate.combine_arch_verdicts({"x86_64": rep_keep, "aarch64": rep_keep})[0], "KEEP")

    def test_offline_cli_ab_gate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            bjson = tdp / "base.json"
            cjson = tdp / "cand.json"
            ojson = tdp / "gate.json"
            omd = tdp / "gate.md"
            bjson.write_text(json.dumps(make_suite_doc(1.0)), encoding="utf-8")
            cjson.write_text(json.dumps(make_suite_doc(0.93)), encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(PERF_DIR / "devrez_ab_gate.py"),
                    "--base-json", str(bjson),
                    "--cand-json", str(cjson),
                    "--arch", "x86_64",
                    "--out-json", str(ojson),
                    "--out-md", str(omd),
                    "--format", "json",
                ],
                capture_output=True, text=True, check=True,
            )
            doc = json.loads(proc.stdout)
            self.assertEqual(doc["overall_verdict"], "KEEP")
            self.assertTrue(omd.is_file())
            self.assertIn("KEEP", omd.read_text(encoding="utf-8"))


class TestKissatLockstepTable(unittest.TestCase):
    def test_parsers_c1_and_bench_main(self) -> None:
        c1_out = (
            "s UNSATISFIABLE\n"
            "c conflicts:                     4207\n"
            "c decisions:                     5100\n"
            "c search_ticks:                  987654\n"
        )
        r_c1 = lockstep.parse_c1_stdout(c1_out, 20, 12.5, "/tmp/tseitin_3reg_n40.cnf")
        self.assertEqual(r_c1["cnf"], "tseitin_3reg_n40.cnf")
        self.assertEqual(r_c1["status"], 20)
        self.assertEqual(r_c1["conflicts"], 4207)
        self.assertEqual(r_c1["search_ticks"], 987654)

        bm_line = "/tmp/tseitin_3reg_n40.cnf\t20\t11.250\tconflicts=4207\tlearned_lits=12000\tsearch_ticks=987654"
        r_bm = lockstep.parse_bench_main_line(bm_line)
        self.assertEqual(r_bm["cnf"], "tseitin_3reg_n40.cnf")
        self.assertEqual(r_bm["status"], 20)
        self.assertEqual(r_bm["conflicts"], 4207)
        self.assertEqual(r_bm["search_ticks"], 987654)
        self.assertAlmostEqual(r_bm["wall_ms"], 11.25)

    def test_dedup_up_hard_and_up_ph11_files_and_json(self) -> None:
        # 1. File-based SHA-256 deduplication
        with tempfile.TemporaryDirectory() as td:
            d = pathlib.Path(td)
            (d / "up_hard.cnf").write_text("p cnf 2 1\n1 2 0\n", encoding="utf-8")
            (d / "up_ph11.cnf").write_text("p cnf 2 1\n1 2 0\n", encoding="utf-8")
            (d / "other.cnf").write_text("p cnf 2 1\n-1 2 0\n", encoding="utf-8")
            kept, dropped = lockstep.deduplicate_cnfs(
                ["other.cnf", "up_hard.cnf", "up_ph11.cnf"], cnf_dir=d, enabled=True
            )
            self.assertEqual(kept, ["other.cnf", "up_hard.cnf"])
            self.assertEqual(len(dropped), 1)
            self.assertEqual(dropped[0]["dropped"], "up_ph11.cnf")
            self.assertEqual(dropped[0]["kept"], "up_hard.cnf")

        # 2. JSON-only fallback deduplication without files on disk
        kept2, dropped2 = lockstep.deduplicate_cnfs(
            ["a.cnf", "up_hard.cnf", "up_ph11.cnf"], cnf_dir=None, enabled=True
        )
        self.assertEqual(kept2, ["a.cnf", "up_hard.cnf"])
        self.assertEqual(dropped2[0]["dropped"], "up_ph11.cnf")

    def test_lockstep_counts_unclamped_vs_clamped_gm_and_divergence_sort(self) -> None:
        cnfs = [
            "small_fast.cnf",     # exact lockstep, 4ms vs 2ms -> unclamped 2.0x, clamped 1.0x!
            "exact_big.cnf",      # exact lockstep, 100ms vs 100ms -> 1.0x
            "root_off1.cnf",      # status & search_ticks match, conflicts 23 vs 24 (NOT exact lockstep)
            "div_mild.cnf",       # ticks 1200 vs 1000 (div_ratio 1.2x)
            "div_fast_win.cnf",   # ticks 500 vs 1500 (div_ratio 3.0x!)
            "lost_solve.cnf",     # cand TO vs c1 UNSAT (div_ratio inf!)
            "up_hard.cnf",        # exact lockstep, 200ms vs 200ms
            "up_ph11.cnf",        # duplicate of up_hard.cnf -> must be dropped!
        ]
        c1_rows = {
            "small_fast.cnf":   {"status": 20, "conflicts": 10, "search_ticks": 100, "wall_ms": 2.0},
            "exact_big.cnf":    {"status": 10, "conflicts": 500, "search_ticks": 5000, "wall_ms": 100.0},
            "root_off1.cnf":    {"status": 20, "conflicts": 24, "search_ticks": 300, "wall_ms": 40.0},
            "div_mild.cnf":     {"status": 10, "conflicts": 100, "search_ticks": 1000, "wall_ms": 50.0},
            "div_fast_win.cnf": {"status": 20, "conflicts": 300, "search_ticks": 1500, "wall_ms": 300.0},
            "lost_solve.cnf":   {"status": 20, "conflicts": 900, "search_ticks": 9000, "wall_ms": 500.0},
            "up_hard.cnf":      {"status": 20, "conflicts": 400, "search_ticks": 4000, "wall_ms": 200.0},
            "up_ph11.cnf":      {"status": 20, "conflicts": 400, "search_ticks": 4000, "wall_ms": 200.0},
        }
        cand_rows = {
            "small_fast.cnf":   {"status": 20, "conflicts": 10, "search_ticks": 100, "wall_ms": 4.0},
            "exact_big.cnf":    {"status": 10, "conflicts": 500, "search_ticks": 5000, "wall_ms": 100.0},
            "root_off1.cnf":    {"status": 20, "conflicts": 23, "search_ticks": 300, "wall_ms": 40.0},
            "div_mild.cnf":     {"status": 10, "conflicts": 110, "search_ticks": 1200, "wall_ms": 60.0},
            "div_fast_win.cnf": {"status": 20, "conflicts": 100, "search_ticks": 500, "wall_ms": 100.0},
            "lost_solve.cnf":   {"status": 0,  "conflicts": 999, "search_ticks": 9999, "wall_ms": 30000.0},
            "up_hard.cnf":      {"status": 20, "conflicts": 400, "search_ticks": 4000, "wall_ms": 200.0},
            "up_ph11.cnf":      {"status": 20, "conflicts": 400, "search_ticks": 4000, "wall_ms": 200.0},
        }
        rep = lockstep.compare_lockstep(cnfs, cand_rows, c1_rows, clamp_ms=20.0, dedup=True)
        sm = rep["summary"]
        self.assertEqual(sm["raw_cnf_count"], 8)
        self.assertEqual(sm["dedup_cnf_count"], 7)
        self.assertEqual(sm["common_solved"], 6)
        self.assertEqual(sm["c1_solved"], 7)
        self.assertEqual(sm["cand_solved"], 6)
        self.assertEqual(sm["exact_lockstep"], 3)  # small_fast, exact_big, up_hard
        self.assertEqual(sm["ticks_lockstep"], 4)  # + root_off1
        self.assertEqual(sm["exact_lockstep_str"], "3 / 6")

        # Verify unclamped vs 20ms-clamped W-GM differ accurately:
        # common ratios unclamped: [2.0, 1.0, 1.0, 1.2, 0.333333, 1.0] -> GM = (0.8)**(1/6) ~ 0.9635
        # common ratios clamped 20ms: [1.0, 1.0, 1.0, 1.2, 0.333333, 1.0] -> GM = (0.4)**(1/6) ~ 0.8584
        cm = sm["common_metrics"]
        expected_unclamped = math.exp(sum(math.log(x) for x in [2.0, 1.0, 1.0, 1.2, 100.0 / 300.0, 1.0]) / 6.0)
        expected_clamped = math.exp(sum(math.log(x) for x in [1.0, 1.0, 1.0, 1.2, 100.0 / 300.0, 1.0]) / 6.0)
        self.assertAlmostEqual(cm["unclamped_w_gm"], expected_unclamped, places=4)
        self.assertAlmostEqual(cm["clamped_w_gm"], expected_clamped, places=4)
        self.assertAlmostEqual(cm["w_am"], (4 + 100 + 40 + 60 + 100 + 200) / (2 + 100 + 40 + 50 + 300 + 200), places=4)

        # Non-lockstep sorted by divergence ratio descending:
        # lost_solve (inf) -> div_fast_win (3.0x) -> div_mild (1.2x) -> root_off1 (1.043x conflicts)
        nl_names = [r["cnf"] for r in rep["non_lockstep"]]
        self.assertEqual(nl_names, ["lost_solve.cnf", "div_fast_win.cnf", "div_mild.cnf", "root_off1.cnf"])

    def test_lockstep_cli_from_results_json(self) -> None:
        doc = {
            "agg": {
                "C1_kissat404": {
                    "a.cnf": {"verdict": "UNSAT", "wall_ms": 10.0, "telem": {"status": 20, "conflicts": 100, "search_ticks": 1000}},
                    "up_hard.cnf": {"verdict": "SAT", "wall_ms": 50.0, "telem": {"status": 10, "conflicts": 200, "search_ticks": 2000}},
                    "up_ph11.cnf": {"verdict": "SAT", "wall_ms": 50.0, "telem": {"status": 10, "conflicts": 200, "search_ticks": 2000}},
                },
                "C4_obj_bm": {
                    "a.cnf": {"verdict": "UNSAT", "wall_ms": 15.0, "telem": {"status": 20, "conflicts": 100, "search_ticks": 1000}},
                    "up_hard.cnf": {"verdict": "SAT", "wall_ms": 40.0, "telem": {"status": 10, "conflicts": 200, "search_ticks": 2000}},
                    "up_ph11.cnf": {"verdict": "SAT", "wall_ms": 40.0, "telem": {"status": 10, "conflicts": 200, "search_ticks": 2000}},
                },
            }
        }
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            rjson = tdp / "results.json"
            rjson.write_text(json.dumps(doc), encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(ROOT / "bench/kissat/check_lockstep_table.py"),
                    "--results-json", str(rjson),
                    "--require-lockstep", "2",
                    "--format", "json",
                ],
                capture_output=True, text=True, check=True,
            )
            rep = json.loads(proc.stdout)
            self.assertEqual(rep["summary"]["exact_lockstep_str"], "2 / 2")
            self.assertEqual(rep["summary"]["dedup_cnf_count"], 2)

    def test_resolve_canary_suite(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            cnf_dir, cnfs = lockstep.resolve_suite_cnfs("42", tdp)
            manifest = json.loads((cnf_dir / "manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(len(cnfs), len(manifest["canaries"]))
            self.assertGreaterEqual(len(cnfs), 34)
            self.assertTrue((cnf_dir / cnfs[0]).is_file())


if __name__ == "__main__":
    unittest.main()
