#!/usr/bin/env python3
"""Unit tests for FI-ROAD-0 raw FastInterp CI guard (`scripts/perf/check_fi_raw_gate.py`)."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


PERF_DIR = pathlib.Path(__file__).resolve().parent
if str(PERF_DIR) not in sys.path:
    sys.path.insert(0, str(PERF_DIR))

import analyze_c0_8suite as ana  # noqa: E402
import check_fi_raw_gate as gate  # noqa: E402
import stage_fi_8suite_static as stg_fi  # noqa: E402


def _make_manifest(suites: list[str] | None = None, *, workload_count: int | None = None) -> dict:
    active_suites = suites if suites is not None else list(ana.SUITE_ORDER)
    specs = stg_fi.build_3lane_workload_specs(active_suites)
    if workload_count is not None:
        specs = specs[:workload_count]
    return {
        "schema_version": 1,
        "arch": "x86_64",
        "git_rev": "335f0b295",
        "pure_bytecode_only": True,
        "unmodified_leanc_c": True,
        "opt_pack64_c_invoked": False,
        "host_selftest": "fi_pack64 self-test: PASS (8 suite bytecode programs verified)",
        "suites": active_suites,
        "workloads": specs,
        "pack64_vm_codegen": {
            "vm_engine": "raw",
            "vm_opt_mode": "raw",
            "unmodified_leanc_c": True,
            "opt_pack64_c_invoked": False,
            "opt_pack64_arms": 0,
            "runPackedLoop_text_bytes": 11360,
            "runPackedLoop_indirect_br": 3,
        },
        "bytecode_programs": [
            {
                "stem": "lrat",
                "limb_kernels": 0,
                "std_kernels": 25,
                "mem_kernels": 2,
                "limb_add_kernels": 0,
                "scan_kernels": 9,
                "leb128_kernels": 8,
                "mem_bit_kernels": 0,
                "nat_gcd_kernels": 0,
                "indirect_scan_kernels": 6,
                "sort_shift_kernels": 0,
                "float64_kernels": 0,
            }
        ],
    }


def _make_jsonl_rows(
    suites: list[str],
    *,
    fi_ratio: float = 15.0,
    bad_parity_workload: str | None = None,
) -> list[dict]:
    specs = stg_fi.build_3lane_workload_specs(suites)
    rows: list[dict] = []
    for spec in specs:
        wl = spec["workload"]
        for r_idx in (0, 1):
            for lane, ms in (("clang", 10.0), ("leanqbe", 9.0), ("fastinterp", 10.0 * fi_ratio)):
                parity_ok = not (bad_parity_workload == wl and lane == "fastinterp")
                chk = "rc=999" if (not parity_ok) else "rc=20"
                rows.append({
                    "arch": "x86_64",
                    "suite": spec["suite"],
                    "workload": wl,
                    "kind": spec["kind"],
                    "lane": lane,
                    "round": 0,
                    "slot": r_idx,
                    "rep": r_idx,
                    "cpu": 0,
                    "exit_code": 0,
                    "timed_out": False,
                    "bench_rc": 20 if parity_ok else 999,
                    "has_bench_rc": True,
                    "verdict": "OK",
                    "checksum": chk,
                    "wall_ms": ms + 1.0,
                    "internal_ms": ms,
                    "has_internal_ms": True,
                    "init_ms": 0.1 if lane == "fastinterp" else -1.0,
                    "has_init_ms": lane == "fastinterp",
                    "parity_ok": parity_ok,
                })
    return rows


class TestCheckFiRawGate(unittest.TestCase):
    def test_timeout_validation_and_gdb_ban(self) -> None:
        self.assertEqual(gate.validate_timeout_s(180), 180)
        self.assertEqual(gate.validate_timeout_s(1), 1)
        for bad in (0, -5, 181, 300):
            with self.assertRaises(ValueError):
                gate.validate_timeout_s(bad)
        gate.assert_no_gdb_in_cmd(["/tmp/bin/fi_suite_runner", "--timeout", "180"])
        for bad_cmd in (["gdb", "-ex", "run"], ["/usr/bin/gdb", "--batch"]):
            with self.assertRaises(RuntimeError):
                gate.assert_no_gdb_in_cmd(bad_cmd)

    def test_manifest_raw_invariants(self) -> None:
        manifest = _make_manifest()
        with tempfile.TemporaryDirectory() as td:
            wdir = pathlib.Path(td)
            res = gate.evaluate_raw_manifest(manifest, arch="x86_64", suites=list(ana.SUITE_ORDER), work_dir=wdir)
            self.assertTrue(res["ok"], res["failures"])
            self.assertEqual(res["workload_count"], 29)
            self.assertEqual(res["static_total_kernels"], 50)

            bad_opt_manifest = _make_manifest()
            bad_opt_manifest["opt_pack64_c_invoked"] = True
            res_bad = gate.evaluate_raw_manifest(bad_opt_manifest, arch="x86_64", suites=list(ana.SUITE_ORDER))
            self.assertFalse(res_bad["ok"])

            bad_src_manifest = _make_manifest()
            bad_src_manifest["pack64_vm_codegen"]["pack64_vm_c_src"] = "/tmp/Pack64VM.opt.c"
            res_bad_src = gate.evaluate_raw_manifest(bad_src_manifest, arch="x86_64", suites=list(ana.SUITE_ORDER))
            self.assertFalse(res_bad_src["ok"])

            opt_dir = wdir / "fi_vm_obj_x86_64_raw_auto"
            opt_dir.mkdir(parents=True)
            (opt_dir / "Pack64VM.opt.c").write_text("/* forbidden */", encoding="utf-8")
            res_opt_file = gate.evaluate_raw_manifest(
                manifest, arch="x86_64", suites=list(ana.SUITE_ORDER), work_dir=wdir
            )
            self.assertFalse(res_opt_file["ok"])

    def test_parity_and_gm_regression_gates(self) -> None:
        suites = list(ana.SUITE_ORDER)
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "ok.jsonl"
            p.write_text("\n".join(json.dumps(r) for r in _make_jsonl_rows(suites, fi_ratio=16.0)) + "\n")
            s_int = stg_fi.summarize_3lane_jsonl(p, metric="internal")
            s_wall = stg_fi.summarize_3lane_jsonl(p, metric="wall")
            base_gm, base_src = gate.resolve_baseline_gm(suites)
            par, reg = gate.evaluate_parity_and_regression(
                s_int,
                s_wall,
                expected_workloads=29,
                baseline_gm=base_gm,
                baseline_source=base_src,
                max_regression_pct=10.0,
                max_gm_ratio=None,
                max_workload_ratio=60.0,
            )
            self.assertTrue(par["ok"], par["failures"])
            self.assertEqual(par["passed_workloads"], 29)
            self.assertTrue(reg["ok"], reg["failures"])
            self.assertAlmostEqual(reg["actual_gm"], 16.0, places=3)

            # Fail on regression > max_regression_pct
            p_slow = pathlib.Path(td) / "slow.jsonl"
            p_slow.write_text("\n".join(json.dumps(r) for r in _make_jsonl_rows(suites, fi_ratio=25.0)) + "\n")
            s_slow_int = stg_fi.summarize_3lane_jsonl(p_slow, metric="internal")
            s_slow_wall = stg_fi.summarize_3lane_jsonl(p_slow, metric="wall")
            _, reg_fail = gate.evaluate_parity_and_regression(
                s_slow_int,
                s_slow_wall,
                expected_workloads=29,
                baseline_gm=base_gm,
                baseline_source=base_src,
                max_regression_pct=10.0,
                max_gm_ratio=None,
                max_workload_ratio=60.0,
            )
            self.assertFalse(reg_fail["ok"])

            # Fail on single workload ratio > 60x cap
            p_cap = pathlib.Path(td) / "cap.jsonl"
            p_cap.write_text("\n".join(json.dumps(r) for r in _make_jsonl_rows(suites, fi_ratio=65.0)) + "\n")
            s_cap_int = stg_fi.summarize_3lane_jsonl(p_cap, metric="internal")
            s_cap_wall = stg_fi.summarize_3lane_jsonl(p_cap, metric="wall")
            _, reg_cap = gate.evaluate_parity_and_regression(
                s_cap_int,
                s_cap_wall,
                expected_workloads=29,
                baseline_gm=100.0,
                baseline_source="cli",
                max_regression_pct=10.0,
                max_gm_ratio=None,
                max_workload_ratio=60.0,
            )
            self.assertFalse(reg_cap["ok"])

            # Fail on single parity mismatch
            p_par = pathlib.Path(td) / "bad_parity.jsonl"
            p_par.write_text(
                "\n".join(
                    json.dumps(r)
                    for r in _make_jsonl_rows(suites, fi_ratio=16.0, bad_parity_workload="lrat_chain")
                )
                + "\n"
            )
            s_par = stg_fi.summarize_3lane_jsonl(p_par, metric="internal")
            par_fail, _ = gate.evaluate_parity_and_regression(
                s_par,
                s_wall,
                expected_workloads=29,
                baseline_gm=base_gm,
                baseline_source=base_src,
                max_regression_pct=10.0,
                max_gm_ratio=None,
                max_workload_ratio=60.0,
            )
            self.assertFalse(par_fail["ok"])
            self.assertEqual(par_fail["passed_workloads"], 28)

    def test_baseline_json_resolution(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bp = pathlib.Path(td) / "base.json"
            bp.write_text(
                json.dumps({
                    "summary_internal": {"overall": {"geomean_8suite_fi_vs_clang": 17.43}},
                    "summary_wall": {"overall": {"geomean_8suite_fi_vs_clang": 14.10}},
                }),
                encoding="utf-8",
            )
            gm_int, _ = gate.resolve_baseline_gm(["Collatz"], baseline_json=bp, metric="internal")
            gm_wall, _ = gate.resolve_baseline_gm(["Collatz"], baseline_json=bp, metric="wall")
            self.assertAlmostEqual(gm_int, 17.43)
            self.assertAlmostEqual(gm_wall, 14.10)

    def test_probe_parsing_kernel_coverage_and_cow_clone_gate(self) -> None:
        manifest = _make_manifest()
        cases = gate.build_probe_cases(manifest)
        self.assertEqual(
            [c["name"] for c in cases],
            [
                "collatz_sweep",
                "uf_call",
                "lrat_iters1",
                "lrat_iters5",
                "bignum_divmod_64_32",
                "cec_iters1",
                "arisca_iters1",
                "bv_iters1",
                "kissat_iters1",
            ],
        )

        counts = gate.parse_probe_counts(
            "noisy stdout\nFI_PROBE_COUNTS copy_nonlinear=1 copy_sarray=1 stepPackLimbStd=70050 "
            "execStd=70050 execMem=2 execScan=28035 execLeb128=26006 execIndirectScan=16007 stepPackCold=1\n"
        )
        self.assertEqual(counts["copy_nonlinear"], 1)
        self.assertEqual(counts["execStd"], 70050)

        subset_manifest = _make_manifest(["Collatz", "LRAT", "UnionFind", "BigNum", "Cec"])
        sub_cases = gate.build_probe_cases(subset_manifest)
        ok_outputs = {
            "collatz_sweep": {"returncode": 0, "counts": {"copy_nonlinear": 0, "execStd": 0}},
            "uf_call": {"returncode": 0, "counts": {"copy_nonlinear": 1, "execStd": 0}},
            "lrat_iters1": {
                "returncode": 0,
                "counts": {
                    "copy_nonlinear": 1,
                    "execStd": 70050,
                    "execMem": 2,
                    "execScan": 28035,
                    "execLeb128": 26006,
                    "execIndirectScan": 16007,
                },
            },
            "lrat_iters5": {
                "returncode": 0,
                "counts": {"copy_nonlinear": 5, "execStd": 350250},
            },
            "bignum_divmod_64_32": {
                "returncode": 0,
                "counts": {"copy_nonlinear": 100, "execStd": 400, "execMem": 400},
            },
            "cec_iters1": {
                "returncode": 0,
                "counts": {
                    "copy_nonlinear": 1,
                    "execStd": 598874,
                    "execMem": 106612,
                    "execScan": 6933,
                    "execMemBit": 1113,
                    "execIndirectScan": 433157,
                    "execSortShift": 2820,
                },
            },
        }
        res_ok = gate.evaluate_probe_results(ok_outputs, sub_cases, max_cow_clones_per_call=1.0)
        self.assertTrue(res_ok["ok"], res_ok["failures"])
        self.assertEqual(res_ok["cow_clone_checks"]["lrat_iters5_minus_1_per_iter"], 1.0)

        # Simulate non-linear v_mem/v_hi COW clone regression
        bad_cow = json.loads(json.dumps(ok_outputs))
        bad_cow["lrat_iters5"]["counts"]["copy_nonlinear"] = 5001
        res_cow = gate.evaluate_probe_results(bad_cow, sub_cases, max_cow_clones_per_call=1.0)
        self.assertFalse(res_cow["ok"])

        # Simulate zero kernel dispatch regression
        bad_kern = json.loads(json.dumps(ok_outputs))
        bad_kern["lrat_iters1"]["counts"]["execIndirectScan"] = 0
        res_kern = gate.evaluate_probe_results(bad_kern, sub_cases, max_cow_clones_per_call=1.0)
        self.assertFalse(res_kern["ok"])

    def test_markdown_report_formatting(self) -> None:
        suites = ["Collatz", "LRAT"]
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "mini.jsonl"
            p.write_text("\n".join(json.dumps(r) for r in _make_jsonl_rows(suites, fi_ratio=12.0)) + "\n")
            s_int = stg_fi.summarize_3lane_jsonl(p, metric="internal")
            s_wall = stg_fi.summarize_3lane_jsonl(p, metric="wall")
            par, reg = gate.evaluate_parity_and_regression(
                s_int,
                s_wall,
                expected_workloads=2,
                baseline_gm=15.0,
                baseline_source="cli",
                max_regression_pct=10.0,
                max_gm_ratio=None,
                max_workload_ratio=60.0,
            )
            report = {
                "schema_version": 1,
                "gate": "FI-ROAD-0",
                "status": "PASS",
                "git_rev": "335f0b295",
                "arch": "x86_64",
                "suites": suites,
                "rounds": 1,
                "timeout_s": 180,
                "metric": "internal",
                "checks": {
                    "no_gdb_invoked": True,
                    "timeout_within_180s": True,
                    "raw_unmodified_leanc": {
                        "ok": True,
                        "runPackedLoop_text_bytes": 11360,
                        "runPackedLoop_indirect_br": 3,
                        "static_total_kernels": 50,
                    },
                    "check_pack64_vm": {"ok": True},
                    "parity": par,
                    "timing_regression": reg,
                    "kernel_coverage_and_cow": {
                        "ok": True,
                        "total_exec_fires": 70050,
                        "per_probe": {"lrat_iters1": {"copy_nonlinear": 1, "execStd": 70050}},
                    },
                },
                "summary_internal": s_int,
                "summary_wall": s_wall,
                "failures": [],
            }
            md = gate.format_gate_markdown(report)
            self.assertIn("FI-ROAD-0 Raw FastInterp Gate Report (`PASS`)", md)
            self.assertIn("`2/2` workloads OK", md)
            self.assertIn("70050", md)

    def test_stage_failure_markdown_safe(self) -> None:
        fail_report = {
            "schema_version": 1,
            "gate": "FI-ROAD-0",
            "status": "FAIL",
            "git_rev": "335f0b295",
            "arch": "x86_64",
            "suites": list(ana.SUITE_ORDER),
            "rounds": 1,
            "timeout_s": 180,
            "metric": "internal",
            "checks": {
                "no_gdb_invoked": True,
                "timeout_within_180s": True,
                "raw_unmodified_leanc": {"ok": False},
                "check_pack64_vm": {"ok": False},
                "parity": {"ok": False, "passed_workloads": 0, "total_workloads": 0},
                "timing_regression": {"ok": False, "metric": "internal"},
                "kernel_coverage_and_cow": {"ok": False, "total_exec_fires": 0, "per_probe": {}},
            },
            "summary_internal": {},
            "summary_wall": {},
            "failures": ["stage_fi_8suite_static.py failed (rc=1)"],
        }
        md = gate.format_gate_markdown(fail_report)
        self.assertIn("FI-ROAD-0 Raw FastInterp Gate Report (`FAIL`)", md)
        self.assertIn("stage_fi_8suite_static.py failed (rc=1)", md)

    def test_resolve_wrap_targets_cps_and_fallback_discovery(self) -> None:
        pfx = "lp_LeanQbe_LeanQbe_T_FastInterp_"
        cps_syms = {
            "lean_copy_sarray_nonlinear",
            "lean_copy_sarray",
            f"{pfx}stepPackLimbK___at___00spec__3___redArg",
            f"{pfx}stepPackNatDivK___at___00spec__2___redArg",
            f"{pfx}stepPackLimbStdK___at___00spec__5___redArg",
            f"{pfx}stepPackStdMemK___at___00spec__6___redArg",
            f"{pfx}stepPackStdScanK___at___00spec__8___redArg",
            f"{pfx}stepPackStdLeb128K___at___00spec__9___redArg",
            f"{pfx}stepPackStdIndLinkK___at___00spec__11___redArg",
            f"{pfx}stepPackStdIndScanK___at___00spec__12___redArg",
            f"{pfx}stepPackStdFloat64K___at___00spec__13___redArg",
            f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg",
            f"{pfx}stepPackColdInv___redArg",
            f"{pfx}execLimbKernelHiLin___redArg",
            f"{pfx}execLimbAddHi___redArg",
            f"{pfx}execMemBitKernelHi___redArg",
            f"{pfx}sortShiftCore___redArg",
            # Legacy symbols and noise that must NOT double-count or match.
            f"{pfx}stepPackLimb___redArg",
            f"{pfx}stepPackLimbStd___redArg",
            f"{pfx}stepPackCold___redArg",
            f"{pfx}execStdKernelHi___redArg",
            f"{pfx}execSortShiftHi___redArg",
            f"{pfx}stepPackStdMemK___at___00spec__6___redArg___boxed",
            f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg___lam__0",
            f"{pfx}stepPackStdScanK___at___00spec__8___redArg.llvm.1234",
        }
        targets = gate.resolve_wrap_targets(cps_syms)
        by_sym = {sym: (kind, keys) for sym, kind, keys in targets}

        self.assertIn(f"{pfx}stepPackLimbStdK___at___00spec__5___redArg", by_sym)
        self.assertEqual(
            by_sym[f"{pfx}stepPackLimbStdK___at___00spec__5___redArg"],
            ("step6", ("stepPackLimbStd", "execStd")),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdMemK___at___00spec__6___redArg"],
            ("step6", ("execMem",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdScanK___at___00spec__8___redArg"],
            ("step6", ("execScan",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdLeb128K___at___00spec__9___redArg"],
            ("step6", ("execLeb128",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdIndScanK___at___00spec__12___redArg"],
            ("step6", ("execIndirectScan",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdIndLinkK___at___00spec__11___redArg"],
            ("step6", ("execIndirectScan",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg"],
            ("step6", ("execAddMul",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackStdFloat64K___at___00spec__13___redArg"],
            ("step6", ("execFloat64",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}sortShiftCore___redArg"],
            ("sort_core", ("execSortShift",)),
        )
        self.assertEqual(
            by_sym[f"{pfx}stepPackColdInv___redArg"],
            ("step_cold", ("stepPackCold",)),
        )
        for suppressed in (
            f"{pfx}stepPackLimb___redArg",
            f"{pfx}stepPackLimbStd___redArg",
            f"{pfx}stepPackCold___redArg",
            f"{pfx}execStdKernelHi___redArg",
            f"{pfx}execSortShiftHi___redArg",
            f"{pfx}stepPackStdMemK___at___00spec__6___redArg___boxed",
            f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg___lam__0",
            f"{pfx}stepPackStdScanK___at___00spec__8___redArg.llvm.1234",
        ):
            self.assertNotIn(suppressed, by_sym)

        # Fallback non-CPS symbols are selected when CPS handlers are absent.
        legacy_syms = {
            "lean_copy_sarray_nonlinear",
            f"{pfx}stepPackLimb___redArg",
            f"{pfx}stepPackNatDiv___redArg",
            f"{pfx}stepPackLimbStd___redArg",
            f"{pfx}stepPackNatGcd___redArg",
            f"{pfx}stepPackCold___redArg",
            f"{pfx}execStdKernelHi___redArg",
            f"{pfx}execMemKernelHi___redArg",
            f"{pfx}execScanKernelHiLin___redArg",
            f"{pfx}execLeb128KernelHiLin___redArg",
            f"{pfx}execIndirectScanHi___redArg",
            f"{pfx}execSortShiftHi___redArg",
        }
        legacy_targets = gate.resolve_wrap_targets(legacy_syms)
        legacy_syms_out = {sym for sym, _, _ in legacy_targets}
        self.assertEqual(legacy_syms_out, legacy_syms)

    def test_render_probe_wrap_c_and_nonlto_probe_link_flags(self) -> None:
        pfx = "lp_LeanQbe_LeanQbe_T_FastInterp_"
        targets = gate.resolve_wrap_targets({
            "lean_copy_sarray_nonlinear",
            f"{pfx}stepPackLimbStdK___at___00spec__5___redArg",
            f"{pfx}stepPackStdMemK___at___00spec__6___redArg",
            f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg",
            f"{pfx}stepPackStdFloat64K___at___00spec__13___redArg",
            f"{pfx}sortShiftCore___redArg",
            f"{pfx}stepPackColdInv___redArg",
        })
        c_src = gate.render_probe_wrap_c(targets)
        self.assertIn(f"__wrap_{pfx}stepPackLimbStdK___at___00spec__5___redArg", c_src)
        self.assertIn("cnt_stepPackLimbStd++; cnt_execStd++;", c_src)
        self.assertIn("execAddMul=%llu", c_src)
        self.assertIn("execFloat64=%llu", c_src)
        self.assertIn("execAddMul", gate.DYNAMIC_EXEC_KEYS)
        self.assertIn("execFloat64", gate.DYNAMIC_EXEC_KEYS)

        with tempfile.TemporaryDirectory() as td:
            wdir = pathlib.Path(td)
            obj_dir = wdir / "fi_vm_obj_x86_64_raw_auto"
            obj_dir.mkdir()
            (obj_dir / "Pack64VM.o").write_bytes(b"bitcode")
            (obj_dir / "Word.o").write_bytes(b"bitcode")
            (obj_dir / "fi_pack64_rt.o").write_bytes(b"bitcode")
            pack64_c = wdir / "Pack64VM.c"
            rt_c = wdir / "fi_pack64_rt.c"
            pack64_c.write_text("/* fake */", encoding="utf-8")
            rt_c.write_text("/* fake */", encoding="utf-8")
            pack64_bin = wdir / "fi_pack64"
            pack64_bin.write_bytes(b"elf")
            probe_bin = wdir / "fi_pack64_road0_probe"

            seen_cmds: list[list[str]] = []

            def fake_run_checked(cmd: list[str], **_kwargs) -> subprocess.CompletedProcess[str]:
                seen_cmds.append(cmd)
                if "-c" in cmd and "-o" in cmd:
                    out_idx = cmd.index("-o") + 1
                    pathlib.Path(cmd[out_idx]).write_bytes(b"nonlto-elf-o")
                elif "-o" in cmd:
                    out_idx = cmd.index("-o") + 1
                    pathlib.Path(cmd[out_idx]).write_bytes(b"probe-elf")
                return subprocess.CompletedProcess(cmd, 0, "", "")

            fake_src_map = {
                "Pack64VM": (pack64_c, False),
                "fi_pack64_rt": (rt_c, True),
            }
            nm_syms = {
                "lean_copy_sarray_nonlinear",
                f"{pfx}stepPackLimbStdK___at___00spec__5___redArg",
                f"{pfx}stepPackStdScanK___at___00spec__8___redArg",
                f"{pfx}stepPackStdAddMulK___at___00spec__14___redArg",
            }
            with (
                mock.patch.object(gate, "_probe_c_source_map", return_value=fake_src_map),
                mock.patch.object(gate, "run_checked", side_effect=fake_run_checked),
                mock.patch.object(gate, "discover_pack64_symbols", return_value={"lean_copy_sarray_nonlinear"}),
                mock.patch.object(gate, "discover_defined_symbols", return_value=nm_syms),
            ):
                out_path, wrapped_keys = gate.build_wrap_probe_binary(
                    arch="x86_64",
                    pack64_bin=pack64_bin,
                    obj_dir=obj_dir,
                    out_probe_bin=probe_bin,
                )

            self.assertEqual(out_path, probe_bin)
            self.assertIn("execStd", wrapped_keys)
            self.assertIn("execScan", wrapped_keys)
            self.assertIn("execAddMul", wrapped_keys)

            compile_cmds = [c for c in seen_cmds if "-c" in c]
            self.assertEqual(len(compile_cmds), 3)  # Pack64VM.c, fi_pack64_rt.c, wrap_probe.c
            rebuilt_cmds = [c for c in compile_cmds if "fi_road0_probe_objs" in " ".join(c)]
            self.assertEqual(len(rebuilt_cmds), 2)
            for cmd in rebuilt_cmds:
                self.assertIn("-fsemantic-interposition", cmd)
                self.assertIn("-fPIC", cmd)
                self.assertNotIn("-flto=thin", cmd)
                self.assertNotIn("-fno-semantic-interposition", cmd)

            link_cmds = [c for c in seen_cmds if str(probe_bin) in c]
            self.assertEqual(len(link_cmds), 1)
            link_cmd = link_cmds[0]
            self.assertIn("-Wl,--lto-O0", link_cmd)
            self.assertIn(f"-Wl,--wrap={pfx}stepPackLimbStdK___at___00spec__5___redArg", link_cmd)
            self.assertIn(f"-Wl,--wrap={pfx}stepPackStdScanK___at___00spec__8___redArg", link_cmd)
            self.assertIn(f"-Wl,--wrap={pfx}stepPackStdAddMulK___at___00spec__14___redArg", link_cmd)
            self.assertNotIn("-flto=thin", link_cmd)
            self.assertNotIn("-fno-semantic-interposition", link_cmd)
            # Production obj_dir/*.o must remain untouched.
            self.assertEqual((obj_dir / "Pack64VM.o").read_bytes(), b"bitcode")
            self.assertEqual((obj_dir / "fi_pack64_rt.o").read_bytes(), b"bitcode")


if __name__ == "__main__":
    unittest.main()
