#!/usr/bin/env python3
"""Hermetic unit tests for 3-tier Kissat fidelity & anti-degradation CI (KISSAT-FID-CI-1)."""

from __future__ import annotations

import io
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest import mock

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import check_fidelity_sentinels as cfs  # noqa: E402
import gen_fidelity_sentinels as gfs  # noqa: E402


def _make_telem_line(path: str = "/tmp/s01.cnf", status: int = 20, ms: float = 25.0, **overrides: int) -> str:
    defaults: dict[str, int] = {
        "conflicts": 100,
        "learned_lits": 420,
        "min_removed": 85,
        "num_irred": 500,
        "num_redundant": 80,
        "num_binary": 200,
        "switched": 1,
        "search_ticks": 50000,
        "rephased": 1,
        "reductions": 1,
        "tier1": 2,
        "tier2": 6,
        "restarts": 5,
        "oom": 0,
        "fuel": 999900,
        "max_vars": 1000,
        "cur_vars": 250,
        "unassigned": 0,
        "otfs": 3,
        "eager_sub": 1,
        "probings": 2,
        "eliminations": 1,
        "elim_bound": 0,
        "hbr": 0,
        "trans": 12,
        "viv": 40,
        "subst": 250,
        "cong": 60,
        "sweep": 25,
        "bve": 800,
        "bce": 0,
        "bva": 20,
        "walks": 1,
        "fwd_sub": 15,
        "fwd_str": 4,
        "work_init_bytes": 16 << 20,
        "work_final_bytes": 16 << 20,
        "oom_retries": 0,
        "ext_cap": 131072,
        "ext_len": 1200,
        "scr_cap": 262144,
        "wcap": 524288,
        "arena_cap": 1048576,
        "decisions": 310,
        "bigbig": 0,
        "backbone_comps": 2,
    }
    defaults.update(overrides)
    kvs = "\t".join(f"{k}={v}" for k, v in defaults.items())
    return f"{path}\t{status}\t{ms:.3f}\t{kvs}"


class TestSentinelGenerationAndSizeGuards(unittest.TestCase):
    def test_checked_in_golden_and_tier2_manifest_size_and_schema(self) -> None:
        self.assertTrue(cfs.DEFAULT_GOLDEN_PATH.is_file())
        self.assertTrue(cfs.DEFAULT_TIER2_MANIFEST.is_file())

        golden_bytes = cfs.DEFAULT_GOLDEN_PATH.read_bytes()
        manifest_bytes = cfs.DEFAULT_TIER2_MANIFEST.read_bytes()
        self.assertLess(len(golden_bytes), 25 * 1024)
        self.assertLess(len(manifest_bytes), 12 * 1024)
        self.assertLess(len(golden_bytes), 100 * 1024)
        self.assertLess(len(manifest_bytes), 100 * 1024)

        golden = json.loads(golden_bytes.decode("utf-8"))
        self.assertEqual(golden["schema_version"], 1)
        self.assertEqual(golden["kissat_ref_version"], "4.0.4")
        self.assertEqual(golden["generator_sha256"], gfs.generator_sha256())
        self.assertEqual(len(golden["sentinels"]), 22)
        for idx in range(1, 23):
            sid = f"s{idx:02d}"
            self.assertIn(sid, golden["sentinels"])
            for k in cfs.GOLDEN_EXACT_KEYS:
                self.assertIn(k, golden["sentinels"][sid]["telem"])

        tier2 = json.loads(manifest_bytes.decode("utf-8"))
        self.assertEqual(tier2["schema_version"], 1)
        self.assertEqual(tier2["total_cnfs"], 72)
        self.assertEqual(len(tier2["cnfs"]), 72)
        self.assertEqual(len({c["id"] for c in tier2["cnfs"]}), 72)
        canaries = [c for c in tier2["cnfs"] if c["is_canary"]]
        strat = [c for c in tier2["cnfs"] if not c["is_canary"]]
        self.assertEqual(len(canaries), 20)
        self.assertEqual(len(strat), 52)
        self.assertEqual(
            {c["rc_tag"] for c in canaries},
            {"RC-1", "RC-2", "RC-3", "RC-4", "RC-5"},
        )

        # Ensure zero .cnf blobs are tracked under bench/kissat/.
        self.assertEqual(list(HERE.glob("*.cnf")), [])

    def test_deterministic_sentinel_generation_and_cache_hit(self) -> None:
        with tempfile.TemporaryDirectory() as td1, tempfile.TemporaryDirectory() as td2:
            p1, p2 = Path(td1), Path(td2)
            m1 = gfs.generate_sentinels(p1, only={"s01", "s03", "s19"}, use_cache=False)
            m2 = gfs.generate_sentinels(p2, only={"s01", "s03", "s19"}, use_cache=False)
            self.assertEqual(m1["total_sentinels"], 3)
            for s1, s2 in zip(m1["sentinels"], m2["sentinels"]):
                b1 = (p1 / s1["file"]).read_bytes()
                b2 = (p2 / s2["file"]).read_bytes()
                self.assertEqual(b1, b2, s1["id"])
                if s1["id"] == "s19":
                    self.assertLessEqual(len(b1), 16384)


class TestTelemetryParserAndFaultInjection(unittest.TestCase):
    def test_47_key_telemetry_parser_and_c1_parser(self) -> None:
        self.assertEqual(len(cfs.FULL_INT_TELEM_KEYS), 47)
        line = _make_telem_line("/tmp/s15.cnf", status=20, ms=80.0, bve=2000, bigbig=1)
        rec = cfs.parse_bench_main_telemetry(line)
        for k in cfs.FULL_INT_TELEM_KEYS:
            self.assertIn(k, rec)
            self.assertIsInstance(rec[k], int)
        self.assertEqual(rec["inproc_aborts"], 0)
        self.assertAlmostEqual(rec["ms_per_1k_bve"], 40.0)
        self.assertEqual(rec["bigbig"], 1)

        bad_line = "\t".join(_make_telem_line().split("\t")[:-3])
        with self.assertRaises(ValueError):
            cfs.parse_bench_main_telemetry(bad_line)

        c1_out = (
            "c conflicts: 100\n"
            "c decisions: 310\n"
            "c search_ticks: 50000\n"
            "c sweep_equivalences: 15\n"
            "c sweep_units: 10\n"
            "c eliminated: 800\n"
            "c factored: 20\n"
        )
        c1_rec = cfs.parse_c1_stats(c1_out, 20, 30.0, "s15.cnf")
        self.assertEqual(c1_rec["status"], 20)
        self.assertEqual(c1_rec["sweep"], 25)
        self.assertEqual(c1_rec["bve"], 800)
        self.assertEqual(c1_rec["bva"], 20)

    def test_rc1_to_rc5_fault_injections_fail_loudly(self) -> None:
        base_telem = cfs.parse_bench_main_telemetry(_make_telem_line())
        golden_entry = {
            "name": "synthetic",
            "ref_ms": 25.0,
            "telem": {k: int(base_telem[k]) for k in cfs.GOLDEN_EXACT_KEYS},
        }

        # Clean baseline passes with zero errors.
        spec_clean = {"id": "s08", "expected_status": 20, "min_counters": {"bve": 50}}
        self.assertEqual(
            cfs.evaluate_tier1_sentinel(spec_clean, dict(base_telem), golden_entry=golden_entry),
            [],
        )

        # RC-1a: silent zero-scratch abort (ext_cap = 0 / scr_cap = 0).
        t_zero_scr = cfs.parse_bench_main_telemetry(_make_telem_line(ext_cap=0, scr_cap=0))
        errs_scr = cfs.evaluate_tier1_sentinel(spec_clean, t_zero_scr, golden_entry=golden_entry)
        self.assertTrue(any("silent inprocessing abort" in e for e in errs_scr), errs_scr)

        # RC-1b: work_sizing.h 64 MiB initial workspace cap on >=6 MB CNF (s20).
        spec_s20 = {
            "id": "s20",
            "expected_status": 20,
            "min_work_init_mb": 256,
            "bytes": 6_300_000,
            "min_cnf_bytes": 6_000_000,
        }
        t_64m = cfs.parse_bench_main_telemetry(
            _make_telem_line(work_init_bytes=64 << 20, work_final_bytes=64 << 20)
        )
        errs_64m = cfs.evaluate_tier1_sentinel(spec_s20, t_64m, golden_entry=golden_entry)
        self.assertTrue(any("RC-1 workspace cap regression" in e for e in errs_64m), errs_64m)

        # RC-1c: silent OOM swallowing (oom_retries == 0 on forced-4MiB s21/s22, or bve drop vs unretried).
        spec_s22 = {
            "id": "s22",
            "expected_status": 20,
            "require_oom_retries": 1,
            "min_work_final_mb": 16,
        }
        t_swallow = cfs.parse_bench_main_telemetry(
            _make_telem_line(work_init_bytes=4 << 20, work_final_bytes=4 << 20, oom_retries=0, bve=10)
        )
        errs_oom = cfs.evaluate_tier1_sentinel(
            spec_s22, t_swallow, unretried_telem=base_telem
        )
        self.assertTrue(any("silent OOM swallowing" in e for e in errs_oom), errs_oom)
        self.assertTrue(any("forced-OOM retry diverged" in e for e in errs_oom), errs_oom)

        # RC-2 / C14/UPBUG-1: bigbig == 1 on ~25%-binary >100k-clause sentinel s13 (0.99% bug regression),
        # plus intentional live-C1 counter divergence allowance while still enforcing C0/C1 status parity.
        spec_s13 = {
            "id": "s13",
            "expected_status": 20,
            "require_bigbig": 0,
            "allow_c1_divergence": "C14/UPBUG-1",
        }
        t_buggy_099 = cfs.parse_bench_main_telemetry(_make_telem_line(bigbig=1))
        errs_rc2 = cfs.evaluate_tier1_sentinel(spec_s13, t_buggy_099)
        self.assertTrue(any("RC-2 99.0% vs 0.99%" in e for e in errs_rc2), errs_rc2)
        c1_diverged = dict(base_telem, conflicts=1154, decisions=57099)
        self.assertEqual(
            cfs.evaluate_tier1_sentinel(
                spec_s13, dict(base_telem), golden_entry=golden_entry, c1_telem=c1_diverged
            ),
            [],
        )
        errs_c1_status = cfs.evaluate_tier1_sentinel(
            spec_s13, dict(base_telem), golden_entry=golden_entry, c1_telem=dict(c1_diverged, status=10)
        )
        self.assertTrue(any("live C0 vs C1 status mismatch" in e for e in errs_c1_status), errs_c1_status)

        # RC-3: Transitive tick-budget probe order mismatch (`trans` / `search_ticks` divergence).
        spec_s14 = {"id": "s14", "expected_status": 20, "min_counters": {"trans": 1}}
        t_rc3 = cfs.parse_bench_main_telemetry(_make_telem_line(trans=7))
        errs_rc3 = cfs.evaluate_tier1_sentinel(spec_s14, t_rc3, golden_entry=golden_entry)
        self.assertTrue(any("trans(got=7,golden=12)" in e for e in errs_rc3), errs_rc3)

        # RC-4: O(occ) BVE watch scan blowup (`ms_per_1k_bve` ceiling exceeded).
        spec_s15 = {
            "id": "s15",
            "expected_status": 20,
            "min_counters": {"bve": 500},
            "max_ms_per_1k_bve": 240.0,
        }
        t_rc4 = cfs.parse_bench_main_telemetry(_make_telem_line(ms=650.0, bve=1000))
        errs_rc4 = cfs.evaluate_tier1_sentinel(spec_s15, t_rc4)
        self.assertTrue(any("RC-4 O(occ) BVE" in e for e in errs_rc4), errs_rc4)

        # RC-5: Fresh BVA variable VSIDS heap tie-break divergence (`conflicts`/`decisions` vs golden & C1).
        spec_s16 = {"id": "s16", "expected_status": 20, "min_counters": {"bva": 5, "switched": 1}}
        t_rc5 = cfs.parse_bench_main_telemetry(_make_telem_line(conflicts=142, decisions=388))
        errs_rc5 = cfs.evaluate_tier1_sentinel(
            spec_s16, t_rc5, golden_entry=golden_entry, c1_telem=base_telem
        )
        self.assertTrue(any("conflicts(got=142,golden=100)" in e for e in errs_rc5), errs_rc5)
        self.assertTrue(any("live C0 vs C1 parity mismatch" in e for e in errs_rc5), errs_rc5)


class TestTier1TimingRetryAndScale(unittest.TestCase):
    def _setup_tier1_fixture(self, td: Path, spec: dict[str, object], base_telem: dict[str, object]) -> tuple[Path, dict[str, object]]:
        (td / "s15.cnf").write_text("p cnf 1 1\n1 0\n", encoding="utf-8")
        gen_sha = "0" * 64
        manifest = {
            "generator_sha256": gen_sha,
            "sentinels": [spec],
        }
        golden_path = td / "golden.json"
        golden_doc = {
            "schema_version": 1,
            "kissat_ref_version": "4.0.4",
            "generator_sha256": gen_sha,
            "sentinels": {
                spec["id"]: {
                    "name": spec["name"],
                    "ref_ms": 260.0,
                    "telem": {k: int(base_telem[k]) for k in cfs.GOLDEN_EXACT_KEYS},
                }
            },
        }
        golden_path.write_text(cfs.format_golden_json(golden_doc), encoding="utf-8")
        return golden_path, manifest

    def test_split_errors_and_timing_scale_validation(self) -> None:
        base_telem = cfs.parse_bench_main_telemetry(
            _make_telem_line("/tmp/s15.cnf", status=20, ms=200.0, bve=2000)
        )
        golden_entry = {
            "name": "s15_bve_high_fanout_gates",
            "ref_ms": 260.0,
            "telem": {k: int(base_telem[k]) for k in cfs.GOLDEN_EXACT_KEYS},
        }
        spec = {
            "id": "s15",
            "name": "s15_bve_high_fanout_gates",
            "expected_status": 20,
            "max_ms_per_1k_bve": 240.0,
        }
        # Timing-only spike: ms_per_1k_bve = 280.0 (> 240.0), deterministic counters match.
        t_spike = cfs.parse_bench_main_telemetry(
            _make_telem_line("/tmp/s15.cnf", status=20, ms=560.0, bve=2000)
        )
        det_errs, time_errs = cfs.evaluate_tier1_sentinel_split(
            spec, t_spike, golden_entry=golden_entry, timing_scale=1.0
        )
        self.assertEqual(det_errs, [])
        self.assertEqual(len(time_errs), 1)
        self.assertIn("ms_per_1k_bve=280.0 > ceiling 240.0", time_errs[0])

        # With KISSAT_FID_TIMING_SCALE=1.5, ceiling becomes 360.0 and passes.
        with mock.patch.dict(os.environ, {"KISSAT_FID_TIMING_SCALE": "1.5"}):
            det_scaled, time_scaled = cfs.evaluate_tier1_sentinel_split(
                spec, t_spike, golden_entry=golden_entry
            )
        self.assertEqual(det_scaled, [])
        self.assertEqual(time_scaled, [])

        for bad_scale in ("0.5", "0", "-1", "nan", "inf", "nope"):
            with mock.patch.dict(os.environ, {"KISSAT_FID_TIMING_SCALE": bad_scale}):
                with self.assertRaises(ValueError):
                    cfs.resolve_timing_scale()

    def test_deterministic_fail_does_not_retry(self) -> None:
        base_telem = cfs.parse_bench_main_telemetry(
            _make_telem_line("/tmp/s15.cnf", status=20, ms=560.0, bve=2000)
        )
        spec = {
            "id": "s15",
            "name": "s15_bve_high_fanout_gates",
            "file": "s15.cnf",
            "expected_status": 20,
            "max_ms_per_1k_bve": 240.0,
        }
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            golden_path, manifest = self._setup_tier1_fixture(td, spec, base_telem)
            # Divergent conflicts (deterministic) + timing spike -> must NOT retry.
            t_bad = cfs.parse_bench_main_telemetry(
                _make_telem_line("/tmp/s15.cnf", status=20, ms=560.0, bve=2000, conflicts=999)
            )
            calls: list[threading.Thread] = []

            def _fake_cand(*_args: object, **_kwargs: object) -> dict[str, object]:
                calls.append(threading.current_thread())
                return dict(t_bad)

            with (
                mock.patch.dict(os.environ, {"KISSAT_FID_TIMING_SCALE": "1.0"}),
                mock.patch.object(cfs.gfs, "default_cache_dir", return_value=td),
                mock.patch.object(cfs.gfs, "generate_sentinels", return_value=manifest),
                mock.patch.object(cfs, "_run_cand_once", side_effect=_fake_cand),
            ):
                rc, report, _md = cfs.run_tier1(
                    cand_bin="/bin/true",
                    c1_bin=None,
                    hermetic=True,
                    asan_smoke=False,
                    update_golden=False,
                    golden_path=golden_path,
                    jobs=2,
                    timeout_s=5.0,
                )
            self.assertEqual(rc, 1)
            self.assertEqual(len(calls), 1)
            self.assertFalse(report["sentinels"][0]["retried"])
            self.assertEqual(report["retry_notes"], [])

    def test_timing_only_fail_retries_once_sequentially_and_passes(self) -> None:
        base_telem = cfs.parse_bench_main_telemetry(
            _make_telem_line("/tmp/s15.cnf", status=20, ms=240.0, bve=2000)
        )
        spec = {
            "id": "s15",
            "name": "s15_bve_high_fanout_gates",
            "file": "s15.cnf",
            "expected_status": 20,
            "max_ms_per_1k_bve": 240.0,
        }
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            golden_path, manifest = self._setup_tier1_fixture(td, spec, base_telem)
            t_spike = cfs.parse_bench_main_telemetry(
                _make_telem_line("/tmp/s15.cnf", status=20, ms=560.0, bve=2000)
            )
            t_clean = cfs.parse_bench_main_telemetry(
                _make_telem_line("/tmp/s15.cnf", status=20, ms=240.0, bve=2000)
            )
            call_threads: list[threading.Thread] = []

            def _fake_cand(*_args: object, **_kwargs: object) -> dict[str, object]:
                call_threads.append(threading.current_thread())
                return dict(t_spike if len(call_threads) == 1 else t_clean)

            stderr_buf = io.StringIO()
            with (
                mock.patch.dict(os.environ, {"KISSAT_FID_TIMING_SCALE": "1.0"}),
                mock.patch.object(cfs.gfs, "default_cache_dir", return_value=td),
                mock.patch.object(cfs.gfs, "generate_sentinels", return_value=manifest),
                mock.patch.object(cfs, "_run_cand_once", side_effect=_fake_cand),
                mock.patch.object(sys, "stderr", stderr_buf),
            ):
                rc, report, md = cfs.run_tier1(
                    cand_bin="/bin/true",
                    c1_bin=None,
                    hermetic=True,
                    asan_smoke=False,
                    update_golden=False,
                    golden_path=golden_path,
                    jobs=4,
                    timeout_s=5.0,
                )
            self.assertEqual(rc, 0, report["errors"])
            self.assertEqual(len(call_threads), 2)
            # Initial run happened on worker thread; retry ran sequentially on main thread.
            self.assertIsNot(call_threads[0], threading.main_thread())
            self.assertIs(call_threads[1], threading.main_thread())
            self.assertTrue(report["sentinels"][0]["retried"])
            self.assertTrue(report["sentinels"][0]["ok"])
            self.assertEqual(len(report["retry_notes"]), 1)
            self.assertIn("[retry-ok]", report["retry_notes"][0])
            self.assertIn("[retry-ok]", md)
            self.assertIn("[retry-ok]", stderr_buf.getvalue())

    def test_timing_fail_twice_fails_gate_after_single_retry(self) -> None:
        base_telem = cfs.parse_bench_main_telemetry(
            _make_telem_line("/tmp/s15.cnf", status=20, ms=240.0, bve=2000)
        )
        spec = {
            "id": "s15",
            "name": "s15_bve_high_fanout_gates",
            "file": "s15.cnf",
            "expected_status": 20,
            "max_ms_per_1k_bve": 240.0,
        }
        with tempfile.TemporaryDirectory() as td_str:
            td = Path(td_str)
            golden_path, manifest = self._setup_tier1_fixture(td, spec, base_telem)
            t_spike = cfs.parse_bench_main_telemetry(
                _make_telem_line("/tmp/s15.cnf", status=20, ms=560.0, bve=2000)
            )
            calls: list[int] = []

            def _fake_cand(*_args: object, **_kwargs: object) -> dict[str, object]:
                calls.append(1)
                return dict(t_spike)

            with (
                mock.patch.dict(os.environ, {"KISSAT_FID_TIMING_SCALE": "1.0"}),
                mock.patch.object(cfs.gfs, "default_cache_dir", return_value=td),
                mock.patch.object(cfs.gfs, "generate_sentinels", return_value=manifest),
                mock.patch.object(cfs, "_run_cand_once", side_effect=_fake_cand),
            ):
                rc, report, _md = cfs.run_tier1(
                    cand_bin="/bin/true",
                    c1_bin=None,
                    hermetic=True,
                    asan_smoke=False,
                    update_golden=False,
                    golden_path=golden_path,
                    jobs=4,
                    timeout_s=5.0,
                )
            self.assertEqual(rc, 1)
            self.assertEqual(len(calls), 2)
            self.assertTrue(report["sentinels"][0]["retried"])
            self.assertFalse(report["sentinels"][0]["ok"])
            self.assertEqual(report["retry_notes"], [])
            self.assertTrue(any("ms_per_1k_bve=280.0 > ceiling 240.0" in e for e in report["errors"]))


class TestTier2AlertsAndTier3ReleaseGates(unittest.TestCase):
    def test_tier2_bucket_alert_canary_loss_and_lockstep_escalation(self) -> None:
        manifest_cnfs = [
            {"id": "c_fast", "bucket": "<0.5s", "is_canary": False, "verdict": "unsat"},
            {"id": "c_slow", "bucket": "2-5s", "is_canary": False, "verdict": "sat"},
            {"id": "c_canary", "bucket": "5-15s", "is_canary": True, "verdict": "sat"},
        ]
        cand_rows = {
            "c_fast": {"status": 20, "ms": 100.0, "conflicts": 50, "search_ticks": 900, "inproc_aborts": 0, "cnf_path": "/tmp/c_fast.cnf"},
            "c_slow": {"status": 10, "ms": 4200.0, "conflicts": 900, "search_ticks": 8500, "inproc_aborts": 0, "cnf_path": "/tmp/c_slow.cnf"},
            "c_canary": {"status": -1, "ms": 20000.0, "timed_out": True, "inproc_aborts": 0, "cnf_path": "/tmp/c_canary.cnf"},
        }
        c1_rows = {
            "c_fast": {"status": 20, "ms": 100.0, "conflicts": 50, "search_ticks": 900},
            "c_slow": {"status": 10, "ms": 3000.0, "conflicts": 800, "search_ticks": 7000},
            "c_canary": {"status": 10, "ms": 6000.0, "conflicts": 1200, "search_ticks": 15000},
        }
        ev = cfs.evaluate_tier2_results(manifest_cnfs, cand_rows, c1_rows, ratio_alert=1.05)
        self.assertTrue(any("historical canary" in e for e in ev["hard_errors"]), ev["hard_errors"])
        self.assertTrue(any("bucket 2-5s" in a for a in ev["ratio_alerts"]), ev["ratio_alerts"])
        self.assertEqual([d["id"] for d in ev["top_diverged"]], ["c_canary", "c_slow"])

        mock_proc = subprocess.CompletedProcess(args=[], returncode=0, stdout="ok", stderr="")
        def _fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            out_idx = cmd.index("--out-json") + 1
            Path(cmd[out_idx]).write_text(
                json.dumps({
                    "results": [{
                        "cnf": "c_slow.cnf",
                        "lockstep": False,
                        "root_cause_class": "PROBE_END_MISMATCH(h_heap)",
                        "first_div_seq": 11063,
                        "ev": "PROBE_END",
                        "cfl": 3312,
                        "ticks": 1829010,
                        "diff_fields": ["h_heap"],
                    }]
                }),
                encoding="utf-8",
            )
            return mock_proc

        with mock.patch.object(cfs.subprocess, "run", side_effect=_fake_run) as m_run:
            escs = cfs._invoke_lockstep_escalation(ev["top_diverged"])
            self.assertEqual(m_run.call_count, 1)
            called_cmd = m_run.call_args[0][0]
            self.assertIn("--cnf", called_cmd)
            self.assertEqual(len(escs), 1)
            self.assertEqual(escs[0]["root_cause_class"], "PROBE_END_MISMATCH(h_heap)")
            self.assertEqual(escs[0]["first_div_seq"], 11063)

    def test_tier3_survival_gate_pass_and_fail_and_ratchet(self) -> None:
        header = (
            "# leanqbe-dual-arch-survival v1\n"
            "# run_tag: test_run\n"
            "# commit: abcdef01\n"
            "# timeout_s: 30\n"
            "id,suite,verdict,x64_c1_ms,x64_c0direct_ms,x64_c4_ms,arm64_c1_ms,arm64_c0direct_ms,arm64_c4_ms\n"
        )
        clean_rows = [
            "i1,Suite A,unsat,200,198,200,220,210,222",
            "i2,Suite A,sat,1200,1190,1205,1300,1240,1310",
            "i3,Suite A,unsat,3500,3480,3510,3600,3450,3620",
            "i4,Suite A,sat,9000,8950,9020,9500,9100,9600",
            "i5,Suite A,unsat,20000,19800,19950,21000,20100,21200",
        ]
        with tempfile.TemporaryDirectory() as td:
            p_clean = Path(td) / "clean.csv.xz"
            p_bad = Path(td) / "bad.csv.xz"
            p_clean.write_bytes(lzma.compress((header + "\n".join(clean_rows) + "\n").encode("utf-8")))

            res_ok = cfs.evaluate_tier3_survival(p_clean)
            self.assertTrue(res_ok["ok"], res_ok["errors"])

            bad_csv = (
                header
                + "i1,Suite A,unsat,200,,,220,210,222\n"
                + "\n".join(clean_rows[1:])
                + "\n"
            )
            p_bad.write_bytes(lzma.compress(bad_csv.encode("utf-8")))
            res_bad = cfs.evaluate_tier3_survival(p_bad, prev_survival_path=p_clean)
            self.assertFalse(res_bad["ok"])
            joined = "\n".join(res_bad["errors"])
            self.assertIn("x64 [<0.5s]: C1-only=1 > 0", joined)
            self.assertIn("historical <5s->TO regression", joined)


if __name__ == "__main__":
    unittest.main()
