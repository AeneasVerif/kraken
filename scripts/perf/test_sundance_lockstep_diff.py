#!/usr/bin/env python3
"""Unit and live 3-lane integration tests for `scripts/perf/sundance_lockstep_diff.py`."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import sys
import tempfile
import time
import unittest

sys.dont_write_bytecode = True

THIS_DIR = pathlib.Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import sundance_lockstep_diff as sld  # noqa: E402


def _has_cached_lockstep_bins() -> bool:
    fp = sld._sundance_source_fingerprint(ROOT)
    bin_dir = sld.DEFAULT_CACHE_DIR.resolve() / f"build_{fp}" / "bin"
    return all(
        (bin_dir / f"sundance_lockstep_{lane}").is_file()
        for lane in ("c0", "asan", "qbe_x64")
    )


def _live_lockstep_enabled() -> bool:
    if os.environ.get("RUN_SUNDANCE_LOCKSTEP_E2E") == "0":
        return False
    if os.environ.get("RUN_SUNDANCE_LOCKSTEP_E2E") == "1":
        return True
    return _has_cached_lockstep_bins()


def _build_chain_lines(events: list[tuple[str, int, int, int, int]]) -> list[str]:
    """Synthesize chained `SUN1` trace lines using exact FNV-1a 64-bit chaining."""
    h_run = sld.FNV64_OFFSET_BASIS
    lines: list[str] = []
    for idx, (ev, rc, a0, a1, h_pay) in enumerate(events, start=1):
        h_run = sld.fnv1a_64_bytes(ev.encode("utf-8"), h_run)
        h_run = sld.fnv1a_64_u64(rc, h_run)
        h_run = sld.fnv1a_64_u64(a0, h_run)
        h_run = sld.fnv1a_64_u64(a1, h_run)
        h_run = sld.fnv1a_64_u64(h_pay, h_run)
        lines.append(
            f"SUN1\tseq={idx}\tev={ev}\trc={rc}\ta0={a0}\ta1={a1}"
            f"\th_pay={h_pay:016x}\th_run={h_run:016x}"
        )
    return lines


class SundanceLockstepDiffTest(unittest.TestCase):
    def test_fnv1a_64_standard_vectors(self) -> None:
        self.assertEqual(sld.fnv1a_64_bytes(b""), 0xCBF29CE484222325)
        self.assertEqual(sld.fnv1a_64_bytes(b"a"), 0xAF63DC4C8601EC8C)
        self.assertEqual(sld.fnv1a_64_bytes(b"foobar"), 0x85944171F73967E8)
        u_val = 0x0807060504030201
        self.assertEqual(
            sld.fnv1a_64_u64(u_val),
            sld.fnv1a_64_bytes(u_val.to_bytes(8, "little")),
        )

    def test_parse_trace_line_and_subsystem_classification(self) -> None:
        self.assertIsNone(sld.parse_trace_line(""))
        self.assertIsNone(sld.parse_trace_line("RC=20 BYTES=512"))
        ln = _build_chain_lines([("FE_PROB", 1, 8, 256, 0x1234ABCD5678EF00)])[0]
        rec = sld.parse_trace_line(ln)
        self.assertIsNotNone(rec)
        assert rec is not None
        self.assertEqual(rec["seq"], 1)
        self.assertEqual(rec["ev"], "FE_PROB")
        self.assertEqual(rec["rc"], 1)
        self.assertEqual(rec["a0"], 8)
        self.assertEqual(rec["a1"], 256)
        self.assertEqual(rec["h_pay"], "1234abcd5678ef00")

        self.assertEqual(sld.classify_subsystem("FE_PROB"), "FRONTEND")
        self.assertEqual(sld.classify_subsystem("CDCL_DECIDE"), "CDCL_PROP")
        self.assertEqual(sld.classify_subsystem("BV_POLY"), "BV_ENGINE")
        self.assertEqual(sld.classify_subsystem("CDCLT_SOLVE"), "EGRAPH_CDCLT")
        self.assertEqual(sld.classify_subsystem("LIRA_CONFLICT"), "LIRA_SIMPLEX_BB")
        self.assertEqual(sld.classify_subsystem("CHK_SUB_LFK"), "PROOF_CHECKER")
        self.assertEqual(sld.classify_subsystem("SUND_DONE"), "DRIVER_GATE")

    def test_bisect_first_divergence_exact_1bit_and_truncation(self) -> None:
        base_events = [
            ("FE_PROB", 1, 16, 192, 0x1111222233334444),
            *[("LIRA_PUSH", 1, 1, k, 0xAAAABBBB00000000 + k) for k in range(1, 30)],
            ("LIRA_CHECK", 20, 20, 1, 0x9999888877776666),
            ("LIRA_CONFLICT", 3, 3, 1024, 0x5555444433332222),
            ("LIRA_CPCP", 20, 192, 448, 0xDEADBEEFCAFEBABE),
            ("CHK_SUB_LFK", 1, 2, 1, 0x0102030405060708),
            ("CHK_SUB_LRAT", 1, 3, 1, 0x8070605040302010),
            ("CHK_DONE", 1, 192, 448, 0xABCDEF0123456789),
            ("SUND_DONE", 20, 4, 4, 0xFEDCBA9876543210),
        ]
        ref_lines = _build_chain_lines(base_events)
        ok = sld.find_first_divergence(ref_lines, list(ref_lines), "c0", "qbe_x64")
        self.assertTrue(ok["lockstep"])
        self.assertEqual(ok["matched_events"], len(base_events))
        self.assertIsNone(ok["first_div_seq"])

        # Flip 1 bit in event index 31 (1-based seq = 32, `LIRA_CONFLICT`).
        mutated = list(base_events)
        ev, rc, a0, a1, hp = mutated[31]
        mutated[31] = (ev, rc, a0, a1, hp ^ 1)
        cand_lines = _build_chain_lines(mutated)
        div = sld.find_first_divergence(ref_lines, cand_lines, "c0", "qbe_x64")
        self.assertFalse(div["lockstep"])
        self.assertEqual(div["first_div_seq"], 32)
        self.assertEqual(div["last_good_seq"], 31)
        self.assertEqual(div["subsystem"], "LIRA_SIMPLEX_BB")
        self.assertEqual(div["ref_event"]["ev"], "LIRA_CONFLICT")
        self.assertIn("h_pay", [d["field"] for d in div["field_diffs"]])

        # Truncate candidate stream after 15 events.
        trunc = sld.find_first_divergence(ref_lines, ref_lines[:15], "c0", "qbe_x64")
        self.assertFalse(trunc["lockstep"])
        self.assertEqual(trunc["first_div_seq"], 16)
        self.assertEqual(trunc["last_good_seq"], 15)
        self.assertEqual(trunc["field_diffs"][0]["field"], "EOF")

    @unittest.skipUnless(
        _live_lockstep_enabled(),
        "Skipping cold Lake lockstep build; run test_sundance_lockstep_diff.py directly or set RUN_SUNDANCE_LOCKSTEP_E2E=1",
    )
    def test_live_3lane_lockstep_and_1bit_fault_injection(self) -> None:
        bins = sld.prepare_and_build_lanes(
            work_dir=sld.DEFAULT_CACHE_DIR,
            root=ROOT,
            lanes=("c0", "asan", "qbe_x64"),
            jobs=16,
        )
        lia_unsat = (
            "(set-logic QF_LIA)\n"
            "(declare-const x Int)\n"
            "(declare-const y Int)\n"
            "(assert (or (>= x 5) (>= y 5)))\n"
            "(assert (<= (+ x y) 3))\n"
            "(assert (>= x 0))\n"
            "(assert (>= y 0))\n"
            "(check-sat)\n"
        )
        uf_unsat = (
            "(set-logic QF_UF)\n"
            "(declare-sort U 0)\n"
            "(declare-const a U)\n"
            "(declare-const b U)\n"
            "(declare-const c U)\n"
            "(declare-fun f (U) U)\n"
            "(assert (= a b))\n"
            "(assert (= b c))\n"
            "(assert (not (= (f a) (f c))))\n"
            "(check-sat)\n"
        )
        prop_sat = (
            "(declare-const p Bool)\n"
            "(declare-const q Bool)\n"
            "(assert (or p q))\n"
            "(assert (not (and p q)))\n"
            "(check-sat)\n"
        )

        for cid, th, smt2, want_v in (
            ("ut_lia_unsat", "QF_LIA", lia_unsat, 20),
            ("ut_uf_unsat", "QF_UF", uf_unsat, 20),
            ("ut_prop_sat", "QF_BOOL", prop_sat, 10),
        ):
            rep = sld.diagnose_instance(cid, th, smt2, bins=bins, lanes=("c0", "asan", "qbe_x64"))
            self.assertTrue(rep["lockstep"], msg=f"3-lane lockstep failed on {cid}: {rep}")
            self.assertEqual(rep["verdict_u32"], want_v)
            self.assertGreaterEqual(rep["event_count"], 4)

        # Inject a 1-bit live return/payload fault in `LIRA_CONFLICT` occurrence #1 on `qbe_x64`
        # and confirm exact event-index localization + Markdown rendering!
        rep_fault = sld.diagnose_instance(
            "ut_lia_fault",
            "QF_LIA",
            lia_unsat,
            bins=bins,
            lanes=("c0", "asan", "qbe_x64"),
            fault_lane="qbe_x64",
            fault_spec="LIRA_CONFLICT:1:ret:0",
        )
        self.assertFalse(rep_fault["lockstep"])
        qbe_cmp = next(c for c in rep_fault["comparisons"] if c["cand_lane"] == "qbe_x64")
        asan_cmp = next(c for c in rep_fault["comparisons"] if c["cand_lane"] == "asan")
        self.assertTrue(asan_cmp["lockstep"], "Unperturbed PrintC-ASan must stay in lockstep with C0")
        self.assertFalse(qbe_cmp["lockstep"])
        self.assertEqual(qbe_cmp["ref_event"]["ev"], "LIRA_CONFLICT")
        self.assertEqual(qbe_cmp["subsystem"], "LIRA_SIMPLEX_BB")
        self.assertIsNotNone(qbe_cmp["first_div_seq"])

        md = sld.format_lockstep_markdown([rep_fault])
        self.assertIn("DIVERGED", md)
        self.assertIn("LIRA_SIMPLEX_BB", md)

    def test_select_tier1_entries_covers_all_12_theories_and_fails_closed(self) -> None:
        mf_path = ROOT / "bench/sundance/manifest_dev.json"
        entries = json.loads(mf_path.read_text(encoding="utf-8"))["entries"]
        picked = sld.select_tier1_entries(entries)
        self.assertEqual(len(picked), 24)

        by_th: dict[str, set[str]] = {}
        for ent in picked:
            by_th.setdefault(ent["theory"], set()).add(ent["expected_status"])
        self.assertEqual(set(by_th.keys()), set(sld.TIER1_THEORIES))
        for th, statuses in by_th.items():
            self.assertEqual(statuses, {"sat", "unsat"}, f"Tier-1 pair incomplete for {th}")

        filtered = [e for e in entries if not (e["theory"] == "QF_RDL" and e["expected_status"] == "unsat")]
        with self.assertRaises(ValueError):
            sld.select_tier1_entries(filtered)

        self.assertEqual(sld.default_lanes_for_host("x86_64"), ("c0", "asan", "qbe_x64"))
        self.assertEqual(sld.default_lanes_for_host("aarch64"), ("c0", "asan", "qbe_arm64"))
        self.assertEqual(
            sld.parse_lanes("c0-direct,printc-asan,leanqbe-arm64"),
            ["c0", "asan", "qbe_arm64"],
        )

    @unittest.skipUnless(
        _live_lockstep_enabled(),
        "Skipping cold Lake lockstep build; run test_sundance_lockstep_diff.py directly or set RUN_SUNDANCE_LOCKSTEP_E2E=1",
    )
    def test_live_tier1_12theory_lockstep_sentinel_under_5s(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            json_p = pathlib.Path(td) / "tier1.json"
            buf = io.StringIO()
            t0 = time.monotonic()
            with contextlib.redirect_stdout(buf):
                rc = sld.main(["--tier1", "--json-out", str(json_p)])
            wall_s = time.monotonic() - t0
            self.assertEqual(rc, 0)
            self.assertLess(wall_s, 5.0, f"Tier-1 sentinel took {wall_s:.2f}s (budget < 5.0s)")

            summary = json.loads(buf.getvalue().strip())
            self.assertEqual(summary["tier"], "tier1")
            self.assertEqual(summary["total_cases"], 24)
            self.assertEqual(summary["lockstep_cases"], 24)
            self.assertEqual(summary["diverged_cases"], 0)
            self.assertEqual(summary["theory_count"], 12)
            self.assertEqual(set(summary["theories_covered"]), set(sld.TIER1_THEORIES))
            self.assertGreater(summary["total_events_verified"], 150)

            full_rep = json.loads(json_p.read_text(encoding="utf-8"))
            self.assertEqual(len(full_rep["reports"]), 24)
            for rep in full_rep["reports"]:
                self.assertTrue(rep["lockstep"], rep["case_id"])
                # Unsupported/fail-closed theories (`QF_DT`, `Quant`) still emit `FE_PROB` + `SUND_DONE` (2).
                self.assertGreaterEqual(rep["event_count"], 2, rep["case_id"])


if __name__ == "__main__":
    if os.environ.get("CHECK_NO_LAKE_TESTS") != "1":
        os.environ.setdefault("RUN_SUNDANCE_LOCKSTEP_E2E", "1")
    unittest.main()
