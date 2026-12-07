#!/usr/bin/env python3
"""Unit and integration tests for `scripts/perf/kissat_lockstep_diff.py` (KIS-2)."""
from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True

THIS_DIR = pathlib.Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
sys.path.insert(0, str(THIS_DIR))

import kissat_lockstep_diff as kld  # noqa: E402


def _make_line(
    seq: int,
    ev: str,
    cfl: int = 10,
    ticks: int = 200,
    vars_: int = 20,
    active: int = 18,
    unass: int = 12,
    lvl: int = 3,
    trl: int = 6,
    prop: int = 6,
    unfl: int = 0,
    irred: int = 40,
    red: int = 10,
    bin_: int = 5,
    stable: int = 0,
    q_srch: int = 7,
    res: int = 0,
    hashed: int = 1,
    h_lgw: str = "0123456789abcdef",
    h_queue: str = "fedcba9876543210",
) -> str:
    base = (
        f"KIS2\tseq={seq}\tev={ev}\tcfl={cfl}\tticks={ticks}"
        f"\tvars={vars_}\tactive={active}\tunass={unass}"
        f"\tlvl={lvl}\ttrl={trl}\tprop={prop}\tunfl={unfl}"
        f"\tirred={irred}\tred={red}\tbin={bin_}\tstable={stable}"
        f"\tred_cnt=1\trst_cnt=0\tsw_cnt=0\tdec_lit=4\tlrn_lits=30"
        f"\tq_srch={q_srch}\tq_last=15\thp_top=4294967295\tres={res}\thashed={hashed}"
    )
    if hashed:
        base += (
            f"\th_wsize=1111111111111111\th_binw=2222222222222222"
            f"\th_lgw={h_lgw}\th_queue={h_queue}"
            f"\th_heap=5555555555555555\th_trail=6666666666666666"
            f"\th_phases=7777777777777777\th_arena=8888888888888888"
        )
    return base


class KissatLockstepDiffUnitTest(unittest.TestCase):
    def test_parse_trace_line_and_ignore_non_trace(self) -> None:
        self.assertIsNone(kld.parse_trace_line(""))
        self.assertIsNone(kld.parse_trace_line("c kissat banner line"))
        rec = kld.parse_trace_line(_make_line(1, "SEARCH_START", cfl=0, ticks=346))
        self.assertIsNotNone(rec)
        assert rec is not None
        self.assertEqual(rec["seq"], 1)
        self.assertEqual(rec["ev"], "SEARCH_START")
        self.assertEqual(rec["ticks"], 346)
        self.assertEqual(rec["hashed"], 1)
        self.assertEqual(rec["h_lgw"], "0123456789abcdef")

    def test_solve_end_ignores_post_search_stable_reset(self) -> None:
        r1 = kld.parse_trace_line(_make_line(50, "SOLVE_END", cfl=1302, ticks=1387234, stable=0, res=20, hashed=0))
        r0 = kld.parse_trace_line(_make_line(50, "SOLVE_END", cfl=1302, ticks=1387234, stable=1, res=20, hashed=0))
        assert r1 is not None and r0 is not None
        self.assertEqual(kld.compare_trace_records(r1, r0), [])

        r0_off1 = kld.parse_trace_line(_make_line(50, "SOLVE_END", cfl=1301, ticks=1387234, stable=1, res=20, hashed=0))
        assert r0_off1 is not None
        diffs = kld.compare_trace_records(r1, r0_off1)
        self.assertEqual(diffs, [{"field": "cfl", "c1": 1302, "c0": 1301}])

    def test_find_first_divergence_lockstep_and_compacting_reduce(self) -> None:
        c1_ok = [
            _make_line(1, "SEARCH_START", cfl=0, ticks=10, vars_=100),
            _make_line(2, "REDUCE_BEGIN", cfl=1000, ticks=50000, vars_=100),
            _make_line(3, "REDUCE_END", cfl=1000, ticks=50000, vars_=80),
            _make_line(4, "SOLVE_END", cfl=1050, ticks=52000, res=20, hashed=0),
        ]
        res_ok = kld.find_first_divergence(c1_ok, list(c1_ok))
        self.assertTrue(res_ok["lockstep"])
        self.assertEqual(res_ok["matched_events"], 4)
        self.assertIsNone(res_ok["first_div_seq"])

        c0_div = [
            c1_ok[0],
            c1_ok[1],
            _make_line(3, "REDUCE_END", cfl=1000, ticks=50000, vars_=80, lvl=0, trl=0, q_srch=12, h_queue="0000000000000001"),
            c1_ok[3],
        ]
        div = kld.find_first_divergence(c1_ok, c0_div)
        self.assertFalse(div["lockstep"])
        self.assertEqual(div["first_div_seq"], 3)
        self.assertEqual(div["last_reduce_seq"], 2)
        self.assertEqual(div["last_reduce_cfl"], 1000)
        cls = kld.classify_divergence(div)
        self.assertTrue(cls.startswith("COMPACTING_REDUCE_END("))
        self.assertIn("lvl", cls)
        self.assertIn("q_srch", cls)

    def test_diff_state_snapshots_ordered_watch_and_queue_srch(self) -> None:
        snap1 = {
            "seq": 10,
            "ev": "REDUCE_END",
            "res": 0,
            "cfl": 1000,
            "ticks": 272974,
            "vars": 4,
            "unass": 2,
            "lvl": 1,
            "trl": 2,
            "prop": 2,
            "unfl": 0,
            "stable": 0,
            "irred": 5,
            "red": 3,
            "bin": 2,
            "elim_lim": 5000,
            "probe_lim": 2000,
            "red_lim": 2000,
            "trail": [[2, 1], [4, 1]],
            "frames": [[1, 2, 0]],
            "queue": {
                "first": 0,
                "last": 3,
                "stamp": 4,
                "srch_idx": 1,
                "srch_st": 2,
                "order": [[0, 1, 4294967295], [1, 2, 0], [2, 3, 1], [3, 4, 2]],
            },
            "heap": {"len": 2, "scinc": "3ff0000000000000", "stack": [1, 0], "scores": [[0, "0000000000000000", 1], [1, "3ff0000000000000", 0]]},
            "watches": [
                ["B:3", "L:4:g=0:r=0:s=3:0,4:aaaa", "L:6:g=0:r=1:s=3:0,6:bbbb"],
                [],
                ["B:5"],
                ["B:0"],
            ],
            "arena": [[0, 0, 0, 0, 2, 3, 0, 4, "aaaa"]],
        }
        snap0 = {
            **snap1,
            "queue": {
                **snap1["queue"],
                "srch_idx": 2,
                "srch_st": 3,
            },
            "watches": [
                # Same watch size (3 entries), swapped order of the 2 large watches!
                ["B:3", "L:6:g=0:r=1:s=3:0,6:bbbb", "L:4:g=0:r=0:s=3:0,4:aaaa"],
                [],
                ["B:5"],
                ["B:0"],
            ],
        }
        sd = kld.diff_state_snapshots(snap1, snap0)
        self.assertEqual(sd["scalar_diffs"], {})
        self.assertIsNone(sd["trail_diff"])
        self.assertIsNotNone(sd["queue_diff"])
        self.assertIsNone(sd["queue_diff"]["first_order_mismatch_idx"])
        self.assertEqual(sd["queue_diff"]["c1_meta"]["srch_idx"], 1)
        self.assertEqual(sd["queue_diff"]["c0_meta"]["srch_idx"], 2)

        ws = sd["watches_summary"]
        self.assertEqual(ws["wsize_diff_lits"], 0)
        self.assertEqual(ws["bin_watch_diff_lits"], 0)
        self.assertEqual(ws["ordered_watch_diff_lits"], 1)
        self.assertTrue(ws["first_ordered_watch_diff"]["same_len"])
        self.assertEqual(ws["first_ordered_watch_diff"]["lit"], 0)
        self.assertEqual(ws["first_ordered_watch_diff"]["idx"], 1)

    def test_instrumentation_missing_anchor_raises(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            (p / "src_Src_Search.c").write_text('#include "kissat_common.h"\nint dummy(void){return 0;}\n', encoding="utf-8")
            with self.assertRaises(RuntimeError):
                kld.inject_c0_instrumentation(p)

    def test_live_build_and_lockstep_plus_injected_divergence(self) -> None:
        # End-to-end test in an isolated temp dir on a compact UNSAT PHP(4,3) CNF.
        clauses = []
        # 4 pigeons into 3 holes -> UNSAT with search conflicts
        def v(p: int, h: int) -> int:
            return p * 3 + h + 1

        for p in range(4):
            clauses.append([v(p, 0), v(p, 1), v(p, 2)])
        for h in range(3):
            for p1 in range(4):
                for p2 in range(p1 + 1, 4):
                    clauses.append([-v(p1, h), -v(p2, h)])

        dimacs = [f"p cnf 12 {len(clauses)}"] + [" ".join(map(str, c)) + " 0" for c in clauses]
        cnf_txt = "\n".join(dimacs) + "\n"

        with tempfile.TemporaryDirectory(prefix="kis2_ut_") as td:
            wdir = pathlib.Path(td)
            cnf_p = wdir / "php_4_3.cnf"
            cnf_p.write_text(cnf_txt, encoding="utf-8")

            bins = kld.prepare_and_build_solvers(work_dir=wdir, root=ROOT, jobs=8)
            diag_ok = kld.diagnose_cnf(cnf_p, bins=bins, deep_dump=True)
            self.assertTrue(diag_ok["lockstep"], msg=f"Expected lockstep on php_4_3, got: {diag_ok}")
            self.assertGreater(diag_ok["matched_events"], 5)

            # Now inject a deliberate decision polarity flip in src_Src_Decide.c and verify pinpoint!
            decide_c = (wdir / "c0_inst_src" / "src_Src_Decide.c").read_text(encoding="utf-8")
            perturbed = decide_c.replace(
                "u32 lit = (dph < (i8)0) ? ((u32)(chosen << 1) | 1u) : (u32)(chosen << 1);",
                "u32 lit = (dph < (i8)0) ? (u32)(chosen << 1) : ((u32)(chosen << 1) | 1u);",
                1,
            )
            bins_bad = kld.prepare_and_build_solvers(
                work_dir=wdir / "bad",
                root=ROOT,
                c0_tu_overrides={"src_Src_Decide.c": perturbed},
                jobs=8,
            )
            diag_bad = kld.diagnose_cnf(cnf_p, bins=bins_bad, deep_dump=True)
            self.assertFalse(diag_bad["lockstep"])
            self.assertEqual(diag_bad["c1_event"]["ev"], "DECIDE_END")
            self.assertIn("dec_lit", [d["field"] for d in diag_bad["field_diffs"]])
            self.assertIsNotNone(diag_bad["snapshot_diff_at"])
            md = kld.format_diagnosis_markdown([diag_ok, diag_bad])
            self.assertIn("php_4_3.cnf", md)
            self.assertIn("DECIDE_END", md)


if __name__ == "__main__":
    unittest.main()
