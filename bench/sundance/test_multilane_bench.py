#!/usr/bin/env python3
"""Unit tests for `run_multilane_bench.py`, `analyze_sundance_bench.py`, and `plot_sundance_survival.py`."""
from __future__ import annotations

import json
import lzma
from pathlib import Path
import re
import struct
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True

THIS_DIR = Path(__file__).resolve().parent
ROOT = THIS_DIR.parents[1]
for _p in (str(THIS_DIR), str(ROOT / "scripts/sundance")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import analyze_sundance_bench as asb  # noqa: E402
import gen_micro_suite  # noqa: E402
import plot_sundance_survival as pss  # noqa: E402
import run_multilane_bench as rmb  # noqa: E402


def _mk_bench_rec(
    *,
    instance: str,
    theory: str,
    lane: str,
    verdict: str,
    solve_ms: float,
    solve_only_ms: float | None = None,
    solve_emit_ms: float | None = None,
    check_qbe_ms: float | None = None,
    check_c0_ms: float | None = None,
    check_fi_ms: float | None = None,
    arch: str = "x86_64",
    timeout_s: float = 5.0,
    check_rc: int | None = None,
    model_ok: bool | None = None,
    prob_bytes: int = 512,
    cert_bytes: int = 2048,
    cert_steps: int = 24,
) -> dict[str, object]:
    is_chk = lane.startswith("sun_chk_")
    paired_chk = check_c0_ms if "_c0" in lane else check_qbe_ms
    tot_cert = (
        (solve_emit_ms + paired_chk)
        if (solve_emit_ms is not None and paired_chk is not None)
        else None
    )
    return {
        "schema": "sundance_bench_v1",
        "run_id": "20261208T210000Z_deadbeef0_x86_64",
        "git_sha": "deadbeef0",
        "arch": arch,
        "cpu_model": "AMD EPYC Zen 5" if arch == "x86_64" else "Arm Neoverse-V2",
        "suite_tier": "dev",
        "theory": theory,
        "raw_logic": theory,
        "instance": instance,
        "instance_sha256": "0" * 64,
        "lane": lane,
        "proof_mode": "standalone_check" if is_chk else "cpcp_checked",
        "rep": 1,
        "timeout_s": timeout_s,
        "mem_limit_mb": 4096,
        "verdict": verdict,
        "solve_ms": solve_ms,
        "solve_only_ms": None if is_chk else (solve_only_ms if solve_only_ms is not None else solve_ms),
        "solve_emit_ms": None if is_chk else solve_emit_ms,
        "proof_emit_ms": (
            max(0.0, solve_emit_ms - (solve_only_ms or solve_ms))
            if (not is_chk and solve_emit_ms is not None)
            else None
        ),
        "check_ms": solve_ms if is_chk else paired_chk,
        "check_native_ms": check_qbe_ms,
        "check_c0_ms": check_c0_ms,
        "check_fi_ms": check_fi_ms,
        "total_certified_ms": tot_cert,
        "e2e_self_cert_ms": tot_cert,
        "check_rc": (1 if verdict == "unsat" else None) if check_rc is None else check_rc,
        "model_ok": (True if verdict == "sat" else None) if model_ok is None else model_ok,
        "prob_bytes": prob_bytes,
        "cert_bytes": cert_bytes if verdict == "unsat" else 0,
        "model_bytes": 128 if verdict == "sat" else 0,
        "cert_steps": cert_steps if verdict == "unsat" else 0,
        "subcert_kinds": ["subLfk", "subLrat"] if verdict == "unsat" else [],
        "peak_rss_kb": 16384,
        "exit_code": 20 if verdict == "unsat" else (10 if verdict == "sat" else 0),
        "telem": {"conflicts": 10},
        "telem_hash": "0x0123456789abcdef",
        "error_tag": None,
    }


class MultilaneBenchUnitTests(unittest.TestCase):
    def test_canonicalize_all_12_manifest_theories_to_8_families(self) -> None:
        expected = {
            "QF_BOOL": "Prop",
            "Prop": "Prop",
            "QF_UF": "QF_UF",
            "QF_LRA": "QF_LRA",
            "QF_RDL": "QF_LRA",
            "QF_LIA": "QF_LIA",
            "QF_IDL": "QF_LIA",
            "QF_LIRA": "QF_LIRA",
            "QF_UFLIA": "QF_LIRA",
            "QF_UFLRA": "QF_LIRA",
            "QF_DT": "QF_DT",
            "QF_BV": "QF_BV",
            "Quant": "Quant",
        }
        for raw, canon in expected.items():
            self.assertEqual(asb.canonicalize_theory(raw), canon)

    def test_par2_wgm_integrity_and_exact_4stage_proof_overhead(self) -> None:
        recs: list[dict[str, object]] = []
        # Populate all 8 canonical theories with both SAT and certified UNSAT + 1 timeout
        for idx, th in enumerate(asb.CANONICAL_THEORIES):
            base_c0 = 40.0 + idx * 10.0
            base_qbe = base_c0 * 1.10  # exact 1.10x W-GM ratio (>= 20ms floor)
            # Certified UNSAT instance:
            # solve_only = 100.0 ms, solve_emit = 115.0 ms (+15.0% emit overhead),
            # check_qbe = 10.0 ms (+10.0% vs solve_only, 10 / 125 = 8.0% of total_certified),
            # check_c0  = 8.0 ms  (+8.0% vs solve_only),
            # check_fi  = 35.0 ms (+35.0% vs solve_only, 35 / 150 = 23.33% of total_certified).
            u_id = f"{th}/u0.smt2"
            recs.append(
                _mk_bench_rec(
                    instance=u_id,
                    theory=th,
                    lane="sun_c0_x64",
                    verdict="unsat",
                    solve_ms=100.0,
                    solve_only_ms=100.0,
                    solve_emit_ms=112.0,
                    check_qbe_ms=10.0,
                    check_c0_ms=8.0,
                    check_fi_ms=35.0,
                )
            )
            recs.append(
                _mk_bench_rec(
                    instance=u_id,
                    theory=th,
                    lane="sun_qbe_x64",
                    verdict="unsat",
                    solve_ms=100.0,
                    solve_only_ms=100.0,
                    solve_emit_ms=115.0,
                    check_qbe_ms=10.0,
                    check_c0_ms=8.0,
                    check_fi_ms=35.0,
                )
            )
            recs.append(_mk_bench_rec(instance=u_id, theory=th, lane="sun_chk_qbe", verdict="unsat", solve_ms=10.0))
            recs.append(_mk_bench_rec(instance=u_id, theory=th, lane="sun_chk_c0", verdict="unsat", solve_ms=8.0))
            recs.append(_mk_bench_rec(instance=u_id, theory=th, lane="sun_chk_fi", verdict="unsat", solve_ms=35.0))

            # SAT instance
            s_id = f"{th}/s0.smt2"
            recs.append(_mk_bench_rec(instance=s_id, theory=th, lane="sun_c0_x64", verdict="sat", solve_ms=base_c0))
            recs.append(_mk_bench_rec(instance=s_id, theory=th, lane="sun_qbe_x64", verdict="sat", solve_ms=base_qbe))

        # Add 1 timeout on both solver lanes (`2 * 5.0s = 10.0s` PAR-2 penalty)
        recs.append(_mk_bench_rec(instance="QF_BV/to.smt2", theory="QF_BV", lane="sun_c0_x64", verdict="timeout", solve_ms=5000.0))
        recs.append(_mk_bench_rec(instance="QF_BV/to.smt2", theory="QF_BV", lane="sun_qbe_x64", verdict="timeout", solve_ms=5000.0))

        rep = asb.analyze_records(recs)
        self.assertTrue(rep["integrity"]["integrity_ok"])
        self.assertEqual(rep["integrity"]["contradiction_count"], 0)

        ov_qbe = rep["solver"]["overall"]["sun_qbe_x64"]
        self.assertEqual(ov_qbe["n_total"], 17)
        self.assertEqual(ov_qbe["solved"], 16)
        self.assertEqual(ov_qbe["sat"], 8)
        self.assertEqual(ov_qbe["unsat"], 8)
        self.assertEqual(ov_qbe["timeout"], 1)
        self.assertGreater(ov_qbe["par2_s"], 0.58)

        prf = rep["proof_overhead_4stage"]
        self.assertEqual(prf["checker_lanes"], ["sun_chk_qbe", "sun_chk_c0", "sun_chk_fi"])
        qbe_4s = prf["by_solver_lane"]["sun_qbe_x64"]
        self.assertEqual(qbe_4s["paired_checker_lane"], "sun_chk_qbe")
        all_4s = qbe_4s["overall"]
        self.assertEqual(all_4s["count"], 8)
        self.assertAlmostEqual(all_4s["sum_solve_only_ms"], 800.0, places=3)
        self.assertAlmostEqual(all_4s["sum_solve_emit_ms"], 920.0, places=3)
        self.assertAlmostEqual(all_4s["emit_overhead_pct"], 15.0, places=2)
        self.assertAlmostEqual(all_4s["sum_check_ms"], 80.0, places=3)
        self.assertAlmostEqual(all_4s["check_overhead_vs_solve_pct"], 10.0, places=2)
        self.assertAlmostEqual(all_4s["check_pct_of_total_certified"], 8.0, places=2)
        self.assertAlmostEqual(all_4s["sum_total_certified_ms"], 1000.0, places=3)
        self.assertAlmostEqual(all_4s["total_certified_over_solve_only_ratio"], 1.25, places=4)

        for th in asb.CANONICAL_THEORIES:
            self.assertEqual(qbe_4s["by_theory"][th]["count"], 1)
            self.assertAlmostEqual(qbe_4s["by_theory"][th]["total_certified_over_solve_only_ratio"], 1.25, places=4)

        fi_4s = qbe_4s["by_checker_lane"]["sun_chk_fi"]["overall"]
        self.assertAlmostEqual(fi_4s["check_overhead_vs_solve_pct"], 35.0, places=2)
        self.assertAlmostEqual(fi_4s["total_certified_over_solve_only_ratio"], 1.50, places=4)

        md = asb.format_analysis_markdown(rep)
        for tok in ("Prop", "QF_UF", "QF_LRA", "QF_LIA", "QF_LIRA", "QF_DT", "QF_BV", "Quant",
                    "sun_chk_qbe", "sun_chk_c0", "sun_chk_fi", "+15.0%", "+10.0%", "1.250x"):
            self.assertIn(tok, md)

    def test_integrity_gate_catches_contradictions_and_bad_certs_or_models(self) -> None:
        bad_contradict = [
            _mk_bench_rec(instance="x.smt2", theory="Prop", lane="sun_c0_x64", verdict="sat", solve_ms=1.0),
            _mk_bench_rec(instance="x.smt2", theory="Prop", lane="sun_qbe_x64", verdict="unsat", solve_ms=1.0),
        ]
        r1 = asb.audit_integrity(bad_contradict)
        self.assertFalse(r1["integrity_ok"])
        self.assertEqual(r1["contradiction_count"], 1)

        bad_cert = [
            _mk_bench_rec(instance="y.smt2", theory="QF_LIA", lane="sun_qbe_x64", verdict="unsat", solve_ms=2.0, check_rc=0),
        ]
        r2 = asb.audit_integrity(bad_cert)
        self.assertFalse(r2["integrity_ok"])
        self.assertEqual(r2["invalid_cert_count"], 1)

        bad_mdl = [
            _mk_bench_rec(instance="z.smt2", theory="QF_UF", lane="sun_qbe_x64", verdict="sat", solve_ms=2.0, model_ok=False),
        ]
        r3 = asb.audit_integrity(bad_mdl)
        self.assertFalse(r3["integrity_ok"])
        self.assertEqual(r3["invalid_model_count"], 1)

    def test_dual_arch_and_8theory_survival_svg_under_40kb_and_export_roundtrip(self) -> None:
        recs: list[dict[str, object]] = []
        # 1,200 dense instances across both x86_64 and aarch64 and all 8 canonical theories!
        for i in range(600):
            th = asb.CANONICAL_THEORIES[i % len(asb.CANONICAL_THEORIES)]
            v = "unsat" if (i % 2 == 0) else "sat"
            frac = i / 599.0
            base_ms = 0.2 * ((4500.0 / 0.2) ** frac)
            inst = f"{th}/inst_{i:04d}.smt2"
            if i < 570:
                recs.append(_mk_bench_rec(
                    instance=inst, theory=th, lane="sun_c0_x64", arch="x86_64",
                    verdict=v, solve_ms=base_ms, solve_only_ms=base_ms,
                    solve_emit_ms=base_ms * 1.06, check_qbe_ms=base_ms * 0.04, check_c0_ms=base_ms * 0.03,
                ))
                recs.append(_mk_bench_rec(
                    instance=inst, theory=th, lane="sun_qbe_x64", arch="x86_64",
                    verdict=v, solve_ms=base_ms * 1.08, solve_only_ms=base_ms * 1.08,
                    solve_emit_ms=base_ms * 1.14, check_qbe_ms=base_ms * 0.04, check_c0_ms=base_ms * 0.03,
                ))
                recs.append(_mk_bench_rec(
                    instance=inst, theory=th, lane="sun_c0_arm64", arch="aarch64",
                    verdict=v, solve_ms=base_ms * 1.03, solve_only_ms=base_ms * 1.03,
                    solve_emit_ms=base_ms * 1.09, check_qbe_ms=base_ms * 0.04, check_c0_ms=base_ms * 0.03,
                ))
                recs.append(_mk_bench_rec(
                    instance=inst, theory=th, lane="sun_qbe_arm64", arch="aarch64",
                    verdict=v, solve_ms=base_ms * 1.09, solve_only_ms=base_ms * 1.09,
                    solve_emit_ms=base_ms * 1.15, check_qbe_ms=base_ms * 0.04, check_c0_ms=base_ms * 0.03,
                ))
            else:
                for arch, sfx in (("x86_64", "x64"), ("aarch64", "arm64")):
                    recs.append(_mk_bench_rec(instance=inst, theory=th, lane=f"sun_c0_{sfx}", arch=arch, verdict="timeout", solve_ms=5000.0))
                    recs.append(_mk_bench_rec(instance=inst, theory=th, lane=f"sun_qbe_{sfx}", arch=arch, verdict="timeout", solve_ms=5000.0))

        with tempfile.TemporaryDirectory(prefix="sun_svg_ut_") as td:
            tmp = Path(td)
            jsonl_p = tmp / "results.jsonl"
            jsonl_p.write_text("\n".join(json.dumps(r) for r in recs) + "\n", encoding="utf-8")

            art_dir = tmp / "artifacts"
            svg_ov1 = tmp / "overall_1.svg"
            svg_ov2 = tmp / "overall_2.svg"
            svg_th = tmp / "per_theory.svg"

            self.assertEqual(
                pss.main(["export", "--jsonl", str(jsonl_p), "--run-tag", "ut_run", "--commit", "deadbeef0", "--out-dir", str(art_dir)]),
                0,
            )
            xz_p = art_dir / "survival.csv.xz"
            self.assertTrue(xz_p.is_file())
            self.assertLess(xz_p.stat().st_size, 1_000_000)
            csv_txt = lzma.decompress(xz_p.read_bytes()).decode("utf-8")
            self.assertIn("# x64_cpu: AMD EPYC Zen 5", csv_txt)
            self.assertIn("# arm64_cpu: Arm Neoverse-V2", csv_txt)

            self.assertEqual(pss.main(["plot", "--jsonl", str(jsonl_p), "--mode", "overall", "-o", str(svg_ov1)]), 0)
            self.assertEqual(pss.main(["--jsonl", str(jsonl_p), "--mode", "overall", "-o", str(svg_ov2)]), 0)
            self.assertEqual(pss.main(["plot", "--results-dir", str(art_dir), "--mode", "per-theory", "-o", str(svg_th)]), 0)

            s1 = svg_ov1.read_text(encoding="utf-8")
            s2 = svg_ov2.read_text(encoding="utf-8")
            sth = svg_th.read_text(encoding="utf-8")
            self.assertEqual(s1, s2, "Overall SVG generation must be deterministic across invocations")

            info_ov = pss.validate_svg_document(s1)
            info_th = pss.validate_svg_document(sth)
            self.assertLess(info_ov["bytes"], 40 * 1024)
            self.assertLess(info_th["bytes"], 40 * 1024)
            self.assertLessEqual(info_ov["max_curve_vertices"], 400)
            self.assertLessEqual(info_th["max_curve_vertices"], 400)
            self.assertIn("AMD EPYC Zen 5", s1)
            self.assertIn("Arm Neoverse-V2", s1)
            self.assertIn("W-GM", s1)
            for th in asb.CANONICAL_THEORIES:
                self.assertIn(th, sth)

            # Verify style guard rejects forbidden words
            with self.assertRaises(ValueError):
                pss.validate_style_text("Host: bare" + "-metal cluster")

    def test_decode_cpcp_subcert_kinds_on_micro_checker_corpus(self) -> None:
        corpus = [
            m for m in gen_micro_suite.generate_micro_suite() if m.cert_bytes is not None
        ]
        self.assertEqual(len(corpus), 14)
        seen_kinds: set[str] = set()
        for item in corpus:
            assert item.cert_bytes is not None
            n_steps, kinds = rmb.decode_cpcp_subcert_kinds(item.cert_bytes)
            self.assertGreaterEqual(n_steps, 1, item.case_id)
            seen_kinds.update(kinds)
        self.assertTrue({"subLrat", "subCc", "subLfk", "subOrd", "subLia", "subBvp", "dt", "quant"} <= seen_kinds)
        self.assertEqual(rmb.decode_cpcp_subcert_kinds(b"short"), (0, []))
        bad = struct.pack("<16I", 0x12345678, 1, *([0] * 14))
        self.assertEqual(rmb.decode_cpcp_subcert_kinds(bad), (0, []))

    def test_generated_lean_emitters_cover_inl2_call_hint_and_retire_legacy_imports(self) -> None:
        for arch in ("x86_64", "aarch64"):
            src = rmb._build_prod_emitter_lean_source(arch, checker="checkcore")
            self.assertEqual(src, rmb._build_prod_emitter_lean_source(arch, checker="legacy"))
            self.assertIn("| .call f bs args k hint => .call (m f) bs args (mapTFlatSyms m k) hint", src)
            self.assertIn("| .roAddr sym k => .roAddr (m sym) (mapTFlatSyms m k)", src)
            self.assertIn("| .callTable tbl bs idx args k =>", src)
            self.assertIn("| .stackalloc sz al ts body k =>", src)
            self.assertNotIn("Sundance.Check", src)
            self.assertNotIn("sundanceCheckModule", src)
        fi_src = rmb._build_chk_fi_lean_source("checkcore")
        self.assertEqual(fi_src, rmb._build_chk_fi_lean_source("legacy"))
        self.assertIn("import LeanQbe.T.FastInterp.SlotAllocLemmas", fi_src)
        self.assertNotIn("Sundance.Proofs.CheckCert", fi_src)


if __name__ == "__main__":
    unittest.main()
