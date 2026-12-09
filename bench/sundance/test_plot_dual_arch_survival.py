#!/usr/bin/env python3
"""Unit and 73,581-instance stress tests for 41-logic analyzer and dual-arch 2x2 survival plotter."""
from __future__ import annotations

import csv
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True

BENCH_DIR = Path(__file__).resolve().parent
REPO_ROOT = BENCH_DIR.parents[1]
SCRIPT_PATH = BENCH_DIR / "plot_dual_arch_survival.py"
if str(BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(BENCH_DIR))

import analyze_sundance_bench as asb  # noqa: E402
import plot_dual_arch_survival as pda  # noqa: E402
import plot_sundance_survival as pss  # noqa: E402

SVG_NS = "http://www.w3.org/2000/svg"
FORBIDDEN_AXION_RE = re.compile(r"a" r"xion", re.IGNORECASE)
FORBIDDEN_BAREMETAL_RE = re.compile(r"bare[- ]?metal", re.IGNORECASE)
UNLABELED_RATIO_RE = re.compile(r"(?<![WI-])\b(?:GM|AM)\b")


def assert_strict_2x2_svg(
    test: unittest.TestCase,
    svg_text: str,
    *,
    expect_dual: bool = True,
    expect_checker: bool = True,
    max_curve_vertices: int = 400,
) -> dict[str, object]:
    raw_bytes = svg_text.encode("utf-8")
    test.assertLess(len(raw_bytes), 40 * 1024, f"SVG exceeded 40 KB: {len(raw_bytes)} B")
    test.assertIsNone(FORBIDDEN_AXION_RE.search(svg_text))
    test.assertIsNone(FORBIDDEN_BAREMETAL_RE.search(svg_text))

    root = ET.fromstring(svg_text)
    bg_rects = [
        el
        for el in root.findall(f"{{{SVG_NS}}}rect")
        if el.get("width") == "100%" and el.get("height") == "100%" and el.get("fill") == "#ffffff"
    ]
    test.assertTrue(bg_rects, "Expected opaque #ffffff background rect")

    all_text = "\n".join("".join(el.itertext()) for el in root.iter(f"{{{SVG_NS}}}text"))
    test.assertIn("AMD EPYC Zen 5", all_text)
    if expect_dual:
        test.assertIn("Arm Neoverse-V2", all_text)
    if expect_checker:
        test.assertIn("CheckCoreExt", all_text)
        test.assertIn("Verified Checker", all_text)
    test.assertIn("W-GM", all_text)
    test.assertIn("W-AM", all_text)
    for el in root.iter(f"{{{SVG_NS}}}text"):
        txt = "".join(el.itertext())
        test.assertIsNone(UNLABELED_RATIO_RE.search(txt), f"Unlabeled GM/AM in SVG text: {txt!r}")

    curve_vertices: list[int] = []
    panels_seen: set[str] = set()
    for el in root.iter(f"{{{SVG_NS}}}path"):
        if el.get("data-survival-curve") == "1":
            d = el.get("d", "")
            v_cnt = len(re.findall(r"[MLHVmlhv]", d))
            curve_vertices.append(v_cnt)
            test.assertLessEqual(v_cnt, max_curve_vertices)
            if el.get("data-panel"):
                panels_seen.add(el.get("data-panel", ""))
    test.assertGreater(len(curve_vertices), 0)
    return {"bytes": len(raw_bytes), "curve_vertices": curve_vertices, "panels": panels_seen}


def _mk_sundance_rec(
    *,
    instance_id: str,
    instance_field: str | None = None,
    raw_logic: str,
    lane: str,
    verdict: str,
    solve_ms: float | None,
    solve_only_ms: float | None = None,
    solve_emit_ms: float | None = None,
    check_native_ms: float | None = None,
    check_c0_ms: float | None = None,
    check_rc: int | None = None,
    model_ok: bool | None = None,
    arch: str = "x86_64",
    timeout_s: float = 10.0,
    cert_bytes: int = 2048,
    proof_mode: str = "cpcp_checked",
    error_tag: str | None = None,
) -> dict[str, object]:
    rec: dict[str, object] = {
        "schema": "sundance_bench_v1",
        "run_id": "20261209T200000Z_test",
        "git_sha": "deadbeef1",
        "arch": arch,
        "cpu_model": "AMD EPYC Zen 5" if arch == "x86_64" else "Arm Neoverse-V2",
        "suite_tier": "archive_lpt",
        "theory": raw_logic,
        "raw_logic": raw_logic,
        "instance": instance_field if instance_field is not None else instance_id,
        "instance_id": instance_id,
        "instance_sha256": hashlib.sha256(instance_id.encode("utf-8")).hexdigest(),
        "lane": lane,
        "proof_mode": proof_mode,
        "rep": 1,
        "timeout_s": timeout_s,
        "verdict": verdict,
        "solve_ms": solve_ms,
        "solve_only_ms": solve_only_ms,
        "solve_emit_ms": solve_emit_ms,
        "check_ms": check_native_ms,
        "check_native_ms": check_native_ms,
        "check_c0_ms": check_c0_ms,
        "total_certified_ms": (
            (solve_emit_ms + (check_native_ms or 0.0))
            if (solve_emit_ms is not None and verdict == "unsat" and check_rc == 1)
            else solve_emit_ms
        ),
        "check_rc": check_rc,
        "model_ok": model_ok,
        "cert_bytes": cert_bytes if verdict == "unsat" else 0,
        "error_tag": error_tag,
    }
    return rec


class TestPlotDualArchSurvival(unittest.TestCase):
    def test_all_41_archive_logics_map_cleanly_with_zero_unmapped(self) -> None:
        self.assertEqual(len(pda.ALL_41_SMT_LOGICS), 41)
        expected_families = set(asb.ARCHIVE_THEORIES)
        seen_families: set[str] = set()
        for lg in pda.ALL_41_SMT_LOGICS:
            canon = asb.canonicalize_theory(lg)
            self.assertIn(canon, expected_families, f"{lg} mapped to unexpected {canon!r}")
            self.assertEqual(asb.canonicalize_theory(lg.lower()), canon)
            self.assertEqual(asb.canonicalize_theory(canon), canon)
            seen_families.add(canon)

        self.assertEqual(seen_families, expected_families)
        self.assertEqual(asb.canonicalize_theory("BV"), "Quant")
        self.assertEqual(asb.canonicalize_theory("QF_BV"), "QF_BV")
        self.assertEqual(asb.canonicalize_theory("QF_AX"), "QF_Array")
        self.assertEqual(asb.canonicalize_theory("QF_ABV"), "QF_Array")
        self.assertEqual(asb.canonicalize_theory("QF_AUFLIA"), "QF_Array")
        self.assertEqual(asb.canonicalize_theory("QF_ALIA"), "QF_Array")
        self.assertEqual(asb.canonicalize_theory("QF_AUFBV"), "QF_Array")
        self.assertEqual(asb.canonicalize_theory("QF_NIA"), "Other")
        self.assertEqual(asb.canonicalize_theory("QF_SLIA"), "Other")
        self.assertEqual(asb.canonicalize_theory("QF_UFIDL"), "QF_LIRA")
        self.assertEqual(asb.canonicalize_theory("AUFBVFPDTNIRA"), "Quant")

    def test_instance_id_normalization_and_mixed_runner_4stage_and_checker_extraction(self) -> None:
        # Simulate mixed records from remote_sundance_runner.c (instance=rel_path, instance_id=id),
        # run_sundance_archive_lpt.py (instance=id, instance_id=id), and legacy records (instance only).
        recs = [
            _mk_sundance_rec(
                instance_id="ax_u1",
                instance_field="smt2/QF_AX/ax_u1.smt2.xz",
                raw_logic="QF_AX",
                lane="sun_qbe_x64",
                verdict="unsat",
                solve_ms=10.0,
                solve_only_ms=10.0,
                solve_emit_ms=11.0,
                check_native_ms=0.8,
                check_c0_ms=0.6,
                check_rc=1,
            ),
            _mk_sundance_rec(
                instance_id="ax_u1",
                instance_field="ax_u1",
                raw_logic="QF_AX",
                lane="sun_c0_x64",
                verdict="unsat",
                solve_ms=12.0,
                solve_only_ms=12.0,
                solve_emit_ms=13.0,
                check_native_ms=0.8,
                check_c0_ms=0.6,
                check_rc=1,
            ),
            _mk_sundance_rec(
                instance_id="ax_u1",
                instance_field="ax_u1",
                raw_logic="QF_AX",
                lane="cvc5",
                verdict="unsat",
                solve_ms=25.0,
                proof_mode="external",
            ),
            _mk_sundance_rec(
                instance_id="ax_u1",
                instance_field="smt2/QF_AX/ax_u1.smt2.xz",
                raw_logic="QF_AX",
                lane="sun_qbe_arm64",
                verdict="unsat",
                solve_ms=11.5,
                solve_only_ms=11.5,
                solve_emit_ms=12.5,
                check_native_ms=0.9,
                check_c0_ms=0.7,
                check_rc=1,
                arch="aarch64",
            ),
            # Fast-certified UNSAT record (solve_only_ms omitted) in QF_NIA ("Other")
            _mk_sundance_rec(
                instance_id="nia_u2",
                instance_field="nia_u2",
                raw_logic="QF_NIA",
                lane="sun_qbe_x64",
                verdict="unsat",
                solve_ms=15.0,
                solve_only_ms=None,
                solve_emit_ms=15.0,
                check_native_ms=0.4,
                check_c0_ms=0.35,
                check_rc=1,
            ),
            # Legacy record without instance_id key
            {
                "schema": "sundance_bench_v1",
                "arch": "x86_64",
                "theory": "UFLIA",
                "instance": "quant_s1",
                "lane": "z3",
                "verdict": "sat",
                "solve_ms": 18.0,
                "timeout_s": 10.0,
            },
        ]
        rep = asb.analyze_records(recs)
        self.assertTrue(rep["integrity"]["integrity_ok"])
        self.assertIn("QF_Array", rep["solver"]["by_theory"])
        self.assertIn("Other", rep["solver"]["by_theory"])
        self.assertIn("Quant", rep["solver"]["by_theory"])
        self.assertIn("QF_Array", rep["proof_overhead_4stage"]["by_solver_lane"]["sun_qbe_x64"]["by_theory"])

        # Cross-arch contradiction must be caught even when both use lane="cvc5"
        contra_recs = [
            _mk_sundance_rec(
                instance_id="c1", instance_field="smt2/c1.smt2", raw_logic="QF_LIA",
                lane="cvc5", verdict="sat", solve_ms=5.0, arch="x86_64", proof_mode="external",
            ),
            _mk_sundance_rec(
                instance_id="c1", instance_field="c1", raw_logic="QF_LIA",
                lane="cvc5", verdict="unsat", solve_ms=6.0, arch="aarch64", proof_mode="external",
            ),
        ]
        self.assertFalse(asb.audit_integrity(contra_recs)["integrity_ok"])

        ds = pda.records_to_dual_dataset(recs)
        self.assertEqual(len(ds["x64_rows"]), 3)
        self.assertEqual(len(ds["x64_checker_rows"]), 2)
        self.assertEqual(ds["x64_checkers"], ["sun_chk_qbe", "sun_chk_c0"])
        self.assertEqual(ds["arm64_checkers"], ["sun_chk_qbe", "sun_chk_c0"])
        # Verify fast-certified row still populates sun_qbe_cert
        nia_row = next(r for r in ds["x64_rows"] if r["id"] == "nia_u2")
        self.assertAlmostEqual(nia_row["times_ms"]["sun_qbe_cert"], 15.4, places=3)

        # Also check plot_sundance_survival.py 10-theory per-theory grid stays < 40 KB
        recs_41 = [
            _mk_sundance_rec(
                instance_id=f"lg_{i}", raw_logic=lg, lane="sun_qbe_x64",
                verdict="unsat" if i % 2 == 0 else "sat", solve_ms=2.0 + i,
                solve_only_ms=2.0 + i, solve_emit_ms=2.2 + i, check_native_ms=0.2, check_rc=1,
            )
            for i, lg in enumerate(pda.ALL_41_SMT_LOGICS)
        ]
        ds_pss = pss.records_to_arch_dataset(recs_41)
        svg_pss = pss.render_per_theory_survival_svg(ds_pss)
        pss_info = pss.validate_svg_document(svg_pss)
        self.assertLess(pss_info["bytes"], 40 * 1024)
        self.assertIn("QF_Array", svg_pss)
        self.assertIn("Other", svg_pss)

    def test_73581_synthetic_split_export_under_1mb_and_2x2_svg_under_40kb(self) -> None:
        ds = pda.build_synthetic_73k_dataset(n_instances=73581, timeout_s=15.0)
        self.assertEqual(len(ds["x64_rows"]), 73581)
        self.assertEqual(len(ds["arm64_rows"]), 73581)

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "artifacts_73k"
            sol_paths, chk_paths, mf_path, mf = pda.export_split_datasets(
                out_dir, ds, run_tag="sundance_73k_synth", commit="abc123456"
            )
            self.assertEqual([p.name for p in sol_paths], ["survival_solver.csv.xz"])
            self.assertEqual([p.name for p in chk_paths], ["survival_checker.csv.xz"])
            self.assertTrue(mf_path.is_file())
            self.assertTrue(mf["sha12_unique"])
            self.assertEqual(mf["row_count"], 73581)
            self.assertEqual(mf["logic_count"], 41)
            self.assertEqual(set(mf["theory_counts"].keys()), set(asb.ARCHIVE_THEORIES))
            self.assertLess(sol_paths[0].stat().st_size, 1_000_000)
            self.assertLess(chk_paths[0].stat().st_size, 1_000_000)

            # Verify sha12 format & uniqueness inside both compressed CSVs.
            sol_txt = lzma.decompress(sol_paths[0].read_bytes()).decode("utf-8")
            sol_body = [ln for ln in sol_txt.splitlines() if ln and not ln.startswith("#")]
            sol_reader = csv.DictReader(io.StringIO("\n".join(sol_body)))
            seen_sha: set[str] = set()
            seen_logics: set[str] = set()
            for row in sol_reader:
                sh = row["sha12"]
                self.assertRegex(sh, r"^[0-9a-f]{12}$")
                seen_sha.add(sh)
                seen_logics.add(row["logic"])
                if row["x64_sun_qbe_ms"]:
                    self.assertTrue(row["x64_sun_qbe_ms"].isdigit())
            self.assertEqual(len(seen_sha), 73581)
            self.assertEqual(len(seen_logics), 41)

            chk_txt = lzma.decompress(chk_paths[0].read_bytes()).decode("utf-8")
            chk_body = [ln for ln in chk_txt.splitlines() if ln and not ln.startswith("#")]
            chk_reader = csv.DictReader(io.StringIO("\n".join(chk_body)))
            first_chk = next(chk_reader)
            self.assertRegex(first_chk["sha12"], r"^[0-9a-f]{12}$")
            self.assertTrue(first_chk["x64_sun_chk_qbe_us"].isdigit())

            svg1 = Path(td) / "sun_73k_1.svg"
            svg2 = Path(td) / "sun_73k_2.svg"
            self.assertEqual(pda.main(["plot", "--results-dir", str(out_dir), "-o", str(svg1)]), 0)
            self.assertEqual(pda.main(["--results-dir", str(out_dir), "-o", str(svg2)]), 0)
            txt1 = svg1.read_text(encoding="utf-8")
            txt2 = svg2.read_text(encoding="utf-8")
            self.assertEqual(txt1, txt2, "2x2 dual-arch SVG must be deterministic")

            info = assert_strict_2x2_svg(self, txt1, expect_dual=True, expect_checker=True, max_curve_vertices=400)
            self.assertEqual(len(info["curve_vertices"]), 18)
            self.assertEqual(info["panels"], {"solver_x64", "solver_arm64", "checker_x64", "checker_arm64"})
            self.assertIn("Sundance-SMT (upstream)", txt1)
            self.assertIn("0 contradictions", txt1)

    def test_auto_sharding_when_payload_exceeds_budget_and_git_ref_roundtrip(self) -> None:
        ds = pda.build_synthetic_73k_dataset(n_instances=600, timeout_s=10.0)
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            repo = tmp / "repo"
            repo.mkdir()
            git = lambda *args: subprocess.run(
                ["git", "-C", str(repo), *args],
                check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )
            git("init", "-b", "main")
            git("config", "user.name", "Test User")
            git("config", "user.email", "test@example.com")
            (repo / "README.md").write_text("main\n", encoding="utf-8")
            git("add", "README.md")
            git("commit", "-m", "init")
            git("checkout", "-b", "artifacts")

            art_dir = repo / "bench" / "results" / "sun_sharded"
            old_limit = pda.MAX_DATASET_BYTES
            try:
                pda.MAX_DATASET_BYTES = 4000
                sol_ps, chk_ps, _, mf = pda.export_split_datasets(art_dir, ds, run_tag="shard_chk")
                self.assertGreaterEqual(len(sol_ps), 2)
                for p in [*sol_ps, *chk_ps]:
                    self.assertLessEqual(p.stat().st_size, 4000)
            finally:
                pda.MAX_DATASET_BYTES = old_limit

            git("add", "bench/results/sun_sharded")
            git("commit", "-m", "add sharded sundance artifacts")
            git("checkout", "main")

            svg_git = tmp / "git.svg"
            svg_dir = tmp / "dir.svg"
            proc = subprocess.run(
                [
                    sys.executable, "-B", str(SCRIPT_PATH), "plot",
                    "--git-repo", str(repo), "--git-path", "bench/results/sun_sharded",
                    "-o", str(svg_git),
                ],
                check=True, capture_output=True, text=True,
            )
            self.assertIn("Wrote", proc.stdout)

            # Verify directory reload matches git-ref load identically.
            git("checkout", "artifacts")
            self.assertEqual(pda.main(["plot", "--results-dir", str(art_dir), "-o", str(svg_dir)]), 0)
            self.assertEqual(svg_git.read_text(encoding="utf-8"), svg_dir.read_text(encoding="utf-8"))
            assert_strict_2x2_svg(self, svg_git.read_text(encoding="utf-8"))

    def test_x64_arm64_jsonl_cli_and_style_and_sha12_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            x64_jsonl = tmp / "x64.jsonl"
            arm64_jsonl = tmp / "arm64.jsonl"
            x64_recs = [
                _mk_sundance_rec(
                    instance_id=f"i_{k}", raw_logic="QF_AX" if k % 2 == 0 else "QF_BV",
                    lane="sundance_qbe" if k == 0 else "sun_qbe_x64",
                    verdict="unsat", solve_ms=5.0 + k, solve_only_ms=5.0 + k,
                    solve_emit_ms=5.5 + k, check_native_ms=0.25, check_c0_ms=0.20, check_rc=1,
                )
                for k in range(4)
            ] + [
                _mk_sundance_rec(
                    instance_id=f"i_{k}", raw_logic="QF_AX" if k % 2 == 0 else "QF_BV",
                    lane="sun_c0_x64", verdict="unsat", solve_ms=6.0 + k,
                    solve_only_ms=6.0 + k, solve_emit_ms=6.5 + k, check_native_ms=0.25, check_c0_ms=0.20, check_rc=1,
                )
                for k in range(4)
            ]
            arm64_recs = [
                _mk_sundance_rec(
                    instance_id=f"i_{k}", raw_logic="QF_AX" if k % 2 == 0 else "QF_BV",
                    lane="sun_qbe_arm64", verdict="unsat", solve_ms=5.5 + k,
                    solve_only_ms=5.5 + k, solve_emit_ms=6.0 + k, check_native_ms=0.30, check_c0_ms=0.24,
                    check_rc=1, arch="aarch64",
                )
                for k in range(4)
            ]
            x64_jsonl.write_text("\n".join(json.dumps(r) for r in x64_recs) + "\n", encoding="utf-8")
            arm64_jsonl.write_text("\n".join(json.dumps(r) for r in arm64_recs) + "\n", encoding="utf-8")

            svg_out = tmp / "cli.svg"
            self.assertEqual(
                pda.main([
                    "plot", "--x64", str(x64_jsonl), "--arm64", str(arm64_jsonl),
                    "--commit", "12345678", "-o", str(svg_out),
                ]),
                0,
            )
            assert_strict_2x2_svg(self, svg_out.read_text(encoding="utf-8"))
            self.assertEqual(pda.main(["plot", "--svg", str(svg_out), "--check-invariants"]), 0)

            with self.assertRaises(ValueError):
                pda.main(["plot", "--x64", str(x64_jsonl), "--arm64-cpu", "Google A" "xion", "-o", str(tmp / "b1.svg")])
            with self.assertRaises(ValueError):
                pda.main(["plot", "--x64", str(x64_jsonl), "--title", "Bare" "-Metal", "-o", str(tmp / "b2.svg")])
            with self.assertRaises(ValueError):
                pda.validate_svg_document(
                    '<svg xmlns="http://www.w3.org/2000/svg"><rect width="100%" height="100%" fill="#ffffff"/>'
                    '<text x="5" y="10">1.05x GM</text><path d="M0 0h5" data-survival-curve="1"/></svg>'
                )
            with self.assertRaises(ValueError):
                pda.main(["plot", "--x64", str(x64_jsonl), "--max-vertices", "401", "-o", str(tmp / "b3.svg")])

            # Verify collision detection in assign_unique_sha12
            with unittest.mock.patch.object(pda, "sha12_for_id", return_value="0123456789ab"):
                with self.assertRaises(ValueError):
                    pda.assign_unique_sha12(["inst_a", "inst_b"])

    def test_sundance_upstream_canonical_style_order_and_plotting(self) -> None:
        self.assertIn("sundance_upstream", pda.CANONICAL_SOLVER_ORDER)
        st = pda.CANONICAL_SOLVER_STYLES["sundance_upstream"]
        self.assertEqual(st["label"], "Sundance-SMT (upstream)")
        colors = [pda.CANONICAL_SOLVER_STYLES[k]["color"] for k in pda.CANONICAL_SOLVER_ORDER]
        self.assertEqual(len(colors), len(set(colors)), "Canonical solver colors must be unique")

        recs = []
        for arch, sfx in (("x86_64", "x64"), ("aarch64", "arm64")):
            bump = 1.0 if arch == "x86_64" else 1.15
            recs.extend([
                _mk_sundance_rec(
                    instance_id="lia_u1", raw_logic="QF_LIA", lane=f"sun_qbe_{sfx}",
                    verdict="unsat", solve_ms=4.0 * bump, solve_only_ms=4.0 * bump,
                    solve_emit_ms=4.5 * bump, check_native_ms=0.2, check_c0_ms=0.18,
                    check_rc=1, arch=arch,
                ),
                _mk_sundance_rec(
                    instance_id="lia_u1", raw_logic="QF_LIA", lane="sundance_upstream",
                    verdict="unsat", solve_ms=7.0 * bump, solve_only_ms=7.0 * bump,
                    solve_emit_ms=7.0 * bump, arch=arch, proof_mode="none",
                ),
                _mk_sundance_rec(
                    instance_id="lia_s1", raw_logic="QF_LIA", lane=f"sun_qbe_{sfx}",
                    verdict="sat", solve_ms=3.0 * bump, solve_only_ms=3.0 * bump,
                    solve_emit_ms=3.2 * bump, model_ok=True, arch=arch, proof_mode="model_checked",
                ),
                _mk_sundance_rec(
                    instance_id="lia_s1", raw_logic="QF_LIA", lane="sundance_upstream",
                    verdict="sat", solve_ms=5.5 * bump, solve_only_ms=5.5 * bump,
                    solve_emit_ms=5.5 * bump, arch=arch, proof_mode="none",
                ),
                _mk_sundance_rec(
                    instance_id="bv_u1", raw_logic="QF_BV", lane=f"sun_qbe_{sfx}",
                    verdict="unsat", solve_ms=6.0 * bump, solve_only_ms=6.0 * bump,
                    solve_emit_ms=6.5 * bump, check_native_ms=0.25, check_c0_ms=0.20,
                    check_rc=1, arch=arch,
                ),
                _mk_sundance_rec(
                    instance_id="bv_u1", raw_logic="QF_BV", lane="sundance_upstream",
                    verdict="unknown", solve_ms=1.0 * bump, solve_only_ms=1.0 * bump,
                    solve_emit_ms=1.0 * bump, arch=arch, proof_mode="none",
                    error_tag="unsupported_theory",
                ),
            ])
        ds = pda.records_to_dual_dataset(recs)
        self.assertEqual(ds["x64_solvers"], ["sun_qbe", "sun_qbe_cert", "sundance_upstream"])
        self.assertEqual(ds["arm64_solvers"], ["sun_qbe", "sun_qbe_cert", "sundance_upstream"])
        up_bv = next(r for r in ds["x64_rows"] if r["id"] == "bv_u1")
        self.assertNotIn("sundance_upstream", up_bv["times_ms"])

        svg_text, _ = pda.render_dual_arch_svg(ds)
        assert_strict_2x2_svg(self, svg_text, expect_dual=True, expect_checker=True)
        self.assertIn("Sundance-SMT (upstream)", svg_text)
        self.assertIn('data-solver="sundance_upstream"', svg_text)


if __name__ == "__main__":
    unittest.main()
