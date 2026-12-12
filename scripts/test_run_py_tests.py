#!/usr/bin/env python3
"""Unit tests for `scripts/run_py_tests.sh` suite scheduling and `scripts_core` wiring."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
RUN_PY_TESTS = SCRIPTS_DIR / "run_py_tests.sh"
CHECK_SH = SCRIPTS_DIR / "check.sh"


class RunPyTestsTest(unittest.TestCase):
    """Covers suite ordering, Sundance registration, `scripts_core`, and `check.sh` wiring."""

    def test_list_longest_first_and_sundance_suites(self) -> None:
        res = subprocess.run(
            ["bash", str(RUN_PY_TESTS), "--list"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        suites = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        self.assertEqual(
            suites,
            [
                "perf",
                "tools_cpc",
                "cec",
                "sundance",
                "kissat",
                "bench_sundance",
                "firewall",
                "bv_decide",
                "tools_roundtrip",
                "tools_run",
            ],
        )

    def test_help_and_unknown_suite_rejected(self) -> None:
        hlp = subprocess.run(
            ["bash", str(RUN_PY_TESTS), "--help"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=True,
        )
        self.assertIn("sundance", hlp.stdout)
        self.assertIn("bench_sundance", hlp.stdout)
        self.assertIn("tools_roundtrip", hlp.stdout)
        self.assertIn("scripts_core", hlp.stdout)
        self.assertIn("tools_cpc", hlp.stdout)
        self.assertIn("tools_run", hlp.stdout)
        self.assertIn("tools_vibebv", hlp.stdout)

        bad = subprocess.run(
            ["bash", str(RUN_PY_TESTS), "--suite", "no_such_suite"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        self.assertEqual(bad.returncode, 2)
        self.assertIn("unknown suite", bad.stderr)

    def test_check_sh_wires_scripts_core_and_sundance(self) -> None:
        check_txt = CHECK_SH.read_text(encoding="utf-8")
        self.assertIn("--suite scripts_core", check_txt)
        self.assertIn("unittest discover", check_txt)
        self.assertIn("sundance:^scripts/sundance/", check_txt)
        self.assertIn("bench_sundance:^(scripts|bench)/sundance/", check_txt)
        self.assertIn("tools_cpc:^tools/cpc/", check_txt)
        self.assertIn("tools_run:^tools/leanqbe_run/", check_txt)

        self.assertTrue((REPO_ROOT / "scripts" / "sundance" / "test_sundance_fuzzers.py").is_file())
        self.assertTrue((REPO_ROOT / "scripts" / "sundance" / "test_sundance_oracles.py").is_file())
        self.assertTrue((REPO_ROOT / "bench" / "sundance" / "test_multilane_bench.py").is_file())
        self.assertTrue((REPO_ROOT / "bench" / "sundance" / "test_suite_curation.py").is_file())

    def test_scripts_core_parallel_pass_fail_and_cwd_independence(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            scripts = root / "scripts"
            sub = scripts / "subpkg"
            sub.mkdir(parents=True)
            shutil.copy2(RUN_PY_TESTS, scripts / "run_py_tests.sh")

            (scripts / "test_alpha.py").write_text(
                "import os, unittest\n"
                "class A(unittest.TestCase):\n"
                "    def test_ok(self):\n"
                "        self.assertEqual(os.path.basename(os.getcwd()), 'repo')\n",
                encoding="utf-8",
            )
            (scripts / "test_beta.py").write_text(
                "import unittest\n"
                "class B(unittest.TestCase):\n"
                "    def test_ok(self):\n"
                "        self.assertTrue(True)\n",
                encoding="utf-8",
            )
            (sub / "__init__.py").write_text("", encoding="utf-8")
            (sub / "test_ignored.py").write_text(
                "import unittest\n"
                "class Ignored(unittest.TestCase):\n"
                "    def test_should_not_run(self):\n"
                "        raise AssertionError('subdir test must not run in scripts_core')\n",
                encoding="utf-8",
            )

            outside_cwd = Path(td)
            ok = subprocess.run(
                ["bash", str(scripts / "run_py_tests.sh"), "--suite", "scripts_core", "-j", "2"],
                cwd=str(outside_cwd),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
            self.assertIn("total=2 tests across 2 suites, failed=0", ok.stdout)
            self.assertNotIn("test_ignored", ok.stdout)

            # Failing test should print after passing tests so tail captures it cleanly.
            (scripts / "test_alpha.py").write_text(
                "import unittest\n"
                "class A(unittest.TestCase):\n"
                "    def test_fail(self):\n"
                "        self.fail('synthetic-failure-marker')\n",
                encoding="utf-8",
            )
            bad = subprocess.run(
                ["bash", str(scripts / "run_py_tests.sh"), "--suite", "scripts_core", "-j", "2"],
                cwd=str(outside_cwd),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("total=2 tests across 2 suites, failed=1", bad.stdout)
            self.assertIn("synthetic-failure-marker", bad.stdout)
            self.assertLess(bad.stdout.index("[PASS]"), bad.stdout.index("[FAIL]"))

    def test_tools_suites_registered_and_dispatch(self) -> None:
        for rel in (
            "tools/roundtrip_audit/test_roundtrip_audit.py",
            "tools/cpc/test_cpc_tools.py",
            "tools/leanqbe_run/test_leanqbe_run.py",
            "tools/vibebv/test_vibebv.py",
        ):
            self.assertTrue((REPO_ROOT / rel).is_file(), f"missing {rel}")

        rt = subprocess.run(
            ["bash", str(RUN_PY_TESTS), "--suite", "tools_roundtrip"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(rt.returncode, 0, rt.stdout + rt.stderr)
        self.assertIn("[PASS] tools_roundtrip", rt.stdout)
        self.assertIn("total=7 tests across 1 suites, failed=0", rt.stdout)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            (root / "scripts").mkdir(parents=True)
            shutil.copy2(RUN_PY_TESTS, root / "scripts" / "run_py_tests.sh")
            for sub in ("roundtrip_audit", "cpc", "leanqbe_run", "vibebv"):
                d = root / "tools" / sub
                d.mkdir(parents=True)
                (d / "test_smoke.py").write_text(
                    "import unittest\n"
                    "class T(unittest.TestCase):\n"
                    "    def test_ok(self):\n"
                    "        self.assertTrue(True)\n",
                    encoding="utf-8",
                )
            syn = subprocess.run(
                [
                    "bash",
                    str(root / "scripts" / "run_py_tests.sh"),
                    "--suite",
                    "tools_roundtrip",
                    "--suite",
                    "tools_cpc",
                    "--suite",
                    "tools_run",
                    "--suite",
                    "tools_vibebv",
                    "-j",
                    "4",
                ],
                cwd=str(td),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(syn.returncode, 0, syn.stdout + syn.stderr)
            self.assertIn("total=4 tests across 4 suites, failed=0", syn.stdout)
            for suite in ("tools_roundtrip", "tools_cpc", "tools_run", "tools_vibebv"):
                self.assertIn(f"[PASS] {suite}", syn.stdout)

    def test_kissat_fi_archive_e2e_gated_for_no_lake_runs(self) -> None:
        base_env = {
            k: v for k, v in os.environ.items()
            if k not in ("RUN_FI_ARCHIVE_E2E", "CHECK_NO_LAKE_TESTS")
        }
        no_lake_env = {**base_env, "CHECK_NO_LAKE_TESTS": "1"}
        worker_py = REPO_ROOT / "bench" / "kissat" / "test_fi_archive_worker.py"
        e2e_case = "TestFiArchiveWorker.test_end_to_end_build_smoke_and_oom_retry_timeout"
        skip_cases = [
            ("discovery", [sys.executable, "-B", "-m", "unittest", f"bench.kissat.test_fi_archive_worker.{e2e_case}"], base_env),
            ("main_fast", [sys.executable, "-B", str(worker_py), "--fast", e2e_case], base_env),
            ("main_no_lake", [sys.executable, "-B", str(worker_py), e2e_case], no_lake_env),
        ]
        for label, cmd, env in skip_cases:
            res = subprocess.run(
                cmd, cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, timeout=15, check=False
            )
            combined = res.stdout + res.stderr
            self.assertEqual(res.returncode, 0, f"{label}: {combined}")
            self.assertIn("skipped=1", combined, f"{label}: {combined}")

        # Isolated fast unit test in test_fi_archive_worker.py still runs under CHECK_NO_LAKE_TESTS=1.
        fast_unit = subprocess.run(
            [
                sys.executable, "-B", "-m", "unittest",
                "bench.kissat.test_fi_archive_worker.TestFiArchiveWorker.test_unknown_verdict_not_coerced_to_sat",
            ],
            cwd=str(REPO_ROOT), env=no_lake_env, capture_output=True, text=True, timeout=15, check=False,
        )
        fast_out = fast_unit.stdout + fast_unit.stderr
        self.assertEqual(fast_unit.returncode, 0, fast_out)
        self.assertIn("Ran 1 test", fast_out)
        self.assertNotIn("skipped=", fast_out)

        # Synthetic `--suite kissat` dispatch under CHECK_NO_LAKE_TESTS=1 discovers without __main__.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            (root / "scripts").mkdir(parents=True)
            (root / "bench" / "kissat").mkdir(parents=True)
            shutil.copy2(RUN_PY_TESTS, root / "scripts" / "run_py_tests.sh")
            (root / "bench" / "kissat" / "test_fi_archive_worker.py").write_text(
                "import os, unittest\n"
                "class W(unittest.TestCase):\n"
                "    def test_fast(self):\n"
                "        self.assertEqual(os.environ.get('CHECK_NO_LAKE_TESTS'), '1')\n"
                "    @unittest.skipUnless(os.environ.get('RUN_FI_ARCHIVE_E2E') == '1', 'gated')\n"
                "    def test_e2e(self):\n"
                "        raise AssertionError('must not run E2E under kissat discovery')\n"
                "if __name__ == '__main__':\n"
                "    if os.environ.get('CHECK_NO_LAKE_TESTS') != '1':\n"
                "        os.environ.setdefault('RUN_FI_ARCHIVE_E2E', '1')\n"
                "    unittest.main()\n",
                encoding="utf-8",
            )
            ks = subprocess.run(
                ["bash", str(root / "scripts" / "run_py_tests.sh"), "--suite", "kissat"],
                cwd=str(root), env=no_lake_env, capture_output=True, text=True, timeout=15, check=False,
            )
            self.assertEqual(ks.returncode, 0, ks.stdout + ks.stderr)
            self.assertIn("[PASS] kissat", ks.stdout)
            self.assertIn("total=2 tests across 1 suites, failed=0", ks.stdout)

    def test_tools_run_zero_lake_unit_suite_passes_fast(self) -> None:
        base_env = {
            k: v
            for k, v in os.environ.items()
            if k not in ("RUN_LEANQBE_RUN_E2E", "CHECK_NO_LAKE_TESTS")
        }
        res = subprocess.run(
            ["bash", str(RUN_PY_TESTS), "--suite", "tools_run"],
            cwd=str(REPO_ROOT),
            env=base_env,
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("[PASS] tools_run", res.stdout)
        self.assertIn("across 1 suites, failed=0", res.stdout)


if __name__ == "__main__":
    unittest.main()
