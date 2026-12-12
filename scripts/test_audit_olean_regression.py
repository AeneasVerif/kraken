#!/usr/bin/env python3
"""Deterministic regression & git-diff unit tests for `scripts/_audit_olean_regression.py`."""

from __future__ import annotations

import ast
import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import _audit_olean_regression as aor  # noqa: E402
import audit_olean_bloat as aob  # noqa: E402


def _git_env(ts: int) -> dict[str, str]:
    return {
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_AUTHOR_DATE": f"{ts} +0000",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
        "GIT_COMMITTER_DATE": f"{ts} +0000",
    }


def _write_mod_artifacts(
    d: Path, mod: str, pub_sz: int, priv_sz: int | None, mtime: int
) -> None:
    pub_p = d / (mod.replace(".", "/") + ".olean")
    pub_p.parent.mkdir(parents=True, exist_ok=True)
    pub_p.write_bytes(b"LEAN" + b"X" * pub_sz)
    os.utime(pub_p, (mtime, mtime))
    if priv_sz is not None:
        priv_p = d / (mod.replace(".", "/") + ".olean.private")
        priv_p.write_bytes(b"LEAN" + b"P" * priv_sz)
        os.utime(priv_p, (mtime, mtime))


def _run_aob(repo: Path, *extra: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"), "--root", str(repo), *extra],
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
    )


def _init_repo_with_warm(
    base_dir: Path, files: dict[str, str], ts: int
) -> tuple[Path, Path, Path, Path]:
    """Create a git repo with `.gitignore` for `.lake/` and a matching clean `warm_wt` clone."""
    repo = base_dir / "repo"
    warm_wt = base_dir / "warm_wt"
    local_dir = repo / ".lake" / "build" / "lib" / "lean"
    warm_dir = warm_wt / ".lake" / "build" / "lib" / "lean"
    repo.mkdir(parents=True)
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
    (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
    for rel, body in files.items():
        p = repo / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body, encoding="utf-8")
    subprocess.run(["git", "add", ".gitignore", *files.keys()], cwd=repo, check=True, timeout=30)
    subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=_git_env(ts), check=True, timeout=30)
    subprocess.run(["git", "clone", "-q", str(repo), str(warm_wt)], check=True, timeout=30)
    local_dir.mkdir(parents=True)
    warm_dir.mkdir(parents=True)
    return repo, warm_wt, local_dir, warm_dir


class TestAuditOleanRegression(unittest.TestCase):
    """Covers pub/priv git-diff regressions, warm parity, split/rename math, and edge cases."""

    def test_pub_regression_guard_rdeps_scoping_and_baselines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, _warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "BaseMod.lean": "module\npublic def x : Nat := 1\n",
                    "UserMod.lean": "module\npublic import BaseMod\ntheorem u : True := trivial\n",
                    "Unrelated.lean": "module\ntheorem un : True := trivial\n",
                },
                t0,
            )

            # Warm baseline has small BaseMod + UserMod, and a huge 10 MB Unrelated.olean.
            for nm, sz in (("BaseMod", 500_000), ("UserMod", 500_000), ("Unrelated", 10_000_000)):
                _write_mod_artifacts(warm_dir, nm, sz, 10_000, t0 + 100)

            # Non-.lean edit -> 0 rdeps -> passes even with small threshold.
            (repo / "README.md").write_text("hi\n", encoding="utf-8")
            proc_nonlean = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-pub-regression", "0.1", "--json",
            )
            self.assertEqual(proc_nonlean.returncode, 0, proc_nonlean.stderr)
            self.assertEqual(json.loads(proc_nonlean.stdout)["pub_regression"]["rdeps_count"], 0)

            # Edit BaseMod.lean publicly; rebuild UserMod locally with +6 MB bloat (Unrelated untouched).
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "BaseMod", 600_000, 10_000, t0 + 300)
            _write_mod_artifacts(local_dir, "UserMod", 6_500_000, 10_000, t0 + 300)

            # Unrelated is 10 MB, but only BaseMod (+0.1 MB) and rdep UserMod (+6.0 MB) = +6.1 MB count.
            proc_pass = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-pub-regression", "7.0", "--json",
            )
            self.assertEqual(proc_pass.returncode, 0, proc_pass.stderr)
            reg_ok = json.loads(proc_pass.stdout)["pub_regression"]
            self.assertFalse(reg_ok["exceeded"])
            self.assertEqual(reg_ok["checked_count"], 2)
            self.assertAlmostEqual(reg_ok["total_delta_mb"], 6.1, places=2)

            proc_fail = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-pub-regression", "5.0",
            )
            self.assertEqual(proc_fail.returncode, 1)
            self.assertIn("FAIL (delta=+6.10 MB, limit=5.00 MB)", proc_fail.stdout)
            self.assertIn("UserMod", proc_fail.stdout)

            # `--base-json` and `--base-olean-dir` work equivalently without `warm_dir`.
            base_json_path = base_dir / "base.json"
            base_json_path.write_text(
                json.dumps({
                    "top_oleans": [
                        {"module": "BaseMod", "pub_bytes": 500_004},
                        {"module": "UserMod", "pub_bytes": 500_004},
                    ]
                }),
                encoding="utf-8",
            )
            for extra_args in (["--base-json", str(base_json_path)], ["--base-olean-dir", str(warm_dir)]):
                proc_explicit = _run_aob(
                    repo, "--no-warm-fallback", "--base", "HEAD",
                    "--top", "0", "--fail-on-pub-regression", "5.0", *extra_args, "--json",
                )
                self.assertEqual(proc_explicit.returncode, 1)
                reg_ex = json.loads(proc_explicit.stdout)["pub_regression"]
                self.assertTrue(reg_ex["exceeded"])
                self.assertAlmostEqual(reg_ex["total_delta_mb"], 6.1, places=2)

    def test_git_subprocess_calls_pass_timeout_and_propagate_timeout_expired(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            (repo / "A.lean").write_text("module\n", encoding="utf-8")

            seen_timeouts: list[object] = []
            seen_cmds: list[list[str]] = []

            def fake_run(cmd, *args, **kwargs):
                seen_timeouts.append(kwargs.get("timeout"))
                seen_cmds.append(list(cmd))
                if "diff" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout="A.lean\n", stderr="")
                if "ls-files" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout=b"", stderr=b"")

            with mock.patch.object(aob.subprocess, "run", side_effect=fake_run):
                changed = aob.list_changed_lean_files(repo, "HEAD")
                self.assertEqual(changed, [repo / "A.lean"])
                self.assertTrue(aob._module_existed_at_git_ref(repo, "HEAD", "A"))

            self.assertEqual(len(seen_timeouts), 3)
            for t in seen_timeouts:
                self.assertEqual(t, aob.GIT_SUBPROCESS_TIMEOUT_SEC)
                self.assertGreater(t, 0)
            # P2-3: both git diff and git ls-files in list_changed_lean_files pass core.quotepath=false.
            for cmd in seen_cmds[:2]:
                self.assertIn("core.quotepath=false", cmd)

            with mock.patch.object(
                aob.subprocess,
                "run",
                side_effect=subprocess.TimeoutExpired(cmd=["git"], timeout=30.0),
            ):
                with self.assertRaises(subprocess.TimeoutExpired):
                    aob.list_changed_lean_files(repo, "HEAD")
                with self.assertRaises(subprocess.TimeoutExpired):
                    aob._module_existed_at_git_ref(repo, "HEAD", "A")

    def test_all_subprocess_calls_specify_timeout(self) -> None:
        missing: list[str] = []
        for path in (Path(aob.__file__), Path(aor.__file__)):
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src)
            for node in ast.walk(tree):
                if (
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Attribute)
                    and isinstance(node.func.value, ast.Name)
                    and node.func.value.id == "subprocess"
                    and node.func.attr in ("run", "check_output", "check_call", "call")
                ):
                    if not any(kw.arg == "timeout" for kw in node.keywords):
                        missing.append(f"{path.name}:{node.lineno}")
        self.assertEqual(missing, [], f"subprocess call(s) missing timeout=: {missing}")

    def test_priv_regression_guard_ratchet_and_unbaselined_existing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, _warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "BaseMod.lean": "module\ndef x : Nat := 1\n",
                    "UserMod.lean": "module\npublic import BaseMod\ntheorem u : True := trivial\n",
                    "UnbaselinedMod.lean": "module\ndef ub : Nat := 0\n",
                    "Unrelated.lean": "module\ntheorem un : True := trivial\n",
                },
                t0,
            )

            for nm, p_sz in (("BaseMod", 500_000), ("UserMod", 500_000), ("Unrelated", 10_000_000)):
                _write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 100)

            # 1. Non-.lean edit skips `.olean` dir scanning completely via fast-path.
            (repo / "NOTES.md").write_text("docs\n", encoding="utf-8")
            buf = io.StringIO()
            with mock.patch.object(aob, "_scan_and_census_olean_dirs") as mock_scan:
                with contextlib.redirect_stdout(buf):
                    rc = aob.main([
                        "--root", str(repo), "--warm-dir", str(warm_dir), "--base", "HEAD",
                        "--top", "0", "--no-census", "--fail-on-priv-regression", "0.0", "--json",
                    ])
                self.assertEqual(rc, 0)
                self.assertEqual(json.loads(buf.getvalue())["priv_regression"]["rdeps_count"], 0)
                mock_scan.assert_not_called()

            # 2. Shrink BaseMod priv + unchanged UserMod + pre-existing UnbaselinedMod absent from warm -> OK!
            (repo / "BaseMod.lean").write_text("module\ndef x : Nat := 2\n", encoding="utf-8")
            (repo / "UnbaselinedMod.lean").write_text("module\ndef ub : Nat := 1\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            os.utime(repo / "UnbaselinedMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 400_000, t0 + 300)
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 300)
            _write_mod_artifacts(local_dir, "UnbaselinedMod", 10_000, 3_000_000, t0 + 300)

            proc_ok = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            priv_ok = json.loads(proc_ok.stdout)["priv_regression"]
            self.assertFalse(priv_ok["exceeded"])
            self.assertEqual(priv_ok["checked_count"], 2)
            self.assertEqual(priv_ok["unbaselined_count"], 1)
            self.assertAlmostEqual(priv_ok["total_delta_mb"], -0.1, places=2)

            # 3. Grow UserMod `.olean.private` by +150 KB -> net +50 KB fails strict 0.0 MB ratchet.
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 650_000, t0 + 400)
            proc_fail = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0",
            )
            self.assertEqual(proc_fail.returncode, 1)
            self.assertIn("priv regression check", proc_fail.stdout)
            self.assertIn("FAIL (delta=+0.05 MB, limit=0.00 MB)", proc_fail.stdout)
            self.assertIn("UserMod", proc_fail.stdout)

            # Raising threshold to 0.1 MB passes; `--base-json` & `--base-olean-dir` match equivalently.
            proc_tol = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.1", "--json",
            )
            self.assertEqual(proc_tol.returncode, 0, proc_tol.stderr)
            base_json_path = base_dir / "base.json"
            base_json_path.write_text(
                json.dumps({
                    "top_oleans": [
                        {"module": "BaseMod", "priv_bytes": 500_004},
                        {"module": "UserMod", "priv_bytes": 500_004},
                    ]
                }),
                encoding="utf-8",
            )
            for extra_args in (["--base-json", str(base_json_path)], ["--base-olean-dir", str(warm_dir)]):
                proc_ex = _run_aob(
                    repo, "--no-warm-fallback", "--base", "HEAD",
                    "--top", "0", "--fail-on-priv-regression", "0.0", *extra_args, "--json",
                )
                self.assertEqual(proc_ex.returncode, 1)
                self.assertAlmostEqual(json.loads(proc_ex.stdout)["priv_regression"]["total_delta_mb"], 0.05, places=2)

            # 4. Brand-new additive module is reported in `new_modules_mb` (passing 0.0 MB ratchet)
            #    while existing-module bloat still fails, and `baseline_kind == "none"` stays unbaselined.
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 500_000, t0 + 400)
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 400)
            (repo / "NewMod.lean").write_text("module\ndef n : Nat := 1\n", encoding="utf-8")
            os.utime(repo / "NewMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "NewMod", 10_000, 200_000, t0 + 400)

            proc_new_ok = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_new_ok.returncode, 0, proc_new_ok.stderr)
            new_reg = json.loads(proc_new_ok.stdout)["priv_regression"]
            self.assertFalse(new_reg["exceeded"])
            self.assertEqual(new_reg["new_modules_count"], 1)
            self.assertAlmostEqual(new_reg["new_modules_mb"], 0.2, places=2)
            self.assertAlmostEqual(new_reg["total_delta_mb"], 0.0, places=2)

            # Bloating an existing module alongside a brand-new module still fails the 0.0 MB ratchet.
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 550_000, t0 + 450)
            proc_new_plus_bloat = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_new_plus_bloat.returncode, 1)
            bloat_reg = json.loads(proc_new_plus_bloat.stdout)["priv_regression"]
            self.assertAlmostEqual(bloat_reg["total_delta_mb"], 0.05, places=2)
            self.assertAlmostEqual(bloat_reg["new_modules_mb"], 0.2, places=2)
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 460)

            proc_no_base = _run_aob(
                repo, "--no-warm-fallback", "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_no_base.returncode, 0, proc_no_base.stderr)
            nb_reg = json.loads(proc_no_base.stdout)["priv_regression"]
            self.assertEqual(nb_reg["baseline_kind"], "none")
            self.assertEqual(nb_reg["checked_count"], 0)

    def test_priv_regression_prefers_local_over_newer_warm_and_credits_renames_deletes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, _warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "BaseMod.lean": "module\npublic def x : Nat := 1\n",
                    "UserMod.lean": "module\npublic import BaseMod\ndef u : Nat := x\n",
                    "HelperMod.lean": "module\ndef h : Nat := 7\n",
                },
                t0,
            )

            for nm, p_sz in (("BaseMod", 400_000), ("UserMod", 500_000), ("HelperMod", 300_000)):
                _write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 100)

            # [P1-19]: Local builds bloated UserMod at t0+300, then warm refreshes at t0+800 (newer mtime!).
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 400_000, t0 + 300)
            _write_mod_artifacts(local_dir, "UserMod", 10_000, 650_000, t0 + 300)
            for nm, p_sz in (("BaseMod", 400_000), ("UserMod", 500_000), ("HelperMod", 300_000)):
                _write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 800)

            proc_p19 = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_p19.returncode, 1)
            reg_p19 = json.loads(proc_p19.stdout)["priv_regression"]
            self.assertTrue(reg_p19["exceeded"])
            self.assertAlmostEqual(reg_p19["total_delta_mb"], 0.15, places=2)
            by_mod_p19 = {it["module"]: it for it in reg_p19["items"]}
            self.assertEqual(by_mod_p19["UserMod"]["source"], "local")

            # If UserMod was NOT built in local at all, warm is never compared against warm as checked,
            # AND UserMod is explicitly reported in unbuilt_rdeps + unbaselined_count (P1-6).
            (local_dir / "UserMod.olean").unlink()
            (local_dir / "UserMod.olean.private").unlink()
            proc_unbuilt = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_unbuilt.returncode, 0, proc_unbuilt.stderr)
            reg_unbuilt = json.loads(proc_unbuilt.stdout)["priv_regression"]
            self.assertEqual([it["module"] for it in reg_unbuilt["items"]], ["BaseMod"])
            self.assertEqual(reg_unbuilt["unbaselined_count"], 1)
            self.assertEqual(reg_unbuilt["unbuilt_rdeps_count"], 1)
            self.assertEqual(reg_unbuilt["unbuilt_rdeps"], ["UserMod"])

            # [P1-21a]: Pure `git mv UserMod.lean RenamedUser.lean` gets UserMod's 500 KB baseline credit.
            subprocess.run(["git", "checkout", "-q", "BaseMod.lean"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "mv", "UserMod.lean", "RenamedUser.lean"], cwd=repo, check=True, timeout=30)
            os.utime(repo / "RenamedUser.lean", (t0 + 250, t0 + 250))
            _write_mod_artifacts(local_dir, "RenamedUser", 10_000, 500_000, t0 + 400)
            proc_mv_ok = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_mv_ok.returncode, 0, proc_mv_ok.stderr)
            reg_mv_ok = json.loads(proc_mv_ok.stdout)["priv_regression"]
            self.assertEqual(reg_mv_ok["new_modules_count"], 0)
            self.assertEqual(reg_mv_ok["checked_count"], 1)
            self.assertAlmostEqual(reg_mv_ok["total_delta_mb"], 0.0, places=2)

            # Bloating during `git mv` still fails against the old module's baseline!
            _write_mod_artifacts(local_dir, "RenamedUser", 10_000, 620_000, t0 + 450)
            proc_mv_bloat = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_mv_bloat.returncode, 1)
            self.assertAlmostEqual(
                json.loads(proc_mv_bloat.stdout)["priv_regression"]["total_delta_mb"], 0.12, places=2
            )

            # [P1-21b]: Merging/deleting HelperMod (-300 KB credit) offsets +250 KB growth in BaseMod (-50 KB net).
            _write_mod_artifacts(local_dir, "RenamedUser", 10_000, 500_000, t0 + 460)
            subprocess.run(["git", "rm", "-q", "HelperMod.lean"], cwd=repo, check=True, timeout=30)
            (repo / "BaseMod.lean").write_text(
                "module\npublic def x : Nat := 2\npublic def h : Nat := 7\n", encoding="utf-8"
            )
            os.utime(repo / "BaseMod.lean", (t0 + 450, t0 + 450))
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 650_000, t0 + 500)
            proc_del_credit = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_del_credit.returncode, 0, proc_del_credit.stderr)
            reg_del = json.loads(proc_del_credit.stdout)["priv_regression"]
            self.assertEqual(reg_del["deleted_modules_count"], 1)
            self.assertAlmostEqual(reg_del["deleted_credit_mb"], 0.3, places=2)
            self.assertAlmostEqual(reg_del["total_delta_mb"], -0.05, places=2)

    def test_warm_root_parity_fails_closed_and_skips_existence_probe(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "BaseMod.lean": "module\npublic def x : Nat := 1\n",
                    "UserMod.lean": "module\npublic import BaseMod\ndef u : Nat := x\n",
                },
                t0,
            )

            _write_mod_artifacts(warm_dir, "BaseMod", 10_000, 400_000, t0 + 100)
            _write_mod_artifacts(warm_dir, "UserMod", 10_000, 400_000, t0 + 100)
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            (repo / "NewMod.lean").write_text("module\ndef n : Nat := 1\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            os.utime(repo / "NewMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 500_000, t0 + 300)
            _write_mod_artifacts(local_dir, "NewMod", 10_000, 200_000, t0 + 300)

            olean_dirs = [("local", local_dir), ("warm", warm_dir)]
            cur_stats, _, _, _ = aob._scan_and_census_olean_dirs(
                olean_dirs, source_root=repo, fresh_only=True, prefer_local=True
            )
            rdeps = ["BaseMod", "UserMod", "NewMod"]

            # 1. Matching clean HEAD -> trusts warm baseline and flags BaseMod +100 KB growth.
            ok_rep = aob.check_priv_regression(repo, "HEAD", 0.0, cur_stats, olean_dirs=olean_dirs, rdeps=rdeps)
            self.assertTrue(ok_rep.baseline_kind.startswith("warm:"))
            self.assertTrue(ok_rep.exceeded)
            self.assertEqual(ok_rep.new_modules_count, 1)
            self.assertEqual(ok_rep.unbuilt_rdeps_count, 1)
            self.assertEqual(ok_rep.unbuilt_rdeps, ["UserMod"])

            # 2. TimeoutExpired, empty SHA / non-zero rev-parse, or HEAD mismatch -> warm-stale & skips existence probe.
            orig_run = subprocess.run

            def _check_stale(run_patch, expect_unbaselined: int = 3) -> None:
                with (
                    mock.patch.object(aor, "_module_existed_at_git_ref") as mock_exist,
                    run_patch,
                ):
                    for fn in (aob.check_priv_regression, aob.check_pub_regression):
                        rep = fn(repo, "HEAD", 0.0, cur_stats, olean_dirs=olean_dirs, rdeps=rdeps)
                        self.assertTrue(rep.baseline_kind.startswith("warm-stale:"), rep.baseline_kind)
                        self.assertEqual(rep.checked_count, 0)
                        self.assertEqual(rep.new_modules_count, 0)
                        self.assertEqual(rep.unbaselined_count, expect_unbaselined)
                        self.assertEqual(rep.unbuilt_rdeps_count, 1)
                        self.assertFalse(rep.exceeded)
                    mock_exist.assert_not_called()

            def run_timeout(cmd, *args, **kwargs):
                if "rev-parse" in cmd and "--is-inside-work-tree" not in cmd:
                    raise subprocess.TimeoutExpired(cmd=cmd, timeout=5)
                return orig_run(cmd, *args, **kwargs)

            def run_empty_sha(cmd, *args, **kwargs):
                if "rev-parse" in cmd and "--is-inside-work-tree" not in cmd:
                    return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="err")
                return orig_run(cmd, *args, **kwargs)

            _check_stale(mock.patch.object(aob.subprocess, "run", side_effect=run_timeout))
            _check_stale(mock.patch.object(aob.subprocess, "run", side_effect=run_empty_sha))

            (warm_wt / "Extra.lean").write_text("module\n", encoding="utf-8")
            subprocess.run(["git", "add", "Extra.lean"], cwd=warm_wt, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "drift"], cwd=warm_wt, env=_git_env(t0), check=True, timeout=30)
            _check_stale(contextlib.nullcontext())

    def test_p1_4_split_file_and_delete_recreate_no_phantom_credit(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, _warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "B.lean": "module\ndef b : Nat := 1\n",
                    "U.lean": "module\ndef u : Nat := 1\n",
                    "OldBig.lean": "module\ndef ob : Nat := 1\n",
                },
                t0,
            )
            _write_mod_artifacts(warm_dir, "B", 10_000, 5_000_000, t0 + 100)
            _write_mod_artifacts(warm_dir, "U", 10_000, 1_000_000, t0 + 100)
            _write_mod_artifacts(warm_dir, "OldBig", 10_000, 1_000_000, t0 + 100)

            # Case 1: Split B (5.0 MB -> 0.1 MB) + bloated new shard C (9.8 MB) -> MUST FAIL (+4.9 MB).
            (repo / "B.lean").write_text("module\ndef b : Nat := 2\n", encoding="utf-8")
            (repo / "C.lean").write_text("module\ndef c : Nat := 999\n", encoding="utf-8")
            os.utime(repo / "B.lean", (t0 + 200, t0 + 200))
            os.utime(repo / "C.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "B", 10_000, 100_000, t0 + 300)
            _write_mod_artifacts(local_dir, "C", 10_000, 9_800_000, t0 + 300)

            proc_split = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_split.returncode, 1)
            reg_split = json.loads(proc_split.stdout)["priv_regression"]
            self.assertTrue(reg_split["exceeded"])
            self.assertAlmostEqual(reg_split["total_delta_mb"], 4.9, places=2)

            # Case 2: Split B (-4.9 MB) + unrelated bloat U (+4.9 MB, so existing_delta==0!) + C (+9.8 MB) -> +9.8 MB!
            (repo / "U.lean").write_text("module\ndef u : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "U.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "U", 10_000, 5_900_000, t0 + 300)
            proc_subsidy = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_subsidy.returncode, 1)
            reg_sub = json.loads(proc_subsidy.stdout)["priv_regression"]
            self.assertAlmostEqual(reg_sub["total_delta_mb"], 9.8, places=2)

            # Case 3: Genuine diet split B (5.0 -> 0.1 MB) + C (2.0 MB), U unchanged -> -2.9 MB PASS!
            subprocess.run(["git", "checkout", "-q", "U.lean"], cwd=repo, check=True, timeout=30)
            _write_mod_artifacts(local_dir, "C", 10_000, 2_000_000, t0 + 350)
            proc_diet = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_diet.returncode, 0, proc_diet.stderr)
            self.assertAlmostEqual(json.loads(proc_diet.stdout)["priv_regression"]["total_delta_mb"], -2.9, places=2)

            # Case 4: Delete OldBig (1.0 MB) + add NewBig (10.0 MB, untracked) -> MUST FAIL (+9.0 MB)!
            subprocess.run(["git", "checkout", "-q", "B.lean"], cwd=repo, check=True, timeout=30)
            (repo / "C.lean").unlink()
            subprocess.run(["git", "rm", "-q", "OldBig.lean"], cwd=repo, check=True, timeout=30)
            (repo / "NewBig.lean").write_text("module\ndef nb : Nat := 42\n", encoding="utf-8")
            os.utime(repo / "NewBig.lean", (t0 + 400, t0 + 400))
            _write_mod_artifacts(local_dir, "NewBig", 10_000, 10_000_000, t0 + 450)
            proc_del_rec = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_del_rec.returncode, 1)
            reg_dr = json.loads(proc_del_rec.stdout)["priv_regression"]
            self.assertTrue(reg_dr["exceeded"])
            self.assertAlmostEqual(reg_dr["total_delta_mb"], 9.0, places=2)

    def test_p1_4_overwrite_rename_accounts_for_both_baselines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            old_body = "\n".join(f"def old_fn_{i} : Nat := {i}" for i in range(40)) + "\n"
            repo, _warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "OldMod.lean": "module\n" + old_body,
                    "TargetMod.lean": "module\ndef tgt : Nat := 1\n",
                },
                t0,
            )
            # Combined base = TargetMod (500 KB) + OldMod (1.0 MB) = 1.5 MB.
            _write_mod_artifacts(warm_dir, "OldMod", 10_000, 1_000_000, t0 + 100)
            _write_mod_artifacts(warm_dir, "TargetMod", 10_000, 500_000, t0 + 100)

            subprocess.run(["git", "mv", "-f", "OldMod.lean", "TargetMod.lean"], cwd=repo, check=True, timeout=30)
            os.utime(repo / "TargetMod.lean", (t0 + 200, t0 + 200))

            # TargetMod is 1.0 MB (same as OldMod; prior 500 KB TargetMod gone) -> net -0.5 MB PASS!
            _write_mod_artifacts(local_dir, "TargetMod", 10_000, 1_000_000, t0 + 300)
            proc_ok = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            reg_ok = json.loads(proc_ok.stdout)["priv_regression"]
            self.assertEqual(reg_ok["deleted_modules_count"], 1)
            self.assertAlmostEqual(reg_ok["total_delta_mb"], -0.5, places=2)

            # Bloating overwritten TargetMod to 1.6 MB (> 1.5 MB combined) -> net +0.1 MB FAIL!
            _write_mod_artifacts(local_dir, "TargetMod", 10_000, 1_600_000, t0 + 350)
            proc_fail = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_fail.returncode, 1)
            self.assertAlmostEqual(json.loads(proc_fail.stdout)["priv_regression"]["total_delta_mb"], 0.1, places=2)

    def test_p1_5_warm_root_stale_fails_closed_on_missing_git_symlinks_dirty_and_stale_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {"BaseMod.lean": "module\ndef x : Nat := 1\n"},
                t0,
            )

            # 1. Clean matching warm_wt -> not stale.
            self.assertFalse(aor._check_warm_root_stale(repo, warm_dir, "HEAD"))

            # 2. Missing `.git` -> MUST fail closed (return True)!
            no_git_warm = base_dir / "no_git" / ".lake" / "build" / "lib" / "lean"
            no_git_warm.mkdir(parents=True)
            self.assertTrue(aor._check_warm_root_stale(repo, no_git_warm, "HEAD"))

            # 3. Broken `.git` symlink -> MUST fail closed (return True)!
            broken_wt = base_dir / "broken_git"
            broken_lean = broken_wt / ".lake" / "build" / "lib" / "lean"
            broken_lean.mkdir(parents=True)
            (broken_wt / ".git").symlink_to(base_dir / "does_not_exist")
            self.assertTrue(aor._check_warm_root_stale(repo, broken_lean, "HEAD"))

            # 4. Symlinked `warm_d` -> MUST fail closed (return True)!
            sym_parent = base_dir / "sym_wt" / ".lake" / "build" / "lib"
            sym_parent.mkdir(parents=True)
            sym_lean = sym_parent / "lean"
            sym_lean.symlink_to(warm_dir, target_is_directory=True)
            self.assertTrue(aor._check_warm_root_stale(repo, sym_lean, "HEAD"))

            # 5. Symlink loop `warm_d` -> MUST fail closed (return True)!
            loop_a = base_dir / "loop_a"
            loop_b = base_dir / "loop_b"
            loop_a.symlink_to(loop_b)
            loop_b.symlink_to(loop_a)
            self.assertTrue(aor._check_warm_root_stale(repo, loop_a, "HEAD"))

            # 6. Dirty warm worktree (`git status --porcelain` non-empty) -> MUST fail closed!
            (warm_wt / "BaseMod.lean").write_text("module\ndef x : Nat := 999\n", encoding="utf-8")
            self.assertTrue(aor._check_warm_root_stale(repo, warm_dir, "HEAD"))
            subprocess.run(["git", "checkout", "-q", "BaseMod.lean"], cwd=warm_wt, check=True, timeout=30)
            self.assertFalse(aor._check_warm_root_stale(repo, warm_dir, "HEAD"))

            # 7. Stale `.olean` inside clean `warm_wt` is skipped via `fresh_only=True, source_root=warm_root`.
            _write_mod_artifacts(warm_dir, "BaseMod", 10_000, 400_000, t0 - 500)  # older than commit t0!
            (repo / "BaseMod.lean").write_text("module\ndef x : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            _write_mod_artifacts(local_dir, "BaseMod", 10_000, 800_000, t0 + 300)
            proc_stale_warm = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_stale_warm.returncode, 0, proc_stale_warm.stderr)
            reg = json.loads(proc_stale_warm.stdout)["priv_regression"]
            self.assertTrue(reg["baseline_kind"].startswith("warm:"))
            self.assertEqual(reg["checked_count"], 0)
            self.assertEqual(reg["unbaselined_count"], 1)

    def test_p1_6_missing_private_unbuilt_rdeps_and_no_warm_leak_on_explicit_base(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo, warm_wt, local_dir, warm_dir = _init_repo_with_warm(
                base_dir,
                {
                    "M1.lean": "module\ndef m1 : Nat := 1\n",
                    "M2.lean": "module\ndef m2 : Nat := 1\n",
                },
                t0,
            )
            _write_mod_artifacts(warm_dir, "M1", 10_000, 5_000_000, t0 + 100)
            _write_mod_artifacts(warm_dir, "M2", 10_000, 1_000_000, t0 + 100)

            (repo / "M1.lean").write_text("module\ndef m1 : Nat := 2\n", encoding="utf-8")
            (repo / "M2.lean").write_text("module\ndef m2 : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "M1.lean", (t0 + 200, t0 + 200))
            os.utime(repo / "M2.lean", (t0 + 200, t0 + 200))

            # 1. Missing `M1.olean.private` (only `M1.olean` exists) MUST NOT create fake -5.0 MB credit!
            _write_mod_artifacts(local_dir, "M1", 10_000, None, t0 + 300)
            _write_mod_artifacts(local_dir, "M2", 10_000, 5_900_000, t0 + 300)  # +4.9 MB bloat!

            proc_no_priv = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_no_priv.returncode, 1)
            reg_np = json.loads(proc_no_priv.stdout)["priv_regression"]
            self.assertTrue(reg_np["exceeded"])
            self.assertAlmostEqual(reg_np["total_delta_mb"], 4.9, places=2)
            self.assertEqual(reg_np["unbaselined_count"], 1)
            self.assertEqual(reg_np["unbuilt_rdeps"], ["M1"])

            # 2. Stale local `.olean` (`touch M2.lean` newer than M2.olean) is counted in unbaselined + unbuilt_rdeps.
            _write_mod_artifacts(local_dir, "M1", 10_000, 5_000_000, t0 + 300)
            os.utime(repo / "M2.lean", (t0 + 500, t0 + 500))
            proc_stale_rdep = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_stale_rdep.returncode, 0, proc_stale_rdep.stderr)
            reg_sr = json.loads(proc_stale_rdep.stdout)["priv_regression"]
            self.assertEqual(reg_sr["checked_count"], 1)
            self.assertEqual(reg_sr["unbaselined_count"], 1)
            self.assertEqual(reg_sr["unbuilt_rdeps"], ["M2"])

            # 3. Explicit `--base-json` / `--base-olean-dir` MUST NOT leak unvalidated `warm` into `cur_by_mod`!
            (local_dir / "M2.olean").unlink()
            (local_dir / "M2.olean.private").unlink()
            # Make warm_wt drifted & bloated for M2 without passing --no-warm-fallback.
            (warm_wt / "Dirty.lean").write_text("module\n", encoding="utf-8")
            _write_mod_artifacts(warm_dir, "M2", 10_000, 9_000_000, t0 + 900)
            base_json = base_dir / "base.json"
            base_json.write_text(
                json.dumps({
                    "top_oleans": [
                        {"module": "M1", "priv_bytes": 5_000_004},
                        {"module": "M2", "priv_bytes": 1_000_004},
                    ]
                }),
                encoding="utf-8",
            )
            proc_json = _run_aob(
                repo, "--warm-dir", str(warm_dir), "--base-json", str(base_json),
                "--base", "HEAD", "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_json.returncode, 0, proc_json.stderr)
            reg_js = json.loads(proc_json.stdout)["priv_regression"]
            self.assertEqual([it["module"] for it in reg_js["items"]], ["M1"])
            self.assertEqual(reg_js["unbuilt_rdeps"], ["M2"])

    def test_p2_3_merge_base_deleted_credit_and_min_filters(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            t0 = int(time.time()) - 5_000
            repo = base_dir / "repo"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            base_ol = base_dir / "base_ol"
            repo.mkdir(parents=True)
            local_dir.mkdir(parents=True)
            base_ol.mkdir(parents=True)

            subprocess.run(["git", "init", "-q", "-b", "main"], cwd=repo, check=True, timeout=30)
            (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
            (repo / "Shared.lean").write_text("module\ndef s : Nat := 1\n", encoding="utf-8")
            subprocess.run(["git", "add", ".gitignore", "Shared.lean"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "fork"], cwd=repo, env=_git_env(t0), check=True, timeout=30)

            # Create feature branch at fork point, then advance `main` by adding MainOnly.lean (2 MB)!
            subprocess.run(["git", "checkout", "-q", "-b", "feat"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "checkout", "-q", "main"], cwd=repo, check=True, timeout=30)
            (repo / "MainOnly.lean").write_text("module\ndef m : Nat := 1\n", encoding="utf-8")
            subprocess.run(["git", "add", "MainOnly.lean"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "main-only"], cwd=repo, env=_git_env(t0 + 10), check=True, timeout=30)

            # Switch back to `feat` and bloat `Shared` by +500 KB!
            subprocess.run(["git", "checkout", "-q", "feat"], cwd=repo, check=True, timeout=30)
            (repo / "Shared.lean").write_text("module\ndef s : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "Shared.lean", (t0 + 200, t0 + 200))

            _write_mod_artifacts(base_ol, "Shared", 50_000, 500_000, t0 + 100)
            _write_mod_artifacts(base_ol, "MainOnly", 50_000, 2_000_000, t0 + 100)
            _write_mod_artifacts(local_dir, "Shared", 50_000, 1_000_000, t0 + 300)

            # 1. Merge-base diff MUST NOT grant +2.0 MB deleted credit for MainOnly.lean added on `main`!
            proc_mb = _run_aob(
                repo, "--no-warm-fallback", "--base", "main", "--base-olean-dir", str(base_ol),
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_mb.returncode, 1)
            reg_mb = json.loads(proc_mb.stdout)["priv_regression"]
            self.assertEqual(reg_mb["deleted_modules_count"], 0)
            self.assertAlmostEqual(reg_mb["total_delta_mb"], 0.5, places=2)

            # 2. `--min-pub-mb 5.0 --min-congr 10` MUST NOT hide `Shared` (pub=0.05 MB, congr=0) from regression!
            proc_min = _run_aob(
                repo, "--no-warm-fallback", "--base", "main", "--base-olean-dir", str(base_ol),
                "--top", "5", "--no-census", "--min-pub-mb", "5.0", "--min-congr", "10",
                "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_min.returncode, 1)
            out_min = json.loads(proc_min.stdout)
            self.assertEqual(out_min["top_oleans"], [])
            self.assertTrue(out_min["priv_regression"]["exceeded"])
            self.assertAlmostEqual(out_min["priv_regression"]["total_delta_mb"], 0.5, places=2)


if __name__ == "__main__":
    unittest.main()
