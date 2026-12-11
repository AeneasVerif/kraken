#!/usr/bin/env python3
"""Self-tests for `scripts/check_bio_netlist_placeholder.sh` and preflight step `1d`."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
GUARD_SCRIPT = SCRIPTS_DIR / "check_bio_netlist_placeholder.sh"
PLACEHOLDER_REL = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/bio_netlist_redacted.v"
PLACEHOLDER_TEXT = (
    "PLACEHOLDER_REPLACE_ME: this is NOT the BIO netlist. "
    "Replace this file with the real bio_netlist_redacted.v "
    "(9992158 bytes, sha256 "
    "1e56326254cdbbb3218a21307ce172ca7f48705a3fd8f6a84440d6435004c7ef) "
    "or set BAOCHIP_BIO_NETLIST_DIR; see README.md in this directory. "
    "NEVER commit the real netlist.\n"
)

_GIT_ENV: dict[str, str] = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_AUTHOR_NAME": "Test",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_EMAIL": "test@example.com",
}


def _git(repo: Path, *args: str, extra_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, **_GIT_ENV}
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )


def _run_guard(repo: Path, extra_env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, **_GIT_ENV}
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["bash", str(GUARD_SCRIPT), "--root", str(repo)],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )


def _make_clean_repo(root: Path) -> Path:
    ph = root / PLACEHOLDER_REL
    ph.parent.mkdir(parents=True, exist_ok=True)
    ph.write_text(PLACEHOLDER_TEXT, encoding="utf-8")
    _git(root, "init", "-q")
    _git(root, "add", PLACEHOLDER_REL)
    _git(root, "commit", "-q", "-m", "add BIO netlist placeholder")
    return root


class TestCheckBioNetlistPlaceholder(unittest.TestCase):
    """Covers positive, warning, temporary-index negative, companion, and 1 MiB cap cases."""

    def test_clean_repo_passes_without_warning(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            res = _run_guard(repo)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("check_bio_netlist_placeholder: OK", res.stdout)
            self.assertNotIn("WARNING:", res.stderr)

    def test_working_tree_diff_warns_without_failing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            synthetic = "// synthetic working-tree override\n" + ("wire w;\n" * 260)
            (repo / PLACEHOLDER_REL).write_text(synthetic, encoding="utf-8")
            res = _run_guard(repo)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("WARNING:", res.stderr)
            self.assertIn("BAOCHIP_BIO_NETLIST_DIR", res.stderr)
            self.assertIn("Do NOT stage", res.stderr)

    def test_temp_git_index_file_rejects_staged_synthetic_netlist(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            repo = _make_clean_repo(tmp_path / "repo")
            tmp_index = tmp_path / "tmp.index"
            shutil.copy2(repo / ".git" / "index", tmp_index)
            extra = {"GIT_INDEX_FILE": str(tmp_index)}

            # Stage a synthetic 2 KB multi-line file ONLY in the temporary index.
            synthetic = "// synthetic 2 KB multi-line Verilog\n" + ("assign w = 1'b0;\n" * 130)
            self.assertGreater(len(synthetic), 2048)
            blob_sha = subprocess.run(
                ["git", "-C", str(repo), "hash-object", "-w", "--stdin"],
                input=synthetic,
                env={**os.environ, **_GIT_ENV},
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()
            _git(
                repo,
                "update-index",
                "--cacheinfo",
                f"100644,{blob_sha},{PLACEHOLDER_REL}",
                extra_env=extra,
            )

            res = _run_guard(repo, extra_env=extra)
            self.assertNotEqual(res.returncode, 0, "expected guard to reject modified temp index")
            self.assertIn("index:", res.stderr)
            self.assertIn("blob size", res.stderr)

            # Confirm the real repo index is untouched and still passes.
            res_real = _run_guard(repo)
            self.assertEqual(res_real.returncode, 0, res_real.stdout + res_real.stderr)

    def test_rejects_multiline_small_placeholder_and_bad_prefix(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            (repo / PLACEHOLDER_REL).write_text("PLACEHOLDER_REPLACE_ME\nsecond line\n", encoding="utf-8")
            _git(repo, "add", PLACEHOLDER_REL)
            res = _run_guard(repo)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("must be a single line", res.stderr)

            (repo / PLACEHOLDER_REL).write_text("module fake; endmodule\n", encoding="utf-8")
            _git(repo, "add", PLACEHOLDER_REL)
            res2 = _run_guard(repo)
            self.assertNotEqual(res2.returncode, 0)
            self.assertIn("does not start with `PLACEHOLDER_REPLACE_ME`", res2.stderr)

            # Commit bad placeholder so HEAD check is also exercised.
            _git(repo, "commit", "-q", "-m", "bad head")
            res3 = _run_guard(repo)
            self.assertNotEqual(res3.returncode, 0)
            self.assertIn("HEAD:", res3.stderr)

    def test_rejects_forbidden_companions_and_duplicate_netlist(self) -> None:
        forbidden = [
            "some/dir/stdcells_rtl.v",
            "mbdff.v",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/oss_replacements.v",
            "tier1/Bao1xBioNetlist/bio_bdma_netlist_wrapper.v",
            "other/place/bio_netlist_redacted.v",
        ]
        for rel in forbidden:
            with self.subTest(rel=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("// synthetic\n", encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected rejection for `{rel}`")
                self.assertIn(rel, res.stderr)

    def test_rejects_tracked_file_over_1mb_under_bio_or_tier1_bio(self) -> None:
        oversized_paths = [
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.txt",
            "tier1/Bao1xBioNetlist/big_dump.txt",
        ]
        payload = "x" * (1024 * 1024 + 1)
        for rel in oversized_paths:
            with self.subTest(rel=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(payload, encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected 1 MiB rejection for `{rel}`")
                self.assertIn("1 MiB limit", res.stderr)

    def test_preflight_wiring_contains_step_1d(self) -> None:
        pf_txt = (SCRIPTS_DIR / "preflight.sh").read_text(encoding="utf-8")
        self.assertIn("check_bio_netlist_placeholder.sh", pf_txt)
        self.assertIn('launch_step "1d"', pf_txt)

    def test_real_repo_passes_when_placeholder_committed(self) -> None:
        # In the real repo, once placeholder is committed in HEAD and index, guard passes.
        has_head = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "cat-file", "-e", f"HEAD:{PLACEHOLDER_REL}"],
            capture_output=True,
            check=False,
        ).returncode == 0
        if not has_head:
            self.skipTest("placeholder not yet committed in HEAD")
        res = _run_guard(REPO_ROOT)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)


if __name__ == "__main__":
    unittest.main()
