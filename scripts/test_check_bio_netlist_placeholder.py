#!/usr/bin/env python3
"""Self-tests for `scripts/check_bio_netlist_placeholder.sh` and preflight step `1d`.

Covers Audit R93 hardening (`P1-2`, `P1-3`, `P1-4`, `P2-4`) in addition to the core S0 checks:
- Canonical placeholder mode (`100644`) & exact SHA-256 in HEAD and index
- Working-tree divergence non-fatal warning
- Temporary `GIT_INDEX_FILE` negative test
- `P1-2`: commit-then-revert history leaks (feature branch default & explicit `--base`)
- `P1-3`: case/extension/subdir renames under `Bio/Netlist/` and repo-wide stem & SHA-256 checks
- `P1-4`: `120000` symlinks, `160000` gitlinks, prefix-only modified placeholder, fail-closed `cat-file`
- `P2-4`: case-insensitive `Bio/` / `tier1/Bao1xBioNetlist/` path guarding
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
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


def _git(
    repo: Path,
    *args: str,
    extra_env: dict[str, str] | None = None,
    stdin_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, **_GIT_ENV}
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        input=stdin_text,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )


def _run_guard(
    repo: Path,
    *extra_args: str,
    extra_env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    env = {**os.environ, **_GIT_ENV}
    if extra_env:
        env.update(extra_env)
    return subprocess.run(
        ["bash", str(GUARD_SCRIPT), "--root", str(repo), *extra_args],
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
    """Covers positive, warning, temp-index, history-leak, rename/digest, symlink/gitlink cases."""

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
            blob_sha = _git(repo, "hash-object", "-w", "--stdin", stdin_text=synthetic).stdout.strip()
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
            self.assertIn("not the canonical placeholder", res.stderr)

            # Confirm the real repo index is untouched and still passes.
            res_real = _run_guard(repo)
            self.assertEqual(res_real.returncode, 0, res_real.stdout + res_real.stderr)

    def test_p1_4_rejects_prefix_only_modified_placeholder_and_bad_mode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            # Prefix-only single-line <1KB file with embedded Verilog (R93 P1-4).
            sneaky = "PLACEHOLDER_REPLACE_ME; module leak(input a); endmodule\n"
            (repo / PLACEHOLDER_REL).write_text(sneaky, encoding="utf-8")
            _git(repo, "add", PLACEHOLDER_REL)
            res = _run_guard(repo)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("not the canonical placeholder", res.stderr)

            # Commit it so HEAD canonical SHA-256 enforcement is also verified.
            _git(repo, "commit", "-q", "-m", "bad prefix-only placeholder")
            res_head = _run_guard(repo)
            self.assertNotEqual(res_head.returncode, 0)
            self.assertIn("HEAD:", res_head.stderr)

            # Executable mode 100755 on canonical content must also be rejected.
            repo2 = _make_clean_repo(Path(tmp) / "repo2")
            ph_sha = _git(repo2, "rev-parse", f"HEAD:{PLACEHOLDER_REL}").stdout.strip()
            _git(repo2, "update-index", "--cacheinfo", f"100755,{ph_sha},{PLACEHOLDER_REL}")
            res_exec = _run_guard(repo2)
            self.assertNotEqual(res_exec.returncode, 0)
            self.assertIn("git mode `100755`", res_exec.stderr)

    def test_p1_4_rejects_symlinks_120000_and_gitlinks_160000(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

            # 1. Mode 120000 symlink at PLACEHOLDER_REL containing canonical placeholder bytes.
            repo1 = _make_clean_repo(tmp_path / "repo1")
            ph_sha = _git(repo1, "rev-parse", f"HEAD:{PLACEHOLDER_REL}").stdout.strip()
            _git(repo1, "update-index", "--cacheinfo", f"120000,{ph_sha},{PLACEHOLDER_REL}")
            res1 = _run_guard(repo1)
            self.assertNotEqual(res1.returncode, 0)
            self.assertIn("120000", res1.stderr)
            _git(repo1, "commit", "-q", "-m", "symlink placeholder")
            res1_h = _run_guard(repo1)
            self.assertNotEqual(res1_h.returncode, 0)
            self.assertIn("HEAD:", res1_h.stderr)

            # 2. Mode 120000 symlink elsewhere under Bio/ and tier1/Bao1xBioNetlist/.
            for link_rel in (
                "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/escape.txt",
                "tier1/Bao1xBioNetlist/escape.txt",
                "bio/lower_escape.txt",
            ):
                with self.subTest(link_rel=link_rel):
                    repo_l = _make_clean_repo(tmp_path / ("link_" + link_rel.replace("/", "_")))
                    tgt_sha = _git(
                        repo_l, "hash-object", "-w", "--stdin", stdin_text="/etc/hosts"
                    ).stdout.strip()
                    _git(repo_l, "update-index", "--add", "--cacheinfo", f"120000,{tgt_sha},{link_rel}")
                    res_l = _run_guard(repo_l)
                    self.assertNotEqual(res_l.returncode, 0)
                    self.assertIn("forbidden symlink (mode 120000)", res_l.stderr)
                    _git(repo_l, "commit", "-q", "-m", "commit symlink")
                    res_lh = _run_guard(repo_l)
                    self.assertNotEqual(res_lh.returncode, 0)
                    self.assertIn("HEAD: forbidden symlink (mode 120000)", res_lh.stderr)

            # 3. Mode 160000 gitlink under Bio/ (R93 P1-4).
            repo_g = _make_clean_repo(tmp_path / "repo_gitlink")
            head_sha = _git(repo_g, "rev-parse", "HEAD").stdout.strip()
            gl_rel = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/submod"
            _git(repo_g, "update-index", "--add", "--cacheinfo", f"160000,{head_sha},{gl_rel}")
            res_g = _run_guard(repo_g)
            self.assertNotEqual(res_g.returncode, 0)
            self.assertIn("forbidden gitlink/submodule (mode 160000)", res_g.stderr)
            _git(repo_g, "commit", "-q", "-m", "commit gitlink")
            res_gh = _run_guard(repo_g)
            self.assertNotEqual(res_gh.returncode, 0)
            self.assertIn("HEAD: forbidden gitlink/submodule (mode 160000)", res_gh.stderr)

    def test_p1_4_fails_closed_on_missing_blob_object(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            rel = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/orphan.txt"
            p = repo / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("synthetic content for missing-object test\n", encoding="utf-8")
            _git(repo, "add", rel)
            blob_sha = _git(repo, "rev-parse", f":{rel}").stdout.strip()
            # Delete the loose object to force `git cat-file --batch-check` missing failure.
            obj_path = repo / ".git" / "objects" / blob_sha[:2] / blob_sha[2:]
            self.assertTrue(obj_path.is_file())
            obj_path.unlink()
            res = _run_guard(repo)
            self.assertNotEqual(res.returncode, 0, "guard must fail closed on missing git object")
            self.assertIn("missing", res.stderr.lower())

    def test_p1_3_rejects_case_ext_subdir_renames_and_forbidden_stems(self) -> None:
        forbidden = [
            "some/dir/stdcells_rtl.v",
            "some/dir/STDCELLS_RTL.v",
            "some/dir/stdcells_rtl.sv",
            "some/dir/stdcells_rtl.txt",
            "MBDFF.SVH",
            "mbdff.v.gz",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/oss_replacements.v",
            "tier1/Bao1xBioNetlist/Bio_Bdma_Netlist_Wrapper.sv",
            "other/place/BIO_NETLIST_REDACTED.v",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/sub/cells.v",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/sub/cells.SV",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/defs.vh",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/defs.svh",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/gate.blif",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/net.json",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/dump.v.gz",
            "LeanQbe/T/Examples/Quartz/Bao1x/BIO/netlist/upper.V",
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

    def test_p1_3_rejects_exact_sha256_match_under_innocent_path(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            payload = b"synthetic confidential companion fixture\n"
            digest = hashlib.sha256(payload).hexdigest()
            pin_arg = f"{len(payload)}:{digest}"

            innocent = repo / "docs" / "completely_unrelated.txt"
            innocent.parent.mkdir(parents=True, exist_ok=True)
            innocent.write_bytes(payload)
            _git(repo, "add", "docs/completely_unrelated.txt")

            # Index hit.
            res_idx = _run_guard(repo, "--extra-forbidden-digest", pin_arg)
            self.assertNotEqual(res_idx.returncode, 0)
            self.assertIn("matches pinned confidential BIO artifact", res_idx.stderr)

            # HEAD hit.
            _git(repo, "commit", "-q", "-m", "commit innocent-named confidential blob")
            res_head = _run_guard(repo, "--extra-forbidden-digest", pin_arg)
            self.assertNotEqual(res_head.returncode, 0)
            self.assertIn("HEAD:", res_head.stderr)

    def test_p1_2_rejects_commit_then_revert_history_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

            # 1. Commit-then-revert of oversized Bio file on feature branch off
            #    `andreser/experimental/lqbewip`, tested BOTH with default (no --base) & `--base`.
            repo = _make_clean_repo(tmp_path / "repo_hist_big")
            _git(repo, "branch", "andreser/experimental/lqbewip")
            _git(repo, "checkout", "-q", "-b", "feat/leaky")
            leak = repo / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/reverted_big.txt"
            leak.parent.mkdir(parents=True, exist_ok=True)
            leak.write_text("x" * (1024 * 1024 + 16), encoding="utf-8")
            _git(repo, "add", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/reverted_big.txt")
            _git(repo, "commit", "-q", "-m", "accidental big commit")
            _git(repo, "rm", "-q", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/reverted_big.txt")
            _git(repo, "commit", "-q", "-m", "revert accidental big commit")

            res_default = _run_guard(repo)
            self.assertNotEqual(res_default.returncode, 0, "default invocation must catch history leak")
            self.assertIn("history(andreser/experimental/lqbewip..HEAD)", res_default.stderr)
            self.assertIn("1 MiB limit", res_default.stderr)

            res_explicit = _run_guard(repo, "--base", "andreser/experimental/lqbewip")
            self.assertNotEqual(res_explicit.returncode, 0)
            self.assertIn("commit-then-revert", res_explicit.stderr)

            # 2. Commit-then-revert of renamed confidential digest under innocent path.
            repo2 = _make_clean_repo(tmp_path / "repo_hist_sha")
            _git(repo2, "branch", "andreser/experimental/lqbewip")
            _git(repo2, "checkout", "-q", "-b", "feat/leaky-sha")
            payload = b"synthetic leaked companion bytes in history\n"
            pin_arg = f"{len(payload)}:{hashlib.sha256(payload).hexdigest()}"
            inn = repo2 / "notes" / "temp.txt"
            inn.parent.mkdir(parents=True, exist_ok=True)
            inn.write_bytes(payload)
            _git(repo2, "add", "notes/temp.txt")
            _git(repo2, "commit", "-q", "-m", "accidental digest commit")
            _git(repo2, "rm", "-q", "notes/temp.txt")
            _git(repo2, "commit", "-q", "-m", "revert digest commit")

            res_sha = _run_guard(repo2, "--extra-forbidden-digest", pin_arg)
            self.assertNotEqual(res_sha.returncode, 0)
            self.assertIn("matches pinned confidential BIO artifact", res_sha.stderr)

            # 3. Commit-then-revert of modified PLACEHOLDER_REL (even small prefix-only).
            repo3 = _make_clean_repo(tmp_path / "repo_hist_ph")
            _git(repo3, "branch", "andreser/experimental/lqbewip")
            _git(repo3, "checkout", "-q", "-b", "feat/leaky-ph")
            (repo3 / PLACEHOLDER_REL).write_text(
                "PLACEHOLDER_REPLACE_ME; module bad; endmodule\n", encoding="utf-8"
            )
            _git(repo3, "add", PLACEHOLDER_REL)
            _git(repo3, "commit", "-q", "-m", "overwrite placeholder")
            (repo3 / PLACEHOLDER_REL).write_text(PLACEHOLDER_TEXT, encoding="utf-8")
            _git(repo3, "add", PLACEHOLDER_REL)
            _git(repo3, "commit", "-q", "-m", "restore placeholder")

            res_ph = _run_guard(repo3)
            self.assertNotEqual(res_ph.returncode, 0)
            self.assertIn("not the canonical placeholder", res_ph.stderr)

            # 4. Invalid explicit --base ref fails closed.
            res_bad_base = _run_guard(repo3, "--base", "no-such-ref-xyz")
            self.assertNotEqual(res_bad_base.returncode, 0)
            self.assertIn("does not resolve to a valid commit", res_bad_base.stderr)

    def test_p2_4_case_insensitive_bio_1mb_cap(self) -> None:
        oversized_paths = [
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.txt",
            "LeanQbe/T/Examples/Quartz/Bao1x/BIO/Verify/big.txt",
            "bio/big.txt",
            "tier1/Bao1xBioNetlist/big_dump.txt",
            "tier1/bao1xbionetlist/big_dump.txt",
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
