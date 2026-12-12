#!/usr/bin/env python3
"""Self-tests for `scripts/check_bio_netlist_placeholder.sh` and preflight step `1d`.

Covers Audit R93 & R94 hardening (`P1-2..P1-4`, `P2-4`, R94 `P1-4..P1-7`, `P2-10`, `P2-11`):
- Canonical placeholder mode (`100644`) & exact SHA-256 in HEAD and index
- Working-tree divergence non-fatal warning
- Temporary `GIT_INDEX_FILE` negative test
- R93 `P1-2` / R94 `P1-4`: commit-then-revert leaks (feature branch, local `lqbewip == HEAD`
  falling through to `origin/andreser/experimental/lqbewip`, and `--depth=5` shallow clones)
- R93 `P1-3` / R94 `P1-5`: `Bio/Netlist/` allowlist-only policy, expanded EDA/archive extensions,
  repo-wide SHA-256 digest & content-marker + compressed-archive scanning (zero false positives on
  `.lean`/`.md` files naming `MB4SRLSDF`/`CKLNQD`)
- R94 `P1-6`: `"mbdff"` substring match & leading-dot hidden files (`.mbdff.v`, `.mbdff.txt`)
- R94 `P1-7`: duplicate decoy path (`A_decoy/big.dat`) & pre-base blob copied into `Bio/` & reverted
- R93 `P1-4`: `120000` symlinks, `160000` gitlinks, prefix-only placeholder, fail-closed `cat-file`
- R93 `P2-4` / R94 `P2-10` / `P2-11`: case-insensitive Bio paths, `--all-refs`, empty `--flag=` rejection
"""

from __future__ import annotations

import base64
import gzip
import hashlib
import lzma
import os
import shutil
import struct
import subprocess
import tempfile
import unittest
import zipfile
import zlib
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
    """Covers positive, warning, temp-index, history, rename/content, symlink/gitlink, and R94 bypasses."""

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

            res_real = _run_guard(repo)
            self.assertEqual(res_real.returncode, 0, res_real.stdout + res_real.stderr)

    def test_p1_4_rejects_prefix_only_modified_placeholder_and_bad_mode(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            sneaky = "PLACEHOLDER_REPLACE_ME; module leak(input a); endmodule\n"
            (repo / PLACEHOLDER_REL).write_text(sneaky, encoding="utf-8")
            _git(repo, "add", PLACEHOLDER_REL)
            res = _run_guard(repo)
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("not the canonical placeholder", res.stderr)

            _git(repo, "commit", "-q", "-m", "bad prefix-only placeholder")
            res_head = _run_guard(repo)
            self.assertNotEqual(res_head.returncode, 0)
            self.assertIn("HEAD:", res_head.stderr)

            repo2 = _make_clean_repo(Path(tmp) / "repo2")
            ph_sha = _git(repo2, "rev-parse", f"HEAD:{PLACEHOLDER_REL}").stdout.strip()
            _git(repo2, "update-index", "--cacheinfo", f"100755,{ph_sha},{PLACEHOLDER_REL}")
            res_exec = _run_guard(repo2)
            self.assertNotEqual(res_exec.returncode, 0)
            self.assertIn("git mode `100755`", res_exec.stderr)

    def test_p1_4_rejects_symlinks_120000_and_gitlinks_160000(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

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

            res_idx = _run_guard(repo, "--extra-forbidden-digest", pin_arg)
            self.assertNotEqual(res_idx.returncode, 0)
            self.assertIn("matches pinned confidential BIO artifact", res_idx.stderr)

            _git(repo, "commit", "-q", "-m", "commit innocent-named confidential blob")
            res_head = _run_guard(repo, "--extra-forbidden-digest", pin_arg)
            self.assertNotEqual(res_head.returncode, 0)
            self.assertIn("HEAD:", res_head.stderr)

    def test_p1_2_rejects_commit_then_revert_history_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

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

            res_bad_base = _run_guard(repo3, "--base", "no-such-ref-xyz")
            self.assertNotEqual(res_bad_base.returncode, 0)
            self.assertIn("does not resolve to a valid commit", res_bad_base.stderr)

    def test_r94_p1_4_local_lqbewip_equals_head_and_shallow_depth5(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

            # A. Local `andreser/experimental/lqbewip == HEAD`, 22 commits ahead of
            #    `origin/andreser/experimental/lqbewip`, with leak at commit 1 & revert at commit 2.
            origin = _make_clean_repo(tmp_path / "origin_repo")
            _git(origin, "checkout", "-q", "-b", "andreser/experimental/lqbewip")
            clone = tmp_path / "clone_local_ahead"
            subprocess.run(
                ["git", "clone", "-q", str(origin), str(clone)],
                env={**os.environ, **_GIT_ENV},
                check=True,
            )
            leak_rel = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/old_leak.txt"
            (clone / leak_rel).parent.mkdir(parents=True, exist_ok=True)
            (clone / leak_rel).write_text("x" * (1024 * 1024 + 8), encoding="utf-8")
            _git(clone, "add", leak_rel)
            _git(clone, "commit", "-q", "-m", "commit 1 leak")
            _git(clone, "rm", "-q", leak_rel)
            _git(clone, "commit", "-q", "-m", "commit 2 revert")
            for k in range(20):
                (clone / "README.txt").write_text(f"clean {k}\n", encoding="utf-8")
                _git(clone, "add", "README.txt")
                _git(clone, "commit", "-q", "-m", f"clean {k}")

            res_ahead = _run_guard(clone)
            self.assertNotEqual(
                res_ahead.returncode,
                0,
                "local lqbewip == HEAD must fall through to origin/andreser/experimental/lqbewip",
            )
            self.assertIn("origin/andreser/experimental/lqbewip..HEAD", res_ahead.stderr)

            # B. Shallow clone (`--depth=5`) with leak at HEAD~3 and revert at HEAD~2.
            src = _make_clean_repo(tmp_path / "shallow_src")
            (src / "a.txt").write_text("0\n", encoding="utf-8")
            _git(src, "add", "a.txt")
            _git(src, "commit", "-q", "-m", "c1")
            s_leak = "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/shallow_leak.txt"
            (src / s_leak).parent.mkdir(parents=True, exist_ok=True)
            (src / s_leak).write_text("x" * (1024 * 1024 + 8), encoding="utf-8")
            _git(src, "add", s_leak)
            _git(src, "commit", "-q", "-m", "c2 leak")
            _git(src, "rm", "-q", s_leak)
            _git(src, "commit", "-q", "-m", "c3 revert")
            for k in range(2):
                (src / "a.txt").write_text(f"post {k}\n", encoding="utf-8")
                _git(src, "add", "a.txt")
                _git(src, "commit", "-q", "-m", f"c_post_{k}")

            shallow = tmp_path / "shallow_clone"
            subprocess.run(
                ["git", "clone", "-q", "--depth=5", f"file://{src}", str(shallow)],
                env={**os.environ, **_GIT_ENV},
                check=True,
            )
            res_shallow = _run_guard(shallow)
            self.assertNotEqual(
                res_shallow.returncode,
                0,
                "shallow --depth=5 clone must scan all reachable commits, not just HEAD~1..HEAD",
            )
            self.assertIn("1 MiB limit", res_shallow.stderr)

    def test_r94_p1_5_allowlist_expanded_exts_and_content_markers(self) -> None:
        # 1. Bio/Netlist/ allowlist rejects all non-(.lean/.md/PLACEHOLDER_REL) files.
        netlist_rejected = [
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/cells.vg",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/cells.vp",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/cells.vlg",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/dump.xz",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/notes.txt",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/extensionless",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/.hidden.md",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/trick.v.md",
        ]
        for rel in netlist_rejected:
            with self.subTest(netlist_rejected=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("benign text\n", encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected allowlist rejection for `{rel}`")
                self.assertIn("Bio/Netlist/ allowlist", res.stderr)

        # 2. Expanded EDA/archive extensions rejected across Bio/ & tier1/Bao1xBioNetlist/.
        bio_ext_rejected = [
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Arch/cells.vg",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Arch/cells.lib",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/timing.sdf",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/dump.edif",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/cone.aig",
            "tier1/Bao1xBioNetlist/dump.xz",
            "tier1/Bao1xBioNetlist/dump.zst",
            "tier1/Bao1xBioNetlist/dump.bz2",
            "tier1/Bao1xBioNetlist/dump.zip",
            "tier1/Bao1xBioNetlist/dump.tar",
            "tier1/Bao1xBioNetlist/dump.7z",
            "tier1/Bao1xBioNetlist/dump.b64",
        ]
        for rel in bio_ext_rejected:
            with self.subTest(bio_ext_rejected=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("benign\n", encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected extension rejection for `{rel}`")

        # 3. Content-marker + compressed-archive scanning catches 1-byte-modified leaks anywhere.
        content_leaks: list[tuple[str, bytes]] = [
            ("docs/bio_cells.v", b"module MB4SRLSDFCNQD (input CP); endmodule\n// +1\n"),
            ("docs/gate.vg", b"module CKLNQD (input CP, input E, output Q); endmodule\n"),
            ("docs/renamed.txt", b"// renamed excerpt\nmodule bio_bdma (input aclk); endmodule\n"),
            ("docs/bridge.txt", b"CM7AAB_DW_640 u_bridge ();\n"),
            ("docs/packed.xz", lzma.compress(b"module CKLNQD (input CP); endmodule\n")),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/opaque.txt",
                lzma.compress(b"hello compressed payload"),
            ),
        ]
        for rel, body in content_leaks:
            with self.subTest(content_leak=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res_idx = _run_guard(repo)
                self.assertNotEqual(res_idx.returncode, 0, f"expected content rejection for `{rel}`")
                _git(repo, "commit", "-q", "-m", "commit content leak")
                res_head = _run_guard(repo)
                self.assertNotEqual(res_head.returncode, 0, f"expected HEAD content rejection for `{rel}`")

        # 4. Legitimate .lean / .md files under Bio/Netlist/ naming MB4SRLSDF / CKLNQD pass cleanly.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            for rel, txt in (
                (
                    "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/BioCells.lean",
                    "def cellNames := [\"MB4SRLSDFCNQD\", \"CKLNQD\", \"CM7AAB_DW_640\"]\n",
                ),
                (
                    "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/FRONTEND_NOTES.md",
                    "# Notes\nMentions `MB4SRLSDF`, `CKLNQD`, and `module bio_bdma`.\n",
                ),
            ):
                p = repo / rel
                p.write_text(txt, encoding="utf-8")
                _git(repo, "add", rel)
            _git(repo, "commit", "-q", "-m", "legitimate lean and md")
            res_ok = _run_guard(repo)
            self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_r94_p1_6_mbdff_substring_and_leading_dot_hidden_files(self) -> None:
        cases = [
            "docs/my_mbdff.txt",
            "docs/.mbdff.v",
            "docs/.MBDFF.txt",
            "docs/.stdcells_rtl.sv",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/mbdff_copy.txt",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/.mbdff.txt",
            "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/my_mbdff_copy.lean",
        ]
        for rel in cases:
            with self.subTest(rel=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("benign\n", encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected P1-6 rejection for `{rel}`")
                self.assertIn("forbidden BIO netlist/companion stem", res.stderr)

    def test_r94_p1_7_duplicate_decoy_and_pre_base_bio_history_leaks(self) -> None:
        big = b"x" * (1024 * 1024 + 64)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)

            # A. Duplicate >1 MiB blob at alphabetically earlier `A_decoy/big.dat` + `Bio/Verify/big.dat`
            #    committed and reverted (masks rev-list --objects `4a`; caught by `4b`).
            repo1 = _make_clean_repo(tmp_path / "repo_decoy")
            _git(repo1, "branch", "andreser/experimental/lqbewip")
            _git(repo1, "checkout", "-q", "-b", "feat/decoy")
            for rel in ("A_decoy/big.dat", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.dat"):
                p = repo1 / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(big)
                _git(repo1, "add", rel)
            _git(repo1, "commit", "-q", "-m", "add decoy and bio big")
            _git(repo1, "rm", "-q", "A_decoy/big.dat", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.dat")
            _git(repo1, "commit", "-q", "-m", "revert both")

            res1 = _run_guard(repo1, "--base", "andreser/experimental/lqbewip")
            self.assertNotEqual(res1.returncode, 0, "Step 4b must catch duplicate decoy >1 MiB Bio blob")
            self.assertIn("1 MiB limit", res1.stderr)

            # B. Pre-base >1 MiB blob copied into `Bio/Verify/big.dat` and reverted
            #    (excluded from rev-list --objects `4a`; caught by `4b`).
            repo2 = _make_clean_repo(tmp_path / "repo_prebase_big")
            (repo2 / "docs").mkdir(parents=True, exist_ok=True)
            (repo2 / "docs/big.dat").write_bytes(big)
            _git(repo2, "add", "docs/big.dat")
            _git(repo2, "commit", "-q", "-m", "pre-base big outside Bio")
            _git(repo2, "branch", "andreser/experimental/lqbewip")
            _git(repo2, "checkout", "-q", "-b", "feat/copy-prebase")
            bio_big = repo2 / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.dat"
            bio_big.parent.mkdir(parents=True, exist_ok=True)
            bio_big.write_bytes(big)
            _git(repo2, "add", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.dat")
            _git(repo2, "commit", "-q", "-m", "copy pre-base big into Bio")
            _git(repo2, "rm", "-q", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Verify/big.dat")
            _git(repo2, "commit", "-q", "-m", "revert copy")

            res2 = _run_guard(repo2, "--base", "andreser/experimental/lqbewip")
            self.assertNotEqual(res2.returncode, 0, "Step 4b must catch pre-base >1 MiB copied into Bio")
            self.assertIn("1 MiB limit", res2.stderr)

            # C. Pre-base confidential-digest blob copied & reverted (caught by `4b` digest check).
            repo3 = _make_clean_repo(tmp_path / "repo_prebase_sha")
            payload = b"pre-base synthetic confidential digest fixture\n"
            pin_arg = f"{len(payload)}:{hashlib.sha256(payload).hexdigest()}"
            (repo3 / "docs").mkdir(parents=True, exist_ok=True)
            (repo3 / "docs/seed.txt").write_bytes(payload)
            _git(repo3, "add", "docs/seed.txt")
            _git(repo3, "commit", "-q", "-m", "pre-base seed")
            _git(repo3, "rm", "-q", "docs/seed.txt")
            _git(repo3, "commit", "-q", "-m", "remove seed before base")
            _git(repo3, "branch", "andreser/experimental/lqbewip")
            _git(repo3, "checkout", "-q", "-b", "feat/reintroduce-sha")
            (repo3 / "docs").mkdir(parents=True, exist_ok=True)
            (repo3 / "docs/reintro.txt").write_bytes(payload)
            _git(repo3, "add", "docs/reintro.txt")
            _git(repo3, "commit", "-q", "-m", "reintroduce pre-base sha")
            _git(repo3, "rm", "-q", "docs/reintro.txt")
            _git(repo3, "commit", "-q", "-m", "revert reintro")

            res3 = _run_guard(
                repo3,
                "--base",
                "andreser/experimental/lqbewip",
                "--extra-forbidden-digest",
                pin_arg,
            )
            self.assertNotEqual(res3.returncode, 0, "Step 4b must catch pre-base confidential digest")
            self.assertIn("matches pinned confidential BIO artifact", res3.stderr)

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

    def test_r94_p2_10_all_refs_and_p2_11_empty_equals_flags(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            _git(repo, "checkout", "-q", "-b", "temp-tag-branch")
            p = repo / "docs" / "tag_leak.v"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("module CKLNQD (input CP); endmodule\n", encoding="utf-8")
            _git(repo, "add", "docs/tag_leak.v")
            _git(repo, "commit", "-q", "-m", "leak on tag")
            _git(repo, "tag", "leaky-tag")
            _git(repo, "checkout", "-q", "-")
            _git(repo, "branch", "-q", "-D", "temp-tag-branch")

            res_all = _run_guard(repo, "--all-refs")
            self.assertNotEqual(res_all.returncode, 0, "--all-refs must scan non-HEAD tags")
            self.assertIn("CKLNQD", res_all.stderr)

            # Empty `--flag=` values must exit 2 (R94 P2-11).
            for bad_flag in ("--base=", "--root=", "--extra-forbidden-digest="):
                res_bad = subprocess.run(
                    ["bash", str(GUARD_SCRIPT), bad_flag],
                    env={**os.environ, **_GIT_ENV},
                    capture_output=True,
                    text=True,
                    timeout=15,
                    check=False,
                )
                self.assertEqual(res_bad.returncode, 2, f"{bad_flag} should exit 2")

    def test_r95_p1_8_lean_and_md_archive_and_verilog_dump_blocked(self) -> None:
        # 1. Archives renamed to `.lean` / `.md` (including inside Bio/Netlist/) must fail closed.
        arch_cases: list[tuple[str, bytes]] = [
            ("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/notes.md", lzma.compress(b"secret")),
            ("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/Notes.lean", gzip.compress(b"secret")),
            ("docs/dump.lean", b"\x28" + b"\xb5\x2f\xfd" + b"\x00" * 32),
            ("docs/dump.md", b"\x00" * 257 + b"ust" + b"ar\x0000" + b"\x00" * 248),
        ]
        for rel, body in arch_cases:
            with self.subTest(arch_lm=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected archive rejection on `{rel}`")
                self.assertIn("forbidden compressed/archive", res.stderr)

        # 2. Verilog module-body dumps and >=1-instance gate dumps inside `.md` (and `.lean`) fail closed.
        dump_cases: list[tuple[str, str]] = [
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/notes.md",
                "module bio_bdma_I_rbif_bioram1kx32 (input aclk);\n  wire w;\nendmodule\n",
            ),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/Notes.lean",
                "module MB4SRLSDFCNQD (input CP, output Q1);\n  assign Q1 = 1'b0;\nendmodule\n",
            ),
            (
                "docs/dump.lean",
                "module AOI21D (input A1, A2, B, output ZN);\n  assign ZN = 1'b0;\nendmodule\n",
            ),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/gates.md",
                "".join(f"  MB4SRLSDFCNQD u_{i} (.CP(clk), .D1(d), .Q1(q));\n" for i in range(26)),
            ),
        ]
        for rel, body in dump_cases:
            with self.subTest(dump_lm=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected dump rejection on `{rel}`")

        # 3. Legitimate `.lean`/`.md` mentioning cell names & <40 synthetic instances pass cleanly.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo")
            synth_test = repo / "tier1/Bao1xBioNetlist/BioElabTest.lean"
            synth_test.parent.mkdir(parents=True, exist_ok=True)
            synth_test.write_text(
                "-- Synthetic 14-gate test fixture\n"
                + "".join(f"  AN2D u_{i} (.A1(a), .A2(b), .Z(y));\n" for i in range(14)),
                encoding="utf-8",
            )
            _git(repo, "add", "tier1/Bao1xBioNetlist/BioElabTest.lean")
            res_ok = _run_guard(repo)
            self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_r95_p1_9_suffixed_identifiers_and_expanded_stdcells(self) -> None:
        snippets = [
            ("mb4_suffix", "MB4SRLSDFCNQD u_ff (.CP(clk));\n"),
            ("mb2_suffix", "MB2SRLSDFQD u_ff2 (.CP(clk));\n"),
            ("mangled_top", "wire bio_bdma_I_rbif_bioram1kx32_rbif_slave_AW_10_DW_32_net;\n"),
            ("sdfcnqd_inst", "SDFCNQD u0 (.CP(clk), .D(d), .Q(q));\n"),
            ("aoi21d_inst", "AOI21D u1 (.A1(a), .A2(b), .B(c), .ZN(y));\n"),
            ("mux4d_inst", "MUX4D u2 (.I0(a), .I1(b), .I2(c), .I3(d), .Z(y));\n"),
            ("inr4d_inst", "INR4D u3 (.A1(a), .B1(b), .ZN(y));\n"),
            ("lnqd_inst", "LNQD u4 (.D(a), .EN(e), .Q(q));\n"),
            ("xnr3d_inst", "XNR3D u5 (.A1(a), .A2(b), .A3(c), .ZN(y));\n"),
            ("fa1d_inst", "FA1D u6 (.A(a), .B(b), .CI(c), .S(s), .CO(co));\n"),
            ("ha1d_inst", "HA1D u7 (.A(a), .B(b), .S(s), .C(co));\n"),
            ("maoi22d_inst", "MAOI22D u8 (.A1(a), .A2(b), .B1(c), .B2(d), .ZN(y));\n"),
            ("moai22d_inst", "MOAI22D u9 (.A1(a), .A2(b), .B1(c), .B2(d), .ZN(y));\n"),
            ("buffd_inst", "BUFFD u10 (.I(a), .Z(y));\n"),
        ]
        for name, body in snippets:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / "docs" / "submod.v"
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                _git(repo, "add", "docs/submod.v")
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected P1-9 rejection for `{name}`")

    def test_r95_p1_10_archives_fail_closed_repo_wide_and_base64_blocked(self) -> None:
        opaque_archives: list[tuple[str, bytes]] = [
            ("docs/data.zst", b"\x28" + b"\xb5\x2f\xfd" + b"\x00" * 64),
            ("docs/data.7z", b"7z" + b"\xbc\xaf\x27\x1c" + b"\x00" * 64),
            ("docs/data.lz4", b"\x04" + b"\x22\x4d\x18" + b"\x00" * 64),
            ("docs/corrupt.xz", b"\xfd" + b"7zXZ\x00not-a-valid-xz-stream"),
            (
                "docs/padded.gz",
                gzip.compress((b"A" * (1024 * 1024 + 64)) + b"\nmodule CKLNQD; endmodule\n"),
            ),
            ("docs/pack.tar", b"\x00" * 257 + b"ust" + b"ar\x0000" + b"\x00" * 248),
        ]
        for rel, body in opaque_archives:
            with self.subTest(archive=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"archive `{rel}` must fail closed")
                self.assertIn("forbidden compressed/archive", res.stderr)

        # Base64-encoded companion & base64-encoded archive must fail closed too.
        b64_payload = base64.b64encode(
            (b"// padded\n" * 30) + b"module MB4SRLSDFCNQD (input CP); endmodule\n"
        )
        b64_arch = base64.b64encode(lzma.compress(b"hidden payload" * 40).ljust(260, b"\x00"))
        for rel, body in (
            ("docs/enc.b64", b64_payload),
            ("docs/enc.txt", b64_payload),
            ("LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/enc.md", b64_arch),
        ):
            with self.subTest(b64=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"base64 leak `{rel}` must fail closed")
                self.assertIn("base64", res.stderr)

    def test_r95_p1_11_all_refs_catches_pathless_tag_to_blob(self) -> None:
        # 1. Direct tag to confidential-content blob (`git tag leak <blob-sha>`).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_tag_content")
            sha = _git(
                repo,
                "hash-object",
                "-w",
                "--stdin",
                stdin_text="MB4SRLSDFCNQD u_tag (.CP(clk));\n",
            ).stdout.strip()
            _git(repo, "tag", "leak-blob", sha)
            res = _run_guard(repo, "--all-refs")
            self.assertNotEqual(res.returncode, 0, "--all-refs must catch pathless tag-to-blob")
            self.assertIn("<pathless-ref-blob>", res.stderr)
            self.assertIn("MB4SRLSDFCNQD", res.stderr)

        # 2. Direct tag to confidential-digest blob (`--extra-forbidden-digest`).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_tag_digest")
            raw = "synthetic pathless tag digest fixture\n"
            pin = f"{len(raw.encode())}:{hashlib.sha256(raw.encode()).hexdigest()}"
            sha = _git(repo, "hash-object", "-w", "--stdin", stdin_text=raw).stdout.strip()
            _git(repo, "tag", "leak-digest", sha)
            res = _run_guard(repo, "--all-refs", "--extra-forbidden-digest", pin)
            self.assertNotEqual(res.returncode, 0, "--all-refs must catch pathless digest blob")
            self.assertIn("matches pinned confidential BIO artifact", res.stderr)

        # 3. Direct tag to archive blob (zstd).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_tag_arch")
            zst_file = Path(tmp) / "tmp.zst"
            zst_file.write_bytes(b"\x28" + b"\xb5\x2f\xfd" + b"\x00" * 32)
            sha = _git(repo, "hash-object", "-w", str(zst_file)).stdout.strip()
            _git(repo, "tag", "leak-zst", sha)
            res = _run_guard(repo, "--all-refs")
            self.assertNotEqual(res.returncode, 0, "--all-refs must catch pathless archive blob")
            self.assertIn("forbidden compressed/archive", res.stderr)

    def test_r95_scan_cache_separates_lean_and_other_modes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache_home = tmp_path / "xdg_cache"
            repo = _make_clean_repo(tmp_path / "repo")
            # Copy script into repo so cache path activates.
            (repo / "scripts").mkdir(parents=True, exist_ok=True)
            shutil.copy2(GUARD_SCRIPT, repo / "scripts" / "check_bio_netlist_placeholder.sh")
            body = "-- mentions CKLNQD and MB4SRLSDFCNQD in doc comment\n"
            doc = repo / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/Doc.lean"
            doc.write_text(body, encoding="utf-8")
            _git(repo, "add", "LeanQbe/T/Examples/Quartz/Bao1x/Bio/Netlist/Doc.lean")
            _git(repo, "commit", "-q", "-m", "clean lean comment")

            env = {"XDG_CACHE_HOME": str(cache_home)}
            res_ok = _run_guard(repo, extra_env=env)
            self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

            # Reusing the EXACT SAME blob SHA under a non-.lean path must STILL be rejected!
            bad = repo / "docs" / "same_blob.v"
            bad.parent.mkdir(parents=True, exist_ok=True)
            bad.write_text(body, encoding="utf-8")
            _git(repo, "add", "docs/same_blob.v")
            res_bad = _run_guard(repo, extra_env=env)
            self.assertNotEqual(
                res_bad.returncode,
                0,
                "clean cache for .lean mode must never mask non-.lean content scan",
            )
            self.assertIn("CKLNQD", res_bad.stderr)

    def test_r96_wrapped_urlsafe_unpadded_nested_base64_hex_and_utf16(self) -> None:
        raw_secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        b64_std = base64.b64encode(raw_secret)
        b64_url = base64.urlsafe_b64encode(b"\xfb\xff" + raw_secret).rstrip(b"=")
        b64_nested = base64.b64encode(b64_std)
        b64_w32 = b"\n".join(b64_std[i : i + 32] for i in range(0, len(b64_std), 32))
        b64_arch = base64.b64encode(lzma.compress(b"hello"))
        hex_secret = raw_secret.hex().encode("ascii")

        cases: list[tuple[str, bytes]] = [
            ("docs/comment_b64.txt", b"# benign header comment\n" + b64_std + b"\n"),
            ("docs/fenced_b64.md", b"# Notes\n\n```\n" + b64_w32 + b"\n```\n" + (b"prose line.\n" * 40)),
            ("docs/pem_b64.txt", b"-----BEGIN DATA-----\n" + b64_w32 + b"\n-----END DATA-----\n"),
            ("docs/json_b64.json", b'{"payload": "' + b64_std + b'"}\n'),
            ("docs/lean_b64.lean", b'-- benign comment\ndef payload := "' + b64_std + b'"\n'),
            ("docs/urlsafe_unpadded.txt", b64_url + b"\n"),
            ("docs/nested_b64.txt", b64_nested + b"\n"),
            ("docs/fenced_b64_arch.md", b"intro\n```\n" + b64_arch + b"\n```\n"),
            ("docs/hex_dump.txt", hex_secret + b"\n"),
            ("docs/utf16_bom.txt", raw_secret.decode("ascii").encode("utf-16")),
            ("docs/utf16_le_nobom.txt", raw_secret.decode("ascii").encode("utf-16-le")),
        ]
        for rel, body in cases:
            with self.subTest(encoded=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected R96 encoded leak rejection for `{rel}`")

    def test_r96_offset_padded_and_expanded_archives_fail_closed(self) -> None:
        # Build a valid real ZIP and a valid legacy v7 tar header (no `ustar`).
        with tempfile.TemporaryDirectory() as ztmp:
            zpath = Path(ztmp) / "a.zip"
            with zipfile.ZipFile(zpath, "w") as zf:
                zf.writestr("a.txt", "hello")
            zip_bytes = zpath.read_bytes()

        v7 = bytearray(512)
        v7[0:6] = b"a.txt\x00"
        v7[100:108] = b"0000644\x00"
        v7[124:136] = b"00000000005\x00"
        v7[148:156] = b"        "
        chk = sum(v7)
        v7[148:156] = f"{chk:06o}\x00 ".encode("ascii")
        v7_tar = bytes(v7) + b"hello" + b"\x00" * 507

        cases: list[tuple[str, bytes]] = [
            ("docs/prefixed_xz.md", b"# note\n" + lzma.compress(b"payload")),
            ("docs/sfx_zip.sh", b"#!/bin/sh\necho hi\n" + zip_bytes),
            ("docs/prefixed_gz.lean", b"-- comment\n" + gzip.compress(b"payload")),
            ("docs/prefixed_zst.txt", b"\n" + b"\x28" + b"\xb5\x2f\xfd" + b"\x00" * 32),
            ("docs/raw_zlib.bin", zlib.compress(b"module bio_bdma; endmodule\n" * 20)),
            ("docs/prefixed_zlib.txt", b"# hdr\n" + zlib.compress(b"hello world " * 20)),
            ("docs/rar.dat", b"Rar" + b"!\x1a\x07\x00" + b"\x00" * 32),
            ("docs/ar.dat", b"!<ar" + b"ch>\n" + b" " * 60),
            ("docs/cpio.dat", b"070" + b"701" + b"0" * 100),
            ("docs/v7.tar.txt", v7_tar),
        ]
        for rel, body in cases:
            with self.subTest(archive=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected R96 archive rejection for `{rel}`")
                self.assertIn("forbidden compressed/archive", res.stderr)

    def test_r96_lean_md_unanchored_attr_escaped_submod_positional_and_single_line(self) -> None:
        cases: list[tuple[str, str]] = [
            ("docs/attr_mod.md", "(* top = 1 *) module bio_bdma_x (input a);\nendmodule\n"),
            ("docs/cmt_mod.lean", "/* hdr */ module /* c */ MB4SRLSDFCNQD (input CP);\nendmodule\n"),
            ("docs/esc_mod.lean", "module \\bio_bdma_I_rbif (input a);\nendmodule\n"),
            ("docs/submod_pico.md", "module picorv32_0_0_1_foo (input clk);\nendmodule\n"),
            ("docs/submod_fifo.lean", "module regfifo3 (input clk);\nendmodule\n"),
            ("docs/yosys_anon.lean", "/* Generated by Yosys 0.9 */\nmodule anon (input a);\nendmodule\n"),
            # Single-line packed gates + positional ports in .lean (>= 40) & .md (>= 1).
            ("docs/one_gate.md", "(* keep *) AN2D u0 (y, a, b);\n"),
            ("docs/packed_lean.lean", " ".join(f"AN2D u_{i} (y, a, b);" for i in range(42)) + "\n"),
            ("docs/pos_non_lm.v", "module \\bio_bdma_x (input a); endmodule\n"),
        ]
        for rel, body in cases:
            with self.subTest(verilog_bypass=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"expected R96 Verilog dump rejection for `{rel}`")

        # Annotated tag message smuggling (`git tag -a leak -F ...`) must be caught by --all-refs.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_ann_tag")
            _git(
                repo,
                "tag",
                "-a",
                "ann-msg-leak",
                "-m",
                "module MB4SRLSDFCNQD (input CP); endmodule\n",
                "HEAD",
            )
            res_tag = _run_guard(repo, "--all-refs")
            self.assertNotEqual(res_tag.returncode, 0, "--all-refs must catch annotated tag message leak")
            self.assertIn("annotated-tag", res_tag.stderr)

    def test_r96_cache_hardening_rejects_symlink_and_group_writable_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache_home = tmp_path / "xdg_cache"
            cache_dir = cache_home / "lean-qbe"
            cache_dir.mkdir(parents=True)
            repo = _make_clean_repo(tmp_path / "repo")
            (repo / "scripts").mkdir(parents=True, exist_ok=True)
            dst_script = repo / "scripts" / "check_bio_netlist_placeholder.sh"
            shutil.copy2(GUARD_SCRIPT, dst_script)
            script_key = hashlib.sha256(dst_script.read_bytes()).hexdigest()

            bad = repo / "docs" / "poison.v"
            bad.parent.mkdir(parents=True, exist_ok=True)
            bad.write_text("MB4SRLSDFCNQD u0 (.CP(clk));\n", encoding="utf-8")
            _git(repo, "add", "docs/poison.v")
            bad_sha = _git(repo, "rev-parse", ":docs/poison.v").stdout.strip()

            # Group-writable poisoned cache file must be ignored (fail-closed scan runs!).
            poison_file = cache_dir / "bio_guard_scan_v3.json"
            poison_file.write_text(
                f'{{"script_key":"{script_key}","clean_blobs":["other:{bad_sha}"]}}',
                encoding="utf-8",
            )
            os.chmod(poison_file, 0o666)
            res_gw = _run_guard(repo, extra_env={"XDG_CACHE_HOME": str(cache_home)})
            self.assertNotEqual(res_gw.returncode, 0, "group-writable cache must be ignored")

            # Symlinked cache file must be ignored (fail-closed scan runs!).
            poison_file.unlink()
            real_target = tmp_path / "real_poison.json"
            real_target.write_text(
                f'{{"script_key":"{script_key}","clean_blobs":["other:{bad_sha}"]}}',
                encoding="utf-8",
            )
            os.chmod(real_target, 0o600)
            poison_file.symlink_to(real_target)
            res_sym = _run_guard(repo, extra_env={"XDG_CACHE_HOME": str(cache_home)})
            self.assertNotEqual(res_sym.returncode, 0, "symlinked cache must be ignored")

    def test_r98_p0_3_preflight_end_to_end_and_base_widening(self) -> None:
        def _stage_mini_preflight(repo: Path) -> None:
            sc = repo / "scripts"
            sc.mkdir(parents=True, exist_ok=True)
            for name in ("preflight.sh", "check_bio_netlist_placeholder.sh", "_common.py", "_lean_lexer.py", "lean_imports.py", "c0_layout.py"):
                shutil.copy2(SCRIPTS_DIR / name, sc / name)
            for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
                shutil.copytree(SCRIPTS_DIR / dname, sc / dname, dirs_exist_ok=True)
            (sc / "check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            (sc / "sync_hubs.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            # 1. Clean 1-commit repo (`HAS_BASE_COMMIT=0`) must PASS `preflight.sh` (`P0-3`).
            repo1 = _make_clean_repo(tmp_path / "one_commit")
            _stage_mini_preflight(repo1)
            _git(repo1, "add", "scripts")
            _git(repo1, "commit", "--amend", "--no-edit", "-q")
            res1 = subprocess.run(
                ["bash", str(repo1 / "scripts" / "preflight.sh")],
                cwd=str(repo1),
                env={**os.environ, **_GIT_ENV},
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(res1.returncode, 0, res1.stdout + res1.stderr)
            self.assertIn("== preflight: ALL PASSED ==", res1.stdout)

            # 2. 2-commit leak-then-revert off `andreser/experimental/lqbewip`: must be rejected
            #    by `--base HEAD~1`, `--base HEAD`, `preflight.sh`, `preflight.sh HEAD~1`, `preflight.sh HEAD`!
            repo2 = _make_clean_repo(tmp_path / "two_commit_revert")
            _stage_mini_preflight(repo2)
            _git(repo2, "add", "scripts")
            _git(repo2, "commit", "-q", "-m", "stage preflight scripts")
            _git(repo2, "branch", "andreser/experimental/lqbewip")
            _git(repo2, "checkout", "-q", "-b", "feat/r98-p03")
            leak = repo2 / "docs" / "leak.v"
            leak.parent.mkdir(parents=True, exist_ok=True)
            leak.write_text("module MB4SRLSDFCNQD (input CP); endmodule\n", encoding="utf-8")
            _git(repo2, "add", "docs/leak.v")
            _git(repo2, "commit", "-q", "-m", "commit 1 leak")
            _git(repo2, "rm", "-q", "docs/leak.v")
            _git(repo2, "commit", "-q", "-m", "commit 2 revert")

            for base_arg in ("HEAD~1", "HEAD"):
                r_dir = _run_guard(repo2, "--base", base_arg)
                self.assertNotEqual(r_dir.returncode, 0, f"--base {base_arg} must still catch 2-commit revert")
            for pf_args in ([], ["HEAD~1"], ["HEAD"]):
                r_pf = subprocess.run(
                    ["bash", str(repo2 / "scripts" / "preflight.sh"), *pf_args],
                    cwd=str(repo2),
                    env={**os.environ, **_GIT_ENV},
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertNotEqual(r_pf.returncode, 0, f"preflight.sh {pf_args} must catch 2-commit revert")

    def test_r98_p0_4_decoy_pk0304_does_not_mask_embedded_archives(self) -> None:
        decoy = b"X" + b"PK" + b"\x03\x04"
        payloads: list[tuple[str, bytes]] = [
            ("xz", decoy + lzma.compress(b"secret")),
            ("gz", decoy + gzip.compress(b"secret")),
            ("zst", decoy + b"\x28" + b"\xb5\x2f\xfd" + b"\x00" * 32),
            ("7z", decoy + b"7z" + b"\xbc\xaf\x27\x1c" + b"\x00" * 32),
            ("tar", decoy + b"\x00" * 257 + b"ust" + b"ar\x0000" + b"\x00" * 248),
            ("rar", decoy + b"Rar" + b"!\x1a\x07\x00" + b"\x00" * 32),
            ("lz4", decoy + b"\x04" + b"\x22\x4d\x18" + b"\x00" * 32),
            ("ar", decoy + b"!<ar" + b"ch>\n" + b" " * 60),
        ]
        for kind, body in payloads:
            with self.subTest(decoy_kind=kind), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / "docs" / f"decoy_{kind}.bin"
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", f"docs/decoy_{kind}.bin")
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"XPK\\x03\\x04 decoy must not mask `{kind}`")
                self.assertIn("forbidden compressed/archive", res.stderr)

    def test_r98_p0_5_zlib_wbits_png_512b_deflate_lzma_and_6_embedded_formats(self) -> None:
        secret = b"module bio_bdma (input aclk); endmodule\n" * 6

        def _mk_png_chunk(ctype: bytes, cdata: bytes) -> bytes:
            crc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
            return struct.pack(">I", len(cdata)) + ctype + cdata + struct.pack(">I", crc)

        ihdr = _mk_png_chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0))
        idat = _mk_png_chunk(b"IDAT", zlib.compress(b"\x00\xff\x00\x00"))
        iend = _mk_png_chunk(b"IEND", b"")
        png_sig = b"\x89P" + b"NG\r\n\x1a\n"
        valid_png = png_sig + ihdr + idat + iend
        ztxt_secret_png = png_sig + ihdr + _mk_png_chunk(b"zTXt", b"k\x00\x00" + zlib.compress(secret)) + idat + iend

        # Build wbits=14 zlib, raw deflate, lzma-alone, valid cpio, and v7 tar fixtures.
        co14 = zlib.compressobj(level=9, wbits=14)
        z14 = co14.compress(secret) + co14.flush()
        co_raw = zlib.compressobj(level=9, wbits=-15)
        raw_def = co_raw.compress(secret) + co_raw.flush()
        lz_alone = lzma.compress(secret, format=lzma.FORMAT_ALONE)

        fname = b"a.v\x00"
        cpio_hdr = (
            b"070" + b"701"
            + b"00000001" * 11
            + f"{len(fname):08x}".encode("ascii")
            + b"00000000"
            + fname
            + b"data"
        )
        v7 = bytearray(512)
        v7[0:6] = b"a.txt\x00"
        v7[100:108] = b"0000644\x00"
        v7[124:136] = b"00000000005\x00"
        v7[148:156] = b"        "
        v7[148:156] = f"{sum(v7):06o}\x00 ".encode("ascii")
        v7_tar = bytes(v7) + b"hello" + b"\x00" * 507

        rejected_cases: list[tuple[str, bytes]] = [
            ("zlib_off_512", b"A" * 512 + zlib.compress(secret)),
            ("zlib_decoy", b"X\x78\x9c\x00\x00" + zlib.compress(secret)),
            ("forged_png", png_sig + zlib.compress(secret)),
            ("png_ztxt_secret", ztxt_secret_png),
            ("zlib_wbits14", z14),
            ("raw_deflate", raw_def),
            ("lzma_alone", lz_alone),
            ("lzma_alone_off1", b"\n" + lz_alone),
            ("cpio_off1", b"\n" + cpio_hdr),
            ("lzip_off1", b"\n" + b"LZ" + b"IP\x01" + b"\x00" * 32),
            ("cab_off1", b"\n" + b"MS" + b"CF\x00\x00\x00\x00" + b"\x00" * 32),
            ("sqsh_off1", b"\n" + b"hs" + b"qs" + b"\x00" * 32),
            ("xar_off1", b"\n" + b"xa" + b"r!\x00\x1c" + b"\x00" * 32),
            ("v7_tar_off1", b"\n" + v7_tar),
        ]
        for label, body in rejected_cases:
            with self.subTest(p05=label), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / "docs" / f"{label}.dat"
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", f"docs/{label}.dat")
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"P0-5 case `{label}` must be rejected")

        # Positive control: genuine valid PNG with clean metadata passes.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_png_ok")
            p = repo / "docs" / "clean.png"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(valid_png)
            _git(repo, "add", "docs/clean.png")
            res_ok = _run_guard(repo)
            self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_r98_p0_6_base64_wrappers_gluing_nesting_cross_utf16_utf32_and_hex(self) -> None:
        secret = b"module MB4SRLSDFCNQD (input CP, output Q1); assign Q1 = 1'b0; endmodule\n"
        b64 = base64.b64encode(secret)
        b64_w12 = b"\n".join(b64[i : i + 12] for i in range(0, len(b64), 12))
        b64_4l = b64
        for _ in range(3):
            b64_4l = base64.b64encode(b64_4l)
        b64_9l = b"benign text payload for depth test!" * 2
        for _ in range(9):
            b64_9l = base64.b64encode(b64_9l)
        hx = secret.hex().encode("ascii")
        hx_chunks64 = b"\n\n".join(hx[i : i + 64] for i in range(0, len(hx), 64))
        spaced_hx = b" ".join(f"{b:02x}".encode("ascii") for b in secret)
        bsx_hx = b"".join(f"\\x{b:02x}".encode("ascii") for b in secret)
        lean_arr = b"def arr := ByteArray.mk #[" + b", ".join(f"0x{b:02x}".encode("ascii") for b in secret) + b"]\n"

        cases: list[tuple[str, bytes]] = [
            ("docs/indent4.md", b"    " + b64 + b"\n"),
            ("docs/indent1.txt", b" " + b64 + b"\n"),
            ("docs/tab.txt", b"\t" + b64 + b"\n"),
            ("docs/trail_sp.txt", b64 + b" \n"),
            ("docs/single_q.py", b"x = '" + b64 + b"'\n"),
            ("docs/blockquote.md", b"> " + b64 + b"\n"),
            ("docs/dbl_sp_cmt.txt", b"#  " + b64 + b"\n"),
            ("docs/data_uri.md", b"url(data:text/plain;base64," + b64 + b")\n"),
            ("docs/glued_hdr.txt", b"DataSectionStart1\n" + b64 + b"\n"),
            ("docs/adj_padded.txt", b"QUFBQUFBQUFBQUFBQUFBQQ==\n" + b64 + b"\n"),
            ("docs/wrap12.txt", b64_w12 + b"\n"),
            ("docs/json_arr40.json", b'["' + b64[:40] + b'", "' + b64[40:] + b'"]\n'),
            ("docs/b64_4layer.txt", b64_4l + b"\n"),
            ("docs/b64_9layer_failclosed.txt", b64_9l + b"\n"),
            ("docs/hex_of_b64.txt", b64.hex().encode("ascii") + b"\n"),
            ("docs/b64_of_hex.txt", base64.b64encode(hx) + b"\n"),
            ("docs/utf16_off64.txt", b"# " + b"A" * 64 + b"\n" + secret.decode().encode("utf-16")),
            ("docs/utf16_surrogate.txt", b"\xff\xfe\x00\xd8" + secret.decode().encode("utf-16-le")),
            ("docs/utf32_le.txt", secret.decode().encode("utf-32-le")),
            ("docs/utf32_be.txt", secret.decode().encode("utf-32-be")),
            ("docs/spaced_hex_hdr.txt", b"# dump\n" + spaced_hx + b"\n"),
            ("docs/hex64_blank.txt", hx_chunks64 + b"\n"),
            ("docs/bsx_hex.py", b's = b"' + bsx_hx + b'"\n'),
            ("docs/lean_bytearr.lean", lean_arr),
            ("docs/base32.txt", base64.b32encode(secret) + b"\n"),
            ("docs/ascii85.txt", b"<~" + base64.a85encode(secret) + b"~>\n"),
        ]
        for rel, body in cases:
            with self.subTest(p06=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(body)
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"P0-6 case `{rel}` must be rejected")

    def test_r98_p0_7_gate_prefilter_escaped_ident_and_no_endmodule_bypasses(self) -> None:
        cases: list[tuple[str, str]] = [
            ("docs/two_sp.v", "SDFCNQD  u_0 (.CP(clk));\n"),
            ("docs/nl_lparen.v", "SDFCNQD u_0\n(.CP(clk));\n"),
            ("docs/nl_ident.v", "SDFCNQD\nu_0 (.CP(clk));\n"),
            ("docs/drv_str.md", "MB4SRLSDFCNQD1 u0 (.CP(clk));\n"),
            ("docs/infix_an2xd.md", "AN2XD u0 (y, a, b);\n"),
            ("docs/esc_inst.v", "SDFCNQD \\u_reg[0] (.CP(clk));\n"),
            ("docs/esc_inst.md", "SDFCNQD \\u_core.g0 (.CP(clk));\n"),
            ("docs/esc_inst.lean", "".join(f"SDFCNQD \\u_reg[{i}] (.CP(clk));\n" for i in range(42))),
            ("docs/no_endmod.md", "module MB4SRLSDFCNQD (input CP, output Q1);\n  assign Q1 = 1'b0;\n"),
            ("docs/no_endmod.lean", "module bio_bdma_x (input aclk);\n  wire w;\n"),
            ("docs/sl_cmt_mod.v", "module // comment\n MB4SRLSDFCNQD (input CP);\nendmodule\n"),
            ("docs/ml_cmt_mod.md", "module /* a * b */ bio_bdma (input aclk);\nendmodule\n"),
        ]
        for rel, body in cases:
            with self.subTest(p07=rel), tempfile.TemporaryDirectory() as tmp:
                repo = _make_clean_repo(Path(tmp) / "repo")
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                _git(repo, "add", rel)
                res = _run_guard(repo)
                self.assertNotEqual(res.returncode, 0, f"P0-7 case `{rel}` must be rejected")

    def test_r98_p0_8_commit_message_smuggling_and_benign_prose(self) -> None:
        # 1. Verilog module dump in commit message rejected in default AND --all-refs.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_cmt_mod")
            _git(
                repo,
                "commit",
                "--allow-empty",
                "-q",
                "-m",
                "module MB4SRLSDFCNQD (input CP, input D1, output Q1); assign Q1 = D1; endmodule",
            )
            self.assertNotEqual(_run_guard(repo).returncode, 0)
            self.assertNotEqual(_run_guard(repo, "--all-refs").returncode, 0)

        # 2. Base64-encoded secret in commit message rejected.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_cmt_b64")
            b64 = base64.b64encode(b"module CKLNQD (input CP, output Q); endmodule\n").decode("ascii")
            _git(repo, "commit", "--allow-empty", "-q", "-m", f"notes\n\n{b64}\n")
            self.assertNotEqual(_run_guard(repo).returncode, 0)

        # 3. Positive control: normal commit message mentioning cell names passes.
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_cmt_ok")
            _git(
                repo,
                "commit",
                "--allow-empty",
                "-q",
                "-m",
                "feat(bio): audit BioCells 130-cell library (CKLNQD, MB4SRLSDF, CM7AAB_DW_640)",
            )
            res_ok = _run_guard(repo)
            self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_r98_p1_13_to_p1_17_cache_resilience_tag_tree_self_script_and_sharding(self) -> None:
        # 1. Cache positive hit, 0o775 dir ignored, non-UTF8 cache resilient, script-change invalidation,
        #    and LEANQBE_NO_SCAN_CACHE=1 bypass (`P1-13`, `P1-17`).
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache_home = tmp_path / "xdg"
            repo = _make_clean_repo(tmp_path / "repo_cache")
            (repo / "scripts").mkdir(parents=True, exist_ok=True)
            dst_sc = repo / "scripts" / "check_bio_netlist_placeholder.sh"
            shutil.copy2(GUARD_SCRIPT, dst_sc)
            (repo / "docs").mkdir(parents=True, exist_ok=True)
            (repo / "docs" / "clean.txt").write_text("hello world\n", encoding="utf-8")
            _git(repo, "add", "docs/clean.txt")
            _git(repo, "commit", "-q", "-m", "add clean doc")

            env = {"XDG_CACHE_HOME": str(cache_home)}
            r_cold = _run_guard(repo, extra_env=env)
            self.assertEqual(r_cold.returncode, 0, r_cold.stdout + r_cold.stderr)
            self.assertIn("scanned=4/4", r_cold.stdout)

            # Warm run must get a positive cache hit (`scanned=3/4` — clean.txt cached; 2 commits + placeholder uncached).
            r_warm = _run_guard(repo, extra_env=env)
            self.assertEqual(r_warm.returncode, 0, r_warm.stdout + r_warm.stderr)
            self.assertIn("scanned=3/4", r_warm.stdout)

            # LEANQBE_NO_SCAN_CACHE=1 must bypass cache (`scanned=4/4`).
            r_nocache = _run_guard(repo, extra_env={**env, "LEANQBE_NO_SCAN_CACHE": "1"})
            self.assertEqual(r_nocache.returncode, 0, r_nocache.stdout + r_nocache.stderr)
            self.assertIn("scanned=4/4", r_nocache.stdout)

            # Modifying the guard script must invalidate `script_key` (`scanned=4/4`).
            alt_sc = tmp_path / "alt_guard.sh"
            alt_sc.write_bytes(GUARD_SCRIPT.read_bytes() + b"\n# bump key\n")
            os.chmod(alt_sc, 0o755)
            r_inval = subprocess.run(
                ["bash", str(alt_sc), "--root", str(repo)],
                env={**os.environ, **_GIT_ENV, **env},
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(r_inval.returncode, 0, r_inval.stdout + r_inval.stderr)
            self.assertIn("scanned=4/4", r_inval.stdout)

            # Corrupt non-UTF8 cache file must NOT crash; rescans cleanly (`P1-13`).
            cfile = cache_home / "lean-qbe" / "bio_guard_scan_v3.json"
            cfile.write_bytes(b"\xff\xfe\x80\x81not-utf8")
            r_corrupt = _run_guard(repo, extra_env=env)
            self.assertEqual(r_corrupt.returncode, 0, r_corrupt.stdout + r_corrupt.stderr)

            # Group-writable 0o775 cache dir must be ignored (`P1-13`).
            os.chmod(cache_home / "lean-qbe", 0o775)
            r_gdir = _run_guard(repo, extra_env=env)
            self.assertEqual(r_gdir.returncode, 0, r_gdir.stdout + r_gdir.stderr)
            self.assertIn("scanned=4/4", r_gdir.stdout)

        # 2. `tag -> tree` symlink under `--all-refs` AND `refs/notes/commits` in default mode (`P1-15`).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_tree_tag")
            bsha = _git(repo, "hash-object", "-w", "--stdin", stdin_text="/etc/passwd").stdout.strip()
            sub_t = _git(repo, "mktree", stdin_text=f"120000 blob {bsha}\tescape.txt\n").stdout.strip()
            root_t = _git(repo, "mktree", stdin_text=f"040000 tree {sub_t}\tbio\n").stdout.strip()
            _git(repo, "tag", "tree-sym-tag", root_t)
            r_tt = _run_guard(repo, "--all-refs")
            self.assertNotEqual(r_tt.returncode, 0, "tag->tree symlink under bio/ must be rejected")
            self.assertIn("forbidden symlink (mode 120000)", r_tt.stderr)

        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_notes")
            _git(repo, "notes", "add", "-m", "module MB4SRLSDFCNQD (input CP); endmodule", "HEAD")
            r_note = _run_guard(repo)
            self.assertNotEqual(r_note.returncode, 0, "refs/notes leak must be caught in default mode")

        # 3. Guard self-script allowlist cannot hide a behavioral companion or base64 payload (`P1-16`).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_self")
            sc_test = repo / "scripts" / "test_check_bio_netlist_placeholder.py"
            sc_test.parent.mkdir(parents=True, exist_ok=True)
            behav = "\n".join([
                "# synthetic test file",
                "module MB4SRLSDFCNQD (input CP, input D1, output Q1);",
                "  input CP;",
                "  input D1;",
                "  output Q1;",
                "  reg q_int;",
                "  assign Q1 = q_int;",
                "endmodule",
            ]) + "\n"
            sc_test.write_text(behav, encoding="utf-8")
            _git(repo, "add", "scripts/test_check_bio_netlist_placeholder.py")
            r_self = _run_guard(repo)
            self.assertNotEqual(r_self.returncode, 0, "behavioral companion inside guard test script must fail")

        # 4. >= 2,000-blob repo exercising ProcessPoolExecutor fork-sharded path (`P1-17`).
        with tempfile.TemporaryDirectory() as tmp:
            repo = _make_clean_repo(Path(tmp) / "repo_2050")
            d = repo / "bulk"
            d.mkdir()
            for idx in range(2050):
                (d / f"f_{idx:04d}.txt").write_text(f"clean item {idx}\n", encoding="utf-8")
            _git(repo, "add", "bulk")
            _git(repo, "commit", "-q", "-m", "add 2050 clean files")
            r_bulk_ok = _run_guard(repo, extra_env={"LEANQBE_NO_SCAN_CACHE": "1"})
            self.assertEqual(r_bulk_ok.returncode, 0, r_bulk_ok.stdout + r_bulk_ok.stderr)
            (d / "f_1999.txt").write_text("MB4SRLSDFCNQD u0 (.CP(clk));\n", encoding="utf-8")
            _git(repo, "add", "bulk/f_1999.txt")
            r_bulk_bad = _run_guard(repo, extra_env={"LEANQBE_NO_SCAN_CACHE": "1"})
            self.assertNotEqual(r_bulk_bad.returncode, 0, "fork-sharded scan must catch leak in 2050 blobs")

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
