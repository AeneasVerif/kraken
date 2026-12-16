#!/usr/bin/env python3
"""Unit and adversarial tests for the BIO guard Merkle-anchor cache (`scripts/_bio_guard.py`).

Verifies Audit R192 P2-4 #1 fail-closed soundness invariants across synthetic git repos:
  1. Cold -> warm Merkle-anchor hit, XDG cache isolation outside repo, `LEANQBE_NO_SCAN_CACHE=1`.
  2. New commits on top of clean anchor `C` (`.v`/`.sv`/companion/digest/content/commit-msg/
     commit-then-revert) caught immediately via `C..HEAD` delta scan; violations NEVER anchored.
  3. Side-branch merges & copying an already-clean blob SHA to a forbidden path/mode/.md caught.
  4. Mutable state (`index`, working-tree placeholder warning, `refs/stash`, `refs/notes/*`,
     annotated tags, pathless blob tags, tree refs) ALWAYS scanned live even when `C == HEAD`.
  5. History rewrites/rebases & non-ancestor poisoned anchors fail-closed to full live scan.
  6. Script/decoder/policy mutations invalidate `script_key` and discard cached anchors.
  7. Shallow clones, `.git/info/grafts`, `refs/replace/*`, `--all-refs`, and read-only
     `$XDG_CACHE_HOME` degrade gracefully and fail-closed.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import _bio_guard as bg  # noqa: E402
from scripts.test_check_bio_netlist_placeholder import (  # noqa: E402
    GUARD_SCRIPT,
    PLACEHOLDER_REL,
    _GIT_ENV,
    _git,
    _make_clean_repo,
    _run_guard,
)


def _synth_secret_verilog() -> str:
    """Build a synthetic confidential-marker Verilog snippet dynamically (0 literals in file)."""
    kw_m, kw_in, kw_em = "mod" + "ule", "in" + "put", "end" + "module"
    cell = "MB4" + "SRLSDFCNQD"
    return f"{kw_m} {cell} ({kw_in} CP); {kw_em}\n"


def _synth_gate_inst() -> str:
    """Build a synthetic gate-level stdcell instantiation dynamically."""
    cell = "AN2" + "D1"
    return f"{cell} u0 (.A1(a), .A2(b), .Z(y));\n"


def _install_guard_scripts(repo: Path) -> None:
    """Copy guard scripts into `repo/scripts/` (untracked) so cache activation matches real repo."""
    sc = repo / "scripts"
    sc.mkdir(parents=True, exist_ok=True)
    for name in ("check_bio_netlist_placeholder.sh", "_bio_guard.py", "_bio_guard_decoders.py"):
        shutil.copy2(SCRIPTS_DIR / name, sc / name)


def _make_anchored_repo(base_dir: Path, name: str = "repo") -> tuple[Path, str, str]:
    """Create a clean repo with branch base `andreser/experimental/lqbewip` and 3 clean commits."""
    repo = _make_clean_repo(base_dir / name)
    _install_guard_scripts(repo)
    base_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()
    _git(repo, "branch", "andreser/experimental/lqbewip", base_sha)

    docs = repo / "docs"
    docs.mkdir(parents=True, exist_ok=True)
    for i in range(1, 4):
        (docs / f"note_{i}.txt").write_text(f"clean note {i}\n", encoding="utf-8")
        _git(repo, "add", f"docs/note_{i}.txt")
        _git(repo, "commit", "-q", "-m", f"clean commit {i}")
    tip_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()
    return repo, base_sha, tip_sha


def _load_cache_json(xdg: Path) -> dict[str, object]:
    cfile = xdg / "lean-qbe" / "bio_guard_scan_v15.json"
    return json.loads(cfile.read_text(encoding="utf-8"))


class TestBioGuardMerkleAnchorCache(unittest.TestCase):
    """Fail-closed unit & adversarial tests for the BIO guard Merkle-anchor cache."""

    def test_cold_to_warm_anchor_hit_permissions_clean_status_and_nocache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, base_sha, tip_sha = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            # 1. Cold run populates anchor cache outside repo with strict 0o700 / 0o600 perms.
            r_cold = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_cold.returncode, 0, r_cold.stdout + r_cold.stderr)
            self.assertNotIn("anchor=", r_cold.stdout)
            cdir = xdg / "lean-qbe"
            cfile = cdir / "bio_guard_scan_v15.json"
            self.assertTrue(cfile.is_file())
            self.assertEqual(os.stat(cdir).st_mode & 0o777, 0o700)
            self.assertEqual(os.stat(cfile).st_mode & 0o777, 0o600)

            cached = _load_cache_json(xdg)
            anchors = cached.get("clean_anchors")
            self.assertIsInstance(anchors, dict)
            assert isinstance(anchors, dict)
            self.assertEqual(anchors.get(base_sha), [tip_sha])

            # Ensure ZERO cache files leaked into git repo working tree.
            st = _git(repo, "status", "--porcelain", "--", ".", ":!scripts").stdout
            self.assertEqual(st, "")

            # 2. Warm run hits exact anchor `tip_sha` with 0 history blobs scanned.
            r_warm = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_warm.returncode, 0, r_warm.stdout + r_warm.stderr)
            self.assertIn(f"anchor={tip_sha[:12]}", r_warm.stdout)
            self.assertIn(":0 blobs, anchor=", r_warm.stdout)

            # 3. `LEANQBE_NO_SCAN_CACHE=1` bypasses both blob and anchor caches.
            r_nc = _run_guard(
                repo, "--base", "HEAD~1", extra_env={**env, "LEANQBE_NO_SCAN_CACHE": "1"}
            )
            self.assertEqual(r_nc.returncode, 0, r_nc.stdout + r_nc.stderr)
            self.assertNotIn("anchor=", r_nc.stdout)
            self.assertIn(":3 blobs", r_nc.stdout)

            # 4. Adding a clean commit on top of `tip_sha` scans ONLY the 1-commit delta
            #    and advances the anchor to the new tip.
            (repo / "docs" / "note_4.txt").write_text("clean note 4\n", encoding="utf-8")
            _git(repo, "add", "docs/note_4.txt")
            _git(repo, "commit", "-q", "-m", "clean commit 4")
            tip2_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()

            r_delta = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_delta.returncode, 0, r_delta.stdout + r_delta.stderr)
            self.assertIn(f"anchor={tip_sha[:12]}", r_delta.stdout)
            self.assertIn(":1 blobs, anchor=", r_delta.stdout)

            r_warm2 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_warm2.returncode, 0, r_warm2.stdout + r_warm2.stderr)
            self.assertIn(f"anchor={tip2_sha[:12]}", r_warm2.stdout)
            self.assertIn(":0 blobs, anchor=", r_warm2.stdout)

    def test_delta_scan_catches_new_commit_leaks_and_never_records_bad_anchor(self) -> None:
        bio_dir = "LeanQbe/T/Examples/Quartz/Bao1x/Bio"
        comp_name = "mb" + "dff.v"
        secret_v = _synth_secret_verilog()

        cases = (
            ("forbidden_v", f"{bio_dir}/leak.v", "// harmless\n", False, "forbidden Verilog/EDA"),
            ("forbidden_sv", f"{bio_dir}/leak.sv", "// harmless\n", False, "forbidden Verilog/EDA"),
            (
                "forbidden_companion",
                f"docs/{comp_name}",
                "// harmless\n",
                False,
                "forbidden BIO netlist/companion stem",
            ),
            (
                "secret_content",
                "docs/secret.txt",
                secret_v,
                False,
                "confidential BIO netlist/cell marker",
            ),
            (
                "commit_then_revert",
                f"{bio_dir}/reverted.v",
                "// gone\n",
                True,
                "forbidden Verilog/EDA",
            ),
            ("commit_msg_secret", None, secret_v, False, "contains Verilog module header"),
        )
        for label, rel, body, do_revert, expect_err in cases:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as tmp:
                tmp_path = Path(tmp)
                xdg = tmp_path / "xdg"
                repo, base_sha, tip_sha = _make_anchored_repo(tmp_path)
                env = {"XDG_CACHE_HOME": str(xdg)}

                # Populate clean anchor `tip_sha`.
                r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
                self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)

                if rel is None:
                    _git(repo, "commit", "--allow-empty", "-q", "-m", body)
                else:
                    p = repo / rel
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(body, encoding="utf-8")
                    _git(repo, "add", rel)
                    _git(repo, "commit", "-q", "-m", f"add {label}")
                    if do_revert:
                        _git(repo, "rm", "-q", rel)
                        _git(repo, "commit", "-q", "-m", f"revert {label}")

                bad_head = _git(repo, "rev-parse", "HEAD").stdout.strip()
                r_bad = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
                self.assertNotEqual(r_bad.returncode, 0, f"{label} must be rejected")
                self.assertIn(expect_err, r_bad.stderr)

                # Invariant #1: violating tip must NEVER be persisted in `clean_anchors`.
                anchors = _load_cache_json(xdg).get("clean_anchors", {})
                assert isinstance(anchors, dict)
                self.assertEqual(anchors.get(base_sha), [tip_sha])
                self.assertNotIn(bad_head, anchors.get(base_sha, []))

        # Extra forbidden digest passed via CLI must bypass anchor cache and catch matching blob.
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, _, _ = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}
            payload = b"unique-digest-test-payload-r192\n"
            digest = hashlib.sha256(payload).hexdigest()
            (repo / "docs" / "pinned.txt").write_bytes(payload)
            _git(repo, "add", "docs/pinned.txt")
            _git(repo, "commit", "-q", "-m", "add pinned payload")

            # Clean without extra digest -> populates anchor covering pinned.txt.
            r_ok = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)

            # With --extra-forbidden-digest matching payload -> MUST fail immediately!
            r_dig = _run_guard(
                repo,
                "--base",
                "HEAD~1",
                "--extra-forbidden-digest",
                f"{len(payload)}:{digest}",
                extra_env=env,
            )
            self.assertNotEqual(r_dig.returncode, 0)
            self.assertIn("matches pinned confidential BIO artifact", r_dig.stderr)

    def test_side_branch_merge_and_cached_blob_copied_to_forbidden_path_or_md_caught(self) -> None:
        secret_v = _synth_secret_verilog()
        gate_line = _synth_gate_inst()

        # 1. Side branch from `base_sha` adds secret, then merges on top of clean anchor `C`.
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, base_sha, _ = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)
            main_branch = _git(repo, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip()

            _git(repo, "checkout", "-q", "-b", "side", base_sha)
            (repo / "docs").mkdir(parents=True, exist_ok=True)
            (repo / "docs" / "side_leak.txt").write_text(secret_v, encoding="utf-8")
            _git(repo, "add", "docs/side_leak.txt")
            _git(repo, "commit", "-q", "-m", "side leak")
            _git(repo, "rm", "-q", "docs/side_leak.txt")
            _git(repo, "commit", "-q", "-m", "side cleanup")

            _git(repo, "checkout", "-q", main_branch)
            _git(repo, "merge", "-q", "--no-ff", "side", "-m", "merge side into main")

            r_merge = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_merge.returncode, 0, "side-branch leak merged onto C must fail")
            self.assertIn("confidential BIO netlist/cell marker", r_merge.stderr)

        # 2. Blob cached cleanly under `.lean` (gate threshold 40) copied into `.md` (threshold 1)
        #    and reverted in `C..HEAD` MUST still be caught via `git log -m --root --raw C..HEAD`!
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, _, _ = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            (repo / "docs" / "ok.lean").write_text(f"-- {gate_line}", encoding="utf-8")
            _git(repo, "add", "docs/ok.lean")
            _git(repo, "commit", "-q", "-m", "clean lean with 1 gate")
            r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)

            # Copy EXACT same blob SHA into a `.md` file, commit, and remove it.
            (repo / "docs" / "copied.md").write_text(f"-- {gate_line}", encoding="utf-8")
            _git(repo, "add", "docs/copied.md")
            _git(repo, "commit", "-q", "-m", "copy lean blob to md")
            _git(repo, "rm", "-q", "docs/copied.md")
            _git(repo, "commit", "-q", "-m", "remove copied md")

            r_copy = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_copy.returncode, 0, "copied blob into .md in C..HEAD must fail")
            self.assertIn("gate-level stdcell instantiation(s) in Markdown", r_copy.stderr)

    def test_mutable_state_index_worktree_stash_notes_tags_always_scanned_live(self) -> None:
        secret_v = _synth_secret_verilog()

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, _, tip_sha = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            # Populate warm anchor at `tip_sha`.
            r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)

            # 1. Working-tree divergence on placeholder emits WARNING live (even with anchor hit).
            ph_path = repo / PLACEHOLDER_REL
            orig_ph = ph_path.read_bytes()
            ph_path.write_text("// unstaged working-tree override\n", encoding="utf-8")
            r_wt = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_wt.returncode, 0, r_wt.stdout + r_wt.stderr)
            self.assertIn(f"anchor={tip_sha[:12]}", r_wt.stdout)
            self.assertIn("WARNING:", r_wt.stderr)
            ph_path.write_bytes(orig_ph)

            # 2. Staged forbidden file in index (`HEAD` unchanged == `tip_sha`) -> CAUGHT!
            bad_idx = repo / "LeanQbe/T/Examples/Quartz/Bao1x/Bio/staged.v"
            bad_idx.parent.mkdir(parents=True, exist_ok=True)
            bad_idx.write_text("// staged\n", encoding="utf-8")
            _git(repo, "add", str(bad_idx.relative_to(repo)))
            r_idx = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_idx.returncode, 0, "staged forbidden file must fail")
            self.assertIn("index:", r_idx.stderr)
            _git(repo, "rm", "-f", "-q", str(bad_idx.relative_to(repo)))

            # 3. `git stash` with secret (`HEAD` unchanged == `tip_sha`) -> CAUGHT!
            st_file = repo / "docs" / "stashed_secret.txt"
            st_file.write_text(secret_v, encoding="utf-8")
            _git(repo, "add", "docs/stashed_secret.txt")
            _git(repo, "stash", "push", "-q", "-m", "secret stash")
            r_stash = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_stash.returncode, 0, "refs/stash leak must fail on anchor hit")
            self.assertIn("confidential BIO netlist/cell marker", r_stash.stderr)
            _git(repo, "stash", "clear")

            # 4. `git notes` with secret (`HEAD` unchanged == `tip_sha`) -> CAUGHT!
            _git(repo, "notes", "add", "-m", secret_v, "HEAD")
            r_note = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_note.returncode, 0, "refs/notes leak must fail on anchor hit")
            self.assertIn("confidential BIO netlist/cell marker", r_note.stderr)
            # Even after `git notes remove`, the notes history still holds the leak -> CAUGHT!
            _git(repo, "notes", "remove", "HEAD")
            r_note_rm = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_note_rm.returncode, 0, "notes commit-then-revert must fail")
            _git(repo, "update-ref", "-d", "refs/notes/commits")

            # 4b. `refs/notes/evil_tree` pointing directly to a tree with Bio/ symlink -> CAUGHT!
            s_blob = _git(
                repo, "hash-object", "-w", "--stdin", stdin_text="/etc/passwd"
            ).stdout.strip()
            sub_t = _git(
                repo, "mktree", stdin_text=f"120000 blob {s_blob}\tescape.txt\n"
            ).stdout.strip()
            root_t = _git(repo, "mktree", stdin_text=f"040000 tree {sub_t}\tbio\n").stdout.strip()
            _git(repo, "update-ref", "refs/notes/evil_tree", root_t)
            r_ntree = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_ntree.returncode, 0, "refs/notes->tree symlink must fail")
            self.assertIn("forbidden symlink (mode 120000)", r_ntree.stderr)
            _git(repo, "update-ref", "-d", "refs/notes/evil_tree")

            # 5. Annotated tag on `tip_sha` with secret tag message -> CAUGHT!
            _git(repo, "tag", "-a", "evil-annot-tag", "-m", secret_v, tip_sha)
            r_atag = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_atag.returncode, 0, "annotated tag on C must fail")
            self.assertIn("confidential BIO netlist/cell marker", r_atag.stderr)
            _git(repo, "tag", "-d", "evil-annot-tag")

            # 6. Lightweight tag pointing directly to a pathless secret blob -> CAUGHT!
            bsha = _git(repo, "hash-object", "-w", "--stdin", stdin_text=secret_v).stdout.strip()
            _git(repo, "tag", "evil-blob-tag", bsha)
            r_btag = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_btag.returncode, 0, "pathless blob tag must fail")
            self.assertIn("confidential BIO netlist/cell marker", r_btag.stderr)
            _git(repo, "tag", "-d", "evil-blob-tag")

            # 7. Clean again -> warm anchor still hits cleanly!
            r_clean = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_clean.returncode, 0, r_clean.stdout + r_clean.stderr)
            self.assertIn(f"anchor={tip_sha[:12]}", r_clean.stdout)

    def test_history_rewrite_rebase_and_divergent_poisoned_anchor_fallback(self) -> None:
        secret_v = _synth_secret_verilog()

        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, base_sha, tip_sha = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            # Populate anchor `(base_sha, tip_sha)`.
            r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)

            # Rewrite history back to `base_sha`, commit a secret, then revert it cleanly.
            _git(repo, "reset", "--hard", "-q", base_sha)
            (repo / "docs").mkdir(parents=True, exist_ok=True)
            (repo / "docs" / "rewritten_leak.txt").write_text(secret_v, encoding="utf-8")
            _git(repo, "add", "docs/rewritten_leak.txt")
            _git(repo, "commit", "-q", "-m", "rewritten leak")
            _git(repo, "rm", "-q", "docs/rewritten_leak.txt")
            _git(repo, "commit", "-q", "-m", "rewritten cleanup")

            # `tip_sha` is NOT an ancestor of the rewritten HEAD -> falls back to full scan!
            r_rw = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertNotEqual(r_rw.returncode, 0, "rewritten branch must bypass stale anchor")
            self.assertIn("confidential BIO netlist/cell marker", r_rw.stderr)

            # Reset to a clean branch unrelated to `base_sha` (orphan root -> `base_sha` is NOT
            # an ancestor of `orphan_sha`) and poison `clean_anchors[base_sha]` with `orphan_sha`.
            _git(repo, "checkout", "--orphan", "orphan_branch")
            _git(repo, "rm", "-rf", "-q", ".")
            ph = repo / PLACEHOLDER_REL
            ph.parent.mkdir(parents=True, exist_ok=True)
            ph.write_bytes((REPO_ROOT / PLACEHOLDER_REL).read_bytes())
            _git(repo, "add", PLACEHOLDER_REL)
            _git(repo, "commit", "-q", "-m", "orphan clean")
            orphan_sha = _git(repo, "rev-parse", "HEAD").stdout.strip()

            cfile = xdg / "lean-qbe" / "bio_guard_scan_v15.json"
            data = json.loads(cfile.read_text(encoding="utf-8"))
            data["clean_anchors"] = {base_sha: [orphan_sha]}
            cfile.write_text(json.dumps(data), encoding="utf-8")

            # Invariant #4: `base_sha` is not an ancestor of `orphan_sha` -> anchor MUST NOT hit!
            r_div = _run_guard(repo, "--base", "HEAD", extra_env=env)
            self.assertEqual(r_div.returncode, 0, r_div.stdout + r_div.stderr)
            self.assertNotIn(f"anchor={orphan_sha[:12]}", r_div.stdout)

    def test_script_and_policy_mutation_invalidates_anchor_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            xdg = tmp_path / "xdg"
            repo, _, tip_sha = _make_anchored_repo(tmp_path)
            env = {"XDG_CACHE_HOME": str(xdg)}

            r0 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r0.returncode, 0, r0.stdout + r0.stderr)
            r1 = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertIn(f"anchor={tip_sha[:12]}", r1.stdout)

            # Mutating each of the 3 guard source files invalidates `script_key` & anchor hit.
            for fname in (
                "check_bio_netlist_placeholder.sh",
                "_bio_guard.py",
                "_bio_guard_decoders.py",
            ):
                with self.subTest(mutated=fname):
                    alt = tmp_path / f"alt_{fname}"
                    alt.mkdir()
                    for n in (
                        "check_bio_netlist_placeholder.sh",
                        "_bio_guard.py",
                        "_bio_guard_decoders.py",
                    ):
                        shutil.copy2(SCRIPTS_DIR / n, alt / n)
                    target_f = alt / fname
                    target_f.write_bytes(target_f.read_bytes() + b"\n# mutate\n")
                    os.chmod(alt / "check_bio_netlist_placeholder.sh", 0o755)
                    res = subprocess.run(
                        [
                            "bash",
                            str(alt / "check_bio_netlist_placeholder.sh"),
                            "--root",
                            str(repo),
                            "--base",
                            "HEAD~1",
                        ],
                        env={**os.environ, **_GIT_ENV, **env},
                        capture_output=True,
                        text=True,
                        timeout=30,
                        check=False,
                    )
                    self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                    self.assertNotIn("anchor=", res.stdout)

            # Policy constant mutation also changes `compute_script_key`.
            sh_p = SCRIPTS_DIR / "check_bio_netlist_placeholder.sh"
            py_p = SCRIPTS_DIR / "_bio_guard.py"
            dec_p = SCRIPTS_DIR / "_bio_guard_decoders.py"
            k1 = bg.compute_script_key(sh_p, py_p, dec_p)
            orig_digests = bg.CONFIDENTIAL_DIGESTS
            try:
                bg.CONFIDENTIAL_DIGESTS = {**orig_digests, 1234: {"0" * 64: "synth.v"}}
                k2 = bg.compute_script_key(sh_p, py_p, dec_p)
            finally:
                bg.CONFIDENTIAL_DIGESTS = orig_digests
            self.assertNotEqual(k1, k2)

    def test_shallow_grafts_replace_all_refs_and_readonly_xdg_degrade_safely(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            repo, base_sha, tip_sha = _make_anchored_repo(tmp_path, "origin_repo")

            # 1. Read-only XDG cache home degrades gracefully without crashing.
            ro_xdg = tmp_path / "ro_xdg"
            ro_xdg.mkdir(mode=0o500)
            try:
                r_ro = _run_guard(
                    repo, "--base", "HEAD~1", extra_env={"XDG_CACHE_HOME": str(ro_xdg)}
                )
                self.assertEqual(r_ro.returncode, 0, r_ro.stdout + r_ro.stderr)
                self.assertNotIn("anchor=", r_ro.stdout)
            finally:
                os.chmod(ro_xdg, 0o700)

            # 2. Populate a normal warm anchor first, then verify `--all-refs`, `info/grafts`,
            #    and `refs/replace/*` each disable anchor usage fail-closed.
            xdg = tmp_path / "xdg"
            env = {"XDG_CACHE_HOME": str(xdg)}
            r_cold = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertEqual(r_cold.returncode, 0, r_cold.stdout + r_cold.stderr)
            r_warm = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
            self.assertIn(f"anchor={tip_sha[:12]}", r_warm.stdout)

            r_all = _run_guard(repo, "--all-refs", extra_env=env)
            self.assertEqual(r_all.returncode, 0, r_all.stdout + r_all.stderr)
            self.assertNotIn("anchor=", r_all.stdout)

            grafts = repo / ".git" / "info" / "grafts"
            grafts.parent.mkdir(parents=True, exist_ok=True)
            grafts.write_text(f"{tip_sha} {base_sha}\n", encoding="utf-8")
            try:
                r_gr = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
                self.assertEqual(r_gr.returncode, 0, r_gr.stdout + r_gr.stderr)
                self.assertNotIn("anchor=", r_gr.stdout)
            finally:
                grafts.unlink()

            rep_target = _git(
                repo,
                "commit-tree",
                f"{base_sha}^{{tree}}",
                stdin_text="clean replacement commit\n",
            ).stdout.strip()
            _git(repo, "update-ref", f"refs/replace/{base_sha}", rep_target)
            try:
                r_rep = _run_guard(repo, "--base", "HEAD~1", extra_env=env)
                self.assertEqual(r_rep.returncode, 0, r_rep.stdout + r_rep.stderr)
                self.assertNotIn("anchor=", r_rep.stdout)
            finally:
                _git(repo, "update-ref", "-d", f"refs/replace/{base_sha}")

            # Non-default GIT_REPLACE_REF_BASE MUST also disable anchor usage fail-closed (R196-P2-1).
            _git(repo, "update-ref", f"refs/custom_replace/{base_sha}", rep_target)
            try:
                r_crep = _run_guard(
                    repo,
                    "--base",
                    "HEAD~1",
                    extra_env={**env, "GIT_REPLACE_REF_BASE": "refs/custom_replace/"},
                )
                self.assertEqual(r_crep.returncode, 0, r_crep.stdout + r_crep.stderr)
                self.assertNotIn("anchor=", r_crep.stdout)
            finally:
                _git(repo, "update-ref", "-d", f"refs/custom_replace/{base_sha}")

            # 3. Shallow clone MUST NOT use or record anchors.
            shallow_repo = tmp_path / "shallow_repo"
            subprocess.run(
                ["git", "clone", "-q", "--depth=2", f"file://{repo}", str(shallow_repo)],
                env={**os.environ, **_GIT_ENV},
                check=True,
                capture_output=True,
            )
            _install_guard_scripts(shallow_repo)
            shallow_xdg = tmp_path / "shallow_xdg"
            s_env = {"XDG_CACHE_HOME": str(shallow_xdg)}
            r_sh1 = _run_guard(shallow_repo, "--base", "HEAD~1", extra_env=s_env)
            self.assertEqual(r_sh1.returncode, 0, r_sh1.stdout + r_sh1.stderr)
            r_sh2 = _run_guard(shallow_repo, "--base", "HEAD~1", extra_env=s_env)
            self.assertEqual(r_sh2.returncode, 0, r_sh2.stdout + r_sh2.stderr)
            self.assertNotIn("anchor=", r_sh2.stdout)

    def test_r197_p1_1_same_size_replace_ref_cannot_bypass_or_poison_cache(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            repo, _, _ = _make_anchored_repo(tmp_path, "origin_repo")
            xdg = tmp_path / "xdg"
            env = {"XDG_CACHE_HOME": str(xdg)}
            secret = _synth_secret_verilog()
            benign = "x" * len(secret)
            self.assertEqual(len(secret.encode()), len(benign.encode()))
            (repo / "notes.txt").write_text(secret, encoding="utf-8")
            _git(repo, "add", "notes.txt")
            _git(repo, "commit", "-q", "-m", "leak secret in notes.txt")
            secret_sha = _git(repo, "rev-parse", "HEAD:notes.txt").stdout.strip()
            benign_sha = _git(
                repo, "hash-object", "-w", "--stdin", stdin_text=benign
            ).stdout.strip()

            # 1. Default refs/replace/<secret_sha> MUST NOT hide leak or poison clean_cache.
            _git(repo, "update-ref", f"refs/replace/{secret_sha}", benign_sha)
            try:
                r_rep = _run_guard(repo, "--base", "HEAD~2", extra_env=env)
                self.assertNotEqual(r_rep.returncode, 0, r_rep.stdout + r_rep.stderr)
                self.assertIn("confidential BIO netlist/cell marker", r_rep.stderr)
            finally:
                _git(repo, "update-ref", "-d", f"refs/replace/{secret_sha}")

            # 2. Non-default GIT_REPLACE_REF_BASE MUST ALSO fail closed.
            _git(repo, "update-ref", f"refs/custom_replace/{secret_sha}", benign_sha)
            try:
                r_crep = _run_guard(
                    repo,
                    "--base",
                    "HEAD~2",
                    extra_env={**env, "GIT_REPLACE_REF_BASE": "refs/custom_replace/"},
                )
                self.assertNotEqual(r_crep.returncode, 0, r_crep.stdout + r_crep.stderr)
                self.assertIn("confidential BIO netlist/cell marker", r_crep.stderr)
            finally:
                _git(repo, "update-ref", "-d", f"refs/custom_replace/{secret_sha}")

            # 3. After removing replace refs, subsequent run STILL fails (zero cache poison).
            r_after = _run_guard(repo, "--base", "HEAD~2", extra_env=env)
            self.assertNotEqual(r_after.returncode, 0, r_after.stdout + r_after.stderr)
            self.assertIn("confidential BIO netlist/cell marker", r_after.stderr)


if __name__ == "__main__":
    unittest.main()
