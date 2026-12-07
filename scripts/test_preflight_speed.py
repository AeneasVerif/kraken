#!/usr/bin/env python3
"""Unit tests for Lane G preflight parallelization, fast parsers, and scan cache."""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import lean_imports as li  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )


def _init_git_repo(root: Path, files: dict[str, str], msg: str = "base") -> str:
    for rel, txt in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(txt, encoding="utf-8")
    _git(root, "init")
    _git(root, "config", "user.name", "Test")
    _git(root, "config", "user.email", "test@example.com")
    _git(root, "config", "commit.gpgsign", "false")
    _git(root, "add", "-A")
    _git(root, "commit", "-m", msg)
    return _git(root, "rev-parse", "HEAD").stdout.strip()


def _stage_preflight_scripts(root: Path) -> Path:
    scripts = root / "scripts"
    scripts.mkdir(parents=True, exist_ok=True)
    for name in (
        "preflight.sh",
        "lean_imports.py",
        "c0_layout.py",
    ):
        shutil.copy2(SCRIPTS_DIR / name, scripts / name)
    for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
        shutil.copytree(SCRIPTS_DIR / dname, scripts / dname)
    (scripts / "check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
    (scripts / "sync_hubs.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
    return scripts / "preflight.sh"


class TestFastLeanScanning(unittest.TestCase):
    """Covers `_strip_lean_lines`, `strip_comments_line`, and `audit_lean_source` edge cases."""

    def test_strip_lean_lines_and_doc_opens_edge_cases(self) -> None:
        samples = [
            "",
            "-- plain comment\n/-- doc\nstill doc -/ def a := 1\n",
            "/- /- nested -/ still comment -/\ndef b := \"-- not comment /- nope -/\"\n",
            "def chars := ['a', '\\'', '\\\"', '\"'] ++ [\"x\\ny\", \"z\\\nw\"]\n",
            "def prime_id' := x'' + 1 -- trailing\n",
            "/-! mod doc -/\nun/- sneaky -/safe def weird := 0\n",
            "\"unterminated\\",
        ]
        for s in samples:
            cleaned, doc_opens = li._strip_lean_lines(s)
            self.assertEqual(len(doc_opens), s.count("\n") + 1)
            self.assertEqual(cleaned.count("\n"), s.count("\n"))

        cleaned, doc_opens = li._strip_lean_lines(
            "def x := 1\n/-- doc -/\ntheorem t : True := trivial\n"
        )
        self.assertEqual(doc_opens, [False, True, False, False])
        self.assertNotIn("doc", cleaned)

    def test_strip_comments_line_fast_paths(self) -> None:
        cases = [
            ("public import Foo.Bar  ", 0, ("public import Foo.Bar", 0, False)),
            ("import Foo -- inline", 0, ("import Foo", 0, False)),
            ("/-- doc", 0, ("", 1, False)),
            ("/-! mod", 0, ("", 1, True)),
            ("still inside comment", 2, ("", 2, False)),
            ("close -/ import Baz", 1, ("import Baz", 0, False)),
            ("nested /- inside -/ end", 1, ("", 1, False)),
        ]
        for raw, depth, want in cases:
            self.assertEqual(li.strip_comments_line(raw, depth), want, (raw, depth))

    def test_audit_lean_source_detects_all_violation_classes(self) -> None:
        src = (
            "module\n"
            "import all LeanQbe.T.IL\n"
            "<<<<<<< HEAD\n"
            "@[expose] theorem bad_exp : True := by sorry\n"
            "def ok : Nat := 1\n"
        )
        rep = li.audit_lean_source("LeanQbe/T/Examples/Kissat/Proofs/Bad.lean", src)
        errs = li.collect_hygiene_violations("LeanQbe/T/Examples/Kissat/Proofs/Bad.lean", rep)
        joined = "\n".join(errs)
        self.assertIn("merge conflict marker", joined)
        self.assertIn("forbidden `import all`", joined)
        self.assertIn("@[expose] on theorem/lemma", joined)
        self.assertIn("forbidden token", joined)


class TestScanForbiddenBlobCache(unittest.TestCase):
    """Covers `scan_forbidden_tokens` warm cache, dirty invalidation, and deletions."""

    def test_blob_cache_hits_and_invalidates_on_dirty_delete_and_untracked(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            cache_home = Path(tmp) / "cache"
            _init_git_repo(
                root,
                {
                    "LeanQbe/T/Clean.lean": "module\n-- sorry in comment only\ndef ok : Nat := 1\n",
                    "LeanQbe/T/Another.lean": "module\ndef ok2 : Nat := 2\n",
                },
            )

            old_xdg = os.environ.get("XDG_CACHE_HOME")
            os.environ["XDG_CACHE_HOME"] = str(cache_home)
            try:
                # 1. Cold scan populates cache cleanly.
                self.assertEqual(li.scan_forbidden_tokens(root), [])
                cache_file = cache_home / "lean-qbe" / "forbidden_scan.json"
                self.assertTrue(cache_file.is_file())

                # 2. Warm scan passes cleanly.
                self.assertEqual(li.scan_forbidden_tokens(root), [])

                # 3. Dirty working-tree modification must bypass cache and fail.
                clean_p = root / "LeanQbe/T/Clean.lean"
                orig_txt = clean_p.read_text(encoding="utf-8")
                clean_p.write_text("module\ntheorem bad : True := by sorry\n", encoding="utf-8")
                hits_dirty = li.scan_forbidden_tokens(root)
                self.assertTrue(any("Clean.lean:2:" in h for h in hits_dirty), hits_dirty)

                # Restore clean content and verify warm scan passes again.
                clean_p.write_text(orig_txt, encoding="utf-8")
                self.assertEqual(li.scan_forbidden_tokens(root), [])

                # 4. Untracked file with banned token must be scanned & fail.
                untr = root / "LeanQbe/T/UntrackedBad.lean"
                untr.write_text("module\naxiom badAx : False\n", encoding="utf-8")
                hits_untr = li.scan_forbidden_tokens(root)
                self.assertTrue(any("UntrackedBad.lean:2:" in h for h in hits_untr), hits_untr)
                untr.unlink()

                # 5. Deleted tracked file must still be caught even with warm cache.
                (root / "LeanQbe/T/Another.lean").unlink()
                hits_del = li.scan_forbidden_tokens(root)
                self.assertTrue(
                    any("tracked file missing from working tree" in h for h in hits_del),
                    hits_del,
                )
            finally:
                if old_xdg is None:
                    os.environ.pop("XDG_CACHE_HOME", None)
                else:
                    os.environ["XDG_CACHE_HOME"] = old_xdg


class TestPreflightParallelRunnerSemantics(unittest.TestCase):
    """Covers parallel `preflight.sh` step ordering, failure propagation, and fast-path guards."""

    def test_parallel_preflight_order_and_failures(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pf = _stage_preflight_scripts(root)
            base_sha = _init_git_repo(
                root,
                {"README.md": "ok\n", "LeanQbe/T/Ok.lean": "module\ndef x := 1\n"},
            )

            # Multi-commit history: clean Merge PR commit + clean second commit.
            (root / "LeanQbe/T/Ok.lean").write_text("module\ndef x := 2\n", encoding="utf-8")
            _git(root, "add", "-A")
            _git(root, "commit", "-m", "Merge PR #42: clean merge")

            ok_res = subprocess.run(
                ["bash", str(pf), base_sha],
                cwd=str(root), capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertEqual(ok_res.returncode, 0, ok_res.stdout + ok_res.stderr)
            # Verify deterministic ordered headers.
            order_markers = [
                "== preflight: 1. whitespace & conflict markers ==",
                "== preflight: 1b. commit-message #[0-9]+ guard",
                "== preflight: 1c. large-file git-history guard",
                "== preflight: 2. firewall & strict hub sync",
                "== preflight: 3. changed .lean hygiene",
                "== preflight: 3b. P0-1 TCB diff guard",
                "== preflight: ALL PASSED ==",
            ]
            positions = [ok_res.stdout.index(m) for m in order_markers]
            self.assertEqual(positions, sorted(positions))

            # Comment-split `un/-c-/safe` obfuscation on changed line must still trigger Step 3b!
            (root / "LeanQbe/T/Ok.lean").write_text(
                "module\nun/- comment -/safe def sneaks : Nat := 0\n", encoding="utf-8"
            )
            _git(root, "add", "-A")
            _git(root, "commit", "-m", "sneaky unsafe")
            bad_unsafe = subprocess.run(
                ["bash", str(pf), base_sha],
                cwd=str(root), capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertNotEqual(bad_unsafe.returncode, 0)
            self.assertIn("forbidden TCB token `unsafe`", bad_unsafe.stderr)

            # Reset clean and test firewall failure propagation (Step 2a).
            _git(root, "reset", "--hard", "HEAD~1")
            (root / "scripts/check_firewall.py").write_text(
                "import sys\nprint('FAIL: synthetic firewall leak', file=sys.stderr)\nsys.exit(1)\n",
                encoding="utf-8",
            )
            bad_fw = subprocess.run(
                ["bash", str(pf), base_sha],
                cwd=str(root), capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertNotEqual(bad_fw.returncode, 0)
            self.assertIn("synthetic firewall leak", bad_fw.stderr)

            # Restore firewall stub and test headlines.d invalid check (Step 3c2).
            (root / "scripts/check_firewall.py").write_text(
                "import sys\nsys.exit(0)\n", encoding="utf-8"
            )
            (root / "scripts/headlines.d").mkdir()
            (root / "scripts/headlines.d/test.txt").write_text(
                "LeanQbe.T.MissingMod bad_thm\n", encoding="utf-8"
            )
            bad_hl = subprocess.run(
                ["bash", str(pf), base_sha],
                cwd=str(root), capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertNotEqual(bad_hl.returncode, 0)
            self.assertIn("missing module `LeanQbe.T.MissingMod`", bad_hl.stderr)


if __name__ == "__main__":
    unittest.main()
