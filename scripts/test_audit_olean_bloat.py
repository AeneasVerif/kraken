#!/usr/bin/env python3
"""Deterministic unit tests for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import audit_olean_bloat as aob  # noqa: E402


class TestAuditOleanBloat(unittest.TestCase):
    """Covers `OpCode.wp` regex/comment stripping, `--base` diff filtering, and `.olean` scanning."""

    def test_opwp_simp_detection_and_dsimp_exclusion(self) -> None:
        src = """
theorem t1 : True := by
  simp only [wpGen, Op.wp, OpCode.wp, vals]
  simpa [OpCode.wp, liftCmp] using h
  simp_all [
    wp,
    OpCode.wp,
    Arg.val
  ]
  dsimp only [wpGen, Op.wp, OpCode.wp, vals]
  dsimp [OpCode.wp]
  unfold OpCode.wp
  rw [OpCode.wp]
  simp only [foo]
  exact trivial
"""
        hits = aob.find_opwp_simp_hits(src, "Mod.lean")
        self.assertEqual(len(hits), 3)
        self.assertEqual([(h.tactic, h.line, h.opwp_line) for h in hits], [
            ("simp", 3, 3),
            ("simpa", 4, 4),
            ("simp_all", 5, 7),
        ])

    def test_comment_and_string_stripping_preserves_lines(self) -> None:
        src = '''
-- simp only [OpCode.wp]
/- nested /-
simp only [OpCode.wp]
-/
simpa [OpCode.wp] using h
-/
def doc : String := "simp only [OpCode.wp] \\"escaped\\""
theorem real : True := by
  simp (config := { zeta := false }) only [
    Op.wp, OpCode.wp
  ]
  trivial
'''
        hits = aob.find_opwp_simp_hits(src, "Comments.lean")
        self.assertEqual(len(hits), 1)
        self.assertEqual(hits[0].line, 10)
        self.assertEqual(hits[0].opwp_line, 11)
        self.assertEqual(hits[0].tactic, "simp")

    def test_simp_without_brackets_does_not_bleed_into_later_opwp(self) -> None:
        src = """
theorem t1 : True := by
  simp
  dsimp only [OpCode.wp]
  trivial

theorem t2 (h : OpCode.wp c x P) : True := by
  simp at h
  exact trivial
"""
        hits = aob.find_opwp_simp_hits(src, "NoBleed.lean")
        self.assertEqual(hits, [])

    def test_olean_dir_byte_and_congr_eq_scanning(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            olean_root = Path(tmp) / ".lake" / "build" / "lib" / "lean"
            pkg = olean_root / "Foo" / "Bar"
            pkg.mkdir(parents=True)

            big_pub = pkg / "Big.olean"
            big_priv = pkg / "Big.olean.private"
            big_srv = pkg / "Big.olean.server"
            congr_blob = b"\x00".join(f"congr_eq_{i}".encode() for i in range(1, 68))
            big_pub.write_bytes(b"LEAN" + congr_blob + b"X" * 20_000)
            big_priv.write_bytes(b"P" * 5_000)
            big_srv.write_bytes(b"S" * 1_000)

            small_pub = pkg / "Small.olean"
            small_pub.write_bytes(b"LEAN\x00congr_eq_1\x00congr_eq_2\x00" + b"Y" * 1_000)

            stats = aob.scan_olean_dir(olean_root, sort_by="pub")
            self.assertEqual([s.module for s in stats], ["Foo.Bar.Big", "Foo.Bar.Small"])
            self.assertEqual(stats[0].congr_eq_count, 67)
            self.assertEqual(stats[0].priv_bytes, 5_000)
            self.assertEqual(stats[0].server_bytes, 1_000)
            self.assertEqual(
                stats[0].total_bytes,
                stats[0].pub_bytes + 5_000 + 1_000,
            )
            self.assertEqual(stats[1].congr_eq_count, 2)

            filtered = aob.scan_olean_dir(olean_root, min_congr=10)
            self.assertEqual([s.module for s in filtered], ["Foo.Bar.Big"])

    def test_base_diff_filtering_and_cli_json_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            # Legacy file committed at base contains an OpCode.wp simp bomb.
            legacy = repo / "Legacy.lean"
            legacy.write_text(
                "theorem old : True := by\n  simp only [OpCode.wp]\n", encoding="utf-8"
            )
            clean = repo / "Clean.lean"
            clean.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            subprocess.run(["git", "add", "Legacy.lean", "Clean.lean"], cwd=repo, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "base"], cwd=repo, env=env, check=True
            )

            # Modify only Clean.lean without introducing OpCode.wp simp -> --base HEAD passes.
            clean.write_text(
                "theorem ok : True := by\n  dsimp only [OpCode.wp]\n  trivial\n",
                encoding="utf-8",
            )
            proc_ok = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--base",
                    "HEAD",
                    "--top",
                    "0",
                    "--fail-on-opwp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            data_ok = json.loads(proc_ok.stdout)
            self.assertEqual(data_ok["opwp_scanned_files"], 1)
            self.assertEqual(data_ok["opwp_hit_count"], 0)

            # Introduce a new untracked Lean file with a simp [OpCode.wp] bomb -> fails with exit 1.
            bad = repo / "NewBad.lean"
            bad.write_text(
                "theorem bad : True := by\n  simpa [Op.wp, OpCode.wp] using h\n",
                encoding="utf-8",
            )
            proc_bad = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--base",
                    "HEAD",
                    "--top",
                    "0",
                    "--fail-on-opwp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_bad.returncode, 1)
            data_bad = json.loads(proc_bad.stdout)
            self.assertEqual(data_bad["opwp_hit_count"], 1)
            self.assertEqual(data_bad["opwp_hits"][0]["file"], "NewBad.lean")
            self.assertEqual(data_bad["opwp_hits"][0]["tactic"], "simpa")


if __name__ == "__main__":
    unittest.main()
