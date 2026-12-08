#!/usr/bin/env python3
"""Deterministic unit tests for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import audit_olean_bloat as aob  # noqa: E402


class TestAuditOleanBloat(unittest.TestCase):
    """Covers `OpCode.wp`, `Operation.interp`, `ArrVals`/`ArrayFieldTag` scans & `.olean` merge."""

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

    def test_stale_tagging_and_fresh_only_filtering(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            commit_ts = 1_700_000_000
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{commit_ts} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{commit_ts} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            for name in ("Fresh.lean", "TraceFresh.lean", "Stale.lean", "Dirty.lean"):
                (repo / name).write_text("theorem ok : True := trivial\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "Fresh.lean", "TraceFresh.lean", "Stale.lean", "Dirty.lean"],
                cwd=repo,
                check=True,
            )
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=repo, env=env, check=True)

            # Simulate a fresh worktree checkout touching clean files to `now`,
            # proving clean tracked files compare against `git log -1 %ct` rather than checkout mtime.
            checkout_ts = commit_ts + 50_000
            for name in ("Fresh.lean", "TraceFresh.lean", "Stale.lean"):
                os.utime(repo / name, (checkout_ts, checkout_ts))

            # Modify Dirty.lean locally without committing so its filesystem mtime is authoritative.
            (repo / "Dirty.lean").write_text(
                "theorem ok : True := by exact trivial\n", encoding="utf-8"
            )
            dirty_src_ts = commit_ts + 500
            os.utime(repo / "Dirty.lean", (dirty_src_ts, dirty_src_ts))

            olean_root = repo / ".lake" / "build" / "lib" / "lean"
            olean_root.mkdir(parents=True)

            # Fresh.olean built after commit (still older than worktree checkout_ts, yet fresh).
            fresh_ol = olean_root / "Fresh.olean"
            fresh_ol.write_bytes(b"LEAN" + b"F" * 4_000)
            os.utime(fresh_ol, (commit_ts + 100, commit_ts + 100))

            # TraceFresh.olean has an older hardlinked mtime, but its .trace was written after commit.
            t_fresh_ol = olean_root / "TraceFresh.olean"
            t_fresh_ol.write_bytes(b"LEAN" + b"T" * 3_000)
            os.utime(t_fresh_ol, (commit_ts - 5_000, commit_ts - 5_000))
            t_fresh_tr = olean_root / "TraceFresh.trace"
            t_fresh_tr.write_text("{}", encoding="utf-8")
            os.utime(t_fresh_tr, (commit_ts + 120, commit_ts + 120))

            # Stale.olean + Stale.trace are older than commit_ts -> stale.
            stale_ol = olean_root / "Stale.olean"
            stale_ol.write_bytes(b"LEAN\x00congr_eq_1\x00" + b"S" * 10_000)
            os.utime(stale_ol, (commit_ts - 2_000, commit_ts - 2_000))
            stale_tr = olean_root / "Stale.trace"
            stale_tr.write_text("{}", encoding="utf-8")
            os.utime(stale_tr, (commit_ts - 1_000, commit_ts - 1_000))

            # Dirty.olean is newer than commit_ts, yet older than dirty Dirty.lean -> stale.
            dirty_ol = olean_root / "Dirty.olean"
            dirty_ol.write_bytes(b"LEAN" + b"D" * 8_000)
            os.utime(dirty_ol, (commit_ts + 100, commit_ts + 100))

            # Orphaned.olean has no corresponding Orphaned.lean source -> stale.
            orphan_ol = olean_root / "Orphaned.olean"
            orphan_ol.write_bytes(b"LEAN" + b"O" * 6_000)
            os.utime(orphan_ol, (commit_ts + 200, commit_ts + 200))

            # Default scan flags stale modules with `[STALE]` in text and `stale=True` in JSON.
            proc_txt = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--top",
                    "10",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_txt.returncode, 0, proc_txt.stderr)
            self.assertIn("stale=3", proc_txt.stdout)
            self.assertIn("Stale [STALE]", proc_txt.stdout)
            self.assertIn("Dirty [STALE]", proc_txt.stdout)
            self.assertIn("Orphaned [STALE]", proc_txt.stdout)
            self.assertNotIn("Fresh [STALE]", proc_txt.stdout)
            self.assertNotIn("TraceFresh [STALE]", proc_txt.stdout)

            proc_json = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--top",
                    "10",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_json.returncode, 0, proc_json.stderr)
            data_all = json.loads(proc_json.stdout)
            self.assertEqual(data_all["olean_module_count"], 5)
            self.assertEqual(data_all["olean_stale_count"], 3)
            stale_by_mod = {row["module"]: row["stale"] for row in data_all["top_oleans"]}
            self.assertEqual(
                stale_by_mod,
                {
                    "Stale": True,
                    "Dirty": True,
                    "Orphaned": True,
                    "Fresh": False,
                    "TraceFresh": False,
                },
            )

            # `--fresh-only` filters out stale & orphaned modules cleanly.
            proc_fresh = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--fresh-only",
                    "--top",
                    "10",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_fresh.returncode, 0, proc_fresh.stderr)
            data_fresh = json.loads(proc_fresh.stdout)
            self.assertTrue(data_fresh["fresh_only"])
            self.assertEqual(data_fresh["olean_module_count"], 2)
            self.assertEqual(data_fresh["olean_stale_count"], 3)
            self.assertEqual(data_fresh["olean_total_congr_eq"], 0)
            self.assertEqual(
                [row["module"] for row in data_fresh["top_oleans"]],
                ["Fresh", "TraceFresh"],
            )

    def test_newer_of_local_vs_warm_selection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            repo = base / "repo"
            warm_dir = base / "warm" / ".lake" / "build" / "lib" / "lean"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            repo.mkdir(parents=True)
            local_dir.mkdir(parents=True)
            warm_dir.mkdir(parents=True)

            t0 = int(time.time()) - 10_000
            for name in ("WarmWins", "LocalWins", "WarmOnly", "LocalOnly"):
                src = repo / f"{name}.lean"
                src.write_text("theorem ok : True := trivial\n", encoding="utf-8")
                os.utime(src, (t0, t0))

            # WarmWins: local is huge & stale (t0 - 500), warm is small & fresh (t0 + 500).
            lw = local_dir / "WarmWins.olean"
            lw.write_bytes(b"LEAN" + b"A" * 50_000)
            os.utime(lw, (t0 - 500, t0 - 500))
            ww = warm_dir / "WarmWins.olean"
            ww.write_bytes(b"LEAN" + b"a" * 2_000)
            os.utime(ww, (t0 + 500, t0 + 500))

            # LocalWins: local is fresh & newer (t0 + 700), warm is stale & older (t0 - 300).
            ll = local_dir / "LocalWins.olean"
            ll.write_bytes(b"LEAN" + b"B" * 3_000)
            os.utime(ll, (t0 + 700, t0 + 700))
            wl = warm_dir / "LocalWins.olean"
            wl.write_bytes(b"LEAN" + b"b" * 30_000)
            os.utime(wl, (t0 - 300, t0 - 300))

            # WarmOnly & LocalOnly.
            wo = warm_dir / "WarmOnly.olean"
            wo.write_bytes(b"LEAN" + b"c" * 4_000)
            os.utime(wo, (t0 + 100, t0 + 100))
            lo = local_dir / "LocalOnly.olean"
            lo.write_bytes(b"LEAN" + b"d" * 5_000)
            os.utime(lo, (t0 + 100, t0 + 100))

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_dir),
                    "--top",
                    "10",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            data = json.loads(proc.stdout)
            self.assertEqual(data["olean_module_count"], 4)
            self.assertEqual(data["olean_stale_count"], 0)
            by_mod = {row["module"]: row for row in data["top_oleans"]}
            self.assertEqual(by_mod["WarmWins"]["source"], "warm")
            self.assertEqual(by_mod["WarmWins"]["pub_bytes"], 2_004)
            self.assertEqual(by_mod["LocalWins"]["source"], "local")
            self.assertEqual(by_mod["LocalWins"]["pub_bytes"], 3_004)
            self.assertEqual(by_mod["WarmOnly"]["source"], "warm")
            self.assertEqual(by_mod["LocalOnly"]["source"], "local")

            # Pinning `--olean-dir` disables warm merging and scans only the pinned dir.
            proc_pinned = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--olean-dir",
                    str(local_dir),
                    "--warm-dir",
                    str(warm_dir),
                    "--top",
                    "10",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_pinned.returncode, 0, proc_pinned.stderr)
            pinned = json.loads(proc_pinned.stdout)
            self.assertEqual(pinned["olean_module_count"], 3)
            self.assertEqual(pinned["olean_stale_count"], 1)
            pinned_mods = {row["module"]: row for row in pinned["top_oleans"]}
            self.assertNotIn("WarmOnly", pinned_mods)
            self.assertTrue(pinned_mods["WarmWins"]["stale"])
            self.assertEqual(pinned_mods["WarmWins"]["pub_bytes"], 50_004)

    def test_non_git_dir_freshness_uses_filesystem_mtime(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            olean_root = root / ".lake" / "build" / "lib" / "lean"
            olean_root.mkdir(parents=True)
            t0 = int(time.time()) - 5_000
            (root / "ModA.lean").write_text("theorem a : True := trivial\n", encoding="utf-8")
            (root / "ModB.lean").write_text("theorem b : True := trivial\n", encoding="utf-8")
            os.utime(root / "ModA.lean", (t0, t0))
            os.utime(root / "ModB.lean", (t0, t0))

            ol_a = olean_root / "ModA.olean"
            ol_a.write_bytes(b"LEAN" + b"A" * 1_000)
            os.utime(ol_a, (t0 + 10, t0 + 10))
            ol_b = olean_root / "ModB.olean"
            ol_b.write_bytes(b"LEAN" + b"B" * 2_000)
            os.utime(ol_b, (t0 - 10, t0 - 10))

            stats = aob.scan_olean_dir(olean_root, source_root=root)
            by_mod = {s.module: s for s in stats}
            self.assertFalse(by_mod["ModA"].stale)
            self.assertTrue(by_mod["ModB"].stale)
            fresh = aob.scan_olean_dir(olean_root, source_root=root, fresh_only=True)
            self.assertEqual([s.module for s in fresh], ["ModA"])

    def test_interp_simp_detection_and_exclusions(self) -> None:
        src = '''
-- simp only [Directive.interp, Instr.interp, Operation.interp]
/- nested /-
simp only [Operation.interp]
-/
simpa [Operation.interp] using h
-/
def doc : String := "simp only [Operation.interp] \\"escaped\\""
theorem t1 : True := by
  simp only [Directive.interp, Instr.interp, Operation.interp]
  simpa [Kraken.AArch64.Operation.interp] using h
  simp_all [
    _root_.Instr.interp,
    _root_.Operation.interp,
    MachineData.setRegOrZr
  ]
  simp (config := { zeta := false }) only [Operation.interp]
  dsimp only [Directive.interp, Instr.interp, Operation.interp]
  dsimp [Operation.interp]
  unfold Operation.interp
  rw [Operation.interp]
  simp only [t_step_simp, AvxOperation.interp]
  simp only [Instr.interp, Operation.interp_mono hL]
  simp only [Operation.interp.eq_1]
  simp
  dsimp only [Operation.interp]
  exact trivial
'''
        hits = aob.find_interp_simp_hits(src, "Arm64/IselLemmas1.lean")
        self.assertEqual(len(hits), 4)
        self.assertEqual(
            [(h.tactic, h.line, h.interp_line) for h in hits],
            [
                ("simp", 10, 10),
                ("simpa", 11, 11),
                ("simp_all", 12, 14),
                ("simp", 17, 17),
            ],
        )

    def test_interp_simp_cli_and_combined_simp_bombs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            legacy = repo / "Legacy.lean"
            legacy.write_text(
                "theorem old : True := by\n  simp only [Directive.interp, Operation.interp]\n",
                encoding="utf-8",
            )
            clean = repo / "Clean.lean"
            clean.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            subprocess.run(["git", "add", "Legacy.lean", "Clean.lean"], cwd=repo, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=env, check=True)

            # Clean `dsimp only [Operation.interp]` and `AvxOperation.interp` pass `--fail-on-interp-simp`.
            clean.write_text(
                "theorem ok : True := by\n"
                "  dsimp only [Directive.interp, Instr.interp, Operation.interp]\n"
                "  simp only [t_step_simp, AvxOperation.interp]\n"
                "  trivial\n",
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
                    "--fail-on-interp-simp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            data_ok = json.loads(proc_ok.stdout)
            self.assertFalse(data_ok["opwp_checked"])
            self.assertTrue(data_ok["interp_simp_checked"])
            self.assertEqual(data_ok["interp_simp_scanned_files"], 1)
            self.assertEqual(data_ok["interp_simp_hit_count"], 0)

            # Introduce an `Operation.interp` simp hit in a new file:
            # `--fail-on-opwp` still exits 0, while `--fail-on-interp-simp` exits 1.
            bad_interp = repo / "BadInterp.lean"
            bad_interp.write_text(
                "theorem bad_i : True := by\n"
                "  simp only [Directive.interp, Instr.interp, Operation.interp]\n",
                encoding="utf-8",
            )
            proc_opwp_only = subprocess.run(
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
            self.assertEqual(proc_opwp_only.returncode, 0, proc_opwp_only.stderr)
            data_opwp_only = json.loads(proc_opwp_only.stdout)
            self.assertTrue(data_opwp_only["opwp_checked"])
            self.assertFalse(data_opwp_only["interp_simp_checked"])

            proc_interp_fail = subprocess.run(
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
                    "--fail-on-interp-simp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_interp_fail.returncode, 1)
            data_interp_fail = json.loads(proc_interp_fail.stdout)
            self.assertEqual(data_interp_fail["interp_simp_hit_count"], 1)
            self.assertEqual(data_interp_fail["interp_simp_hits"][0]["file"], "BadInterp.lean")
            self.assertEqual(data_interp_fail["interp_simp_hits"][0]["tactic"], "simp")

            # Also add an `OpCode.wp` hit and check `--check-simp-bombs` + `--fail-on-simp-bombs`.
            bad_opwp = repo / "BadOpWp.lean"
            bad_opwp.write_text(
                "theorem bad_w : True := by\n  simp only [OpCode.wp, lift2]\n",
                encoding="utf-8",
            )
            self.assertEqual(
                [h.file for h in aob.scan_interp_simp_in_files(repo, [bad_interp, bad_opwp])],
                ["BadInterp.lean"],
            )
            proc_combo_check = subprocess.run(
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
                    "--check-simp-bombs",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_combo_check.returncode, 0, proc_combo_check.stderr)
            self.assertIn("opwp simp check (base=HEAD): 1 hit(s)", proc_combo_check.stdout)
            self.assertIn(
                "Operation.interp simp check (base=HEAD): 1 hit(s)", proc_combo_check.stdout
            )

            proc_combo_fail = subprocess.run(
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
                    "--fail-on-simp-bombs",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_combo_fail.returncode, 1)
            data_combo = json.loads(proc_combo_fail.stdout)
            self.assertTrue(data_combo["opwp_checked"])
            self.assertTrue(data_combo["interp_simp_checked"])
            self.assertTrue(data_combo["arrset_simp_checked"])
            self.assertEqual(data_combo["opwp_hit_count"], 1)
            self.assertEqual(data_combo["interp_simp_hit_count"], 1)
            self.assertEqual(data_combo["arrset_simp_hit_count"], 0)
            self.assertEqual(data_combo["simp_bombs_hit_count"], 2)

    def test_arrset_simp_detection_and_exclusions(self) -> None:
        src = '''
-- simp [ArrVals.set]
/- nested /-
simp only [ArrayFieldTag.elemTy, ArrayFieldTag.ptr]
-/
simpa [ArrVals.get] using h
-/
def doc : String := "simp [ArrVals.set] \\"escaped\\""
theorem t1 : True := by
  simp [ArrVals.set]
  simp only [AssignMem, ArrayFieldTag.elemTy, ArrayFieldTag.ptr, sep_emp] at hm ⊢
  simpa only [h', vs', Spec.ArrVals.get] using hm'
  simp_all [
    _root_.ArrayFieldTag.ptr,
    sep_assoc
  ]
  simp (config := { zeta := false }) only [ArrVals.set]
  dsimp only [ArrVals.set, ArrVals.get, ArrayFieldTag.elemTy, ArrayFieldTag.ptr]
  dsimp [ArrVals.set]
  unfold ArrVals.set
  rw [ArrayFieldTag.ptr_relocateFullHdr, ArrVals.get_ofFn]
  simp only [ArrVals.get_set_of_not_mem, ArrVals.get_ofFn]
  simp only [ArrayFieldTag.ptr_relocateFullHdr, ArrayFieldTag.ptr_congr_hdr]
  simp only [ArrVals.set.eq_1, ArrayFieldTag.elemTy.eq_1]
  simp only [MyArrVals.set, FooArrayFieldTag.ptr]
  simp
  dsimp only [ArrVals.set]
  exact trivial
'''
        hits = aob.find_arrset_simp_hits(src, "Kissat/Proofs/Collect/Deps.lean")
        self.assertEqual(len(hits), 5)
        self.assertEqual(
            [(h.tactic, h.line, h.arrset_line, h.symbol) for h in hits],
            [
                ("simp", 10, 10, "ArrVals.set"),
                ("simp", 11, 11, "ArrayFieldTag.elemTy"),
                ("simpa", 12, 12, "ArrVals.get"),
                ("simp_all", 13, 14, "ArrayFieldTag.ptr"),
                ("simp", 17, 17, "ArrVals.set"),
            ],
        )

    def test_arrset_simp_cli_and_three_way_combined_simp_bombs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            legacy = repo / "LegacyKissat.lean"
            legacy.write_text(
                "theorem old : True := by\n  simp [ArrVals.set]\n",
                encoding="utf-8",
            )
            clean = repo / "CleanKissat.lean"
            clean.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "LegacyKissat.lean", "CleanKissat.lean"], cwd=repo, check=True
            )
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=env, check=True)

            # Safe `dsimp only` and rewrite lemmas pass `--fail-on-arrset-simp`.
            clean.write_text(
                "theorem ok : True := by\n"
                "  dsimp only [ArrVals.set, ArrVals.get, ArrayFieldTag.elemTy, ArrayFieldTag.ptr]\n"
                "  simp only [ArrVals.get_set_of_not_mem, ArrayFieldTag.ptr_congr_hdr]\n"
                "  trivial\n",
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
                    "--fail-on-arrset-simp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            data_ok = json.loads(proc_ok.stdout)
            self.assertFalse(data_ok["opwp_checked"])
            self.assertFalse(data_ok["interp_simp_checked"])
            self.assertTrue(data_ok["arrset_simp_checked"])
            self.assertEqual(data_ok["arrset_simp_scanned_files"], 1)
            self.assertEqual(data_ok["arrset_simp_hit_count"], 0)
            self.assertEqual(data_ok["arrset_simp_hits"], [])

            # Introduce `ArrVals.set` and `ArrayFieldTag.{elemTy,ptr}` simp hits:
            # `--fail-on-opwp` and `--fail-on-interp-simp` still exit 0, while
            # `--fail-on-arrset-simp` exits 1.
            bad_arrset = repo / "BadArrSet.lean"
            bad_arrset.write_text(
                "theorem bad_a : True := by\n"
                "  simp [ArrVals.set]\n"
                "  simp only [arrAtom_eq_array, ArrayFieldTag.elemTy, ArrayFieldTag.ptr]\n",
                encoding="utf-8",
            )
            for flag in ("--fail-on-opwp", "--fail-on-interp-simp"):
                proc_other = subprocess.run(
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
                        flag,
                        "--json",
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_other.returncode, 0, proc_other.stderr)
                self.assertFalse(json.loads(proc_other.stdout)["arrset_simp_checked"])

            proc_arr_fail = subprocess.run(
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
                    "--fail-on-arrset-simp",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_arr_fail.returncode, 1)
            data_arr_fail = json.loads(proc_arr_fail.stdout)
            self.assertEqual(data_arr_fail["arrset_simp_hit_count"], 2)
            self.assertEqual(
                [h["symbol"] for h in data_arr_fail["arrset_simp_hits"]],
                ["ArrVals.set", "ArrayFieldTag.elemTy"],
            )

            # Add `OpCode.wp` and `Operation.interp` hits to verify 3-way `--check-simp-bombs`
            # and `--fail-on-simp-bombs` combined counts & JSON schema.
            bad_opwp = repo / "BadOpWp.lean"
            bad_opwp.write_text(
                "theorem bad_w : True := by\n  simp only [OpCode.wp]\n",
                encoding="utf-8",
            )
            bad_interp = repo / "BadInterp.lean"
            bad_interp.write_text(
                "theorem bad_i : True := by\n  simpa [Operation.interp] using h\n",
                encoding="utf-8",
            )
            self.assertEqual(
                [
                    h.file
                    for h in aob.scan_arrset_simp_in_files(
                        repo, [bad_arrset, bad_opwp, bad_interp]
                    )
                ],
                ["BadArrSet.lean", "BadArrSet.lean"],
            )

            proc_combo_check = subprocess.run(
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
                    "--check-simp-bombs",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_combo_check.returncode, 0, proc_combo_check.stderr)
            self.assertIn("opwp simp check (base=HEAD): 1 hit(s)", proc_combo_check.stdout)
            self.assertIn(
                "Operation.interp simp check (base=HEAD): 1 hit(s)", proc_combo_check.stdout
            )
            self.assertIn(
                "ArrVals/ArrayFieldTag simp check (base=HEAD): 2 hit(s)",
                proc_combo_check.stdout,
            )

            proc_combo_fail = subprocess.run(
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
                    "--fail-on-simp-bombs",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_combo_fail.returncode, 1)
            data_combo = json.loads(proc_combo_fail.stdout)
            self.assertTrue(data_combo["opwp_checked"])
            self.assertTrue(data_combo["interp_simp_checked"])
            self.assertTrue(data_combo["arrset_simp_checked"])
            self.assertEqual(data_combo["arrset_simp_scanned_files"], 4)
            self.assertEqual(data_combo["opwp_hit_count"], 1)
            self.assertEqual(data_combo["interp_simp_hit_count"], 1)
            self.assertEqual(data_combo["arrset_simp_hit_count"], 2)
            self.assertEqual(data_combo["simp_bombs_hit_count"], 4)


if __name__ == "__main__":
    unittest.main()
