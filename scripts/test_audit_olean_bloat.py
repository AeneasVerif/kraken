#!/usr/bin/env python3
"""Deterministic unit tests for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import json
import os
import struct
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import _common  # noqa: E402
import audit_olean_bloat as aob  # noqa: E402


class _TestOleanPartBuilder:
    """Builds deterministic synthetic Lean 4 v2/v4 `.olean` and `.olean.private` binaries."""

    def __init__(self, base_addr: int, *, version: int = 2) -> None:
        self.base_addr = base_addr
        self.version = version
        hdr_len = 88 if version == 2 else 104
        self.buf = bytearray(hdr_len)

    def _alloc(self, data: bytes) -> int:
        pad = (-len(self.buf)) & 7
        if pad:
            self.buf.extend(b"\x00" * pad)
        ptr = self.base_addr + len(self.buf)
        self.buf.extend(data)
        return ptr

    def mk_hdr(self, cs_sz: int, other: int, tag: int) -> bytes:
        return struct.pack("<iHBB", 0, cs_sz, other, tag)

    def mk_string(self, s: str) -> int:
        raw = s.encode("utf-8") + b"\x00"
        return self._alloc(self.mk_hdr(0, 1, 249) + struct.pack("<QQQ", len(raw), len(raw), len(s)) + raw)

    def mk_name(self, name: str) -> int:
        ptr = 1  # Name.anonymous (scalar 0 -> 0x1)
        if not name:
            return ptr
        for seg in name.split("."):
            if seg.isdigit():
                ptr = self._alloc(self.mk_hdr(24, 2, 2) + struct.pack("<QQ", ptr, (int(seg) << 1) | 1))
            else:
                sp = self.mk_string(seg)
                ptr = self._alloc(self.mk_hdr(24, 2, 1) + struct.pack("<QQ", ptr, sp))
        return ptr

    def mk_expr_const(self, name: str) -> int:
        return self._alloc(self.mk_hdr(24, 2, 4) + struct.pack("<QQ", self.mk_name(name), 1))

    def mk_expr_app(self, fn_ptr: int, arg_ptr: int) -> int:
        return self._alloc(self.mk_hdr(24, 2, 5) + struct.pack("<QQ", fn_ptr, arg_ptr))

    def mk_expr_forall(self, binder_name: str, ty_ptr: int, body_ptr: int) -> int:
        return self._alloc(
            self.mk_hdr(40, 3, 7) + struct.pack("<QQQQ", self.mk_name(binder_name), ty_ptr, body_ptr, 0)
        )

    def mk_expr_str_lit(self, s: str) -> int:
        lit = self._alloc(self.mk_hdr(16, 1, 1) + struct.pack("<Q", self.mk_string(s)))
        return self._alloc(self.mk_hdr(16, 1, 9) + struct.pack("<Q", lit))

    def mk_const_val(self, name: str, ty_ptr: int) -> int:
        return self._alloc(self.mk_hdr(32, 3, 0) + struct.pack("<QQQ", self.mk_name(name), 1, ty_ptr))

    def mk_axiom_info(self, name: str, ty_ptr: int) -> int:
        cv = self.mk_const_val(name, ty_ptr)
        val = self._alloc(self.mk_hdr(24, 1, 0) + struct.pack("<QQ", cv, 0))
        return self._alloc(self.mk_hdr(16, 1, 0) + struct.pack("<Q", val))

    def mk_defn_info(self, name: str, ty_ptr: int, val_ptr: int, *, cv_ptr: int | None = None) -> int:
        cv = cv_ptr if cv_ptr is not None else self.mk_const_val(name, ty_ptr)
        val = self._alloc(self.mk_hdr(48, 4, 0) + struct.pack("<QQQQQ", cv, val_ptr, 1, 1, 0))
        return self._alloc(self.mk_hdr(16, 1, 1) + struct.pack("<Q", val))

    def mk_thm_info(self, name: str, ty_ptr: int, val_ptr: int, *, cv_ptr: int | None = None) -> int:
        cv = cv_ptr if cv_ptr is not None else self.mk_const_val(name, ty_ptr)
        val = self._alloc(self.mk_hdr(32, 3, 0) + struct.pack("<QQQ", cv, val_ptr, 1))
        return self._alloc(self.mk_hdr(16, 1, 2) + struct.pack("<Q", val))

    def mk_array(self, items: list[int]) -> int:
        hdr = self.mk_hdr(0, 0, 246) + struct.pack("<QQ", len(items), len(items))
        body = struct.pack(f"<{len(items)}Q", *items) if items else b""
        return self._alloc(hdr + body)

    def finalize_module_data(self, ci_ptrs: list[int]) -> bytes:
        empty_arr = self.mk_array([])
        consts_arr = self.mk_array(ci_ptrs)
        root_ptr = self._alloc(
            self.mk_hdr(72, 7, 0)
            + struct.pack("<7QQ", empty_arr, empty_arr, consts_arr, empty_arr, empty_arr, 1, 1, 1)
        )
        ver_bytes = b"4.38.0-nightly-test".ljust(33, b"\x00")[:33]
        gh_bytes = (b"a" * 40)[:40]
        self.buf[0:5] = b"olean"
        self.buf[5] = self.version
        self.buf[6] = 1
        self.buf[7:40] = ver_bytes
        self.buf[40:80] = gh_bytes
        if self.version == 2:
            struct.pack_into("<QQ", self.buf, 80, self.base_addr, root_ptr)
        else:
            struct.pack_into("<QQQ", self.buf, 80, self.base_addr, len(self.buf) - 104, root_ptr)
        return bytes(self.buf)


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

            # Default scan excludes stale/orphaned modules (`fresh_only=True`).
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
            self.assertIn("skipped_stale=3", proc_txt.stdout)
            self.assertNotIn("Stale", proc_txt.stdout)
            self.assertNotIn("Dirty", proc_txt.stdout)
            self.assertNotIn("Orphaned", proc_txt.stdout)
            self.assertIn("Fresh", proc_txt.stdout)
            self.assertIn("TraceFresh", proc_txt.stdout)

            # `--no-fresh-only` / `--include-stale` exposes `[STALE]` modules and `stale=True`.
            for flag in ("--no-fresh-only", "--include-stale"):
                proc_stale_txt = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                        "--root",
                        str(repo),
                        "--no-warm-fallback",
                        flag,
                        "--top",
                        "10",
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_stale_txt.returncode, 0, proc_stale_txt.stderr)
                self.assertIn("stale=3", proc_stale_txt.stdout)
                self.assertIn("Stale [STALE]", proc_stale_txt.stdout)
                self.assertIn("Dirty [STALE]", proc_stale_txt.stdout)
                self.assertIn("Orphaned [STALE]", proc_stale_txt.stdout)
                self.assertNotIn("Fresh [STALE]", proc_stale_txt.stdout)
                self.assertNotIn("TraceFresh [STALE]", proc_stale_txt.stdout)

            proc_json = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--no-fresh-only",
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
            self.assertFalse(data_all["fresh_only"])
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

            # Explicit `--fresh-only` and default both filter out stale & orphaned modules cleanly.
            for extra in ([], ["--fresh-only"]):
                proc_fresh = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                        "--root",
                        str(repo),
                        "--no-warm-fallback",
                        *extra,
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

            # Pinning `--olean-dir` disables warm merging; default skips stale WarmWins, `--no-fresh-only` shows it.
            proc_pinned_fresh = subprocess.run(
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
            self.assertEqual(proc_pinned_fresh.returncode, 0, proc_pinned_fresh.stderr)
            pinned_fresh = json.loads(proc_pinned_fresh.stdout)
            self.assertEqual(pinned_fresh["olean_module_count"], 2)
            self.assertEqual(pinned_fresh["olean_stale_count"], 1)
            self.assertEqual(
                {row["module"] for row in pinned_fresh["top_oleans"]},
                {"LocalWins", "LocalOnly"},
            )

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
                    "--no-fresh-only",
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

            stats = aob.scan_olean_dir(olean_root, source_root=root, fresh_only=False)
            by_mod = {s.module: s for s in stats}
            self.assertFalse(by_mod["ModA"].stale)
            self.assertTrue(by_mod["ModB"].stale)
            fresh = aob.scan_olean_dir(olean_root, source_root=root)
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
  dsimp only [AvxOperation.interp]
  simp only [Instr.interp, Operation.interp_mono hL, AvxOperation.interp_mono hL]
  simp only [Operation.interp.eq_1, AvxOperation.interp.eq_1, FooOperation.interp]
  simp
  dsimp only [Operation.interp]
  exact trivial
'''
        hits = aob.find_interp_simp_hits(src, "Arm64/IselLemmas1.lean")
        self.assertEqual(len(hits), 5)
        self.assertEqual(
            [(h.tactic, h.line, h.interp_line) for h in hits],
            [
                ("simp", 10, 10),
                ("simpa", 11, 11),
                ("simp_all", 12, 14),
                ("simp", 17, 17),
                ("simp", 22, 22),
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

            # Clean `dsimp only [Operation.interp, AvxOperation.interp]` passes `--fail-on-interp-simp`.
            clean.write_text(
                "theorem ok : True := by\n"
                "  dsimp only [Directive.interp, Instr.interp, Operation.interp, AvxOperation.interp]\n"
                "  simp only [t_step_simp, AvxOperation.interp_mono]\n"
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

    def test_binary_census_v2_and_v4_multipart_and_duplication(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            olean_dir = root / ".lake" / "build" / "lib" / "lean"
            olean_dir.mkdir(parents=True)
            t0 = int(time.time()) - 1_000
            for name in ("ModV2", "ModV4"):
                src = root / f"{name}.lean"
                src.write_text("module\ntheorem ok : True := trivial\n", encoding="utf-8")
                os.utime(src, (t0, t0))

            # ModV2 (v2 header): shared DAG expr, match_eq, congr_eq, splitter, eqn, and _proof_N.
            p2 = _TestOleanPartBuilder(0x50000000, version=2)
            leaf = p2.mk_expr_const("Nat")
            shared_app = p2.mk_expr_app(leaf, leaf)  # 2 DAG objs, not 3
            pub_cv = p2.mk_const_val("ModV2.thmA", shared_app)
            pub_ax = p2.mk_const_val("ModV2.thmA", shared_app)
            del pub_ax
            # Reuse `pub_cv` inside an axiomInfo in `.olean` and upgrade it to `thmInfo` in `.private`.
            pub_ax_val = p2._alloc(p2.mk_hdr(24, 1, 0) + struct.pack("<QQ", pub_cv, 0))
            ci_thm_pub = p2._alloc(p2.mk_hdr(16, 1, 0) + struct.pack("<Q", pub_ax_val))
            ci_ceq = p2.mk_thm_info("Foo.big.match_1.congr_eq_1", shared_app, leaf)
            ci_meq = p2.mk_thm_info("_private.ModV2.0.Foo.big.match_1.eq_1", leaf, leaf)
            ci_eqn = p2.mk_thm_info("Foo.big.eq_1", leaf, leaf)
            (olean_dir / "ModV2.olean").write_bytes(
                p2.finalize_module_data([ci_thm_pub, ci_ceq, ci_meq, ci_eqn])
            )

            p2_priv = _TestOleanPartBuilder(0x50020000, version=2)
            priv_val = p2_priv.mk_expr_const("True.intro")
            # Cross-region pointer to `pub_cv` in `.olean`!
            ci_thm_priv = p2_priv.mk_thm_info("ModV2.thmA", 0, priv_val, cv_ptr=pub_cv)
            ci_proof = p2_priv.mk_thm_info("_private.ModV2.0.ModV2.thmA._proof_1", priv_val, priv_val)
            (olean_dir / "ModV2.olean.private").write_bytes(
                p2_priv.finalize_module_data([ci_thm_priv, ci_proof])
            )

            # ModV4 (12-07 v4 header): empty-body public axiom + private realizations of same root `Foo.big`.
            p4 = _TestOleanPartBuilder(0x12115CA00000, version=4)
            t4 = p4.mk_expr_const("True")
            ci_pub4 = p4.mk_axiom_info("ModV4.ok", t4)
            (olean_dir / "ModV4.olean").write_bytes(p4.finalize_module_data([ci_pub4]))

            p4_priv = _TestOleanPartBuilder(0x12115CA20000, version=4)
            v4_e = p4_priv.mk_expr_const("True.intro")
            spl_ty = v4_e
            for idx in range(4, 0, -1):
                spl_ty = p4_priv.mk_expr_forall(f"h_{idx}", v4_e, spl_ty)
            ci_spl4 = p4_priv.mk_defn_info("_private.ModV4.0.Foo.big.match_1.splitter", spl_ty, v4_e)
            ci_ceq4 = p4_priv.mk_thm_info("Foo.big.match_1.congr_eq_2", v4_e, v4_e)
            (olean_dir / "ModV4.olean.private").write_bytes(
                p4_priv.finalize_module_data([ci_spl4, ci_ceq4])
            )

            for p in olean_dir.glob("*.olean*"):
                os.utime(p, (t0 + 100, t0 + 100))

            # Default `--top 15` runs fresh-only + constant-level census.
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(root),
                    "--no-warm-fallback",
                    "--top",
                    "15",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            data = json.loads(proc.stdout)
            self.assertTrue(data["fresh_only"])
            self.assertTrue(data["census_enabled"])
            cen = data["census"]
            self.assertIsNotNone(cen)
            self.assertEqual(cen["binary_module_count"], 2)
            # ModV2 pub: thmA(2 DAG) + congr_eq_1(2+1) + match_eq_1(1+1) + eqn_1(1+1) = 9 objs
            # ModV4 pub: ok(1) => total pub_consts=5, pub_objs=10
            self.assertEqual(cen["pub_consts"], 5)
            self.assertEqual(cen["pub_objs"], 10)
            # ModV2 priv: thmA value(1) + _proof_1(1+1) = 1 const, 3 objs
            # ModV4 priv: splitter(5+1) + congr_eq_2(1+1) = 2 consts, 8 objs => total priv=3 consts, 11 objs
            self.assertEqual(cen["priv_consts"], 3)
            self.assertEqual(cen["priv_objs"], 11)
            self.assertEqual(cen["pub_classes"]["congr_eq"]["objs"], 3)
            self.assertEqual(cen["priv_classes"]["splitter"]["consts"], 1)
            self.assertEqual(cen["priv_classes"]["_proof_N"]["consts"], 1)

            roots_by_name = {r["root"]: r for r in cen["top_roots"]}
            self.assertEqual(roots_by_name["Foo.big"]["modules"], 2)
            self.assertEqual(roots_by_name["Foo.big"]["duplication"], 2)
            self.assertEqual(roots_by_name["Foo.big"]["max_arms"], 4)

            # `--census --top 0` skips the module table while printing full census & roots.
            proc_top0 = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(root),
                    "--no-warm-fallback",
                    "--census",
                    "--top",
                    "0",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_top0.returncode, 0, proc_top0.stderr)
            self.assertIn("olean census (2 binary modules)", proc_top0.stdout)
            self.assertIn("Foo.big", proc_top0.stdout)
            self.assertNotIn("Pub MB   Tot MB", proc_top0.stdout)

            # `--no-census` disables binary census, while `census_olean_dirs` API matches CLI totals.
            proc_nocen = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(root),
                    "--no-warm-fallback",
                    "--no-census",
                    "--top",
                    "10",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_nocen.returncode, 0, proc_nocen.stderr)
            nocen_data = json.loads(proc_nocen.stdout)
            self.assertFalse(nocen_data["census_enabled"])
            self.assertIsNone(nocen_data["census"])

            _, _, api_cen, _ = aob.census_olean_dirs([("local", olean_dir)], source_root=root)
            self.assertIsNotNone(api_cen)
            self.assertEqual(api_cen.pub_objs, 10)
            self.assertEqual(api_cen.priv_objs, 11)

    def test_census_driven_split_bomb_detection_and_exclusions(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            olean_dir = repo / ".lake" / "build" / "lib" / "lean"
            olean_dir.mkdir(parents=True)
            t0 = int(time.time()) - 1_000

            (repo / "ModSrc.lean").write_text("module\ndef dummy : Nat := 0\n", encoding="utf-8")
            os.utime(repo / "ModSrc.lean", (t0, t0))

            # Build `.olean` dynamically encoding:
            # - `ModSrc.BigEnum.dispatch` (defnInfo, 16 arms, no str lit) -> bomb
            # - `ModSrc.StrSwitch.eval` (defnInfo, 4 arms, str lit) -> bomb
            # - `ModSrc.Tiny.ok` (defnInfo, 2 arms, str lit) -> NOT bomb (< 3 arms)
            # - `ModSrc.Thm.proved` (thmInfo, 20 arms) -> NOT bomb (theorem)
            b = _TestOleanPartBuilder(0x51000000, version=2)
            t_nat = b.mk_expr_const("Nat")
            ci_defs = [
                b.mk_defn_info("ModSrc.BigEnum.dispatch", t_nat, t_nat),
                b.mk_defn_info("ModSrc.StrSwitch.eval", t_nat, t_nat),
                b.mk_defn_info("ModSrc.Tiny.ok", t_nat, t_nat),
                b.mk_thm_info("ModSrc.Thm.proved", t_nat, t_nat),
            ]
            spl_16 = t_nat
            for i in range(16, 0, -1):
                spl_16 = b.mk_expr_forall(f"h_{i}", t_nat, spl_16)
            ci_defs.append(b.mk_defn_info("ModSrc.BigEnum.dispatch.match_1.splitter", spl_16, t_nat))

            str_pat = b.mk_expr_app(t_nat, b.mk_expr_str_lit("add"))
            spl_4_str = str_pat
            for i in range(4, 0, -1):
                spl_4_str = b.mk_expr_forall(f"h_{i}", str_pat, spl_4_str)
            ci_defs.append(b.mk_defn_info("ModSrc.StrSwitch.eval.match_1.splitter", spl_4_str, t_nat))

            spl_2_str = str_pat
            for i in range(2, 0, -1):
                spl_2_str = b.mk_expr_forall(f"h_{i}", str_pat, spl_2_str)
            ci_defs.append(b.mk_defn_info("ModSrc.Tiny.ok.match_1.splitter", spl_2_str, t_nat))

            spl_20 = t_nat
            for i in range(20, 0, -1):
                spl_20 = b.mk_expr_forall(f"h_{i}", t_nat, spl_20)
            ci_defs.append(b.mk_defn_info("ModSrc.Thm.proved.match_1.splitter", spl_20, t_nat))

            (olean_dir / "ModSrc.olean").write_bytes(b.finalize_module_data(ci_defs))
            os.utime(olean_dir / "ModSrc.olean", (t0 + 100, t0 + 100))

            target_lean = repo / "ProofUser.lean"
            target_lean.write_text(
                "\n".join([
                    "-- simp [BigEnum.dispatch]",
                    'def s : String := "delta BigEnum.dispatch.match_1"',
                    "theorem bad_all : True := by",
                    "  simp only [BigEnum.dispatch]",
                    "  simpa [StrSwitch.eval] using h",
                    "  delta BigEnum.dispatch.match_1",
                    "  exact ⟨by split <;> omega⟩",
                    "  unfold BigEnum.dispatch at h; dsimp only at h; split at h",
                    "  unfold StrSwitch.eval",
                    "  split",
                    "  dsimp only [BigEnum.dispatch]",
                    "  simp only [BigEnum.dispatch.eq_1, Tiny.ok, Thm.proved]",
                    "  trivial",
                ]) + "\n",
                encoding="utf-8",
            )

            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--no-warm-fallback",
                    "--top",
                    "0",
                    "--fail-on-split-bombs",
                    "--json",
                    "ProofUser.lean",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 1)
            out = json.loads(proc.stdout)
            self.assertEqual(out["split_bombs_root_count"], 2)
            self.assertEqual(
                [(h["line"], h["tactic"], h["root"]) for h in out["split_bombs_hits"]],
                [
                    (4, "simp", "ModSrc.BigEnum.dispatch"),
                    (5, "simpa", "ModSrc.StrSwitch.eval"),
                    (6, "delta", "ModSrc.BigEnum.dispatch"),
                    (8, "split", "ModSrc.BigEnum.dispatch"),
                    (10, "split", "ModSrc.StrSwitch.eval"),
                ],
            )

    def test_split_bomb_ignores_local_binders_and_unrelated_unqualified_scopes(self) -> None:
        bomb_roots = {
            "Kraken.AArch64.Print.cond": aob.MatcherRootCensus(
                root="Kraken.AArch64.Print.cond",
                modules=1,
                pub_consts=17,
                pub_objs=100,
                priv_consts=0,
                priv_objs=0,
                est_pub_mb=0.05,
                est_priv_mb=0.0,
                max_arms=16,
                has_str_lit=False,
            ),
            "LeanQbe.T.Examples.Kissat.Spec.ArrSet.pred": aob.MatcherRootCensus(
                root="LeanQbe.T.Examples.Kissat.Spec.ArrSet.pred",
                modules=1,
                pub_consts=42,
                pub_objs=200,
                priv_consts=0,
                priv_objs=0,
                est_pub_mb=0.1,
                est_priv_mb=0.0,
                max_arms=41,
                has_str_lit=False,
            ),
        }

        # 1. Local `let cond` / `let pred` / param binders and applied lemma args in an
        #    unrelated namespace must produce zero false positives (Pack64SuperChainLemmas2 regression).
        clean_src = "\n".join([
            "module",
            "namespace LeanQbe.T.FastInterp",
            "theorem execSup23_sound (cond : Bool) : True := by",
            "  let cond := (1 : Nat) < 2",
            "  let pred := fun x : Nat => x = 0",
            "  simp only [cond] at hc",
            "  rw [hcVal]; simp [cond, hc]",
            "  simpa [pred, hkept] using hte_eq",
            "  simp only [select', select'_correct cond xs ys h']",
            "  simp only [show Print.cond x = \"\" from rfl]",
            "  simp only [-Print.cond]",
            "  unfold cond; split",
            "  trivial",
            "end LeanQbe.T.FastInterp",
        ]) + "\n"
        self.assertEqual(
            aob.find_split_bomb_hits(
                clean_src,
                "LeanQbe/T/FastInterp/Pack64SuperChainLemmas2.lean",
                bomb_roots,
            ),
            [],
        )

        # 2. Even when `Kraken.AArch64.Print` IS open, local `let cond` still shadows
        #    unqualified `cond`, whereas non-shadowed `cond` and qualified `Print.cond` /
        #    `_root_.Kraken.AArch64.Print.cond` are still flagged!
        in_scope_src = "\n".join([
            "module",
            "namespace Kraken.AArch64",
            "open Print",
            "@[expose] public section",
            "mutual",
            "def f1 : Nat := 0",
            "end",
            "end",
            "section Helpers",
            "theorem shadowed : True := by",
            "  let cond := True",
            "  simp only [cond]",
            "  simp [Print.cond]",
            "  simp only [_root_.Kraken.AArch64.Print.cond]",
            "  trivial",
            "end Helpers",
            "theorem real_unqualified : True := by",
            "  simp only [cond]",
            "  unfold cond; split",
            "  trivial",
            "end Kraken.AArch64",
        ]) + "\n"
        hits = aob.find_split_bomb_hits(
            in_scope_src,
            "Kraken/AArch64/PrintTests.lean",
            bomb_roots,
        )
        self.assertEqual(
            [(h.line, h.tactic, h.symbol, h.root) for h in hits],
            [
                (13, "simp", "Print.cond", "Kraken.AArch64.Print.cond"),
                (14, "simp", "Kraken.AArch64.Print.cond", "Kraken.AArch64.Print.cond"),
                (18, "simp", "cond", "Kraken.AArch64.Print.cond"),
                (19, "split", "cond", "Kraken.AArch64.Print.cond"),
            ],
        )

        # 3. Cross-package test module opening one arch namespace disambiguates shared tails.
        dual_roots = {
            "LeanQbe.T.Amd64.Native.opClean": aob.MatcherRootCensus(
                root="LeanQbe.T.Amd64.Native.opClean",
                modules=1,
                pub_consts=58,
                pub_objs=300,
                priv_consts=0,
                priv_objs=0,
                est_pub_mb=0.2,
                est_priv_mb=0.0,
                max_arms=57,
                has_str_lit=False,
            ),
            "LeanQbe.T.Arm64.Native.opClean": aob.MatcherRootCensus(
                root="LeanQbe.T.Arm64.Native.opClean",
                modules=1,
                pub_consts=96,
                pub_objs=500,
                priv_consts=0,
                priv_objs=0,
                est_pub_mb=0.4,
                est_priv_mb=0.0,
                max_arms=95,
                has_str_lit=False,
            ),
        }
        test_mod_src = (
            "module\n"
            "namespace LeanQbeTest.T.Common.SoundnessP0X64\n"
            "open LeanQbe.T.Amd64.Native\n"
            "theorem t : True := by\n"
            "  simp only [opClean]\n"
            "  trivial\n"
        )
        dual_hits = aob.find_split_bomb_hits(
            test_mod_src,
            "LeanQbeTest/T/Common/SoundnessP0X64.lean",
            dual_roots,
            all_tails={"opClean": set(dual_roots)},
        )
        self.assertEqual(
            [(h.line, h.tactic, h.root) for h in dual_hits],
            [(5, "simp", "LeanQbe.T.Amd64.Native.opClean")],
        )

    def test_scandir_olean_skips_symlinks_and_collects_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lib_dir = root / "lib"
            sub = lib_dir / "LeanQbe" / "T"
            sub.mkdir(parents=True)
            f1 = sub / "Alpha.olean"
            f2 = sub / "Beta.olean"
            f1.write_bytes(b"")
            f2.write_bytes(b"")
            (sub / "Alpha.olean.private").write_bytes(b"")

            outside = root / "outside"
            outside.mkdir()
            (outside / "Leaked.olean").write_bytes(b"")
            (lib_dir / "SymDir").symlink_to(outside, target_is_directory=True)
            (sub / "SymFile.olean").symlink_to(outside / "Leaked.olean")

            self.assertTrue(aob._dir_has_olean(lib_dir))
            found = {p.relative_to(lib_dir).as_posix() for p in aob._iter_olean_files(lib_dir)}
            self.assertEqual(found, {"LeanQbe/T/Alpha.olean", "LeanQbe/T/Beta.olean"})
            empty_dir = root / "empty"
            empty_dir.mkdir()
            (empty_dir / "SymOnly").symlink_to(outside, target_is_directory=True)
            self.assertFalse(aob._dir_has_olean(empty_dir))

    def test_warm_olean_dir_honors_xdg_cache_home(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            xdg_cache = root / "xdg_cache"
            warm_lib = xdg_cache / "lean-qbe" / "warm-main-wt" / ".lake" / "build" / "lib" / "lean"
            warm_lib.mkdir(parents=True)
            (warm_lib / "Mod.olean").write_bytes(b"")
            with mock.patch.dict(
                os.environ,
                {"XDG_CACHE_HOME": str(xdg_cache), "WARM_MAIN_CACHE_WT": ""},
            ):
                self.assertEqual(aob._default_warm_olean_dir(), warm_lib)
                self.assertEqual(aob.resolve_olean_dirs(repo), [("warm", warm_lib)])
                self.assertEqual(aob.build_arg_parser().parse_args([]).warm_dir, warm_lib)

    def test_warm_olean_dir_honors_warm_main_cache_wt_over_xdg(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            xdg_cache = root / "xdg_cache"
            xdg_lib = xdg_cache / "lean-qbe" / "warm-main-wt" / ".lake" / "build" / "lib" / "lean"
            custom_wt = root / "custom_warm_wt"
            custom_lib = custom_wt / ".lake" / "build" / "lib" / "lean"
            xdg_lib.mkdir(parents=True)
            custom_lib.mkdir(parents=True)
            (xdg_lib / "XdgMod.olean").write_bytes(b"")
            (custom_lib / "CustomMod.olean").write_bytes(b"")
            with mock.patch.dict(
                os.environ,
                {"XDG_CACHE_HOME": str(xdg_cache), "WARM_MAIN_CACHE_WT": str(custom_wt)},
            ):
                self.assertEqual(aob._default_warm_olean_dir(), custom_lib)
                self.assertEqual(aob.resolve_olean_dirs(repo), [("warm", custom_lib)])
                self.assertEqual(aob.build_arg_parser().parse_args([]).warm_dir, custom_lib)

    def test_default_warm_olean_dir_delegates_to_shared_resolve_warm_main_wt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_home = Path(td) / "home"
            with (
                mock.patch.object(Path, "home", return_value=fake_home),
                mock.patch.dict(os.environ, {"WARM_MAIN_CACHE_WT": "", "XDG_CACHE_HOME": ""}),
            ):
                expected = fake_home / ".cache" / "lean-qbe" / "warm-main-wt"
                self.assertEqual(_common.resolve_warm_main_wt(), expected)
                self.assertEqual(
                    aob._default_warm_olean_dir(),
                    expected / ".lake" / "build" / "lib" / "lean",
                )

    def test_exclude_kraken_filters_static_scans(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            for rel, body in (
                ("Kraken/X64/Bad.lean", "module\ntheorem t : True := by simp [Operation.interp]\n"),
                ("KrakenTop.lean", "module\ntheorem t2 : True := by simp [OpCode.wp]\n"),
                ("archive/Old.lean", "module\ntheorem t3 : True := by simp [ArrVals.get]\n"),
                ("LeanQbe/Clean.lean", "module\ntheorem ok : True := trivial\n"),
            ):
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            base_cmd = [
                sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                "--root", str(repo), "--top", "0", "--no-census",
                "--check-simp-bombs", "--fail-on-simp-bombs", "--json",
            ]
            proc_all = subprocess.run(base_cmd, capture_output=True, text=True, check=False, timeout=30)
            self.assertEqual(proc_all.returncode, 1)
            self.assertEqual(json.loads(proc_all.stdout)["simp_bombs_hit_count"], 3)

            proc_excl = subprocess.run(
                [*base_cmd, "--exclude-kraken"], capture_output=True, text=True, check=False, timeout=30
            )
            self.assertEqual(proc_excl.returncode, 0, proc_excl.stderr)
            excl_data = json.loads(proc_excl.stdout)
            self.assertEqual(excl_data["simp_bombs_hit_count"], 0)
            self.assertEqual(excl_data["simp_bombs_scanned_files"], 1)

            (repo / "LeanQbe" / "Bad.lean").write_text(
                "module\ntheorem bad : True := by simp [Operation.interp]\n", encoding="utf-8"
            )
            proc_bad = subprocess.run(
                [*base_cmd, "--exclude-kraken"], capture_output=True, text=True, check=False, timeout=30
            )
            self.assertEqual(proc_bad.returncode, 1)
            self.assertEqual(json.loads(proc_bad.stdout)["simp_bombs_hit_count"], 1)

            # `--base HEAD --exclude-kraken` excludes both tracked and untracked Kraken files.
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
            subprocess.run(
                ["git", "add", "LeanQbe/Clean.lean", "Kraken/X64/Bad.lean"],
                cwd=repo,
                check=True,
                timeout=30,
            )
            subprocess.run(
                ["git", "commit", "-q", "-m", "init"],
                cwd=repo,
                env={
                    "GIT_AUTHOR_NAME": "T", "GIT_AUTHOR_EMAIL": "t@e",
                    "GIT_COMMITTER_NAME": "T", "GIT_COMMITTER_EMAIL": "t@e",
                },
                check=True,
                timeout=30,
            )
            (repo / "Kraken" / "X64" / "Bad.lean").write_text(
                "module\ntheorem t : True := by simp [Operation.interp, h]\n", encoding="utf-8"
            )
            (repo / "LeanQbe" / "Bad.lean").unlink()
            proc_diff = subprocess.run(
                [*base_cmd, "--base", "HEAD", "--exclude-kraken"],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(proc_diff.returncode, 0, proc_diff.stderr)

    def test_p1_7_simp_rw_simp_arith_guillemets_open_and_attribute_simp(self) -> None:
        # 1. `simp_rw`, `simp_arith`, guillemets (`+«zeta»`, `«OpCode».«wp»`), `open ... in`, `attribute [local simp]`.
        opwp_src = "\n".join([
            "module",
            "open LeanQbe.T (OpCode)",
            "theorem clean_parent_open : True := by simp [wp]",
            "theorem clean_local (wp : Nat) : True := by open OpCode in simp [wp]",
            "attribute [-simp] OpCode.wp",
            "attribute [local -simp] OpCode.wp",
            "theorem bad_all : True := by",
            "  simp_rw [OpCode.wp]",
            "  simp_arith [OpCode.wp]",
            "  simp +«zeta» [OpCode.wp]",
            "  simp [OpCode.«wp»]",
            "  simp [«OpCode».«wp»]",
            "  open OpCode in simp [wp]",
            "  simp [wp]",  # outside previous same-line `open OpCode in` -> NOT a hit
            "  open OpCode in",
            "  simp_rw [«wp»]",
            "  trivial",
            "attribute [local simp] OpCode.wp",
            "attribute [scoped «simp»] «OpCode».«wp»",
            "open OpCode in attribute [local simp] wp",
        ]) + "\n"
        opwp_hits = aob.find_opwp_simp_hits(opwp_src, "P17OpWp.lean")
        self.assertEqual(
            [(h.tactic, h.line) for h in opwp_hits],
            [
                ("simp_rw", 8),
                ("simp_arith", 9),
                ("simp", 10),
                ("simp", 11),
                ("simp", 12),
                ("simp", 13),
                ("simp_rw", 16),
                ("attribute[simp]", 18),
                ("attribute[simp]", 19),
                ("attribute[simp]", 20),
            ],
        )

        # 2. `Operation.interp` & `AvxOperation.interp`: simp_rw, simp_arith, open, attribute, guillemets,
        #    while ignoring `attribute [t_step_simp]`, `dsimp`, and `*_mono`.
        interp_src = "\n".join([
            "module",
            "attribute [t_step_simp] Directive.interp Instr.interp Operation.interp AvxOperation.interp",
            "theorem t : True := by",
            "  simp_rw [Operation.interp]",
            "  simp_arith [AvxOperation.interp]",
            "  simp +«zeta» [AvxOperation.«interp»]",
            "  open Operation in simp [interp]",
            "  open AvxOperation in simp_rw [interp]",
            "  dsimp only [Operation.interp, AvxOperation.interp]",
            "  simp only [Operation.interp_mono, AvxOperation.interp_mono]",
            "attribute [local simp] Operation.interp",
            "attribute [simp] AvxOperation.interp",
        ]) + "\n"
        interp_hits = aob.find_interp_simp_hits(interp_src, "P17Interp.lean")
        self.assertEqual(
            [(h.tactic, h.line) for h in interp_hits],
            [
                ("simp_rw", 4),
                ("simp_arith", 5),
                ("simp", 6),
                ("simp", 7),
                ("simp_rw", 8),
                ("attribute[simp]", 11),
                ("attribute[simp]", 12),
            ],
        )

        # 3. `ArrVals.{set,get}` & `ArrayFieldTag.{elemTy,ptr}`: simp_rw, open, attribute, guillemets.
        arr_src = "\n".join([
            "module",
            "theorem t : True := by",
            "  simp_rw [ArrVals.set]",
            "  simp_arith [ArrayFieldTag.«ptr»]",
            "  open ArrVals in simp [set]",
            "  open ArrayFieldTag (elemTy) in simp [elemTy]",
            "  open ArrayFieldTag (elemTy) in simp [ptr]",  # only elemTy opened -> NOT a hit
            "attribute [local simp] ArrVals.set",
        ]) + "\n"
        arr_hits = aob.find_arrset_simp_hits(arr_src, "P17Arr.lean")
        self.assertEqual(
            [(h.tactic, h.line, h.symbol) for h in arr_hits],
            [
                ("simp_rw", 3, "ArrVals.set"),
                ("simp_arith", 4, "ArrayFieldTag.ptr"),
                ("simp", 5, "ArrVals.set"),
                ("simp", 6, "ArrayFieldTag.elemTy"),
                ("attribute[simp]", 8, "ArrVals.set"),
            ],
        )

        # 4. General `find_split_bomb_hits`: simp_rw, simp_arith, open ... in (generic segment), attribute, guillemets.
        roots = {
            "LeanQbe.T.OpCode.wp": aob.MatcherRootCensus(
                root="LeanQbe.T.OpCode.wp", modules=1, pub_consts=67, pub_objs=500,
                priv_consts=0, priv_objs=0, est_pub_mb=1.0, est_priv_mb=0.0,
                max_arms=67, has_str_lit=False,
            ),
            "ModSrc.BigEnum.dispatch": aob.MatcherRootCensus(
                root="ModSrc.BigEnum.dispatch", modules=1, pub_consts=17, pub_objs=100,
                priv_consts=0, priv_objs=0, est_pub_mb=0.1, est_priv_mb=0.0,
                max_arms=16, has_str_lit=False,
            ),
        }
        split_src = "\n".join([
            "module",
            "theorem s : True := by",
            "  simp_rw [BigEnum.dispatch]",
            "  simp_arith +«zeta» [BigEnum.«dispatch»]",
            "  open OpCode in simp [wp]",
            "  simp [wp]",  # outside open ... in -> NOT a hit
            "attribute [local simp] BigEnum.dispatch",
        ]) + "\n"
        split_hits = aob.find_split_bomb_hits(split_src, "P17Split.lean", roots)
        self.assertEqual(
            [(h.line, h.tactic, h.root) for h in split_hits],
            [
                (3, "simp_rw", "ModSrc.BigEnum.dispatch"),
                (4, "simp_arith", "ModSrc.BigEnum.dispatch"),
                (5, "simp", "LeanQbe.T.OpCode.wp"),
                (7, "attribute[simp]", "ModSrc.BigEnum.dispatch"),
            ],
        )

    def test_p2_3_filtered_olean_skips_symlinks_and_stat_oserror(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lib_dir = root / "lib"
            sub = lib_dir / "LeanQbe" / "T"
            sub.mkdir(parents=True)
            real_ol = sub / "Alpha.olean"
            real_ol.write_bytes(b"LEAN" + b"A" * 100)
            outside = root / "outside"
            outside.mkdir()
            (outside / "Leaked.olean").write_bytes(b"LEAN" + b"L" * 100)
            (lib_dir / "SymDir").symlink_to(outside, target_is_directory=True)
            (sub / "SymFile.olean").symlink_to(outside / "Leaked.olean")

            # `_iter_filtered_olean_files` skips both symlink files and files behind symlink dirs.
            filt = frozenset({"LeanQbe.T.Alpha", "LeanQbe.T.SymFile", "SymDir.Leaked"})
            found = {p.relative_to(lib_dir).as_posix() for p in aob._iter_filtered_olean_files(lib_dir, filt)}
            self.assertEqual(found, {"LeanQbe/T/Alpha.olean"})

            # OSError on `priv_path.lstat()` / `srv_path.lstat()` is caught cleanly (no crash).
            (sub / "Alpha.olean.private").write_bytes(b"P" * 50)
            (sub / "Alpha.olean.server").write_bytes(b"S" * 20)
            orig_lstat = Path.lstat

            def flaky_lstat(self_p: Path):
                if self_p.name.endswith((".private", ".server")):
                    raise OSError("simulated race")
                return orig_lstat(self_p)

            with mock.patch.object(Path, "lstat", flaky_lstat):
                res = aob._scan_and_census_worker(
                    ("LeanQbe.T.Alpha", str(real_ol), 100.0, None, False, "local", False, False, False)
                )
            self.assertIsNotNone(res)
            st, _ = res
            self.assertEqual(st.priv_bytes, 0)
            self.assertEqual(st.server_bytes, 0)
            self.assertFalse(st.has_private)

    def test_p1_6_artifact_mtime_does_not_mask_stale_private(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            olean_dir = root / ".lake" / "build" / "lib" / "lean"
            olean_dir.mkdir(parents=True)
            t0 = int(time.time()) - 5_000
            src = root / "Masked.lean"
            src.write_text("module\ndef m : Nat := 1\n", encoding="utf-8")
            os.utime(src, (t0, t0))

            # Newer `.olean` & `.trace` (t0+500), but STALE `.olean.private` (t0-500)!
            pub = olean_dir / "Masked.olean"
            tr = olean_dir / "Masked.trace"
            priv = olean_dir / "Masked.olean.private"
            pub.write_bytes(b"LEAN" + b"A" * 100)
            tr.write_text("{}", encoding="utf-8")
            priv.write_bytes(b"LEAN" + b"P" * 100)
            os.utime(pub, (t0 + 500, t0 + 500))
            os.utime(tr, (t0 + 500, t0 + 500))
            os.utime(priv, (t0 - 500, t0 - 500))

            # Backward-compatible default still returns max(pub, trace); require_sidecars_fresh caps at priv!
            self.assertEqual(_common.artifact_mtime(pub, stem_trace=True), float(t0 + 500))
            self.assertEqual(
                _common.artifact_mtime(pub, stem_trace=True, sidecars=(), require_sidecars_fresh=(".private",)),
                float(t0 - 500),
            )
            stats_all = aob.scan_olean_dir(olean_dir, source_root=root, fresh_only=False)
            self.assertEqual(len(stats_all), 1)
            self.assertTrue(stats_all[0].stale)
            self.assertEqual(aob.scan_olean_dir(olean_dir, source_root=root, fresh_only=True), [])

    def test_pub_eq_def_regression_ratchet_and_missing_baseline_safety(self) -> None:
        def _mk_bin_olean(pub_names: list[str], priv_names: list[str] = ()) -> tuple[bytes, bytes]:
            pb = _TestOleanPartBuilder(0x52000000, version=2)
            ty = pb.mk_expr_const("True")
            pub_bytes = pb.finalize_module_data([pb.mk_thm_info(nm, ty, ty) for nm in pub_names])
            vb = _TestOleanPartBuilder(0x52020000, version=2)
            vty = vb.mk_expr_const("True")
            priv_bytes = vb.finalize_module_data([vb.mk_thm_info(nm, vty, vty) for nm in priv_names])
            return pub_bytes, priv_bytes

        with tempfile.TemporaryDirectory() as td:
            base_dir = Path(td)
            t0 = int(time.time()) - 5_000
            repo = base_dir / "repo"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            base_ol = base_dir / "base_ol"
            repo.mkdir(parents=True)
            local_dir.mkdir(parents=True)
            base_ol.mkdir(parents=True)
            env = {
                "GIT_AUTHOR_NAME": "T", "GIT_AUTHOR_EMAIL": "t@e",
                "GIT_COMMITTER_NAME": "T", "GIT_COMMITTER_EMAIL": "t@e",
                "GIT_AUTHOR_DATE": f"{t0} +0000", "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
            (repo / ".gitignore").write_text(".lake/\n", encoding="utf-8")
            for nm in ("ModA", "UnbaselinedMod", "UnbuiltRdep"):
                body = "module\npublic import ModA\n" if nm == "UnbuiltRdep" else "module\ndef x : Nat := 1\n"
                (repo / f"{nm}.lean").write_text(body, encoding="utf-8")
            subprocess.run(
                ["git", "add", ".gitignore", "ModA.lean", "UnbaselinedMod.lean", "UnbuiltRdep.lean"],
                cwd=repo, check=True, timeout=30,
            )
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=env, check=True, timeout=30)

            # Base ModA has 1 public `.eq_def`; UnbaselinedMod has NO base `.olean`.
            b_pub, b_priv = _mk_bin_olean(["ModA.keep.eq_def", "ModA.ok"])
            (base_ol / "ModA.olean").write_bytes(b_pub)
            (base_ol / "ModA.olean.private").write_bytes(b_priv)
            os.utime(base_ol / "ModA.olean", (t0 + 50, t0 + 50))
            os.utime(base_ol / "ModA.olean.private", (t0 + 50, t0 + 50))

            for nm in ("ModA", "UnbaselinedMod"):
                (repo / f"{nm}.lean").write_text("module\ndef x : Nat := 2\n", encoding="utf-8")
                os.utime(repo / f"{nm}.lean", (t0 + 100, t0 + 100))

            # 1. Private `.eq_def` in ModA + 5 `.eq_def`s in UnbaselinedMod + unbuilt UnbuiltRdep -> PASS (rc=0)!
            c1_pub, c1_priv = _mk_bin_olean(["ModA.keep.eq_def"], ["_private.ModA.0.helper.eq_def"])
            ub_pub, ub_priv = _mk_bin_olean([f"UB.f{i}.eq_def" for i in range(5)])
            for nm, (pb, vb) in (("ModA", (c1_pub, c1_priv)), ("UnbaselinedMod", (ub_pub, ub_priv))):
                (local_dir / f"{nm}.olean").write_bytes(pb)
                (local_dir / f"{nm}.olean.private").write_bytes(vb)
                os.utime(local_dir / f"{nm}.olean", (t0 + 200, t0 + 200))
                os.utime(local_dir / f"{nm}.olean.private", (t0 + 200, t0 + 200))

            cmd_base = [
                sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                "--root", str(repo), "--no-warm-fallback", "--base", "HEAD",
                "--top", "0", "--no-census", "--fail-on-pub-eq-def-regression", "--json",
            ]
            proc_no_base = subprocess.run(cmd_base, capture_output=True, text=True, check=False, timeout=30)
            self.assertEqual(proc_no_base.returncode, 0, proc_no_base.stderr)
            self.assertEqual(json.loads(proc_no_base.stdout)["pub_eq_def_regression"]["baseline_kind"], "none")

            proc_ok = subprocess.run(
                [*cmd_base, "--base-olean-dir", str(base_ol)],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
            rep_ok = json.loads(proc_ok.stdout)["pub_eq_def_regression"]
            self.assertFalse(rep_ok["exceeded"])
            self.assertEqual(rep_ok["checked_count"], 1)
            self.assertEqual(rep_ok["total_delta"], 0)
            self.assertEqual(rep_ok["unbuilt_rdeps"], ["UnbuiltRdep"])

            # 2. ModA leaks a net-new public `.eq_def` (1 -> 2) -> FAIL (rc=1)!
            c2_pub, c2_priv = _mk_bin_olean(["ModA.keep.eq_def", "ModA.leaked.eq_def"])
            (local_dir / "ModA.olean").write_bytes(c2_pub)
            (local_dir / "ModA.olean.private").write_bytes(c2_priv)
            os.utime(local_dir / "ModA.olean", (t0 + 300, t0 + 300))
            os.utime(local_dir / "ModA.olean.private", (t0 + 300, t0 + 300))
            proc_leak = subprocess.run(
                [*cmd_base, "--base-olean-dir", str(base_ol)],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(proc_leak.returncode, 1)
            rep_leak = json.loads(proc_leak.stdout)["pub_eq_def_regression"]
            self.assertTrue(rep_leak["exceeded"])
            self.assertEqual(rep_leak["total_delta"], 1)
            self.assertEqual(rep_leak["items"][0]["module"], "ModA")

    def test_lake_cache_hardlink_private_hash_trace_freshness(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            olean_dir = root / ".lake" / "build" / "lib" / "lean"
            olean_dir.mkdir(parents=True)
            t0 = int(time.time()) - 5_000
            for name in ("CacheRestored", "HashMismatch"):
                src = root / f"{name}.lean"
                src.write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
                os.utime(src, (t0, t0))

            # 1. Cache-restored hardlinks have old mtime (t0-500), while `.olean.private.hash`
            #    and `.trace` (listing the matching `<hash>.olean.private` in `outputs.o`) are fresh.
            pub = olean_dir / "CacheRestored.olean"
            priv = olean_dir / "CacheRestored.olean.private"
            priv_hash = olean_dir / "CacheRestored.olean.private.hash"
            tr = olean_dir / "CacheRestored.trace"
            pub.write_bytes(b"LEAN" + b"A" * 100)
            priv.write_bytes(b"LEAN" + b"P" * 200)
            priv_hash.write_text("3b0a21c026edffc0", encoding="utf-8")
            tr.write_text(
                json.dumps({
                    "synthetic": True,
                    "outputs": {
                        "o": ["f83fe6a626309215.olean", "3b0a21c026edffc0.olean.private"],
                    },
                }),
                encoding="utf-8",
            )
            os.utime(pub, (t0 - 500, t0 - 500))
            os.utime(priv, (t0 - 500, t0 - 500))
            os.utime(priv_hash, (t0 + 200, t0 + 200))
            os.utime(tr, (t0 + 500, t0 + 500))

            self.assertEqual(
                _common.artifact_mtime(
                    pub, stem_trace=True, sidecars=(), require_sidecars_fresh=(".private",)
                ),
                float(t0 + 500),
            )

            # 2. Mismatched `.olean.private.hash` vs `.trace` `outputs.o` stays stale even with
            #    fresh `.hash` and `.trace` mtimes.
            m_pub = olean_dir / "HashMismatch.olean"
            m_priv = olean_dir / "HashMismatch.olean.private"
            m_hash = olean_dir / "HashMismatch.olean.private.hash"
            m_tr = olean_dir / "HashMismatch.trace"
            m_pub.write_bytes(b"LEAN" + b"A" * 100)
            m_priv.write_bytes(b"LEAN" + b"P" * 200)
            m_hash.write_text("deadbeefdeadbeef", encoding="utf-8")
            m_tr.write_text(
                json.dumps({
                    "outputs": {
                        "o": ["f83fe6a626309215.olean", "3b0a21c026edffc0.olean.private"],
                    },
                }),
                encoding="utf-8",
            )
            os.utime(m_pub, (t0 + 500, t0 + 500))
            os.utime(m_priv, (t0 - 500, t0 - 500))
            os.utime(m_hash, (t0 + 500, t0 + 500))
            os.utime(m_tr, (t0 + 500, t0 + 500))

            self.assertEqual(
                _common.artifact_mtime(
                    m_pub, stem_trace=True, sidecars=(), require_sidecars_fresh=(".private",)
                ),
                float(t0 - 500),
            )

            fresh_stats = aob.scan_olean_dir(olean_dir, source_root=root, fresh_only=True)
            self.assertEqual([s.module for s in fresh_stats], ["CacheRestored"])
            all_stats = {s.module: s for s in aob.scan_olean_dir(olean_dir, source_root=root, fresh_only=False)}
            self.assertFalse(all_stats["CacheRestored"].stale)
            self.assertTrue(all_stats["HashMismatch"].stale)

    def test_biocrypto_budget_include_stale_and_fail_on_unbuilt(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bio_rel = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto"
            src_dir = root / bio_rel
            ol_dir = root / ".lake" / "build" / "lib" / "lean" / bio_rel
            src_dir.mkdir(parents=True)
            ol_dir.mkdir(parents=True)
            t0 = int(time.time()) - 5_000
            mod_name = "LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.RebasedMod"
            src = src_dir / "RebasedMod.lean"
            src.write_text("module\n" + "def x : Nat := 1\n" * 10, encoding="utf-8")
            os.utime(src, (t0, t0))

            base_cmd = [
                sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                "--root", str(root), "--no-warm-fallback", "--top", "0", "--no-census",
            ]

            # 1. Completely unbuilt module: `--fail-on-biocrypto-unbuilt` fails closed (rc=1)
            #    and prints a hint when checked=0 and unbuilt>0.
            p_unb_txt = subprocess.run(
                [*base_cmd, "--fail-on-biocrypto-unbuilt"],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(p_unb_txt.returncode, 1)
            self.assertIn("FAIL", p_unb_txt.stdout)
            self.assertIn("hint: 0 modules checked", p_unb_txt.stdout)

            p_unb_json = subprocess.run(
                [*base_cmd, "--fail-on-biocrypto-unbuilt", "--json"],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(p_unb_json.returncode, 1)
            rep_unb = json.loads(p_unb_json.stdout)["biocrypto_budget"]
            self.assertEqual(rep_unb["checked_count"], 0)
            self.assertEqual(rep_unb["unbuilt_count"], 1)
            self.assertEqual(rep_unb["unbuilt_modules"], [mod_name])

            # 2. Stale-mtime artifacts (e.g. after `git rebase` content-hash no-op):
            #    default fresh_only=True treats it as unbuilt, while `--include-stale` checks it!
            pub = ol_dir / "RebasedMod.olean"
            priv = ol_dir / "RebasedMod.olean.private"
            pub.write_bytes(b"LEAN" + b"A" * 100)
            priv.write_bytes(b"LEAN" + b"P" * 4_000)
            os.utime(pub, (t0 - 300, t0 - 300))
            os.utime(priv, (t0 - 300, t0 - 300))

            p_stale_default = subprocess.run(
                [*base_cmd, "--check-biocrypto-budget", "--fail-on-biocrypto-unbuilt", "--json"],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(p_stale_default.returncode, 1)
            self.assertEqual(json.loads(p_stale_default.stdout)["biocrypto_budget"]["checked_count"], 0)

            p_inc_stale = subprocess.run(
                [
                    *base_cmd,
                    "--check-biocrypto-budget",
                    "--fail-on-biocrypto-budget",
                    "--fail-on-biocrypto-unbuilt",
                    "--include-stale",
                    "--json",
                ],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(p_inc_stale.returncode, 0, p_inc_stale.stderr)
            rep_inc = json.loads(p_inc_stale.stdout)["biocrypto_budget"]
            self.assertEqual(rep_inc["checked_count"], 1)
            self.assertEqual(rep_inc["unbuilt_count"], 0)
            self.assertEqual(rep_inc["items"][0]["module"], mod_name)

            # 3. Cache-hardlinked old `.olean`/`.olean.private` with fresh matching `.hash` + `.trace`:
            #    passes `--fail-on-biocrypto-budget --fail-on-biocrypto-unbuilt` WITHOUT `--include-stale`!
            priv_hash = ol_dir / "RebasedMod.olean.private.hash"
            tr = ol_dir / "RebasedMod.trace"
            priv_hash.write_text("0123456789abcdef", encoding="utf-8")
            tr.write_text(
                json.dumps({"outputs": {"o": ["aaaa.olean", "0123456789abcdef.olean.private"]}}),
                encoding="utf-8",
            )
            os.utime(priv_hash, (t0 + 200, t0 + 200))
            os.utime(tr, (t0 + 200, t0 + 200))

            p_cache_ok = subprocess.run(
                [*base_cmd, "--fail-on-biocrypto-budget", "--fail-on-biocrypto-unbuilt", "--json"],
                capture_output=True, text=True, check=False, timeout=30,
            )
            self.assertEqual(p_cache_ok.returncode, 0, p_cache_ok.stderr)
            rep_ok = json.loads(p_cache_ok.stdout)["biocrypto_budget"]
            self.assertEqual(rep_ok["checked_count"], 1)
            self.assertEqual(rep_ok["unbuilt_count"], 0)

    def test_biocrypto_budget_min_mb_for_ratio(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bio_rel = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto"
            src_dir, ol_dir = root / bio_rel, root / ".lake/build/lib/lean" / bio_rel
            src_dir.mkdir(parents=True)
            ol_dir.mkdir(parents=True)
            t0 = int(time.time()) - 5_000

            def _mk(name: str, loc: int, priv_b: int) -> Path:
                src = src_dir / f"{name}.lean"
                src.write_text("module\n" + "def x : Nat := 1\n" * (loc - 1), encoding="utf-8")
                os.utime(src, (t0, t0))
                for suf, data in ((".olean", b"LEAN" + b"A" * 64), (".olean.private", b"P" * priv_b)):
                    p = ol_dir / f"{name}{suf}"
                    p.write_bytes(data)
                    os.utime(p, (t0 + 100, t0 + 100))
                return src

            small_src = _mk("SmallPacked", 60, 300_000)      # 0.30 MB / 60 LOC = 5.0 KB/LOC
            large_src = _mk("LargeBloated", 500, 2_500_000)  # 2.50 MB / 500 LOC = 5.0 KB/LOC
            abs_src = _mk("OverAbsCap", 2_000, 5_500_000)    # 5.50 MB / 2000 LOC = 2.75 KB/LOC

            def _run(*extra: str) -> tuple[int, dict]:
                p = subprocess.run(
                    [sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                     "--root", str(root), "--no-warm-fallback", "--top", "0", "--no-census",
                     "--check-biocrypto-budget", "--fail-on-biocrypto-budget", "--json", *extra],
                    capture_output=True, text=True, check=False, timeout=30,
                )
                return p.returncode, json.loads(p.stdout)["biocrypto_budget"]

            # 0.30 MB / 60 LOC (5.0 KB/LOC) passes at min_mb_for_ratio=2.0, fails at 0.0.
            rc, rep = _run("--biocrypto-min-mb-for-ratio", "2.0", str(small_src))
            self.assertEqual((rc, rep["min_mb_for_ratio"], rep["exceeded"], rep["items"][0]["exceeds_kb_per_loc"]), (0, 2.0, False, False))
            rc, rep = _run("--biocrypto-min-mb-for-ratio", "0.0", str(small_src))
            self.assertEqual((rc, rep["items"][0]["exceeds_kb_per_loc"]), (1, True))
            # 2.50 MB / 500 LOC (5.0 KB/LOC) fails ratio at min_mb_for_ratio=2.0.
            rc, rep = _run("--biocrypto-min-mb-for-ratio", "2.0", str(large_src))
            self.assertEqual((rc, rep["items"][0]["exceeds_kb_per_loc"], rep["items"][0]["exceeds_mb"]), (1, True, False))
            # 5.50 MB / 2000 LOC still fails max_mb=5.0 even with min_mb_for_ratio=10.0.
            rc, rep = _run("--biocrypto-min-mb-for-ratio", "10.0", str(abs_src))
            self.assertEqual((rc, rep["items"][0]["exceeds_kb_per_loc"], rep["items"][0]["exceeds_mb"]), (1, False, True))

    def test_biocrypto_budget_new_only(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bio_rel = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto"
            bio_mod = "LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto"
            src_dir, ol_dir = root / bio_rel, root / ".lake/build/lib/lean" / bio_rel
            src_dir.mkdir(parents=True)
            ol_dir.mkdir(parents=True)
            t0 = int(time.time()) - 5_000
            env = {
                "GIT_AUTHOR_NAME": "T", "GIT_AUTHOR_EMAIL": "t@e",
                "GIT_COMMITTER_NAME": "T", "GIT_COMMITTER_EMAIL": "t@e",
                "GIT_AUTHOR_DATE": f"{t0} +0000", "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=root, check=True, timeout=30)
            (root / ".gitignore").write_text(".lake/\n", encoding="utf-8")
            legacy = src_dir / "LegacyReloc.lean"
            legacy.write_text("module\n" + "def x : Nat := 1\n" * 1_329, encoding="utf-8")
            subprocess.run(["git", "add", ".gitignore", str(legacy.relative_to(root))], cwd=root, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=root, env=env, check=True, timeout=30)

            def _ol(name: str, priv_b: int, ts: int) -> None:
                for suf, data in ((".olean", b"LEAN" + b"A" * 64), (".olean.private", b"P" * priv_b)):
                    p = ol_dir / f"{name}{suf}"
                    p.write_bytes(data)
                    os.utime(p, (ts, ts))

            def _run(*extra: str) -> tuple[int, dict]:
                p = subprocess.run(
                    [sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                     "--root", str(root), "--no-warm-fallback", "--top", "0", "--no-census",
                     "--check-biocrypto-budget", "--fail-on-biocrypto-budget", "--json", *extra],
                    capture_output=True, text=True, check=False, timeout=30,
                )
                return p.returncode, json.loads(p.stdout)["biocrypto_budget"]

            # 3-line edit to over-budget legacy file (5.60 MB): fails without --biocrypto-new-only, skipped with it.
            legacy.write_text(legacy.read_text(encoding="utf-8") + "-- edit\n" * 3, encoding="utf-8")
            os.utime(legacy, (t0 + 100, t0 + 100))
            _ol("LegacyReloc", 5_600_000, t0 + 200)
            rc, rep = _run("--base", "HEAD")
            self.assertEqual((rc, [it["module"] for it in rep["items"]]), (1, [f"{bio_mod}.LegacyReloc"]))
            rc, rep = _run("--base", "HEAD", "--biocrypto-new-only")
            self.assertEqual((rc, rep["new_only"], rep["scanned_count"]), (0, True, 0))

            # Untracked new file over budget fails under --biocrypto-new-only while legacy is skipped.
            added = src_dir / "NewBloated.lean"
            added.write_text("module\n" + "def y : Nat := 1\n" * 499, encoding="utf-8")
            os.utime(added, (t0 + 100, t0 + 100))
            _ol("NewBloated", 2_500_000, t0 + 200)
            rc, rep = _run("--base", "HEAD", "--biocrypto-new-only")
            self.assertEqual((rc, rep["scanned_count"], [it["module"] for it in rep["items"]]), (1, 1, [f"{bio_mod}.NewBloated"]))

            # Committed added file (git diff --diff-filter=A against HEAD~1) fails while modified legacy is skipped.
            subprocess.run(["git", "add", str(legacy.relative_to(root)), str(added.relative_to(root))], cwd=root, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "add new and edit legacy"], cwd=root, env=env, check=True, timeout=30)
            _ol("LegacyReloc", 5_600_000, t0 + 300)
            _ol("NewBloated", 2_500_000, t0 + 300)
            rc, rep = _run("--base", "HEAD~1", "--biocrypto-new-only")
            self.assertEqual((rc, rep["scanned_count"], [it["module"] for it in rep["items"]]), (1, 1, [f"{bio_mod}.NewBloated"]))
            # Healthy new file (1.00 MB / 500 LOC) passes.
            _ol("NewBloated", 1_000_000, t0 + 400)
            rc, rep = _run("--base", "HEAD~1", "--biocrypto-new-only")
            self.assertEqual((rc, rep["exceeded"]), (0, False))

    def test_preflight_wires_biocrypto_budget_safely(self) -> None:
        pf = (SCRIPTS_DIR / "preflight.sh").read_text(encoding="utf-8")
        s = pf.index("step_3h_olean_bloat()")
        step_3h = pf[s:pf.index("\n}\n", s)]
        for tok in ('[ -d "$ROOT/.lake/build/lib/lean" ]', "--check-biocrypto-budget", "--fail-on-biocrypto-budget", "--biocrypto-new-only"):
            self.assertIn(tok, step_3h)
        self.assertNotIn("--fail-on-biocrypto-unbuilt", step_3h)

    def test_ci_scripts_wire_audit_olean_bloat(self) -> None:
        preflight = (SCRIPTS_DIR / "preflight.sh").read_text(encoding="utf-8")
        check_sh = (SCRIPTS_DIR / "check.sh").read_text(encoding="utf-8")
        for script_text in (preflight, check_sh):
            self.assertIn("audit_olean_bloat.py", script_text)
            self.assertIn("--check-simp-bombs", script_text)
            self.assertIn("--fail-on-simp-bombs", script_text)
            self.assertNotIn("--exclude-kraken", script_text)
            self.assertIn("--fail-on-priv-regression", script_text)
            self.assertIn("--fail-on-pub-eq-def-regression", script_text)
            self.assertIn("--purity-spec", script_text)
        self.assertIn('[ -f "$ROOT/scripts/audit_olean_bloat.py" ]', preflight)
        self.assertIn("gate_olean_bloat", check_sh)


if __name__ == "__main__":
    unittest.main()
