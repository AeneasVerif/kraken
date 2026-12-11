#!/usr/bin/env python3
"""Deterministic unit tests for `scripts/audit_olean_bloat.py`."""

from __future__ import annotations

import ast
import contextlib
import io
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

import _audit_olean_regression as aor  # noqa: E402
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

    def test_pub_regression_guard_rdeps_scoping_and_baselines(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            repo = base_dir / "repo"
            warm_dir = base_dir / "warm" / ".lake" / "build" / "lib" / "lean"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            repo.mkdir(parents=True)
            warm_dir.mkdir(parents=True)
            local_dir.mkdir(parents=True)

            t0 = int(time.time()) - 5_000
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{t0} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 1\n", encoding="utf-8")
            (repo / "UserMod.lean").write_text(
                "module\npublic import BaseMod\ntheorem u : True := trivial\n",
                encoding="utf-8",
            )
            (repo / "Unrelated.lean").write_text(
                "module\ntheorem un : True := trivial\n", encoding="utf-8"
            )
            subprocess.run(
                ["git", "add", "BaseMod.lean", "UserMod.lean", "Unrelated.lean"],
                cwd=repo,
                check=True,
            )
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=env, check=True)

            # Warm baseline has small BaseMod + UserMod, and a huge 10 MB Unrelated.olean.
            for nm, sz in (("BaseMod", 500_000), ("UserMod", 500_000), ("Unrelated", 10_000_000)):
                p = warm_dir / f"{nm}.olean"
                p.write_bytes(b"LEAN" + b"W" * sz)
                os.utime(p, (t0 + 100, t0 + 100))

            # Non-.lean edit -> 0 rdeps -> passes even with small threshold.
            (repo / "README.md").write_text("hi\n", encoding="utf-8")
            proc_nonlean = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_dir),
                    "--base",
                    "HEAD",
                    "--top",
                    "0",
                    "--fail-on-pub-regression",
                    "0.1",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_nonlean.returncode, 0, proc_nonlean.stderr)
            self.assertEqual(json.loads(proc_nonlean.stdout)["pub_regression"]["rdeps_count"], 0)

            # Edit BaseMod.lean publicly; rebuild UserMod locally with +6 MB bloat (Unrelated untouched).
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            (local_dir / "BaseMod.olean").write_bytes(b"LEAN" + b"L" * 600_000)
            os.utime(local_dir / "BaseMod.olean", (t0 + 300, t0 + 300))
            (local_dir / "UserMod.olean").write_bytes(b"LEAN" + b"L" * 6_500_000)
            os.utime(local_dir / "UserMod.olean", (t0 + 300, t0 + 300))

            # Unrelated is 10 MB, but only BaseMod (+0.1 MB) and rdep UserMod (+6.0 MB) = +6.1 MB count.
            proc_pass = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_dir),
                    "--base",
                    "HEAD",
                    "--top",
                    "0",
                    "--fail-on-pub-regression",
                    "7.0",
                    "--json",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_pass.returncode, 0, proc_pass.stderr)
            reg_ok = json.loads(proc_pass.stdout)["pub_regression"]
            self.assertFalse(reg_ok["exceeded"])
            self.assertEqual(reg_ok["checked_count"], 2)
            self.assertAlmostEqual(reg_ok["total_delta_mb"], 6.1, places=2)

            proc_fail = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                    "--root",
                    str(repo),
                    "--warm-dir",
                    str(warm_dir),
                    "--base",
                    "HEAD",
                    "--top",
                    "0",
                    "--fail-on-pub-regression",
                    "5.0",
                ],
                capture_output=True,
                text=True,
                check=False,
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
                proc_explicit = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        str(SCRIPTS_DIR / "audit_olean_bloat.py"),
                        "--root",
                        str(repo),
                        "--no-warm-fallback",
                        "--base",
                        "HEAD",
                        "--top",
                        "0",
                        "--fail-on-pub-regression",
                        "5.0",
                        *extra_args,
                        "--json",
                    ],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc_explicit.returncode, 1)
                reg_ex = json.loads(proc_explicit.stdout)["pub_regression"]
                self.assertTrue(reg_ex["exceeded"])
                self.assertAlmostEqual(reg_ex["total_delta_mb"], 6.1, places=2)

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

    def test_git_subprocess_calls_pass_timeout_and_propagate_timeout_expired(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            (repo / "A.lean").write_text("module\n", encoding="utf-8")

            seen_timeouts: list[object] = []

            def fake_run(cmd, *args, **kwargs):
                seen_timeouts.append(kwargs.get("timeout"))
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
        def write_mod_artifacts(d: Path, mod: str, pub_sz: int, priv_sz: int, mtime: int) -> None:
            for ext, sz in ((".olean", pub_sz), (".olean.private", priv_sz)):
                p = d / f"{mod}{ext}"
                p.write_bytes(b"LEAN" + b"X" * sz)
                os.utime(p, (mtime, mtime))

        def run_aob(repo: Path, *extra: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"), "--root", str(repo), *extra],
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )

        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            repo = base_dir / "repo"
            warm_dir = base_dir / "warm" / ".lake" / "build" / "lib" / "lean"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            repo.mkdir(parents=True)
            warm_dir.mkdir(parents=True)
            local_dir.mkdir(parents=True)

            t0 = int(time.time()) - 5_000
            git_env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{t0} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
            (repo / "BaseMod.lean").write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            (repo / "UserMod.lean").write_text(
                "module\npublic import BaseMod\ntheorem u : True := trivial\n", encoding="utf-8"
            )
            (repo / "UnbaselinedMod.lean").write_text("module\ndef ub : Nat := 0\n", encoding="utf-8")
            (repo / "Unrelated.lean").write_text("module\ntheorem un : True := trivial\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "BaseMod.lean", "UserMod.lean", "UnbaselinedMod.lean", "Unrelated.lean"],
                cwd=repo,
                check=True,
                timeout=30,
            )
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=git_env, check=True, timeout=30)

            for nm, p_sz in (("BaseMod", 500_000), ("UserMod", 500_000), ("Unrelated", 10_000_000)):
                write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 100)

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
            write_mod_artifacts(local_dir, "BaseMod", 10_000, 400_000, t0 + 300)
            write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 300)
            write_mod_artifacts(local_dir, "UnbaselinedMod", 10_000, 3_000_000, t0 + 300)

            proc_ok = run_aob(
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
            write_mod_artifacts(local_dir, "UserMod", 10_000, 650_000, t0 + 400)
            proc_fail = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0",
            )
            self.assertEqual(proc_fail.returncode, 1)
            self.assertIn("priv regression check", proc_fail.stdout)
            self.assertIn("FAIL (delta=+0.05 MB, limit=0.00 MB)", proc_fail.stdout)
            self.assertIn("UserMod", proc_fail.stdout)

            # Raising threshold to 0.1 MB passes; `--base-json` & `--base-olean-dir` match equivalently.
            proc_tol = run_aob(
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
                proc_ex = run_aob(
                    repo, "--no-warm-fallback", "--base", "HEAD",
                    "--top", "0", "--fail-on-priv-regression", "0.0", *extra_args, "--json",
                )
                self.assertEqual(proc_ex.returncode, 1)
                self.assertAlmostEqual(json.loads(proc_ex.stdout)["priv_regression"]["total_delta_mb"], 0.05, places=2)

            # 4. Brand-new additive module is reported in `new_modules_mb` (passing 0.0 MB ratchet)
            #    while existing-module bloat still fails, and `baseline_kind == "none"` stays unbaselined.
            write_mod_artifacts(local_dir, "BaseMod", 10_000, 500_000, t0 + 400)
            write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 400)
            (repo / "NewMod.lean").write_text("module\ndef n : Nat := 1\n", encoding="utf-8")
            os.utime(repo / "NewMod.lean", (t0 + 200, t0 + 200))
            write_mod_artifacts(local_dir, "NewMod", 10_000, 200_000, t0 + 400)

            proc_new_ok = run_aob(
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
            write_mod_artifacts(local_dir, "UserMod", 10_000, 550_000, t0 + 450)
            proc_new_plus_bloat = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_new_plus_bloat.returncode, 1)
            bloat_reg = json.loads(proc_new_plus_bloat.stdout)["priv_regression"]
            self.assertAlmostEqual(bloat_reg["total_delta_mb"], 0.05, places=2)
            self.assertAlmostEqual(bloat_reg["new_modules_mb"], 0.2, places=2)
            write_mod_artifacts(local_dir, "UserMod", 10_000, 500_000, t0 + 460)

            proc_no_base = run_aob(
                repo, "--no-warm-fallback", "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_no_base.returncode, 0, proc_no_base.stderr)
            nb_reg = json.loads(proc_no_base.stdout)["priv_regression"]
            self.assertEqual(nb_reg["baseline_kind"], "none")
            self.assertEqual(nb_reg["checked_count"], 0)

    def test_priv_regression_prefers_local_over_newer_warm_and_credits_renames_deletes(self) -> None:
        def write_mod_artifacts(d: Path, mod: str, pub_sz: int, priv_sz: int, mtime: int) -> None:
            for ext, sz in ((".olean", pub_sz), (".olean.private", priv_sz)):
                p = d / (mod.replace(".", "/") + ext)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(b"LEAN" + b"X" * sz)
                os.utime(p, (mtime, mtime))

        def run_aob(repo: Path, *extra: str) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [sys.executable, "-B", str(SCRIPTS_DIR / "audit_olean_bloat.py"), "--root", str(repo), *extra],
                capture_output=True,
                text=True,
                check=False,
                timeout=30,
            )

        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            repo = base_dir / "repo"
            warm_dir = base_dir / "warm" / ".lake" / "build" / "lib" / "lean"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            repo.mkdir(parents=True)
            warm_dir.mkdir(parents=True)
            local_dir.mkdir(parents=True)

            t0 = int(time.time()) - 5_000
            git_env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{t0} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 1\n", encoding="utf-8")
            (repo / "UserMod.lean").write_text(
                "module\npublic import BaseMod\ndef u : Nat := x\n", encoding="utf-8"
            )
            (repo / "HelperMod.lean").write_text("module\ndef h : Nat := 7\n", encoding="utf-8")
            subprocess.run(
                ["git", "add", "BaseMod.lean", "UserMod.lean", "HelperMod.lean"],
                cwd=repo, check=True, timeout=30,
            )
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=git_env, check=True, timeout=30)

            for nm, p_sz in (("BaseMod", 400_000), ("UserMod", 500_000), ("HelperMod", 300_000)):
                write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 100)

            # [P1-19]: Local builds bloated UserMod at t0+300, then warm refreshes at t0+800 (newer mtime!).
            # Regression check MUST keep local (not compare warm vs warm) and fail!
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            write_mod_artifacts(local_dir, "BaseMod", 10_000, 400_000, t0 + 300)
            write_mod_artifacts(local_dir, "UserMod", 10_000, 650_000, t0 + 300)
            for nm, p_sz in (("BaseMod", 400_000), ("UserMod", 500_000), ("HelperMod", 300_000)):
                write_mod_artifacts(warm_dir, nm, 10_000, p_sz, t0 + 800)

            proc_p19 = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_p19.returncode, 1)
            reg_p19 = json.loads(proc_p19.stdout)["priv_regression"]
            self.assertTrue(reg_p19["exceeded"])
            self.assertAlmostEqual(reg_p19["total_delta_mb"], 0.15, places=2)
            by_mod_p19 = {it["module"]: it for it in reg_p19["items"]}
            self.assertEqual(by_mod_p19["UserMod"]["source"], "local")

            # If UserMod was NOT built in local at all, warm is never compared against warm as checked.
            (local_dir / "UserMod.olean").unlink()
            (local_dir / "UserMod.olean.private").unlink()
            proc_unbuilt = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_unbuilt.returncode, 0, proc_unbuilt.stderr)
            reg_unbuilt = json.loads(proc_unbuilt.stdout)["priv_regression"]
            self.assertEqual([it["module"] for it in reg_unbuilt["items"]], ["BaseMod"])

            # [P1-21a]: Pure `git mv UserMod.lean RenamedUser.lean` gets UserMod's 500 KB baseline credit.
            subprocess.run(["git", "checkout", "-q", "BaseMod.lean"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "mv", "UserMod.lean", "RenamedUser.lean"], cwd=repo, check=True, timeout=30)
            os.utime(repo / "RenamedUser.lean", (t0 + 250, t0 + 250))
            write_mod_artifacts(local_dir, "RenamedUser", 10_000, 500_000, t0 + 400)
            proc_mv_ok = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_mv_ok.returncode, 0, proc_mv_ok.stderr)
            reg_mv_ok = json.loads(proc_mv_ok.stdout)["priv_regression"]
            self.assertEqual(reg_mv_ok["new_modules_count"], 0)
            self.assertEqual(reg_mv_ok["checked_count"], 1)
            self.assertAlmostEqual(reg_mv_ok["total_delta_mb"], 0.0, places=2)

            # Bloating during `git mv` still fails against the old module's baseline!
            write_mod_artifacts(local_dir, "RenamedUser", 10_000, 620_000, t0 + 450)
            proc_mv_bloat = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_mv_bloat.returncode, 1)
            self.assertAlmostEqual(
                json.loads(proc_mv_bloat.stdout)["priv_regression"]["total_delta_mb"], 0.12, places=2
            )

            # [P1-21b]: Merging/deleting HelperMod (-300 KB credit) offsets +250 KB growth in BaseMod (-50 KB net).
            write_mod_artifacts(local_dir, "RenamedUser", 10_000, 500_000, t0 + 460)
            subprocess.run(["git", "rm", "-q", "HelperMod.lean"], cwd=repo, check=True, timeout=30)
            (repo / "BaseMod.lean").write_text(
                "module\npublic def x : Nat := 2\npublic def h : Nat := 7\n", encoding="utf-8"
            )
            os.utime(repo / "BaseMod.lean", (t0 + 450, t0 + 450))
            write_mod_artifacts(local_dir, "BaseMod", 10_000, 650_000, t0 + 500)
            proc_del_credit = run_aob(
                repo, "--warm-dir", str(warm_dir), "--base", "HEAD",
                "--top", "0", "--fail-on-priv-regression", "0.0", "--json",
            )
            self.assertEqual(proc_del_credit.returncode, 0, proc_del_credit.stderr)
            reg_del = json.loads(proc_del_credit.stdout)["priv_regression"]
            self.assertEqual(reg_del["deleted_modules_count"], 1)
            self.assertAlmostEqual(reg_del["deleted_credit_mb"], 0.3, places=2)
            self.assertAlmostEqual(reg_del["total_delta_mb"], -0.05, places=2)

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

    def test_warm_root_parity_fails_closed_and_skips_existence_probe(self) -> None:
        def write_mod_artifacts(d: Path, mod: str, pub_sz: int, priv_sz: int, mtime: int) -> None:
            for ext, sz in ((".olean", pub_sz), (".olean.private", priv_sz)):
                p = d / f"{mod}{ext}"
                p.write_bytes(b"LEAN" + b"X" * sz)
                os.utime(p, (mtime, mtime))

        with tempfile.TemporaryDirectory() as tmp:
            base_dir = Path(tmp)
            repo = base_dir / "repo"
            warm_wt = base_dir / "warm_wt"
            warm_dir = warm_wt / ".lake" / "build" / "lib" / "lean"
            local_dir = repo / ".lake" / "build" / "lib" / "lean"
            repo.mkdir(parents=True)
            local_dir.mkdir(parents=True)

            t0 = int(time.time()) - 5_000
            git_env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_AUTHOR_DATE": f"{t0} +0000",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "GIT_COMMITTER_DATE": f"{t0} +0000",
            }
            subprocess.run(["git", "init", "-q"], cwd=repo, check=True, timeout=30)
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 1\n", encoding="utf-8")
            (repo / "UserMod.lean").write_text(
                "module\npublic import BaseMod\ndef u : Nat := x\n", encoding="utf-8"
            )
            subprocess.run(["git", "add", "BaseMod.lean", "UserMod.lean"], cwd=repo, check=True, timeout=30)
            subprocess.run(["git", "commit", "-q", "-m", "base"], cwd=repo, env=git_env, check=True, timeout=30)
            subprocess.run(["git", "clone", "-q", str(repo), str(warm_wt)], check=True, timeout=30)
            warm_dir.mkdir(parents=True)

            write_mod_artifacts(warm_dir, "BaseMod", 10_000, 400_000, t0 + 100)
            write_mod_artifacts(warm_dir, "UserMod", 10_000, 400_000, t0 + 100)
            (repo / "BaseMod.lean").write_text("module\npublic def x : Nat := 2\n", encoding="utf-8")
            (repo / "NewMod.lean").write_text("module\ndef n : Nat := 1\n", encoding="utf-8")
            os.utime(repo / "BaseMod.lean", (t0 + 200, t0 + 200))
            os.utime(repo / "NewMod.lean", (t0 + 200, t0 + 200))
            write_mod_artifacts(local_dir, "BaseMod", 10_000, 500_000, t0 + 300)
            write_mod_artifacts(local_dir, "NewMod", 10_000, 200_000, t0 + 300)

            olean_dirs = [("local", local_dir), ("warm", warm_dir)]
            cur_stats, _, _, _ = aob._scan_and_census_olean_dirs(
                olean_dirs, source_root=repo, fresh_only=True, prefer_local=True
            )
            rdeps = ["BaseMod", "UserMod", "NewMod"]

            # 1. Matching HEAD -> trusts warm baseline and flags BaseMod +100 KB growth.
            ok_rep = aob.check_priv_regression(repo, "HEAD", 0.0, cur_stats, olean_dirs=olean_dirs, rdeps=rdeps)
            self.assertTrue(ok_rep.baseline_kind.startswith("warm:"))
            self.assertTrue(ok_rep.exceeded)
            self.assertEqual(ok_rep.new_modules_count, 1)

            # 2. TimeoutExpired, empty SHA / non-zero rev-parse, or HEAD mismatch -> warm-stale & skips existence probe.
            orig_run = subprocess.run

            def _check_stale(run_patch, expect_unbaselined: int = 2) -> None:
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
            subprocess.run(["git", "commit", "-q", "-m", "drift"], cwd=warm_wt, env=git_env, check=True, timeout=30)
            _check_stale(contextlib.nullcontext())

    def test_ci_scripts_wire_audit_olean_bloat(self) -> None:
        preflight = (SCRIPTS_DIR / "preflight.sh").read_text(encoding="utf-8")
        check_sh = (SCRIPTS_DIR / "check.sh").read_text(encoding="utf-8")
        for script_text in (preflight, check_sh):
            self.assertIn("audit_olean_bloat.py", script_text)
            self.assertIn("--check-simp-bombs", script_text)
            self.assertIn("--fail-on-simp-bombs", script_text)
            self.assertIn("--exclude-kraken", script_text)
            self.assertIn("--fail-on-priv-regression", script_text)
        self.assertIn('[ -f "$ROOT/scripts/audit_olean_bloat.py" ]', preflight)
        self.assertIn("gate_olean_bloat", check_sh)


if __name__ == "__main__":
    unittest.main()
