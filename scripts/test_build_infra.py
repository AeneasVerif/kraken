#!/usr/bin/env python3
"""Unit tests for Build-Speed Lanes A1 + A2 (P0-1, P0-2, P0-4)."""

from __future__ import annotations

import fcntl
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

from firewall import rules_data_purity as rdp  # noqa: E402
import heavy_singleflight as hsf  # noqa: E402
import lake_cache_gc as gc  # noqa: E402
import prune_lake_stale as pls  # noqa: E402


def _run_bash(script: str, *, env: dict[str, str] | None = None, cwd: Path = REPO_ROOT) -> subprocess.CompletedProcess[str]:
    run_env = os.environ.copy()
    if env is not None:
        for k, v in env.items():
            if v is None:
                run_env.pop(k, None)
            else:
                run_env[k] = v
    return subprocess.run(
        ["bash", "-euo", "pipefail", "-c", script],
        cwd=str(cwd),
        env=run_env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args], text=True, timeout=30
    ).strip()


class TestUnifiedLakeCacheDir(unittest.TestCase):
    """P0-2: unified LAKE_CACHE_DIR resolution with/without ELAN_HOME and empty guard."""

    def _make_fake_env(self, root: Path, *, tc: str = "leanprover/lean4:nightly-2026-11-08") -> tuple[Path, Path, Path]:
        home = root / "home"
        repo = root / "repo"
        repo.mkdir(parents=True)
        (repo / "lean-toolchain").write_text(f"{tc}\n", encoding="utf-8")
        tc_cache = home / ".elan" / "toolchains" / "leanprover--lean4-nightly---nightly-2026-11-08" / "lake" / "cache"
        tc_cache.mkdir(parents=True)
        return home, repo, tc_cache

    def test_same_cache_with_and_without_elan_home(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            home, repo, tc_cache = self._make_fake_env(Path(td))
            common_sh = SCRIPTS_DIR / "common.sh"

            # 1. ELAN_HOME set -> toolchain cache
            env_set = {
                "HOME": str(home),
                "ELAN_HOME": str(home / ".elan"),
                "XDG_CACHE_HOME": str(home / ".cache"),
                "LEANQBE_NO_LEAN_PROBE": "1",
            }
            r_set = _run_bash(
                f'unset LAKE_CACHE_DIR; source "{common_sh}"; '
                f'leanqbe_export_lake_cache "{repo}"; '
                'printf "%s|%s|%s\\n" "$LAKE_CACHE_DIR" "$LAKE_ARTIFACT_CACHE" "$LAKE_RESTORE_ARTIFACTS"',
                env=env_set,
            )
            self.assertEqual(r_set.returncode, 0, r_set.stderr)
            self.assertEqual(r_set.stdout.strip(), f"{tc_cache}|true|true")

            # 2. ELAN_HOME unset -> MUST resolve to the exact same toolchain cache!
            r_unset = _run_bash(
                f'unset ELAN_HOME LAKE_CACHE_DIR; source "{common_sh}"; '
                f'leanqbe_export_lake_cache "{repo}"; '
                'printf "%s\\n" "$LAKE_CACHE_DIR"',
                env={"HOME": str(home), "XDG_CACHE_HOME": str(home / ".cache"), "LEANQBE_NO_LEAN_PROBE": "1"},
            )
            self.assertEqual(r_unset.returncode, 0, r_unset.stderr)
            self.assertEqual(r_unset.stdout.strip(), str(tc_cache))

            # 3. Python resolver matches shell resolver identically.
            py_with = gc.resolve_lake_cache_dir(
                repo, env={"ELAN_HOME": str(home / ".elan")}, home=home
            )
            py_without = gc.resolve_lake_cache_dir(repo, env={}, home=home)
            self.assertEqual(py_with, tc_cache)
            self.assertEqual(py_without, tc_cache)

    def test_empty_lake_cache_dir_guarded_and_override_preserved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            home, repo, tc_cache = self._make_fake_env(Path(td))
            common_sh = SCRIPTS_DIR / "common.sh"

            # Empty LAKE_CACHE_DIR="" must be replaced with canonical non-empty cache dir!
            r_empty = _run_bash(
                f'export LAKE_CACHE_DIR=""; unset ELAN_HOME; source "{common_sh}"; '
                f'leanqbe_export_lake_cache "{repo}"; '
                'printf "%s\\n" "$LAKE_CACHE_DIR"',
                env={"HOME": str(home), "LEANQBE_NO_LEAN_PROBE": "1"},
            )
            self.assertEqual(r_empty.returncode, 0, r_empty.stderr)
            self.assertEqual(r_empty.stdout.strip(), str(tc_cache))

            # Explicit non-empty LAKE_CACHE_DIR must be respected.
            custom = Path(td) / "my_custom_cache"
            r_override = _run_bash(
                f'export LAKE_CACHE_DIR="{custom}"; source "{common_sh}"; '
                f'leanqbe_export_lake_cache "{repo}"; '
                'printf "%s\\n" "$LAKE_CACHE_DIR"',
                env={"HOME": str(home), "LEANQBE_NO_LEAN_PROBE": "1"},
            )
            self.assertEqual(r_override.returncode, 0, r_override.stderr)
            self.assertEqual(r_override.stdout.strip(), str(custom))

            # Python resolver guards empty string and preserves override.
            self.assertEqual(
                gc.resolve_lake_cache_dir(repo, env={"LAKE_CACHE_DIR": ""}, home=home),
                tc_cache,
            )
            self.assertEqual(
                gc.resolve_lake_cache_dir(repo, env={"LAKE_CACHE_DIR": str(custom)}, home=home),
                custom,
            )

    def test_fallback_when_toolchain_dir_absent(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            home = Path(td) / "home"
            repo = Path(td) / "repo"
            repo.mkdir(parents=True)
            (repo / "lean-toolchain").write_text("leanprover/lean4:v9.9.9\n", encoding="utf-8")
            common_sh = SCRIPTS_DIR / "common.sh"

            r_fb = _run_bash(
                f'unset ELAN_HOME LAKE_CACHE_DIR; source "{common_sh}"; '
                f'leanqbe_export_lake_cache "{repo}"; '
                'printf "%s\\n" "$LAKE_CACHE_DIR"',
                env={"HOME": str(home), "XDG_CACHE_HOME": str(home / ".xdg"), "LEANQBE_NO_LEAN_PROBE": "1"},
            )
            self.assertEqual(r_fb.returncode, 0, r_fb.stderr)
            self.assertEqual(r_fb.stdout.strip(), str(home / ".xdg" / "lake"))

    def test_no_raw_env_unset_lake_cache_dir_in_scripts(self) -> None:
        for sh_file in sorted(SCRIPTS_DIR.glob("*.sh")):
            text = sh_file.read_text(encoding="utf-8")
            self.assertNotIn(
                "env -u LAKE_CACHE_DIR",
                text,
                f"{sh_file.name} still contains raw `env -u LAKE_CACHE_DIR`",
            )
        beam_txt = (SCRIPTS_DIR / "beam_bounded.sh").read_text(encoding="utf-8")
        self.assertIn("leanqbe_export_lake_cache", beam_txt)
        self.assertIn("export LAKE_CACHE_DIR=", beam_txt)


class TestLakeCacheGC(unittest.TestCase):
    """P0-2: size-capped LRU pruner never deletes st_nlink > 1 hardlinked files."""

    def test_skips_hardlinks_prunes_oldest_unlinked_and_dangling_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache = root / "cache"
            art_dir = cache / "artifacts"
            out_dir = cache / "outputs" / "LeanQbe"
            wt_dir = root / "wt_links"
            art_dir.mkdir(parents=True)
            out_dir.mkdir(parents=True)
            wt_dir.mkdir(parents=True)

            # Create 4 artifacts of 1000 bytes each with distinct timestamps.
            a_pinned_old = art_dir / "1111.olean"
            a_unlinked_old = art_dir / "2222.olean"
            a_unlinked_mid = art_dir / "3333.olean"
            a_unlinked_new = art_dir / "4444.olean"
            tmp_file = art_dir / "5555.olean.copy.tmp"

            for i, p in enumerate((a_pinned_old, a_unlinked_old, a_unlinked_mid, a_unlinked_new), 1):
                p.write_bytes(b"x" * 1000)
                ts = 1_700_000_000 + i * 100
                os.utime(p, (ts, ts))
            tmp_file.write_bytes(b"t" * 500)

            # Hardlink the oldest artifact into a simulated live worktree (st_nlink == 2).
            os.link(a_pinned_old, wt_dir / "1111.olean")
            self.assertEqual(os.lstat(a_pinned_old).st_nlink, 2)

            # Output mappings referencing pinned vs evicted artifacts.
            out_pinned = out_dir / "aaaa.json"
            out_pinned.write_text(
                json.dumps({"data": {"o": ["1111.olean"]}}), encoding="utf-8"
            )
            out_evicted = out_dir / "bbbb.json"
            out_evicted.write_text(
                json.dumps({"data": {"o": ["2222.olean"]}}), encoding="utf-8"
            )
            out_kept = out_dir / "cccc.json"
            out_kept.write_text(
                json.dumps({"data": {"o": ["4444.olean"]}}), encoding="utf-8"
            )

            # Dry-run with cap 2200 bytes: must plan removing 2222 + 3333 (and bbbb.json)
            # while NOT deleting anything on disk and NEVER touching 1111.olean.
            rep_dry = gc.run_gc(cache, max_bytes=2200, dry_run=True)
            self.assertEqual(rep_dry["pinned_files"], 1)
            self.assertEqual(rep_dry["deleted_artifact_count"], 2)
            self.assertIn(str(a_unlinked_old), rep_dry["deleted_artifacts"])
            self.assertIn(str(a_unlinked_mid), rep_dry["deleted_artifacts"])
            self.assertNotIn(str(a_pinned_old), rep_dry["deleted_artifacts"])
            self.assertNotIn(str(a_unlinked_new), rep_dry["deleted_artifacts"])
            self.assertIn(str(out_evicted), rep_dry["deleted_outputs"])
            # Dry-run left all files untouched.
            self.assertTrue(a_unlinked_old.exists())
            self.assertTrue(a_unlinked_mid.exists())
            self.assertTrue(out_evicted.exists())

            # Live apply with cap 2200 bytes.
            rep_apply = gc.run_gc(cache, max_bytes=2200, dry_run=False)
            self.assertEqual(rep_apply["deleted_artifact_count"], 2)
            self.assertTrue(a_pinned_old.exists(), "hardlinked artifact MUST NOT be deleted")
            self.assertFalse(a_unlinked_old.exists())
            self.assertFalse(a_unlinked_mid.exists())
            self.assertTrue(a_unlinked_new.exists())
            self.assertTrue(tmp_file.exists(), "*.tmp files must be skipped")
            self.assertTrue(out_pinned.exists())
            self.assertFalse(out_evicted.exists(), "dangling output should be pruned")
            self.assertTrue(out_kept.exists())

            # Even with cap=0, pinned hardlinked file MUST survive!
            rep_zero = gc.run_gc(cache, max_bytes=0, dry_run=False)
            self.assertTrue(a_pinned_old.exists(), "st_nlink > 1 must survive max_bytes=0")
            self.assertFalse(a_unlinked_new.exists())
            self.assertEqual(rep_zero["pinned_files"], 1)

    def test_scandir_skips_symlinks_tmp_and_matches_dry_run_parity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache = root / "cache"
            art_dir = cache / "artifacts"
            sub_art_dir = art_dir / "aa"
            out_dir = cache / "outputs" / "LeanQbe"
            outside = root / "outside"
            sub_art_dir.mkdir(parents=True)
            out_dir.mkdir(parents=True)
            outside.mkdir(parents=True)

            secret = outside / "secret.olean"
            secret.write_bytes(b"s" * 2048)

            f1 = art_dir / "1111.olean"
            f2 = art_dir / "2222.olean"
            f3 = sub_art_dir / "3333.olean"
            for i, p in enumerate((f1, f2, f3), 1):
                p.write_bytes(b"a" * 1000)
                ts = 1_700_000_000 + i * 100
                os.utime(p, (ts, ts))

            (art_dir / "4444.olean.tmp").write_bytes(b"t" * 500)
            (art_dir / "5555.olean.tmp.99").write_bytes(b"t" * 500)
            (art_dir / "link_file.olean").symlink_to(secret)
            (art_dir / "link_dir").symlink_to(outside)
            (art_dir / "dangling.olean").symlink_to(root / "nonexistent_target")

            out_ref = out_dir / "out1.json"
            out_ref.write_text(json.dumps({"data": {"o": ["1111.olean"]}}), encoding="utf-8")
            (out_dir / "link_out.json").symlink_to(secret)

            rep_dry = gc.run_gc(cache, max_bytes=1500, dry_run=True)
            self.assertEqual(rep_dry["total_files"], 4)  # f1, f2, f3, out_ref
            self.assertEqual(rep_dry["total_bytes"], 3000 + out_ref.stat().st_size)
            self.assertEqual(rep_dry["deleted_artifact_count"], 2)
            self.assertEqual(rep_dry["deleted_artifacts"], [str(f1), str(f2)])
            self.assertEqual(rep_dry["deleted_output_count"], 1)
            self.assertEqual(rep_dry["deleted_outputs"], [str(out_ref)])

            rep_apply = gc.run_gc(cache, max_bytes=1500, dry_run=False)
            for k in (
                "total_files",
                "total_bytes",
                "deleted_artifact_count",
                "deleted_output_count",
                "deleted_artifacts",
                "deleted_outputs",
                "reclaimed_bytes",
                "remaining_bytes",
            ):
                self.assertEqual(rep_dry[k], rep_apply[k], k)

            self.assertFalse(f1.exists())
            self.assertFalse(f2.exists())
            self.assertTrue(f3.exists())
            self.assertFalse(out_ref.exists())
            self.assertTrue(secret.exists(), "symlink target outside cache must never be deleted")

            # Max bytes 0 still leaves symlinked targets untouched.
            gc.run_gc(cache, max_bytes=0, dry_run=False)
            self.assertTrue(secret.exists())


class TestPruneLakeStale(unittest.TestCase):
    """PR-R41-2: os.scandir stale pruning parity & symlink-escape rejection."""

    def _init_repo(self, root: Path) -> Path:
        repo = root / "repo"
        (repo / "LeanQbe" / "Sub").mkdir(parents=True)
        (repo / "LeanQbe" / "Keep.lean").write_text("def keep := 1\n", encoding="utf-8")
        (repo / "LeanQbe" / "Sub" / "AlsoKeep.lean").write_text("def also := 2\n", encoding="utf-8")
        (repo / "LeanQbe" / "Untracked.lean").write_text("def unt := 3\n", encoding="utf-8")
        _git(repo, "init", "-b", "main")
        _git(repo, "config", "user.name", "Test")
        _git(repo, "config", "user.email", "test@example.com")
        _git(repo, "config", "commit.gpgsign", "false")
        _git(repo, "add", "LeanQbe/Keep.lean", "LeanQbe/Sub/AlsoKeep.lean")
        _git(repo, "commit", "-m", "init")
        return repo

    def test_scandir_dry_run_apply_parity_and_symlink_escape_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._init_repo(root)
            build_dir = repo / ".lake" / "build"
            lib_dir = build_dir / "lib" / "lean"
            ir_dir = build_dir / "ir"
            outside = root / "outside"
            (lib_dir / "LeanQbe" / "Sub").mkdir(parents=True)
            (lib_dir / "LeanQbe" / "DeadDir").mkdir(parents=True)
            (ir_dir / "LeanQbe").mkdir(parents=True)
            outside.mkdir(parents=True)

            out_olean = outside / "Secret.olean"
            out_c = outside / "Secret.c"
            out_olean.write_bytes(b"secret-olean")
            out_c.write_bytes(b"secret-c")

            # Tracked valid artifacts (must be preserved).
            keep_files = [
                lib_dir / "LeanQbe" / "Keep.olean",
                lib_dir / "LeanQbe" / "Keep.olean.hash",
                lib_dir / "LeanQbe" / "Sub" / "AlsoKeep.olean",
                ir_dir / "LeanQbe" / "Keep.c",
                ir_dir / "LeanQbe" / "Keep.c.o.export",
                ir_dir / "LeanQbe" / "Keep.setup.json",
            ]
            for p in keep_files:
                p.write_bytes(b"keep")

            # Unknown non-module files (must be skipped, never deleted).
            unk_files = [lib_dir / "LeanQbe" / "note.txt", ir_dir / "misc.bin"]
            for p in unk_files:
                p.write_bytes(b"unk")

            # Stale orphaned artifacts.
            stale_files = [
                lib_dir / "LeanQbe" / "Gone.olean",
                lib_dir / "LeanQbe" / "Gone.olean.private.tmp.42",
                lib_dir / "LeanQbe" / "DeadDir" / "Old.ir",
                ir_dir / "LeanQbe" / "Gone.c",
                ir_dir / "LeanQbe" / "Gone.c.hash",
            ]
            for p in stale_files:
                p.write_bytes(b"stale-data")

            # Untracked-on-disk artifacts.
            untracked_files = [
                lib_dir / "LeanQbe" / "Untracked.olean",
                ir_dir / "LeanQbe" / "Untracked.c",
            ]
            for p in untracked_files:
                p.write_bytes(b"untracked")

            # Symlink escapes (both file and directory symlinks must be ignored).
            (lib_dir / "LeanQbe" / "EscapeFile.olean").symlink_to(out_olean)
            (lib_dir / "EscapeDir").symlink_to(outside)
            (ir_dir / "EscapeIrDir").symlink_to(outside)

            # 1. --keep-untracked preserves untracked-on-disk artifacts.
            r_keep = subprocess.run(
                [sys.executable, "-B", str(SCRIPTS_DIR / "prune_lake_stale.py"),
                 "--root", str(repo), "--dry-run", "--keep-untracked", "--json"],
                capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertEqual(r_keep.returncode, 0, r_keep.stderr)
            d_keep = json.loads(r_keep.stdout)
            self.assertEqual(d_keep["stale_file_count"], len(stale_files))
            self.assertEqual(d_keep["skipped_unknown_count"], 2)

            # 2. Default dry-run includes stale + untracked, ignores symlinks.
            r_dry = subprocess.run(
                [sys.executable, "-B", str(SCRIPTS_DIR / "prune_lake_stale.py"),
                 "--root", str(repo), "--dry-run", "--json"],
                capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertEqual(r_dry.returncode, 0, r_dry.stderr)
            d_dry = json.loads(r_dry.stdout)
            expected_stale = stale_files + untracked_files
            self.assertEqual(d_dry["stale_file_count"], len(expected_stale))
            self.assertEqual(d_dry["scanned_file_count"], len(keep_files) + len(unk_files) + len(expected_stale))
            self.assertEqual(d_dry["skipped_unknown_count"], 2)
            self.assertEqual(d_dry["untracked_on_disk_modules"], ["LeanQbe/Untracked"])
            for p in expected_stale:
                self.assertTrue(p.exists(), f"dry-run must not delete {p}")

            # 3. Apply matches dry-run counts/bytes and removes empty DeadDir without touching symlinks/outside.
            r_app = subprocess.run(
                [sys.executable, "-B", str(SCRIPTS_DIR / "prune_lake_stale.py"),
                 "--root", str(repo), "--apply", "--json"],
                capture_output=True, text=True, timeout=30, check=False,
            )
            self.assertEqual(r_app.returncode, 0, r_app.stderr)
            d_app = json.loads(r_app.stdout)
            self.assertEqual(d_app["deleted_files"], d_dry["stale_file_count"])
            self.assertEqual(d_app["deleted_bytes"], d_dry["stale_bytes"])
            self.assertEqual(d_app["errors"], [])

            for p in expected_stale:
                self.assertFalse(p.exists(), f"stale file should be deleted: {p}")
            self.assertFalse((lib_dir / "LeanQbe" / "DeadDir").exists(), "empty subdir should be pruned")
            for p in keep_files + unk_files:
                self.assertTrue(p.exists(), f"preserved file missing: {p}")
            self.assertTrue(out_olean.exists(), "outside symlink target must NOT be touched")
            self.assertTrue(out_c.exists(), "outside symlink target must NOT be touched")

    def test_validate_build_dir_rejects_protected_subprojects(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            (repo / "bv_decide_qbe" / ".lake" / "build").mkdir(parents=True)
            (repo / "sundance_tactic" / ".lake" / "build").mkdir(parents=True)
            (repo / "native" / ".lake" / "build").mkdir(parents=True)
            with self.assertRaises(ValueError):
                pls.validate_build_dir(repo, str(repo / "bv_decide_qbe" / ".lake" / "build"))
            with self.assertRaises(ValueError):
                pls.validate_build_dir(repo, str(repo / "sundance_tactic" / ".lake" / "build"))
            with self.assertRaises(ValueError):
                pls.validate_build_dir(repo, str(repo / "native" / ".lake" / "build"))


class TestClangResolver(unittest.TestCase):
    """PR-R41-3: shared leanqbe_resolve_clang & leanqbe_clang_extra_flags helpers."""

    def test_resolve_clang_precedence_and_extra_flags(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            home = root / "home"
            repo = root / "repo"
            tc = home / ".elan" / "toolchains" / "leanprover--lean4-nightly---nightly-2026-11-08"
            (tc / "bin").mkdir(parents=True)
            (tc / "include" / "clang").mkdir(parents=True)
            tc_clang = tc / "bin" / "clang"
            tc_clang.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            tc_clang.chmod(0o755)

            repo.mkdir()
            (repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8")

            custom_clang = root / "custom_clang"
            custom_clang.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            custom_clang.chmod(0o755)

            path_dir = root / "path_bin"
            path_dir.mkdir()
            path_clang = path_dir / "clang"
            path_clang.write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            path_clang.chmod(0o755)

            safe_bin = root / "safe_bin"
            safe_bin.mkdir()
            for tool in ("awk", "dirname", "readlink"):
                src = shutil.which(tool)
                if src:
                    (safe_bin / tool).symlink_to(src)

            common_sh = SCRIPTS_DIR / "common.sh"

            # 1. CLANG env overrides PATH and elan toolchain; no extra flags for non-elan binary.
            r1 = _run_bash(
                f'PATH="{path_dir}:{safe_bin}"; source "{common_sh}"; c="$(leanqbe_resolve_clang "{repo}")"; '
                f'flags=($(leanqbe_clang_extra_flags "$c" "{repo}")); '
                'printf "%s|%s\\n" "$c" "${flags[*]}"',
                env={
                    "HOME": str(home),
                    "ELAN_HOME": str(home / ".elan"),
                    "CLANG": str(custom_clang),
                    "LEANQBE_NO_LEAN_PROBE": "1",
                },
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            self.assertEqual(r1.stdout.strip(), f"{custom_clang}|")

            # 2. PATH clang overrides elan toolchain fallback.
            r2 = _run_bash(
                f'PATH="{path_dir}:{safe_bin}"; unset CLANG; source "{common_sh}"; c="$(leanqbe_resolve_clang "{repo}")"; '
                f'flags=($(leanqbe_clang_extra_flags "$c" "{repo}")); '
                'printf "%s|%s\\n" "$c" "${flags[*]}"',
                env={
                    "HOME": str(home),
                    "ELAN_HOME": str(home / ".elan"),
                    "LEANQBE_NO_LEAN_PROBE": "1",
                },
            )
            self.assertEqual(r2.returncode, 0, r2.stderr)
            self.assertEqual(r2.stdout.strip(), f"{path_clang}|")

            # 3. No clang on PATH -> falls back to elan toolchain bin/clang + emits -isystem <tc>/include/clang.
            r3 = _run_bash(
                f'PATH="{safe_bin}"; unset CLANG; source "{common_sh}"; c="$(leanqbe_resolve_clang "{repo}")"; '
                f'flags=($(leanqbe_clang_extra_flags "$c" "{repo}")); '
                'printf "%s|%s\\n" "$c" "${flags[*]}"',
                env={
                    "HOME": str(home),
                    "ELAN_HOME": str(home / ".elan"),
                    "LEANQBE_NO_LEAN_PROBE": "1",
                },
            )
            self.assertEqual(r3.returncode, 0, r3.stderr)
            self.assertEqual(r3.stdout.strip(), f"{tc_clang}|-isystem {tc / 'include' / 'clang'}")

            # 4. Missing everywhere -> fails non-zero loudly.
            r4 = _run_bash(
                f'PATH="{safe_bin}"; unset CLANG; source "{common_sh}"; leanqbe_resolve_clang "{repo}"',
                env={
                    "HOME": str(root / "empty_home"),
                    "ELAN_HOME": str(root / "empty_home" / ".elan"),
                    "LEANQBE_NO_LEAN_PROBE": "1",
                },
            )
            self.assertNotEqual(r4.returncode, 0)
            self.assertIn("no clang found", r4.stderr)

    def test_resolve_cc_cmd_export_wrapper_and_clang_probe(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            home = root / "home"
            repo = root / "repo"
            tc = home / ".elan" / "toolchains" / "leanprover--lean4-nightly---nightly-2026-11-08"
            (tc / "bin").mkdir(parents=True)
            (tc / "include" / "clang").mkdir(parents=True)
            tc_clang = tc / "bin" / "clang"
            tc_clang.write_text("#!/usr/bin/env bash\nprintf 'ARGV:%s\\n' \"$*\"\n", encoding="utf-8")
            tc_clang.chmod(0o755)

            repo.mkdir()
            (repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8")

            custom_cc = root / "custom_cc"
            custom_cc.write_text("#!/usr/bin/env bash\necho CUSTOM\n", encoding="utf-8")
            custom_cc.chmod(0o755)

            safe_bin = root / "safe_bin"
            safe_bin.mkdir()
            for tool in ("awk", "bash", "chmod", "dirname", "ln", "mkdir", "readlink", "rm"):
                src = shutil.which(tool)
                if src:
                    (safe_bin / tool).symlink_to(src)
            gcc_bin = root / "gcc_bin"
            gcc_bin.mkdir()
            fake_gcc = gcc_bin / "gcc"
            fake_gcc.write_text("#!/usr/bin/env bash\necho FAKE_GCC\n", encoding="utf-8")
            fake_gcc.chmod(0o755)

            common_sh = SCRIPTS_DIR / "common.sh"
            base_env = {
                "HOME": str(home),
                "ELAN_HOME": str(home / ".elan"),
                "LEANQBE_NO_LEAN_PROBE": "1",
            }

            # 1. `leanqbe_resolve_cc_cmd` appends `-isystem <tc>/include/clang` on elan clang.
            r1 = _run_bash(
                f'PATH="{safe_bin}"; unset CC CLANG; source "{common_sh}"; '
                f'leanqbe_resolve_cc_cmd CC_CMD "{repo}"; '
                'printf "%s\\n" "${CC_CMD[*]}"',
                env=base_env,
            )
            self.assertEqual(r1.returncode, 0, r1.stderr)
            self.assertEqual(r1.stdout.strip(), f"{tc_clang} -isystem {tc / 'include' / 'clang'}")

            # 2. Explicit `CC` env overrides elan clang and adds no extra flags.
            r2 = _run_bash(
                f'PATH="{safe_bin}"; unset CLANG; source "{common_sh}"; '
                f'leanqbe_resolve_cc_cmd CC_CMD "{repo}"; '
                'printf "%s\\n" "${CC_CMD[*]}"',
                env={**base_env, "CC": str(custom_cc)},
            )
            self.assertEqual(r2.returncode, 0, r2.stderr)
            self.assertEqual(r2.stdout.strip(), str(custom_cc))

            # 3. `--fallback-cc` falls back to `gcc` when clang is missing; strict mode fails.
            no_elan_env = {
                "HOME": str(root / "empty_home"),
                "ELAN_HOME": str(root / "empty_home" / ".elan"),
                "LEANQBE_NO_LEAN_PROBE": "1",
            }
            r3_strict = _run_bash(
                f'PATH="{gcc_bin}:{safe_bin}"; unset CC CLANG; source "{common_sh}"; '
                f'leanqbe_resolve_cc_cmd CC_CMD "{repo}"',
                env=no_elan_env,
            )
            self.assertNotEqual(r3_strict.returncode, 0)
            r3_fb = _run_bash(
                f'PATH="{gcc_bin}:{safe_bin}"; unset CC CLANG; source "{common_sh}"; '
                f'leanqbe_resolve_cc_cmd CC_CMD "{repo}" --fallback-cc; '
                'printf "%s\\n" "${CC_CMD[*]}"',
                env=no_elan_env,
            )
            self.assertEqual(r3_fb.returncode, 0, r3_fb.stderr)
            self.assertEqual(r3_fb.stdout.strip(), str(fake_gcc))

            # 4. `leanqbe_export_cc_with_wrapper` writes an executable wrapper passing `-isystem`.
            wrap_dir = root / "wrap_bin"
            r4 = _run_bash(
                f'PATH="{safe_bin}"; unset CC CLANG; source "{common_sh}"; '
                f'leanqbe_export_cc_with_wrapper "{wrap_dir}" "{repo}"; '
                '"$CC" -std=c99 foo.c',
                env=base_env,
            )
            self.assertEqual(r4.returncode, 0, r4.stderr)
            self.assertTrue((wrap_dir / "clang").is_file())
            self.assertIn(f"ARGV:-isystem {tc / 'include' / 'clang'} -std=c99 foo.c", r4.stdout)

            # 5. `clang_probe.sh` uses `leanqbe_resolve_clang` + `leanqbe_write_clang_wrapper`.
            probe_sh = REPO_ROOT / "test" / "common" / "clang_probe.sh"
            probe_out = root / "probe_out"
            probe_out.mkdir()
            r5 = _run_bash(
                f'PATH="{safe_bin}"; unset CC CLANG; ROOT="{repo}"; '
                f'source "{common_sh}"; source "{probe_sh}"; '
                f'leanqbe_probe_clang "{probe_out}" --wrap-path; '
                'printf "HAS=%s BIN=%s FLAGS=%s\\n" "$HAS_CLANG" "$CLANG_BIN" "${CLANG_STDDEF_FLAGS[*]}"; '
                '"$CLANG_BIN" -c bar.c',
                env=base_env,
            )
            self.assertEqual(r5.returncode, 0, r5.stderr)
            self.assertIn(f"HAS=1 BIN={probe_out / 'bin' / 'clang'} FLAGS=-isystem {tc / 'include' / 'clang'}", r5.stdout)
            self.assertIn(f"ARGV:-isystem {tc / 'include' / 'clang'} -c bar.c", r5.stdout)

            # 6. `clang_probe.sh` without `--wrap-path` exposes CLANG_BIN & CLANG_EXTRA_FLAGS.
            probe_out2 = root / "probe_out2"
            probe_out2.mkdir()
            r6 = _run_bash(
                f'PATH="{safe_bin}"; unset CC CLANG; ROOT="{repo}"; '
                f'source "{common_sh}"; source "{probe_sh}"; '
                f'leanqbe_probe_clang "{probe_out2}"; '
                'printf "BIN=%s EXTRA=%s\\n" "$CLANG_BIN" "${CLANG_EXTRA_FLAGS[*]}"',
                env=base_env,
            )
            self.assertEqual(r6.returncode, 0, r6.stderr)
            self.assertIn(f"BIN={tc_clang} EXTRA=-isystem {tc / 'include' / 'clang'}", r6.stdout)

    def test_clang_callers_use_unified_helpers(self) -> None:
        solvers = (REPO_ROOT / "bench" / "fastinterp" / "solvers.sh").read_text(encoding="utf-8")
        wasm_bench = (REPO_ROOT / "examples" / "wasm_sfi_lz4" / "run_bench.sh").read_text(encoding="utf-8")
        cc_bench = (REPO_ROOT / "bench" / "grind_checkers" / "run_cc_bench.sh").read_text(encoding="utf-8")
        field_bench = (REPO_ROOT / "bench" / "grind_checkers" / "field" / "run_bench.sh").read_text(encoding="utf-8")
        lcnf_bench = (REPO_ROOT / "bench" / "lcnf" / "run_lcnf_vs_lean_bench.sh").read_text(encoding="utf-8")
        root_bench = (REPO_ROOT / "bench" / "run.sh").read_text(encoding="utf-8")
        clang_probe = (REPO_ROOT / "test" / "common" / "clang_probe.sh").read_text(encoding="utf-8")
        native_ci = (REPO_ROOT / "scripts" / "native_ci.sh").read_text(encoding="utf-8")

        self.assertIn("leanqbe_export_cc_with_wrapper", solvers)
        self.assertIn("leanqbe_resolve_cc_cmd", wasm_bench)
        self.assertIn("leanqbe_resolve_cc_cmd", cc_bench)
        self.assertNotRegex(cc_bench, r"(?m)^\s*clang\b")
        self.assertIn("leanqbe_resolve_cc_cmd", field_bench)
        self.assertNotIn("elan which lean", field_bench)
        self.assertIn("leanqbe_resolve_cc_cmd", lcnf_bench)
        self.assertNotIn('CC_BIN="${CC:-clang}"', lcnf_bench)
        self.assertIn("leanqbe_resolve_clang", root_bench)
        self.assertIn("leanqbe_clang_extra_flags_array", root_bench)
        self.assertNotRegex(root_bench, r"\bclang\s+-std=")
        self.assertIn("leanqbe_resolve_clang", clang_probe)
        self.assertIn("leanqbe_clang_extra_flags_array", clang_probe)
        self.assertIn("leanqbe_write_clang_wrapper", clang_probe)
        self.assertNotIn("leanqbe_resolve_toolchain_dir \"$ROOT\"", clang_probe)
        self.assertIn('leanqbe_resolve_cc_cmd CC_CMD "$ROOT" --fallback-cc', native_ci)
        self.assertIn('"${CC_CMD[@]}"', native_ci)
        self.assertNotIn("for cand in cc gcc clang", native_ci)

    def test_bench_scripts_pass_dash_b_to_python3(self) -> None:
        targets = (
            REPO_ROOT / "bench" / "grind_checkers" / "run_linarith_direct_bench.sh",
            REPO_ROOT / "bench" / "run.sh",
            REPO_ROOT / "bench" / "kissat" / "run_devrez.sh",
        )
        for path in targets:
            with self.subTest(script=path.relative_to(REPO_ROOT).as_posix()):
                saw_python3 = False
                for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                    s = raw.strip()
                    if not s or s.startswith("#"):
                        continue
                    if re.search(r"\bpython3\b", s) and "command -v python3" not in s:
                        saw_python3 = True
                        self.assertRegex(
                            s,
                            r"\bpython3\s+-B\b",
                            f"{path.name}:{lineno} invokes python3 without -B: {s}",
                        )
                self.assertTrue(saw_python3, f"expected python3 invocation in {path.name}")


class TestHeavySingleFlight(unittest.TestCase):
    """P0-1: deterministic key, lock acquisition, waiter release, timeout, opt-out."""

    def _make_mini_repo(self, root: Path) -> Path:
        repo = root / "repo"
        (repo / "LeanQbe" / "T" / "Amd64").mkdir(parents=True)
        (repo / "LeanQbe" / "T" / "Examples" / "Kissat" / "Build" / "Amd64").mkdir(parents=True)
        (repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8")
        (repo / "lakefile.toml").write_text('name = "LeanQbe"\n', encoding="utf-8")
        (repo / "LeanQbe" / "T" / "Core.lean").write_text("module\ndef core : Nat := 1\n", encoding="utf-8")
        (repo / "LeanQbe" / "T" / "Amd64" / "AriscaCertWasmFull.lean").write_text(
            "module\nimport LeanQbe.T.Core\ndef cert : Nat := core\n", encoding="utf-8"
        )
        (repo / "LeanQbe" / "T" / "Examples" / "Kissat" / "Build" / "Amd64" / "Full.lean").write_text(
            "module\nimport LeanQbe.T.Core\ndef kissat : Nat := core\n", encoding="utf-8"
        )
        (repo / "Unrelated.lean").write_text("module\ndef u : Nat := 0\n", encoding="utf-8")
        return repo

    def test_deterministic_key_and_target_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._make_mini_repo(Path(td))
            mod = "LeanQbe.T.Amd64.AriscaCertWasmFull"

            # Verify git_blob_id matches `git hash-object`.
            core_p = repo / "LeanQbe" / "T" / "Core.lean"
            expected_blob = subprocess.check_output(
                ["git", "hash-object", str(core_p)], text=True
            ).strip()
            self.assertEqual(hsf.git_blob_id(core_p), expected_blob)

            k1 = hsf.compute_singleflight_key(repo, mod)
            k2 = hsf.compute_singleflight_key(repo, mod)
            self.assertEqual(k1, k2)
            self.assertEqual(len(k1), 24)

            # Editing unrelated file does NOT change key.
            (repo / "Unrelated.lean").write_text("module\ndef u : Nat := 999\n", encoding="utf-8")
            self.assertEqual(hsf.compute_singleflight_key(repo, mod), k1)

            # Editing transitive import changes key.
            core_p.write_text("module\ndef core : Nat := 2\n", encoding="utf-8")
            k3 = hsf.compute_singleflight_key(repo, mod)
            self.assertNotEqual(k3, k1)

            # Editing lean-toolchain changes key.
            (repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-12-01\n", encoding="utf-8")
            k4 = hsf.compute_singleflight_key(repo, mod)
            self.assertNotEqual(k4, k3)

            # Comment/unrelated lake_exe/unrelated lean_lib edits do NOT bust key.
            (repo / "lakefile.toml").write_text(
                'name = "LeanQbe"\n'
                '# comment that must not bust cache\n'
                'defaultTargets = ["UnrelatedExe"]\n'
                '[[lean_lib]]\n'
                'name = "LeanQbeAmd64Core"\n'
                'roots = []\n'
                'globs = ["LeanQbe.T.Amd64.+"]\n'
                '[[lean_lib]]\n'
                'name = "UnrelatedLib"\n'
                'roots = ["Unrelated"]\n'
                '[[lean_exe]]\n'
                'name = "UnrelatedExe"\n'
                'root = "Unrelated"\n',
                encoding="utf-8",
            )
            k_scoped = hsf.compute_singleflight_key(repo, mod)
            (repo / "lakefile.toml").write_text(
                'name = "LeanQbe"\n'
                '# different comment\n'
                'defaultTargets = ["OtherExe"]\n'
                '[[lean_lib]]\n'
                'name = "LeanQbeAmd64Core"\n'
                'roots = []\n'
                'globs = ["LeanQbe.T.Amd64.+"]\n'
                '[[lean_lib]]\n'
                'name = "UnrelatedLib"\n'
                'roots = ["Unrelated"]\n'
                'leanOptions = { linter.all = true }\n'
                '[[lean_exe]]\n'
                'name = "OtherExe"\n'
                'root = "Unrelated"\n',
                encoding="utf-8",
            )
            self.assertEqual(hsf.compute_singleflight_key(repo, mod), k_scoped)

            # Editing owning lib config or package leanOptions DOES change key.
            (repo / "lakefile.toml").write_text(
                'name = "LeanQbe"\n'
                '[leanOptions]\n'
                'warningAsError = true\n'
                '[[lean_lib]]\n'
                'name = "LeanQbeAmd64Core"\n'
                'roots = []\n'
                'globs = ["LeanQbe.T.Amd64.+"]\n',
                encoding="utf-8",
            )
            k5 = hsf.compute_singleflight_key(repo, mod)
            self.assertNotEqual(k5, k_scoped)

            (repo / "lakefile.toml").write_text(
                'name = "LeanQbe"\n'
                '[leanOptions]\n'
                'warningAsError = true\n'
                '[[lean_lib]]\n'
                'name = "LeanQbeAmd64Core"\n'
                'roots = []\n'
                'globs = ["LeanQbe.T.Amd64.+"]\n'
                'precompileLibrary = true\n',
                encoding="utf-8",
            )
            self.assertNotEqual(hsf.compute_singleflight_key(repo, mod), k5)

            # Target detection.
            self.assertEqual(
                hsf.select_heavy_roots(repo, ["LeanQbeAmd64"]),
                [
                    "LeanQbe.T.Examples.Kissat.Build.Amd64.Full",
                    "LeanQbe.T.Amd64.AriscaCertWasmFull",
                ],
            )
            self.assertEqual(hsf.select_heavy_roots(repo, ["LeanQbeCore"]), [])
            self.assertEqual(
                hsf.select_heavy_roots(repo, ["+LeanQbe.T.Amd64.AriscaCertWasmFull:olean"]),
                ["LeanQbe.T.Amd64.AriscaCertWasmFull"],
            )

    def test_holder_builds_once_waiter_blocks_and_releases(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._make_mini_repo(root)
            lock_dir = root / "locks"
            cache_dir = str(root / "fake_cache")
            mod = "LeanQbe.T.Amd64.AriscaCertWasmFull"

            started = threading.Event()
            release_holder = threading.Event()
            build_calls: list[tuple[str, int]] = []

            def holder_build(m: str, _k: str, jobs: int) -> int:
                build_calls.append((m, jobs))
                started.set()
                release_holder.wait(timeout=5.0)
                return 0

            holder_res: list[hsf.SingleFlightResult] = []
            waiter_res: list[hsf.SingleFlightResult] = []

            t_holder = threading.Thread(
                target=lambda: holder_res.append(
                    hsf.run_singleflight_for_root(
                        repo,
                        mod,
                        lock_dir=lock_dir,
                        jobs=6,
                        cache_dir=cache_dir,
                        build_fn=holder_build,
                    )
                )
            )
            t_holder.start()
            self.assertTrue(started.wait(timeout=5.0), "holder did not start build")

            def waiter_build(m: str, _k: str, jobs: int) -> int:
                build_calls.append((f"WAITER:{m}", jobs))
                return 0

            t_waiter = threading.Thread(
                target=lambda: waiter_res.append(
                    hsf.run_singleflight_for_root(
                        repo,
                        mod,
                        lock_dir=lock_dir,
                        wait_timeout=10.0,
                        poll_interval=0.03,
                        jobs=6,
                        cache_dir=cache_dir,
                        build_fn=waiter_build,
                    )
                )
            )
            t_waiter.start()
            time.sleep(0.15)
            self.assertTrue(t_waiter.is_alive(), "waiter should block while holder builds")

            release_holder.set()
            t_holder.join(timeout=5.0)
            t_waiter.join(timeout=5.0)

            self.assertEqual(len(holder_res), 1)
            self.assertEqual(len(waiter_res), 1)
            self.assertEqual(holder_res[0].role, "holder")
            self.assertEqual(holder_res[0].returncode, 0)
            self.assertEqual(waiter_res[0].role, "waited")
            self.assertEqual(waiter_res[0].returncode, 0)
            self.assertEqual(build_calls, [(mod, 6)], "waiter MUST NOT duplicate holder build")

            # Third caller arriving after completion sees warm cache stamp.
            third = hsf.run_singleflight_for_root(
                repo,
                mod,
                lock_dir=lock_dir,
                cache_dir=cache_dir,
                build_fn=waiter_build,
            )
            self.assertEqual(third.role, "cache_warm")
            self.assertEqual(third.returncode, 0)
            self.assertEqual(len(build_calls), 1)

    def test_waiter_timeout_proceeds_gracefully(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._make_mini_repo(root)
            lock_dir = root / "locks"
            lock_dir.mkdir(parents=True)
            mod = "LeanQbe.T.Amd64.AriscaCertWasmFull"
            key = hsf.compute_singleflight_key(repo, mod)
            lock_path = lock_dir / f"leanqbe_sf_{key}.lock"

            # Hold lock externally to simulate a slow holder.
            fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o666)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                t0 = time.monotonic()
                res = hsf.run_singleflight_for_root(
                    repo,
                    mod,
                    lock_dir=lock_dir,
                    wait_timeout=0.25,
                    poll_interval=0.03,
                    cache_dir=str(root / "cache"),
                    build_fn=lambda *_: 99,
                )
                elapsed = time.monotonic() - t0
            finally:
                fcntl.flock(fd, fcntl.LOCK_UN)
                os.close(fd)

            self.assertEqual(res.role, "wait_timeout")
            self.assertEqual(res.returncode, 0, "timeout must proceed gracefully (exit 0)")
            self.assertGreaterEqual(elapsed, 0.2)
            self.assertLess(elapsed, 2.0)

    def test_opt_out_env_var(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._make_mini_repo(root)
            lock_dir = root / "locks"
            mod = "LeanQbe.T.Amd64.AriscaCertWasmFull"

            res = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "heavy_singleflight.py"),
                    "--root",
                    str(repo),
                    "--lock-dir",
                    str(lock_dir),
                    "--roots",
                    mod,
                    "--build-cmd",
                    "false",
                    "--json",
                ],
                env={**os.environ, "LEANQBE_NO_SINGLEFLIGHT": "1"},
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stderr)
            payload = json.loads(res.stdout)
            self.assertEqual(payload["results"][0]["role"], "disabled")
            self.assertFalse(lock_dir.exists(), "disabled mode should not create lock files")

    def test_real_repo_heavy_key_computation(self) -> None:
        res = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPTS_DIR / "heavy_singleflight.py"),
                "--root",
                str(REPO_ROOT),
                "--targets",
                "LeanQbeAmd64",
                "--key-only",
            ],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        lines = [ln.strip() for ln in res.stdout.splitlines() if ln.strip()]
        self.assertGreaterEqual(len(lines), 4)
        for ln in lines:
            mod, key = ln.split()
            self.assertIn(mod, hsf.HEAVY_X64_ROOTS)
            self.assertEqual(len(key), 24)


class TestAdaptiveJobsAndSliceBackstop(unittest.TestCase):
    """P0-4: adaptive -j calculation and leanqbe-builds.slice memory backstop."""

    def _calc_jobs(
        self,
        *,
        nproc: int,
        load1: float,
        mem_avail_mib: int,
        max_jobs: int = 16,
        mem_cap_gib: int = 0,
    ) -> int:
        common_sh = SCRIPTS_DIR / "common.sh"
        res = _run_bash(
            f'source "{common_sh}"; leanqbe_adaptive_jobs "{max_jobs}" "{mem_cap_gib}"',
            env={
                "LEANQBE_TEST_NPROC": str(nproc),
                "LEANQBE_TEST_LOAD1": str(load1),
                "LEANQBE_TEST_MEM_AVAIL_MIB": str(mem_avail_mib),
            },
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        return int(res.stdout.strip())

    def test_adaptive_jobs_respects_32gib_memory_floor_and_idle_cores(self) -> None:
        # Below or at 32 GiB reserve -> MUST clamp to 1 job!
        self.assertEqual(self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=16384), 1)
        self.assertEqual(self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=32768), 1)
        self.assertEqual(self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=36000), 1)

        # 48 GiB avail -> 16 GiB headroom -> 4 jobs (leaves 32 GiB free).
        self.assertEqual(self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=49152), 4)

        # 64 GiB avail -> 32 GiB headroom -> 8 jobs.
        self.assertEqual(self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=65536), 8)

        # Plenty of RAM + plenty of idle cores -> clamped at max_jobs=16.
        self.assertEqual(self._calc_jobs(nproc=128, load1=40.0, mem_avail_mib=150000), 16)

        # Plenty of RAM but heavily loaded CPU (124/128 busy -> 4 idle -> 2 jobs).
        self.assertEqual(self._calc_jobs(nproc=128, load1=124.0, mem_avail_mib=150000), 2)

        # Saturated CPU (load > nproc) -> floor at 1 job.
        self.assertEqual(self._calc_jobs(nproc=128, load1=140.0, mem_avail_mib=150000), 1)

        # Explicit scope memory cap (-m 16G with -j auto -> <= 4 jobs).
        self.assertEqual(
            self._calc_jobs(nproc=128, load1=0.0, mem_avail_mib=150000, mem_cap_gib=16),
            4,
        )

    def test_slice_memory_limits_and_non_systemd_safety(self) -> None:
        common_sh = SCRIPTS_DIR / "common.sh"
        cases = [
            (241767, "180G 200G"),  # 236 GiB host
            (131072, "86G 96G"),    # 128 GiB host
            (65536, "28G 32G"),     # 64 GiB host
            (32768, "21G 24G"),     # 32 GiB host
            (16384, "10G 12G"),     # 16 GiB host
            (4096, "3G 4G"),        # tiny VM
        ]
        for total_mib, expected in cases:
            with self.subTest(total_mib=total_mib):
                res = _run_bash(
                    f'unset LEANQBE_SLICE_MEM_HIGH LEANQBE_SLICE_MEM_MAX; '
                    f'source "{common_sh}"; leanqbe_slice_mem_limits',
                    env={"LEANQBE_TEST_MEM_TOTAL_MIB": str(total_mib)},
                )
                self.assertEqual(res.returncode, 0, res.stderr)
                self.assertEqual(res.stdout.strip(), expected)

        # Non-systemd / CHECK_NO_SCOPE=1 must be a clean exit-0 no-op.
        r_nosd = _run_bash(
            f'source "{common_sh}"; CHECK_NO_SCOPE=1 leanqbe_configure_build_slice leanqbe-builds.slice'
        )
        self.assertEqual(r_nosd.returncode, 0, r_nosd.stderr)

        r_nopath = _run_bash(
            f'source "{common_sh}"; PATH="/nonexistent" leanqbe_configure_build_slice leanqbe-builds.slice'
        )
        self.assertEqual(r_nopath.returncode, 0, r_nopath.stderr)

    def test_build_bounded_auto_and_explicit_jobs(self) -> None:
        # `-j auto -m 16G` caps jobs to 4 even on high-RAM host.
        r_cap = subprocess.run(
            ["bash", str(SCRIPTS_DIR / "build_bounded.sh"), "-j", "auto", "-m", "16G", "--dry-run", "LeanQbeCore"],
            cwd=str(REPO_ROOT),
            env={
                **os.environ,
                "LEANQBE_TEST_NPROC": "128",
                "LEANQBE_TEST_LOAD1": "10.0",
                "LEANQBE_TEST_MEM_AVAIL_MIB": "150000",
            },
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(r_cap.returncode, 0, r_cap.stderr)
        self.assertIn("MemoryMax=16G", r_cap.stdout)
        self.assertIn("LEAN_NUM_THREADS=4", r_cap.stdout)

        # Explicit `-j 3` is 100% respected even under tight simulated MemAvailable.
        r_exp = subprocess.run(
            ["bash", str(SCRIPTS_DIR / "build_bounded.sh"), "-j", "3", "--dry-run", "LeanQbeCore"],
            cwd=str(REPO_ROOT),
            env={
                **os.environ,
                "LEANQBE_TEST_NPROC": "128",
                "LEANQBE_TEST_LOAD1": "120.0",
                "LEANQBE_TEST_MEM_AVAIL_MIB": "16384",
            },
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(r_exp.returncode, 0, r_exp.stderr)
        self.assertIn("LEAN_NUM_THREADS=3", r_exp.stdout)
        self.assertIn("MemoryMax=18G", r_exp.stdout)


class TestWarmMainCache(unittest.TestCase):
    """P0-1: warm_main_cache.sh dry-run, singleton lock, and HEAD-advance loop."""

    def test_singleton_lock_and_head_advance_loop(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "repo"
            wt = root / "warm_wt"
            lock_f = root / "warm.lock"
            seen_log = root / "seen_shas.txt"
            repo.mkdir()
            (repo / "scripts").mkdir()
            for name in ("common.sh", "warm_main_cache.sh"):
                shutil.copy2(SCRIPTS_DIR / name, repo / "scripts" / name)
            (repo / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8")
            (repo / "README.md").write_text("v1\n", encoding="utf-8")
            _git(repo, "init", "-b", "leanqbe/main")
            _git(repo, "config", "user.name", "Test")
            _git(repo, "config", "user.email", "test@example.com")
            _git(repo, "config", "commit.gpgsign", "false")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-m", "v1")
            sha1 = _git(repo, "rev-parse", "HEAD")

            # Create a second commit on a side branch so our build-cmd can advance leanqbe/main.
            _git(repo, "checkout", "-b", "next_head")
            (repo / "README.md").write_text("v2\n", encoding="utf-8")
            _git(repo, "add", "README.md")
            _git(repo, "commit", "-m", "v2")
            sha2 = _git(repo, "rev-parse", "HEAD")
            _git(repo, "checkout", "leanqbe/main")

            # 1. Dry-run succeeds without creating worktree.
            r_dry = subprocess.run(
                [
                    "bash",
                    str(repo / "scripts" / "warm_main_cache.sh"),
                    "--dry-run",
                    "--worktree",
                    str(wt),
                    "--lock",
                    str(lock_f),
                ],
                cwd=str(repo),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(r_dry.returncode, 0, r_dry.stderr)
            self.assertIn(sha1, r_dry.stdout)
            self.assertFalse(wt.exists())

            # 2. If lock is already held, warm_main_cache.sh exits 0 immediately (non-blocking!).
            fd = os.open(str(lock_f), os.O_CREAT | os.O_RDWR, 0o666)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                r_busy = subprocess.run(
                    [
                        "bash",
                        str(repo / "scripts" / "warm_main_cache.sh"),
                        "--worktree",
                        str(wt),
                        "--lock",
                        str(lock_f),
                        "--build-cmd",
                        "exit 99",
                    ],
                    cwd=str(repo),
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
            finally:
                fcntl.flock(fd, fcntl.LOCK_UN)
                os.close(fd)
            self.assertEqual(r_busy.returncode, 0, r_busy.stderr)
            self.assertIn("skipping", r_busy.stdout)

            # 3. Live run with --build-cmd that advances refs/heads/leanqbe/main on sha1 -> loops to sha2!
            build_cmd = (
                f'echo "$WARM_SHA" >> "{seen_log}"; '
                f'if [ "$WARM_SHA" = "{sha1}" ]; then '
                f'git -C "{repo}" update-ref refs/heads/leanqbe/main "{sha2}"; '
                "fi"
            )
            r_loop = subprocess.run(
                [
                    "bash",
                    str(repo / "scripts" / "warm_main_cache.sh"),
                    "--worktree",
                    str(wt),
                    "--lock",
                    str(lock_f),
                    "--build-cmd",
                    build_cmd,
                ],
                cwd=str(repo),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(r_loop.returncode, 0, r_loop.stdout + r_loop.stderr)
            self.assertEqual(
                seen_log.read_text(encoding="utf-8").splitlines(),
                [sha1, sha2],
            )
            _git(repo, "worktree", "remove", "--force", str(wt))


class TestDataPurityWalkPruning(unittest.TestCase):
    """PR-R43-2: pruned os.walk in rules_data_purity skips .lake/.git/native/third_party & symlinks."""

    def test_pruned_walk_skips_excluded_dirs_symlinks_and_preserves_parts_order(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            outside = root / "outside_target"
            (outside / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref").mkdir(parents=True)
            (outside / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref" / "Escaped.lean").write_text(
                "module\n", encoding="utf-8"
            )

            valid_paths = (
                "LeanQbe/T/Examples/Kissat/Ref/Base.lean",
                "LeanQbe/T/Examples/Arisca/Spec/Driver.lean",
                "LeanQbe/T/Examples/Arisca/Spec/Driver/Base.lean",
            )
            for rel in valid_paths:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("module\n", encoding="utf-8")

            # Excluded directories containing matching subtrees must be pruned before descending.
            for skip_dir in (".lake/build", ".git/work", "native", "third_party/pkg"):
                for leaf in (
                    "LeanQbe/T/Examples/Kissat/Ref/Ignored.lean",
                    "LeanQbe/T/Examples/Arisca/Spec/Ignored.lean",
                ):
                    p = root / skip_dir / leaf
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text("module\n", encoding="utf-8")

            # Symlinked dir loop under .lake and symlinked .lean file under Ref/ must be ignored.
            (root / ".lake" / "loop_to_root").symlink_to(root, target_is_directory=True)
            (root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref" / "SymLoop").symlink_to(
                root, target_is_directory=True
            )
            (root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref" / "SymFile.lean").symlink_to(
                outside / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref" / "Escaped.lean"
            )

            visited_dirs: list[str] = []
            orig_walk = os.walk

            def spy_walk(top, *args, **kwargs):
                for dirpath, dirnames, filenames in orig_walk(top, *args, **kwargs):
                    visited_dirs.append(Path(dirpath).name)
                    yield dirpath, dirnames, filenames

            with mock.patch.object(rdp.os, "walk", side_effect=spy_walk):
                refs = rdp.discover_purity_ref_files(root)
                specs = rdp.discover_purity_spec_files(root)

            self.assertEqual(refs, ["LeanQbe/T/Examples/Kissat/Ref/Base.lean"])
            self.assertEqual(
                specs,
                [
                    "LeanQbe/T/Examples/Arisca/Spec/Driver/Base.lean",
                    "LeanQbe/T/Examples/Arisca/Spec/Driver.lean",
                ],
            )
            for forbidden_dir in (".lake", ".git", "native", "third_party"):
                self.assertNotIn(forbidden_dir, visited_dirs)

    def test_pruned_walk_matches_live_repo_purity_files(self) -> None:
        refs = rdp.discover_purity_ref_files(REPO_ROOT)
        specs = rdp.discover_purity_spec_files(REPO_ROOT)
        self.assertIn("LeanQbe/T/Examples/Kissat/Ref/Base.lean", refs)
        self.assertIn("LeanQbe/T/Examples/Bitblast/Spec/HdrRecord.lean", specs)


if __name__ == "__main__":
    unittest.main()
