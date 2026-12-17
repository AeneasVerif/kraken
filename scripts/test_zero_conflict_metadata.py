#!/usr/bin/env python3
"""Unit and git-merge simulation tests for PR-ARCH-2 zero-conflict metadata and hub auto-merge."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import git_ok  # noqa: E402
import c0_layout  # noqa: E402
import check_readme_claims as crc  # noqa: E402
import lean_imports as li  # noqa: E402
import merge_train as mt  # noqa: E402
import rdeps_scope  # noqa: E402
import sync_hubs  # noqa: E402


def _init_git_repo(root: Path) -> None:
    git_ok(root, "init", "-b", "leanqbe/main")
    git_ok(root, "config", "user.name", "Test")
    git_ok(root, "config", "user.email", "test@example.com")
    git_ok(root, "config", "commit.gpgsign", "false")


def _commit_all(root: Path, msg: str) -> str:
    git_ok(root, "add", "-A")
    git_ok(root, "commit", "-m", msg)
    return git_ok(root, "rev-parse", "HEAD").stdout.strip()


class TestZeroConflictMetadata(unittest.TestCase):
    def test_real_repo_split_claims_and_duplicate_id_detection(self) -> None:
        self.assertFalse((REPO_ROOT / "docs/claims_manifest.json").exists())
        self.assertTrue((REPO_ROOT / "docs/claims_meta.json").is_file())
        self.assertTrue((REPO_ROOT / "docs/claims.d").is_dir())

        manifest, files, errs = crc.load_manifest(REPO_ROOT)
        self.assertEqual(errs, [])
        self.assertGreaterEqual(len(manifest["claims"]), 159)
        expected_groups = [
            p for p in (REPO_ROOT / "docs/claims.d").glob("*.json") if not p.name.startswith(".")
        ]
        self.assertGreaterEqual(len(expected_groups), 20)
        self.assertEqual(len(files), 1 + len(expected_groups))  # claims_meta.json + workstream files
        self.assertEqual(
            crc.default_headlines_file_for_path("LeanQbe/Claims/X64/Compiler.lean"),
            "scripts/headlines.d/claims/x64/Compiler.txt",
        )
        self.assertEqual(
            crc.default_headlines_file_for_path("LeanQbe/Claims/Core/Determinism.lean"),
            "scripts/headlines.d/claims/core/Determinism.txt",
        )

        # Duplicate claim IDs across two separate files in docs/claims.d/ must fail.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "docs/claims.d").mkdir(parents=True)
            (root / "docs/claims_meta.json").write_text(
                json.dumps({"schema_version": 2, "readme": "LeanQbe-README.md", "counts": {}}),
                encoding="utf-8",
            )
            claim = {
                "id": "dup_claim_id",
                "workstream": "Alpha",
                "status": "landed",
                "file": "LeanQbe/Claims/Core/A.lean",
                "theorems": ["t1"],
                "layout": "arbitrary_host",
                "level": "Assembly",
                "arch": "core",
                "verdicts": ["ok"],
                "witness": "none",
            }
            (root / "docs/claims.d/alpha.json").write_text(
                json.dumps({"claims": [claim]}), encoding="utf-8"
            )
            (root / "docs/claims.d/beta.json").write_text(
                json.dumps({"claims": [{**claim, "workstream": "Beta"}]}), encoding="utf-8"
            )
            _, _, dup_errs = crc.load_manifest(root)
            self.assertTrue(
                any("duplicate claim id 'dup_claim_id'" in e for e in dup_errs), dup_errs
            )

    def test_write_split_and_export_manifest_roundtrip(self) -> None:
        manifest, _, errs = crc.load_manifest(REPO_ROOT)
        self.assertEqual(errs, [])
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            exported_path = root / "claims_manifest.json"
            proc_exp = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "check_readme_claims.py"),
                    "--root",
                    str(REPO_ROOT),
                    "--export-manifest",
                    str(exported_path),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_exp.returncode, 0, proc_exp.stderr)
            exported_obj = json.loads(exported_path.read_text(encoding="utf-8"))
            self.assertEqual(len(exported_obj["claims"]), len(manifest["claims"]))

            (root / "docs").mkdir()
            shutil.copy2(exported_path, root / "docs/claims_manifest.json")
            proc_split = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SCRIPTS_DIR / "check_readme_claims.py"),
                    "--root",
                    str(root),
                    "--write-split",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_split.returncode, 0, proc_split.stderr)
            (root / "docs/claims_manifest.json").unlink()
            reloaded, _, rerrs = crc.load_manifest(root)
            self.assertEqual(rerrs, [])
            orig_by_id = {c["id"]: crc.resolve_claim_defaults(c) for c in manifest["claims"]}
            reloaded_by_id = {c["id"]: crc.resolve_claim_defaults(c) for c in reloaded["claims"]}
            self.assertEqual(set(orig_by_id), set(reloaded_by_id))
            self.assertEqual(orig_by_id, reloaded_by_id)

    def test_headlines_recursive_loading_and_duplicate_detection(self) -> None:
        for old_mono in ("claims_core.txt", "claims_x64.txt", "claims_arm64.txt"):
            self.assertFalse((REPO_ROOT / "scripts/headlines.d" / old_mono).exists())
        for arch_sub in ("core", "x64", "arm64"):
            self.assertTrue((REPO_ROOT / "scripts/headlines.d/claims" / arch_sub).is_dir())

        self.assertEqual(li.check_headlines_static(REPO_ROOT), [])
        active = li.collect_active_headlines(REPO_ROOT)
        self.assertIn(
            ("LeanQbe.Claims.Core.Compiler", "LeanQbe.Claims.Core.Compiler.compileModule_sound"),
            active,
        )
        self.assertIsNotNone(rdeps_scope.HEADLINES_D_RE.fullmatch("scripts/headlines.d/claims/core/Compiler.txt"))
        self.assertIsNotNone(rdeps_scope.HEADLINES_D_RE.fullmatch("scripts/headlines.d/core.txt"))

        # Recursive duplicate headline detection across per-module .txt files.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            mod_p = root / "LeanQbe/Claims/Core/ModA.lean"
            mod_p.parent.mkdir(parents=True)
            mod_p.write_text("module\ntheorem thm_a : True := trivial\n", encoding="utf-8")
            (root / "scripts/headlines.d/claims/core").mkdir(parents=True)
            (root / "scripts/headlines.d/claims/core/ModA.txt").write_text(
                "LeanQbe.Claims.Core.ModA thm_a\n", encoding="utf-8"
            )
            (root / "scripts/headlines.d/claims/core/ModB.txt").write_text(
                "LeanQbe.Claims.Core.ModA thm_a\n", encoding="utf-8"
            )
            errs = li.check_headlines_static(root)
            self.assertTrue(any("duplicate headline" in e for e in errs), errs)

    def test_c0_scopes_and_legacy_baseline_dir(self) -> None:
        self.assertFalse((REPO_ROOT / "scripts/c0_legacy_baseline.json").exists())
        self.assertTrue((REPO_ROOT / "scripts/c0_legacy_baseline.d").is_dir())
        self.assertTrue((REPO_ROOT / "scripts/c0_scopes.d").is_dir())

        scopes = c0_layout.load_scopes()
        self.assertEqual(len(scopes), 8)
        self.assertEqual(c0_layout.SCOPES, c0_layout.C0_SCOPES)
        self.assertEqual(c0_layout.KISSAT.name, "Kissat")
        self.assertEqual(c0_layout.KISSAT_GF_PUBLIC_SECTION, c0_layout.KISSAT.gf_public_section)

        baseline = c0_layout.load_legacy_baseline(REPO_ROOT / c0_layout.BASELINE_REL_PATH)
        self.assertGreater(len(baseline), 0)
        self.assertLessEqual(len(baseline), 15)
        for k, v in baseline.items():
            self.assertIsInstance(v, int)
            self.assertGreater(v, 0)
            san = c0_layout.sanitize_baseline_path(k)
            self.assertEqual(c0_layout.unsanitize_baseline_filename(san), k)

        # Duplicate scope name must raise ValueError.
        with tempfile.TemporaryDirectory() as td:
            sdir = Path(td)
            base_cfg = {
                "name": "DupScope",
                "root": "LeanQbe/T/Examples/Alpha/",
                "mod_prefix": "LeanQbe.T.Examples.Alpha",
                "src_map": {},
                "legacy_globs": [],
                "legacy_import_re": r"(?:^|\.)Alpha\.Proof(?:\.|$)",
                "legacy_label": "Alpha.Proof.*",
            }
            (sdir / "01_a.json").write_text(json.dumps(base_cfg), encoding="utf-8")
            (sdir / "02_b.json").write_text(
                json.dumps({**base_cfg, "root": "LeanQbe/T/Examples/Beta/"}), encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                c0_layout.load_scopes(sdir)

        # Transition R10 test: base_ref has legacy c0_legacy_baseline.json while HEAD uses .d/.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            legacy_rel = "LeanQbe/T/Examples/Bitblast/Proof/SynthLegacy.lean"
            (root / legacy_rel).parent.mkdir(parents=True)
            (root / legacy_rel).write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            (root / "scripts").mkdir()
            (root / "scripts/c0_legacy_baseline.json").write_text(
                json.dumps({legacy_rel: 2}) + "\n", encoding="utf-8"
            )
            _init_git_repo(root)
            base_sha = _commit_all(root, "base json")

            (root / "scripts/c0_legacy_baseline.json").unlink()
            c0_layout.write_legacy_baseline(root / "scripts/c0_legacy_baseline.d", {legacy_rel: 2})
            _commit_all(root, "migrate to .d")
            self.assertEqual(c0_layout.check_legacy_ratchet({}, base_sha, root), [])

            # Growth in .d without C0-Legacy-Growth trailer must be rejected even across migration.
            c0_layout.write_legacy_baseline(root / "scripts/c0_legacy_baseline.d", {legacy_rel: 3})
            _commit_all(root, "bump without trailer")
            errs = c0_layout.check_legacy_ratchet({}, base_sha, root)
            self.assertTrue(any("C0-Legacy-Growth:" in e for e in errs), errs)

    def test_gitattributes_and_sync_hubs_merge_driver(self) -> None:
        attrs = (REPO_ROOT / ".gitattributes").read_text(encoding="utf-8").splitlines()
        marked = {
            ln.split()[0]
            for ln in attrs
            if ln.strip() and not ln.strip().startswith("#") and ln.strip().endswith("merge=leanqbe-hub")
        }
        self.assertEqual(marked, set(sync_hubs.HUB_PATHS))
        self.assertEqual(len(marked), len(sync_hubs.HUB_PATHS))
        self.assertTrue(
            any(ln.strip() == "scripts/headlines.d/**/*.txt merge=union" for ln in attrs)
        )

        # Pure barrel 3-way set merge: disjoint additions + one deletion.
        base = sync_hubs.render_hub(
            "LeanQbe.T.CoreHub", ["LeanQbe.T.A", "LeanQbe.T.B", "LeanQbe.T.Old"]
        )
        ours = sync_hubs.render_hub(
            "LeanQbe.T.CoreHub", ["LeanQbe.T.A", "LeanQbe.T.B", "LeanQbe.T.FromOurs"]
        )
        theirs = sync_hubs.render_hub(
            "LeanQbe.T.CoreHub",
            ["LeanQbe.T.A", "LeanQbe.T.B", "LeanQbe.T.FromTheirs", "LeanQbe.T.Old"],
        )
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            bp, op, tp = d / "base.lean", d / "ours.lean", d / "theirs.lean"
            bp.write_text(base, encoding="utf-8")
            op.write_text(ours, encoding="utf-8")
            tp.write_text(theirs, encoding="utf-8")
            rc = sync_hubs.main(
                ["--merge-driver", str(bp), str(op), str(tp), "LeanQbe/T/CoreHub.lean"]
            )
            self.assertEqual(rc, 0)
            want = sync_hubs.render_hub(
                "LeanQbe.T.CoreHub",
                ["LeanQbe.T.A", "LeanQbe.T.B", "LeanQbe.T.FromOurs", "LeanQbe.T.FromTheirs"],
            )
            self.assertEqual(op.read_text(encoding="utf-8"), want)

            # Non-barrel declaration edit in hub must NOT silently auto-merge.
            bad_theirs = theirs + "\ndef rogue : Nat := 1\n"
            op.write_text(ours, encoding="utf-8")
            tp.write_text(bad_theirs, encoding="utf-8")
            merged_bad, errs = sync_hubs.merge_barrel_texts(
                base, ours, bad_theirs, rel_path="LeanQbe/T/CoreHub.lean"
            )
            self.assertIsNone(merged_bad)
            self.assertTrue(any("non-barrel" in e for e in errs), errs)

    def test_merge_train_pure_barrel_hub_conflict_normalization(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            (repo / "scripts").mkdir()
            for name in ("sync_hubs.py", "_lean_lexer.py", "lean_imports.py"):
                shutil.copy2(SCRIPTS_DIR / name, repo / "scripts" / name)
            (repo / "scripts/check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            (repo / "scripts/preflight.sh").write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            (repo / "scripts/fast_land.sh").write_text("#!/usr/bin/env bash\nexit 0\n", encoding="utf-8")
            (repo / "scripts/fast_land.sh").chmod(0o755)
            (repo / "lakefile.toml").write_text(
                "\n".join(f'[[lean_lib]]\nname = "{lib}"' for lib in sync_hubs.ROOT_LIBS) + "\n",
                encoding="utf-8",
            )
            # Minimal valid barrel files + one non-hub file.
            for hub in sync_hubs.ALL_HUBS:
                p = repo / li.mod_to_rel_path(hub)
                p.parent.mkdir(parents=True, exist_ok=True)
                imps = list(sync_hubs.SUBSYSTEM_HUBS) if hub == "LeanQbe" else (
                    ["LeanQbe.T.CoreHub"] if hub in ("LeanQbeAmd64", "LeanQbeArm64") else []
                )
                p.write_text(sync_hubs.render_hub(hub, imps), encoding="utf-8")
            (repo / "LeanQbe/T/SharedBase.lean").parent.mkdir(parents=True, exist_ok=True)
            (repo / "LeanQbe/T/SharedBase.lean").write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            _init_git_repo(repo)
            sync_hubs.run_write(repo)
            base_sha = _commit_all(repo, "base")

            # Branch 1 adds LeanQbe/T/Alpha.lean and updates CoreHub (disjoint file, conflicting hub!).
            git_ok(repo, "checkout", "-b", "br-alpha", base_sha)
            (repo / "LeanQbe/T/Alpha.lean").write_text("module\ndef alpha : Nat := 1\n", encoding="utf-8")
            sync_hubs.run_write(repo)
            _commit_all(repo, "add Alpha")

            # Branch 2 adds LeanQbe/T/Beta.lean and updates CoreHub (same adjacent lines -> raw git conflicts!).
            git_ok(repo, "checkout", "-b", "br-beta", base_sha)
            (repo / "LeanQbe/T/Beta.lean").write_text("module\ndef beta : Nat := 2\n", encoding="utf-8")
            sync_hubs.run_write(repo)
            _commit_all(repo, "add Beta")

            # Branch 3 has a real conflict on SharedBase.lean (must still be ejected!).
            git_ok(repo, "checkout", "-b", "br-real-conflict", base_sha)
            (repo / "LeanQbe/T/SharedBase.lean").write_text("module\ndef x : Nat := 999\n", encoding="utf-8")
            _commit_all(repo, "edit SharedBase 1")
            git_ok(repo, "checkout", "leanqbe/main")
            (repo / "LeanQbe/T/SharedBase.lean").write_text("module\ndef x : Nat := 2\n", encoding="utf-8")
            _commit_all(repo, "edit SharedBase 2")

            wt = root / "staging-wt"
            with mock.patch.object(
                mt,
                "execute_lake_build",
                return_value={"status": "pass", "targets": []},
            ):
                rep = mt.run_merge_train(
                    repo,
                    ["br-alpha", "br-beta", "br-real-conflict"],
                    base_ref="leanqbe/main",
                    worktree=wt,
                    dry_run=False,
                    execute=True,
                    fast_land_skip_tests=True,
                    lane="auto",
                )
            self.assertTrue(rep["ok"], rep)
            self.assertEqual(sorted(c["branch"] for c in rep["accepted"]), ["br-alpha", "br-beta"])
            self.assertEqual([e["branch"] for e in rep["ejected"]], ["br-real-conflict"])
            self.assertEqual(rep["ejected"][0]["reason"], "merge_conflict_with_base")

            # Landed HEAD on leanqbe/main must have BOTH Alpha and Beta in CoreHub.lean!
            git_ok(repo, "checkout", "--force", "leanqbe/main")
            core_hub_txt = (repo / "LeanQbe/T/CoreHub.lean").read_text(encoding="utf-8")
            self.assertIn("public import LeanQbe.T.Alpha", core_hub_txt)
            self.assertIn("public import LeanQbe.T.Beta", core_hub_txt)
            self.assertEqual(sync_hubs.run_check(repo, strict=True), 0)
            git_ok(repo, "worktree", "remove", "--force", str(wt))

    def test_simulated_parallel_branches_merge_with_zero_conflicts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            shutil.copy2(REPO_ROOT / ".gitattributes", repo / ".gitattributes")
            (repo / "scripts").mkdir()
            for name in ("sync_hubs.py", "_lean_lexer.py", "lean_imports.py", "setup_git_merge_drivers.sh"):
                shutil.copy2(SCRIPTS_DIR / name, repo / "scripts" / name)
            (repo / "docs/claims.d").mkdir(parents=True)
            (repo / "docs/claims_meta.json").write_text(
                json.dumps({"schema_version": 2, "readme": "LeanQbe-README.md", "counts": {}}),
                encoding="utf-8",
            )
            (repo / "docs/claims.d/base.json").write_text('{"claims": []}\n', encoding="utf-8")
            (repo / "scripts/headlines.d/claims/core").mkdir(parents=True)
            (repo / "scripts/headlines.d/claims/core/Base.txt").write_text(
                "LeanQbe.Claims.Core.Base thm_base\n", encoding="utf-8"
            )
            shutil.copytree(SCRIPTS_DIR / "c0_scopes.d", repo / "scripts/c0_scopes.d")
            (repo / "scripts/c0_legacy_baseline.d").mkdir(parents=True)
            (repo / "LeanQbe/T/CoreHub.lean").parent.mkdir(parents=True)
            (repo / "LeanQbe/T/CoreHub.lean").write_text(
                sync_hubs.render_hub("LeanQbe.T.CoreHub", ["LeanQbe.T.Base"]),
                encoding="utf-8",
            )
            _init_git_repo(repo)
            base_sha = _commit_all(repo, "base metadata and hubs")

            # Install custom merge driver cleanly in repo.
            setup = subprocess.run(
                ["bash", str(repo / "scripts/setup_git_merge_drivers.sh"), "--root", str(repo)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(setup.returncode, 0, setup.stderr)
            chk = subprocess.run(
                ["bash", str(repo / "scripts/setup_git_merge_drivers.sh"), "--root", str(repo), "--check"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(chk.returncode, 0, chk.stderr)

            # Worker A branch.
            git_ok(repo, "checkout", "-b", "feat-alpha", base_sha)
            (repo / "docs/claims.d/alpha.json").write_text('{"claims": [{"id": "alpha"}]}\n', encoding="utf-8")
            (repo / "scripts/headlines.d/claims/core/Alpha.txt").write_text(
                "LeanQbe.Claims.Core.Alpha thm_alpha\n", encoding="utf-8"
            )
            (repo / "scripts/c0_scopes.d/grind_alpha.json").write_text(
                json.dumps({"name": "GrindAlpha"}), encoding="utf-8"
            )
            (repo / "scripts/c0_legacy_baseline.d").mkdir(parents=True, exist_ok=True)
            (repo / "scripts/c0_legacy_baseline.d/LeanQbe__T__AlphaProof.lean.txt").write_text(
                "42\n", encoding="utf-8"
            )
            (repo / "LeanQbe/T/CoreHub.lean").write_text(
                sync_hubs.render_hub("LeanQbe.T.CoreHub", ["LeanQbe.T.Alpha", "LeanQbe.T.Base"]),
                encoding="utf-8",
            )
            _commit_all(repo, "worker alpha")

            # Worker B branch.
            git_ok(repo, "checkout", "-b", "feat-beta", base_sha)
            (repo / "docs/claims.d/beta.json").write_text('{"claims": [{"id": "beta"}]}\n', encoding="utf-8")
            (repo / "scripts/headlines.d/claims/core/Beta.txt").write_text(
                "LeanQbe.Claims.Core.Beta thm_beta\n", encoding="utf-8"
            )
            (repo / "scripts/c0_scopes.d/grind_beta.json").write_text(
                json.dumps({"name": "GrindBeta"}), encoding="utf-8"
            )
            (repo / "scripts/c0_legacy_baseline.d").mkdir(parents=True, exist_ok=True)
            (repo / "scripts/c0_legacy_baseline.d/LeanQbe__T__BetaProof.lean.txt").write_text(
                "17\n", encoding="utf-8"
            )
            (repo / "LeanQbe/T/CoreHub.lean").write_text(
                sync_hubs.render_hub("LeanQbe.T.CoreHub", ["LeanQbe.T.Base", "LeanQbe.T.Beta"]),
                encoding="utf-8",
            )
            _commit_all(repo, "worker beta")

            # Merge both onto leanqbe/main with 0 conflicts.
            git_ok(repo, "checkout", "leanqbe/main")
            m1 = git_ok(repo, "merge", "--no-edit", "feat-alpha", check=False)
            self.assertEqual(m1.returncode, 0, m1.stdout + m1.stderr)
            m2 = git_ok(repo, "merge", "--no-edit", "feat-beta", check=False)
            self.assertEqual(m2.returncode, 0, m2.stdout + m2.stderr)
            self.assertEqual(git_ok(repo, "diff", "--name-only", "--diff-filter=U").stdout.strip(), "")

            for expected in (
                "docs/claims.d/alpha.json",
                "docs/claims.d/beta.json",
                "scripts/headlines.d/claims/core/Alpha.txt",
                "scripts/headlines.d/claims/core/Beta.txt",
                "scripts/c0_scopes.d/grind_alpha.json",
                "scripts/c0_scopes.d/grind_beta.json",
                "scripts/c0_legacy_baseline.d/LeanQbe__T__AlphaProof.lean.txt",
                "scripts/c0_legacy_baseline.d/LeanQbe__T__BetaProof.lean.txt",
            ):
                self.assertTrue((repo / expected).is_file(), f"missing {expected}")
            merged_hub = (repo / "LeanQbe/T/CoreHub.lean").read_text(encoding="utf-8")
            self.assertEqual(
                merged_hub,
                sync_hubs.render_hub(
                    "LeanQbe.T.CoreHub",
                    ["LeanQbe.T.Alpha", "LeanQbe.T.Base", "LeanQbe.T.Beta"],
                ),
            )

    def test_lakefile_dir_globs_sync_hubs_validation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            root_libs = "\n".join(
                f'[[lean_lib]]\nname = "{lib}"\n'
                for lib in sync_hubs.ROOT_LIBS
            )
            (repo / "lakefile.toml").write_text(
                root_libs
                + '[[lean_lib]]\nname = "LeanQbeAmd64Core"\nroots = []\n'
                + 'globs = ["LeanQbe.T.Amd64.AsmV2.+", "LeanQbe.T.Amd64.Base"]\n',
                encoding="utf-8",
            )
            tracked = {
                "LeanQbe.T.Amd64.AsmV2.Codec": repo / "LeanQbe/T/Amd64/AsmV2/Codec.lean",
                "LeanQbe.T.Amd64.AsmV2.NewMod": repo / "LeanQbe/T/Amd64/AsmV2/NewMod.lean",
                "LeanQbe.T.Amd64.Base": repo / "LeanQbe/T/Amd64/Base.lean",
                "LeanQbe.T.Amd64.KissatMain": repo / "LeanQbe/T/Amd64/KissatMain.lean",
            }
            self.assertEqual(sync_hubs.verify_lakefile(repo, tracked), [])

            # Wildcard matching an excluded Kissat/cert file fails closed.
            (repo / "lakefile.toml").write_text(
                root_libs
                + '[[lean_lib]]\nname = "LeanQbeAmd64Core"\nroots = []\n'
                + 'globs = ["LeanQbe.T.Amd64.AsmV2.+", "LeanQbe.T.Amd64.Examples.+", "LeanQbe.T.Amd64.Base"]\n',
                encoding="utf-8",
            )
            bad_tracked = {
                **tracked,
                "LeanQbe.T.Amd64.Examples.NativeAriscaCheck": (
                    repo / "LeanQbe/T/Amd64/Examples/NativeAriscaCheck.lean"
                ),
            }
            errs = sync_hubs.verify_lakefile(repo, bad_tracked)
            self.assertTrue(any("matched excluded" in e for e in errs), errs)

            (repo / "lakefile.toml").write_text(
                root_libs
                + '[[lean_lib]]\nname = "LeanQbeAmd64Core"\nroots = []\n'
                + 'globs = ["LeanQbe.T.Amd64.Missing.+", "LeanQbe.T.Amd64.Base"]\n',
                encoding="utf-8",
            )
            errs2 = sync_hubs.verify_lakefile(repo, tracked)
            self.assertTrue(any("missing module(s)" in e for e in errs2), errs2)
            self.assertTrue(any("match no modules" in e for e in errs2), errs2)


if __name__ == "__main__":
    unittest.main()
