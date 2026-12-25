#!/usr/bin/env python3
"""Unit & smoke tests for P0-1/P0-2/P0-4/P0-5/P1-1/P2-1/P2-2 infrastructure scripts."""

from __future__ import annotations

import collections
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import _common  # noqa: E402
from _common import git_ok  # noqa: E402
import lean_imports as li  # noqa: E402
import rdeps_scope as rs  # noqa: E402
import select_tests as st  # noqa: E402
import sync_hubs as sh  # noqa: E402


_FAST_GIT_ENV: dict[str, str] = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_AUTHOR_NAME": "Test",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_EMAIL": "test@example.com",
}

_ORIG_LIST_LEAN_FILES = li.list_lean_files
_ORIG_PARSE_IMPORTS = li.parse_imports
_ORIG_COLLECT_LEAN_RDEPS = li.collect_lean_rdeps
_ORIG_LIST_TRACKED_MODS = sh.list_tracked_lean_modules
_REPO_LEAN_FILES_CACHE: dict[tuple[object, ...], list[Path]] = {}
_REPO_IMPORTS_CACHE: dict[str, tuple[bool, list[li.ImportStmt]]] = {}
_REPO_TRACKED_MODS_CACHE: dict[str, Path] | None = None
_REPO_LAKE_GRAPH_CACHE: dict[
    frozenset[str], tuple[dict[str, list[tuple[str, li.ImportStmt]]], dict[str, bool]]
] = {}
_REPO_ROOT_PFX = str(REPO_ROOT) + "/"


def _cached_list_lean_files(
    root: Path, *paths: str, include_untracked: bool = True, excludes: tuple[str, ...] = ()
) -> list[Path]:
    if root == REPO_ROOT or root.resolve() == REPO_ROOT:
        key = (paths, include_untracked, excludes)
        cached = _REPO_LEAN_FILES_CACHE.get(key)
        if cached is not None:
            return list(cached)
        res = _ORIG_LIST_LEAN_FILES(
            root, *paths, include_untracked=include_untracked, excludes=excludes
        )
        _REPO_LEAN_FILES_CACHE[key] = res
        return list(res)
    return _ORIG_LIST_LEAN_FILES(
        root, *paths, include_untracked=include_untracked, excludes=excludes
    )


def _cached_parse_imports(path: Path) -> tuple[bool, list[li.ImportStmt]]:
    p_str = str(path)
    if p_str.startswith(_REPO_ROOT_PFX):
        cached = _REPO_IMPORTS_CACHE.get(p_str)
        if cached is not None:
            return cached
        res = _ORIG_PARSE_IMPORTS(path)
        _REPO_IMPORTS_CACHE[p_str] = res
        return res
    return _ORIG_PARSE_IMPORTS(path)


def _cached_collect_lean_rdeps(
    root: Path,
    seeds: object,
    *,
    lean_rel_paths: object = None,
    read_imports_fn: object = None,
    barrels: object = li.BARRELS,
    max_rdeps: int | None = None,
    trace_mode: str = "graph",
    edit_kind: str = "olean",
    seed_edit_kinds: object = None,
) -> list[str] | None:
    if (
        (root == REPO_ROOT or root.resolve() == REPO_ROOT)
        and lean_rel_paths is None
        and read_imports_fn is None
        and trace_mode == "lake"
    ):
        seed_set = set(seeds)  # type: ignore[arg-type]
        if not seed_set:
            return []
        if max_rdeps is not None and len(seed_set) > max_rdeps:
            return None
        bset = frozenset(barrels)  # type: ignore[arg-type]
        graph = _REPO_LAKE_GRAPH_CACHE.get(bset)
        if graph is None:
            rev_imports: dict[str, list[tuple[str, li.ImportStmt]]] = collections.defaultdict(list)
            is_module_map: dict[str, bool] = {}
            for raw_rel in _cached_list_lean_files(REPO_ROOT):
                rel = raw_rel if isinstance(raw_rel, Path) else Path(raw_rel)
                if li.is_kraken_path(rel) or li.is_standalone_non_lake_path(rel):
                    continue
                mod = li.rel_path_to_mod(rel)
                if mod in bset:
                    continue
                full = REPO_ROOT / rel
                if not full.is_file():
                    continue
                uses_mod, stmts = _cached_parse_imports(full)
                is_module_map[mod] = uses_mod
                for imp in stmts:
                    if imp.module not in bset:
                        rev_imports[imp.module].append((mod, imp))
            graph = (dict(rev_imports), is_module_map)
            _REPO_LAKE_GRAPH_CACHE[bset] = graph
        return li.lake_trace_rdeps(
            seed_set,
            graph[0],
            graph[1],
            edit_kind=edit_kind,
            seed_edit_kinds=seed_edit_kinds,  # type: ignore[arg-type]
            max_rdeps=max_rdeps,
        )
    return _ORIG_COLLECT_LEAN_RDEPS(
        root,
        seeds,  # type: ignore[arg-type]
        lean_rel_paths=lean_rel_paths,  # type: ignore[arg-type]
        read_imports_fn=read_imports_fn,  # type: ignore[arg-type]
        barrels=barrels,  # type: ignore[arg-type]
        max_rdeps=max_rdeps,
        trace_mode=trace_mode,
        edit_kind=edit_kind,
        seed_edit_kinds=seed_edit_kinds,  # type: ignore[arg-type]
    )


def _cached_list_tracked_lean_modules(root: Path) -> dict[str, Path]:
    global _REPO_TRACKED_MODS_CACHE
    if root == REPO_ROOT or root.resolve() == REPO_ROOT:
        if _REPO_TRACKED_MODS_CACHE is None:
            _REPO_TRACKED_MODS_CACHE = _ORIG_LIST_TRACKED_MODS(REPO_ROOT)
        return dict(_REPO_TRACKED_MODS_CACHE)
    return _ORIG_LIST_TRACKED_MODS(root)


def _install_repo_import_cache(cls: type[unittest.TestCase]) -> None:
    patches = (
        mock.patch.object(li, "list_lean_files", _cached_list_lean_files),
        mock.patch.object(li, "parse_imports", _cached_parse_imports),
        mock.patch.object(li, "collect_lean_rdeps", _cached_collect_lean_rdeps),
        mock.patch.object(rs, "collect_lean_rdeps", _cached_collect_lean_rdeps),
        mock.patch.object(sh, "list_tracked_lean_modules", _cached_list_tracked_lean_modules),
    )
    for p in patches:
        p.start()
        cls.addClassCleanup(p.stop)


class TestHubIsolationAndNoLegacy(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _install_repo_import_cache(cls)
    def test_no_legacy_libs_or_imports(self) -> None:
        self.assertEqual(len(sh.ALL_HUBS), 17)
        for hub in sh.ALL_HUBS:
            self.assertNotIn("Legacy", hub)
        self.assertFalse((REPO_ROOT / "LeanQbeLegacyTest").exists())
        self.assertFalse((REPO_ROOT / "LeanQbeLegacyAmd64.lean").exists())
        self.assertFalse((REPO_ROOT / "LeanQbeLegacyArm64.lean").exists())

        for p in sorted((REPO_ROOT / "LeanQbeTest").rglob("*.lean")):
            _, imps = li.parse_imports(p)
            for imp in imps:
                self.assertFalse(
                    imp.module.startswith("LeanQbeLegacy"),
                    f"{p} imports retired {imp.module}",
                )


class TestRdepsScope(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _install_repo_import_cache(cls)

    def test_leaf_test_module_small_rdeps(self) -> None:
        mods = rs.compute_rdeps(REPO_ROOT, ["LeanQbeTest/T/Amd64FrameTest.lean"])
        self.assertEqual(mods, ["LeanQbeTest.T.Amd64FrameTest"])

    def test_barrel_skipped_on_leaf_edit(self) -> None:
        mods = rs.compute_rdeps(
            REPO_ROOT,
            [
                "LeanQbe/T/Examples/Kissat/DimacsLemmas.lean",
                "LeanQbe/T/Examples/Kissat/BaseHub.lean",
            ],
        )
        self.assertIsNotNone(mods)
        assert mods is not None
        self.assertIn("LeanQbe.T.Examples.Kissat.DimacsLemmas", mods)
        self.assertNotIn("LeanQbe.T.Examples.Kissat.BaseHub", mods)
        self.assertLess(len(mods), 120)

    def test_fail_closed_cases(self) -> None:
        # Empty list
        self.assertIsNone(rs.compute_rdeps(REPO_ROOT, []))
        # Deletion / missing file
        self.assertIsNone(rs.compute_rdeps(REPO_ROOT, ["LeanQbe/T/DoesNotExist.lean"]))
        # Toolchain / gate files
        for f in (
            "lakefile.toml",
            "lean-toolchain",
            "lake-manifest.json",
            "scripts/check.sh",
            "scripts/AuditAxioms.lean",
        ):
            self.assertIsNone(rs.compute_rdeps(REPO_ROOT, [f]), f)
        # Barrel-only edit -> no non-barrel seeds -> fail closed
        self.assertIsNone(rs.compute_rdeps(REPO_ROOT, ["LeanQbe.lean"]))
        # Widely imported core file exceeds max_rdeps
        self.assertIsNone(rs.compute_rdeps(REPO_ROOT, ["LeanQbe/T/IL.lean"], max_rdeps=250))
        # Standalone native/ & attest/ packages must fail closed so full/bridge tests run
        self.assertIsNone(rs.compute_rdeps(REPO_ROOT, ["native/Test/VerifiedKernelTest.lean"]))

    def test_exe_root_mapping(self) -> None:
        tgts = rs.modules_to_lake_targets(["Main", "MainArm64", "LeanQbeTest.T.Smoke"])
        self.assertEqual(tgts, ["LeanQbeTest.T.Smoke", "leanqbe", "leanqbe-arm64"])


class TestSelectTests(unittest.TestCase):
    def test_proof_doc_script_barrel_zero_suites(self) -> None:
        self.assertEqual(
            st.select_suites(
                [
                    "LeanQbe-README.md",
                    "docs/design.md",
                    "img/kissat_dual_arch_survival.svg",
                    "scripts/check.sh",
                    "scripts/headlines.d/core.txt",
                    "LeanQbe.lean",
                    "LeanQbeAmd64.lean",
                    "LeanQbe/T/Examples/Kissat/Proof/Dimacs/Cert.lean",
                    "LeanQbe/T/Examples/Kissat/Proofs/Watch/wp.lean",
                    "LeanQbe/T/OptLemmas.lean",
                    "LeanQbe/T/Amd64/KissatPlainMode.lean",
                    "LeanQbeTest/T/Smoke.lean",
                    "LeanQbeTest/T/KissatC0Test.lean",
                ]
            ),
            [],
        )

    def test_subsystem_routing(self) -> None:
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Frontend/C0/Lower.lean"]),
            ["./test/c0/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/LeanLCNF/Lower.lean"]),
            ["./test/lcnf/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Bootstrap0/Emit.lean"]),
            ["./test/bootstrap0/run_stage_c_native.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Kissat/Src/Full.lean"]),
            ["python3 -B ./bench/kissat/check_fidelity_sentinels.py --tier1 --asan-smoke"],
        )
        self.assertEqual(
            st.select_suites(["bench/kissat/work_sizing.h"]),
            ["python3 -B ./bench/kissat/check_fidelity_sentinels.py --tier1 --asan-smoke"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Kissat/Dimacs.lean"]),
            ["./test/kissat/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/PrintCpp.lean"]),
            ["./test/cpp/run.sh", "./test/t_lrat/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/PrintQbe.lean"]),
            ["./test/t_qbe/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/LratBytes.lean"]),
            ["./test/t_lrat/run.sh", "./tools/lrat/test_lrat_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["tools/lrat/lrat_check.rs"]),
            ["./test/t_lrat/run.sh", "./tools/lrat/test_lrat_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Cec/Src/Driver.lean"]),
            ["./test/cec/run_smoke.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Wasm/Lower.lean"]),
            ["python3 -B ./test/wasm_spec/run_wast_diff.py"],
        )
        self.assertEqual(
            st.select_suites(["test/wasm_spec/run_wast_diff.py"]),
            ["python3 -B ./test/wasm_spec/run_wast_diff.py"],
        )
        self.assertEqual(
            st.select_suites(["test/binary_layout/run_arisca_full.sh"]),
            ["./test/binary_layout/run_arisca_full.sh"],
        )
        self.assertEqual(
            st.select_suites(["test/asm_elf64/verify_x64_m0.py"]),
            ["python3 -B ./test/asm_elf64/verify_x64_m0.py"],
        )
        self.assertEqual(
            st.select_suites(["test/asm_elf64/verify_arm64_m0.py"]),
            ["python3 -B ./test/asm_elf64/verify_arm64_m0.py"],
        )
        self.assertEqual(
            st.select_suites(["native/LeanQbeNative.lean"]),
            ["./native/check.sh"],
        )
        self.assertEqual(
            st.select_suites(["tier1/Tier1/PostKit.lean"]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["scripts/tier1_check.sh"]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["scripts/headlines.d/tier1/tier1_core.txt"]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["scripts/headlines.d/tier1/README.md"]),
            [],
        )
        self.assertEqual(
            st.select_suites(["bv_decide_qbe/BvDecideQbe/Prover.lean"]),
            ["./bv_decide_qbe/scripts/check.sh"],
        )
        self.assertEqual(
            st.select_suites(["tools/cec/test_cec_pair_tools.sh"]),
            ["./tools/cec/test_cec_pair_tools.sh"],
        )
        self.assertEqual(
            st.select_suites(["examples/native_cec/Main.lean"]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["tier1/Examples/NativeCec/CecCore.lean"]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Sundance/Src/DtQuant.lean"]),
            ["./scripts/tier1_check.sh --suite sundance"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Cpc/Wire/DtWire.lean"]),
            ["./scripts/tier1_check.sh --suite sundance"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Amd64/Examples/NativeCheckCoreExt.lean"]),
            ["./scripts/tier1_check.sh --suite sundance"],
        )
        self.assertEqual(
            st.select_suites([
                "LeanQbe/T/Examples/Sundance/Src/DtQuant.lean",
                "tier1/Tier1/PostKit.lean",
            ]),
            ["./scripts/tier1_check.sh"],
        )
        self.assertIn("./scripts/tier1_check.sh", st.select_suites(["lean-toolchain"]))
        self.assertEqual(
            st.select_suites(["examples/collatz_onefile/CollatzOneFile.lean"]),
            ["./scripts/native_ci.sh"],
        )
        # Runtime test generators in LeanQbeTest/ must not be silently skipped.
        self.assertEqual(
            st.select_suites(["LeanQbeTest/T/C0Test.lean"]),
            ["./test/c0/run.sh"],
        )
        # /Build/ and *Bridge0.lean must not be treated as proof-only.
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Cec/Build/Amd64/Core.lean"]),
            ["./test/cec/run_smoke.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Examples/Cec/Src/ArtBridge.lean"]),
            ["./test/cec/run_smoke.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Amd64/Bignum.lean"]),
            ["./test/t_bignum/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Arm64/ChaCha.lean"]),
            ["./test/t_chacha/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Amd64/Frame.lean"]),
            ["./test/run.sh", "./test/kissat/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/Arm64/Frame.lean"]),
            ["./test/arm64/run.sh", "./test/kissat/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["test/binary_layout/run.sh"]),
            ["./test/binary_layout/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["test/kraken_isa/x64/tier1.py"]),
            ["./test/kraken_isa/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["test/kissat/test_cli_solver.sh"]),
            ["./test/kissat/test_cli_solver.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/BinaryLayout.lean"]),
            ["./test/binary_layout/run.sh"],
        )
        self.assertEqual(
            st.select_suites(["LeanQbe/T/IL.lean"]),
            ["./test/run.sh", "./test/arm64/run.sh", "./test/kissat/run.sh"],
        )


def _current_branch(repo: Path) -> str | None:
    res = git_ok(repo, "symbolic-ref", "--short", "HEAD", check=False)
    if res.returncode != 0:
        return None
    return res.stdout.strip() or None


def _run_fast_land_dry_run(
    script: Path,
    staging: Path,
    target: str,
    *,
    cwd: Path,
    land_branch: str | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if land_branch is None:
        env.pop("LAND_BRANCH", None)
    else:
        env["LAND_BRANCH"] = land_branch
    return subprocess.run(
        ["bash", str(script), "--dry-run", str(staging), target],
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )


class TestCheckAndFastLandSmoke(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        env_patch = mock.patch.dict(os.environ, _FAST_GIT_ENV)
        env_patch.start()
        cls.addClassCleanup(env_patch.stop)

    def test_check_classify_stdin(self) -> None:
        def classify(lines: list[str]) -> str:
            res = subprocess.run(
                ["bash", str(SCRIPTS_DIR / "check.sh"), "--classify-stdin"],
                input="\n".join(lines) + "\n",
                capture_output=True,
                text=True,
                check=True,
                timeout=30,
            )
            return res.stdout.strip()

        self.assertEqual(
            classify(["scripts/preflight.sh", "scripts/select_tests.py", "img/kissat_dual_arch_survival.svg"]),
            "class0",
        )
        self.assertEqual(classify(["scripts/check.sh"]), "full")
        self.assertEqual(classify(["scripts/AuditAxioms.lean"]), "full")
        self.assertEqual(classify(["LeanQbe/T/Amd64/Frame.lean"]), "x64")
        self.assertEqual(classify(["LeanQbe/T/Arm64/Frame.lean"]), "arm64")

    def test_fast_land_dry_run_branch_override(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            cur = _current_branch(REPO_ROOT)
            dirty = bool(git_ok(REPO_ROOT, "status", "--porcelain").stdout.strip())
            head_sha = git_ok(REPO_ROOT, "rev-parse", "HEAD").stdout.strip()
            main_res = git_ok(
                REPO_ROOT, "rev-parse", "--verify", "refs/heads/leanqbe/main^{commit}", check=False
            )
            main_sha = main_res.stdout.strip() if main_res.returncode == 0 else None

            if cur is not None:
                land_branch = cur
            elif main_sha == head_sha:
                land_branch = "leanqbe/main"
            else:
                land_branch = f"__test_detached_cas_{os.getpid()}__"
                while (
                    git_ok(
                        REPO_ROOT,
                        "show-ref",
                        "--verify",
                        "--quiet",
                        f"refs/heads/{land_branch}",
                        check=False,
                    ).returncode
                    == 0
                ):
                    land_branch += "_x"

            res = _run_fast_land_dry_run(
                SCRIPTS_DIR / "fast_land.sh",
                Path(tmp),
                "HEAD",
                cwd=REPO_ROOT,
                land_branch=land_branch,
            )
            # Dirty tree during uncommitted dev is rejected cleanly; clean tree passes dry-run.
            if dirty:
                self.assertIn("working tree is dirty", res.stderr)
            else:
                self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("CHECK_SCOPE=auto", res.stdout)
                if cur is None:
                    self.assertIn("running on detached HEAD", res.stdout)
                    if main_sha is not None and main_sha != head_sha:
                        bad = _run_fast_land_dry_run(
                            SCRIPTS_DIR / "fast_land.sh",
                            Path(tmp),
                            "HEAD",
                            cwd=REPO_ROOT,
                            land_branch="leanqbe/main",
                        )
                        self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
                        self.assertIn("!= refs/heads/leanqbe/main", bad.stderr)

    def test_fast_land_dry_run_symbolic_and_detached_cas(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            staging = Path(tmp) / "staging"
            staging.mkdir()
            (root / "scripts").mkdir(parents=True)
            for name in (
                "fast_land.sh",
                "common.sh",
                "select_tests.py",
                "sync_hubs.py",
                "lean_imports.py",
                "_lean_lexer.py",
            ):
                shutil.copy2(SCRIPTS_DIR / name, root / "scripts" / name)

            git_ok(root, "init")
            git_ok(root, "symbolic-ref", "HEAD", "refs/heads/leanqbe/main")
            git_ok(root, "config", "user.name", "Test")
            git_ok(root, "config", "user.email", "test@example.com")
            git_ok(root, "config", "commit.gpgsign", "false")
            git_ok(root, "add", "scripts")
            git_ok(root, "commit", "-m", "base")

            git_ok(root, "checkout", "-b", "feature")
            (root / "NOTES.md").write_text("doc note\n", encoding="utf-8")
            git_ok(root, "add", "NOTES.md")
            git_ok(root, "commit", "-m", "doc")

            fast_land = root / "scripts" / "fast_land.sh"

            # Symbolic branch mode
            git_ok(root, "checkout", "leanqbe/main")
            sym_ok = _run_fast_land_dry_run(fast_land, staging, "feature", cwd=root)
            self.assertEqual(sym_ok.returncode, 0, sym_ok.stdout + sym_ok.stderr)
            self.assertIn("fast-forwards main", sym_ok.stdout)
            self.assertIn("CHECK_SCOPE=auto", sym_ok.stdout)

            sym_bad = _run_fast_land_dry_run(
                fast_land, staging, "feature", cwd=root, land_branch="other"
            )
            self.assertEqual(sym_bad.returncode, 1, sym_bad.stdout + sym_bad.stderr)
            self.assertIn("must run on 'other'", sym_bad.stderr)

            # Detached HEAD matching leanqbe/main CAS
            git_ok(root, "checkout", "--detach", "leanqbe/main")
            det_ok = _run_fast_land_dry_run(fast_land, staging, "feature", cwd=root)
            self.assertEqual(det_ok.returncode, 0, det_ok.stdout + det_ok.stderr)
            self.assertIn("running on detached HEAD", det_ok.stdout)
            self.assertIn("git update-ref refs/heads/leanqbe/main", det_ok.stdout)
            self.assertIn("CHECK_SCOPE=auto", det_ok.stdout)

            # Detached HEAD CAS mismatch rejected, matching LAND_BRANCH accepted
            git_ok(root, "checkout", "--detach", "feature")
            det_bad = _run_fast_land_dry_run(fast_land, staging, "HEAD", cwd=root)
            self.assertEqual(det_bad.returncode, 1, det_bad.stdout + det_bad.stderr)
            self.assertIn("!= refs/heads/leanqbe/main", det_bad.stderr)

            det_override = _run_fast_land_dry_run(
                fast_land, staging, "HEAD", cwd=root, land_branch="feature"
            )
            self.assertEqual(det_override.returncode, 0, det_override.stdout + det_override.stderr)
            self.assertIn("will CAS-update refs/heads/feature", det_override.stdout)
            self.assertIn("CHECK_SCOPE=auto", det_override.stdout)


class TestP1DecouplingAndHubs(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _install_repo_import_cache(cls)
        env_patch = mock.patch.dict(os.environ, _FAST_GIT_ENV)
        env_patch.start()
        cls.addClassCleanup(env_patch.stop)
        cls._imp_cache: dict[str, list[li.ImportStmt]] = {}

    def test_kissat_hub_split_classification(self) -> None:
        pfx = "LeanQbe.T.Examples.Kissat."
        cases = {
            f"{pfx}Src.Full": f"{pfx}BaseHub",
            f"{pfx}Proof.Dimacs.Cert": f"{pfx}BaseHub",
            f"{pfx}Src.PlainMode": f"{pfx}BaseHub",
            f"{pfx}Core": f"{pfx}BaseHub",
            f"{pfx}Build.Inl.Full": f"{pfx}BaseHub",
            f"{pfx}Build.Oracle.Float64": f"{pfx}BaseHub",
            f"{pfx}Build.Oracle.Amd64.Float64": "LeanQbeAmd64",
            f"{pfx}Build.Oracle.Arm64.Float64": "LeanQbeArm64",
            f"{pfx}Build.Amd64.Float64": "LeanQbeAmd64",
            f"{pfx}Build.Arm64.Float64": "LeanQbeArm64",
        }
        for mod, want in cases.items():
            self.assertEqual(sh.classify_module(mod), want, mod)
            self.assertIn(want, sh.ALL_HUBS)
            self.assertIn(want, rs.BARRELS)

    def test_arch_roots_import_corehub_not_leanqbe(self) -> None:
        for root_mod in (
            "LeanQbeAmd64",
            "LeanQbeArm64",
        ):
            _, imps = li.parse_imports(REPO_ROOT / li.mod_to_rel_path(root_mod))
            direct = {i.module for i in imps}
            self.assertIn("LeanQbe.T.CoreHub", direct, root_mod)
            self.assertNotIn("LeanQbe", direct, root_mod)

    def test_four_unit_tests_decoupled_from_kissat(self) -> None:
        imp_cache: dict[str, list[str]] = {}

        def local_closure(root_mod: str) -> set[str]:
            seen: set[str] = set()
            stack = [root_mod]
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                p = REPO_ROOT / li.mod_to_rel_path(cur)
                if not p.is_file():
                    continue
                seen.add(cur)
                if cur not in imp_cache:
                    imp_cache[cur] = [i.module for i in li.parse_imports(p)[1]]
                for nxt in imp_cache[cur]:
                    if nxt not in seen:
                        stack.append(nxt)
            return seen

        for test_mod in (
            "LeanQbeTest.T.KitTest",
            "LeanQbeTest.T.LegalTest",
            "LeanQbeTest.T.NotationTest",
            "LeanQbeTest.T.TargetConsumerTest",
        ):
            cl = local_closure(test_mod)
            # CoreHub includes pure decoupling helpers (`CompileGuard`, `MainCertInlineProof`),
            # N5 `OptFlat*`/`MainFlat*`, and split lemma modules (still decoupled from Kissat,
            # Wasm, and FastInterp).
            self.assertLess(len(cl), 320, f"{test_mod} closure too large: {len(cl)}")
            kissat = [m for m in cl if "Examples.Kissat" in m]
            self.assertEqual(kissat, [], f"{test_mod} leaked Kissat modules: {kissat[:5]}")
            trimmed = [
                m
                for m in cl
                if m.startswith(("LeanQbe.T.Wasm.", "LeanQbe.T.FastInterp."))
            ]
            self.assertEqual(trimmed, [], f"{test_mod} leaked trimmed modules: {trimmed[:5]}")

    def test_trimmed_hub_classification_and_corehub_separation(self) -> None:
        self.assertEqual(sh.classify_module("LeanQbe.T.Wasm.Ast"), "LeanQbe.T.Wasm.Hub")
        self.assertEqual(
            sh.classify_module("LeanQbe.T.FastInterp.ByteArrayLE"),
            "LeanQbe.T.FastInterp.Hub",
        )
        self.assertEqual(
            sh.classify_module("LeanQbe.T.FastInterp.BenchMain"),
            "LeanQbe.T.Examples.Hub",
        )
        self.assertEqual(
            sh.classify_module("LeanQbe.T.Logic.CanonicalEnv"),
            "LeanQbe.T.CoreHub",
        )
        for hub in (
            "LeanQbe.T.Wasm.Hub",
            "LeanQbe.T.FastInterp.Hub",
        ):
            self.assertIn(hub, sh.ALL_HUBS)
            self.assertIn(hub, rs.BARRELS)
        core_cl = li.compute_import_closure(["LeanQbe.T.CoreHub"], REPO_ROOT, import_cache=self._imp_cache)
        for mod in core_cl:
            self.assertFalse(mod.startswith("LeanQbe.T.Wasm."), mod)
        _, core_direct = li.parse_imports(REPO_ROOT / "LeanQbe/T/CoreHub.lean")
        core_direct_mods = [i.module for i in core_direct]
        self.assertEqual(
            [m for m in core_direct_mods if m.startswith("LeanQbe.T.FastInterp.")],
            [],
        )
        # Verified P2 Std container proofs (`Std.Containers.Proofs.*`) intentionally certify
        # FastInterp execution; every other CoreHub module must stay FastInterp-free.
        core_non_std_fi = [
            m for m in core_direct_mods if not m.startswith("LeanQbe.T.Std.Containers.Proofs.")
        ]
        core_non_std_cl = li.compute_import_closure(core_non_std_fi, REPO_ROOT, import_cache=self._imp_cache)
        for mod in core_non_std_cl:
            self.assertFalse(mod.startswith("LeanQbe.T.FastInterp."), mod)

    def test_optional_lakefile_targets_preserve_defaults(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        self.assertEqual(
            data["defaultTargets"],
            ["LeanQbe", "LeanQbeAmd64", "LeanQbeArm64", "leanqbe", "leanqbe-arm64"],
        )
        libs = {entry["name"] for entry in data.get("lean_lib", [])}
        for name in ("LeanQbeCore", "LeanQbeAmd64Core", "LeanQbeArm64Core", "LeanQbeXed"):
            self.assertIn(name, libs)
        self.assertNotIn("LeanQbeXed", data["defaultTargets"])
        for retired in (
            "LeanQbeCoreTest",
            "LeanQbeLegacyAmd64",
            "LeanQbeLegacyArm64",
            "LeanQbeLegacyTest",
        ):
            self.assertNotIn(retired, libs)
        exes = {entry["name"]: entry for entry in data.get("lean_exe", [])}
        self.assertIn("audit_axioms", exes)
        self.assertEqual(exes["audit_axioms"]["root"], "scripts.AuditAxioms")

    def test_xed_detached_from_examples_hub(self) -> None:
        self.assertIsNone(sh.classify_module("LeanQbe.T.Examples.Xed.Summary"))
        _, imps = li.parse_imports(REPO_ROOT / "LeanQbe/T/Examples/Hub.lean")
        xed_imps = [i.module for i in imps if "Examples.Xed" in i.module]
        self.assertEqual(xed_imps, [])
        hub_cl = li.compute_import_closure(["LeanQbe.T.Examples.Hub"], REPO_ROOT, import_cache=self._imp_cache)
        self.assertEqual([m for m in hub_cl if "Examples.Xed" in m], [])

    def test_core_libs_zero_kissat_closure(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        by_name = {entry["name"]: entry for entry in data.get("lean_lib", [])}
        self.assertNotIn("LeanQbe.T.Examples.Hub", by_name["LeanQbeCore"].get("globs", []))
        for arch_lib, pfx in (
            ("LeanQbeAmd64Core", "LeanQbe.T.Amd64."),
            ("LeanQbeArm64Core", "LeanQbe.T.Arm64."),
        ):
            self.assertNotIn(f"{pfx}Determinism", by_name[arch_lib].get("globs", []))

        cache = self._imp_cache
        tracked = sh.list_tracked_lean_modules(REPO_ROOT)
        self.assertEqual(sh.check_core_lib_isolation(REPO_ROOT, tracked, cache), [])
        for lib_name in ("LeanQbeCore", "LeanQbeAmd64Core", "LeanQbeArm64Core"):
            seeds = sh._expand_lib_seeds(by_name[lib_name], tracked)
            cl = li.compute_import_closure(seeds, REPO_ROOT, import_cache=cache)
            kissat = [m for m in cl if "kissat" in m.lower()]
            self.assertEqual(kissat, [], f"{lib_name} leaked Kissat: {kissat[:5]}")

    def test_framecalc_precompile_closure_self_contained(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        lib_list = data.get("lean_lib", [])
        idx_by_name = {entry["name"]: i for i, entry in enumerate(lib_list)}
        by_name = {entry["name"]: entry for entry in lib_list}

        for name in ("KrakenFrameCalcDeps", "LeanQbeFrameCalcDeps", "LeanQbeFrameCalc"):
            self.assertIn(name, by_name)
            self.assertGreater(idx_by_name[name], idx_by_name["LeanQbe"])
            self.assertGreater(idx_by_name[name], idx_by_name["Kraken"])

        fc_entry = by_name["LeanQbeFrameCalc"]
        self.assertTrue(
            fc_entry.get("precompileLibrary") or fc_entry.get("precompileModules"),
            "LeanQbeFrameCalc must enable precompileLibrary or precompileModules",
        )

        dep_roots: set[str] = set()
        for dep_lib in ("KrakenFrameCalcDeps", "LeanQbeFrameCalcDeps"):
            roots = by_name[dep_lib].get("roots", [])
            self.assertTrue(roots, f"{dep_lib} must declare explicit roots")
            for mod in roots:
                path = REPO_ROOT / (mod.replace(".", "/") + ".lean")
                self.assertTrue(path.is_file(), f"stale {dep_lib} root: {mod}")
                subdir = REPO_ROOT / mod.replace(".", "/")
                self.assertFalse(
                    subdir.is_dir(),
                    f"{dep_lib} root {mod} has subdir and would claim submodules",
                )
                dep_roots.add(mod)

        imp_re = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
        fc_companion_libs = (
            "LeanQbeBvBitCore",
            "LeanQbeLimbGrind",
            "LeanQbeC0GrindLemmas",
            "LeanQbeLimbGrindTactics",
            "LeanQbeLimbGrindSyntax",
            "LeanQbeFcFieldsExt",
        )
        for comp in fc_companion_libs:
            if comp in by_name:
                self.assertGreater(idx_by_name[comp], idx_by_name["LeanQbe"])
                self.assertGreater(idx_by_name[comp], idx_by_name["Kraken"])
        fc_libs = [
            name
            for name in by_name
            if (name.startswith("LeanQbeFrameCalc") and not name.endswith("Deps"))
            or name in fc_companion_libs
        ]
        fc_mods: list[str] = []
        for lib_name in fc_libs:
            fc_mods.extend(by_name[lib_name].get("globs", []))
        self.assertIn("LeanQbe.T.Logic.FrameCalc", fc_mods)
        fc_mod_set = set(fc_mods)
        seen = set(fc_mods)
        queue = list(fc_mods)
        external: set[str] = set()
        while queue:
            mod = queue.pop()
            path = REPO_ROOT / (mod.replace(".", "/") + ".lean")
            if not path.is_file():
                continue
            for imp in imp_re.findall(path.read_text(encoding="utf-8")):
                if imp.startswith(("LeanQbe.", "Kraken.")) and imp not in seen:
                    seen.add(imp)
                    queue.append(imp)
                    if imp not in fc_mod_set:
                        external.add(imp)

        missing = sorted(external - dep_roots)
        self.assertEqual(
            missing,
            [],
            f"FrameCalc transitive dep(s) missing from *FrameCalcDeps (would link LeanQbe/Kraken:shared): {missing}",
        )

    def test_framecalc_globs_split_without_wildcards(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        lib_list = data.get("lean_lib", [])
        idx_by_name = {entry["name"]: i for i, entry in enumerate(lib_list)}
        by_name = {entry["name"]: entry for entry in lib_list}

        for entry in lib_list:
            for g in entry.get("globs", []):
                self.assertNotIn(
                    "FrameCalc.+",
                    g,
                    f"{entry['name']} retains monolithic wildcard glob {g}",
                )
                self.assertNotIn(
                    "FrameCalcExt.+",
                    g,
                    f"{entry['name']} retains monolithic wildcard glob {g}",
                )

        fc_libs = [name for name in by_name if name.startswith("LeanQbeFrameCalc") and not name.endswith("Deps")]
        for name in (
            "LeanQbeFrameCalcJoinLoop",
            "LeanQbeFrameCalcEngine",
            "LeanQbeFrameCalcWnf",
            "LeanQbeFrameCalcStd",
            "LeanQbeFrameCalcStdC0",
            "LeanQbeFrameCalcKStep",
            "LeanQbeFrameCalcHead",
            "LeanQbeFrameCalcStepper",
            "LeanQbeFrameCalc",
            "LeanQbeFrameCalcExtListSimp",
            "LeanQbeFrameCalcExtLoop",
            "LeanQbeFrameCalcExtSubExpr",
            "LeanQbeFrameCalcExt",
        ):
            self.assertIn(name, by_name)
            self.assertGreater(idx_by_name[name], idx_by_name["LeanQbe"])
            self.assertGreater(idx_by_name[name], idx_by_name["Kraken"])
            self.assertEqual(
                by_name[name].get("roots"),
                [],
                f"{name} must set roots = [] so Lake does not swallow sibling submodules",
            )

        owned: dict[str, str] = {}
        for name in fc_libs:
            for g in by_name[name].get("globs", []):
                self.assertNotIn(g, owned, f"duplicate FrameCalc ownership for {g}: {owned.get(g)} and {name}")
                owned[g] = name

        all_fc_mods = (
            ["LeanQbe.T.Logic.FrameCalc"]
            + [
                li.rel_path_to_mod(p.relative_to(REPO_ROOT))
                for p in sorted((REPO_ROOT / "LeanQbe/T/Logic/FrameCalc").rglob("*.lean"))
            ]
            + [
                li.rel_path_to_mod(p.relative_to(REPO_ROOT))
                for p in sorted((REPO_ROOT / "LeanQbe/T/Logic/FrameCalcExt").rglob("*.lean"))
            ]
        )
        all_fc_set = set(all_fc_mods)
        stale_owned = sorted(set(owned) - all_fc_set)
        self.assertEqual(stale_owned, [], f"stale FrameCalc globs in lakefile.toml: {stale_owned}")
        # Downstream non-precompiled proof helpers under FrameCalc/ or FrameCalcExt/ may stay in
        # `LeanQbe`, provided no precompiled `LeanQbeFrameCalc*` library depends on them.
        unowned_fc = all_fc_set - set(owned)
        owned_cl = li.compute_import_closure(sorted(owned), REPO_ROOT, import_cache=self._imp_cache)
        leaked_unowned = sorted(unowned_fc & owned_cl)
        self.assertEqual(
            leaked_unowned,
            [],
            f"precompiled LeanQbeFrameCalc* lib imports unowned FrameCalc module(s): {leaked_unowned}",
        )
        # Leaf isolation checks: editing KStep or any FrameCalcExt module does not taint sibling leaves.
        self.assertEqual(by_name["LeanQbeFrameCalcKStep"]["globs"], ["LeanQbe.T.Logic.FrameCalc.KStep"])
        self.assertEqual(by_name["LeanQbeFrameCalcExtListSimp"]["globs"], ["LeanQbe.T.Logic.FrameCalcExt.ListSimp"])
        self.assertEqual(by_name["LeanQbeFrameCalcExtLoop"]["globs"], ["LeanQbe.T.Logic.FrameCalcExt.LoopTactic"])
        self.assertEqual(by_name["LeanQbeFrameCalcExtSubExpr"]["globs"], ["LeanQbe.T.Logic.FrameCalcExt.SubExpr"])

    def test_core_and_claims_zero_bytearrayle(self) -> None:
        data = tomllib.loads((REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8"))
        by_name = {entry["name"]: entry for entry in data.get("lean_lib", [])}
        self.assertNotIn("LeanQbe.T.Examples.Hub", by_name["LeanQbeCore"].get("globs", []))

        tracked = sh.list_tracked_lean_modules(REPO_ROOT)
        cache = self._imp_cache

        def expand_seeds(entry: dict[str, object]) -> list[str]:
            items = entry.get("globs")
            if items is None:
                items = entry.get("roots", [entry["name"]])
            seeds: list[str] = []
            for item in items:
                s = str(item)
                if s.endswith(".+"):
                    pfx = s[:-1]
                    seeds.extend(m for m in tracked if m.startswith(pfx))
                else:
                    seeds.append(s)
            return seeds

        for lib_name in (
            "LeanQbeAmd64Core",
            "LeanQbeArm64Core",
            "LeanQbeClaimsCore",
            "LeanQbeClaimsX64",
            "LeanQbeClaimsArm64",
        ):
            cl = li.compute_import_closure(expand_seeds(by_name[lib_name]), REPO_ROOT, import_cache=cache)
            leaks = sorted(m for m in cl if m.startswith("LeanQbe.T.FastInterp."))
            self.assertEqual(leaks, [], f"{lib_name} transitively imports FastInterp/ByteArrayLE: {leaks[:5]}")

        # `LeanQbeCore` frontend hubs and non-`Std.Containers.Proofs` CoreHub modules must also
        # remain completely free of FastInterp/ByteArrayLE.
        core_seeds: list[str] = []
        for seed in expand_seeds(by_name["LeanQbeCore"]):
            if seed == "LeanQbe.T.CoreHub":
                _, direct = li.parse_imports(REPO_ROOT / "LeanQbe/T/CoreHub.lean")
                core_seeds.extend(
                    i.module
                    for i in direct
                    if not i.module.startswith("LeanQbe.T.Std.Containers.Proofs.")
                )
            else:
                core_seeds.append(seed)
        core_cl = li.compute_import_closure(core_seeds, REPO_ROOT, import_cache=cache)
        core_leaks = sorted(m for m in core_cl if m.startswith("LeanQbe.T.FastInterp."))
        self.assertEqual(
            core_leaks,
            [],
            f"LeanQbeCore (excluding Std.Containers.Proofs.*) imports FastInterp/ByteArrayLE: {core_leaks[:5]}",
        )


class _ReusablePreflightRepo:
    """Reusable temp git repo supporting fast reset and in-process hygiene execution."""

    def __init__(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.root = Path(self._td.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        for name in ("preflight.sh", "lean_imports.py", "_lean_lexer.py", "c0_layout.py"):
            shutil.copy2(SCRIPTS_DIR / name, scripts / name)
        for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
            shutil.copytree(SCRIPTS_DIR / dname, scripts / dname)
        (scripts / "check_firewall.py").write_text(
            "import sys\nsys.exit(0)\n", encoding="utf-8"
        )
        (scripts / "sync_hubs.py").write_text(
            "import sys\nsys.exit(0)\n", encoding="utf-8"
        )
        git_ok(self.root, "init")
        git_ok(self.root, "config", "user.name", "Test")
        git_ok(self.root, "config", "user.email", "test@example.com")
        git_ok(self.root, "config", "commit.gpgsign", "false")
        git_ok(self.root, "add", "-A")
        git_ok(self.root, "commit", "-m", "scripts-base")
        self._scripts_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

        (self.root / "README.md").write_text("ok\n", encoding="utf-8")
        git_ok(self.root, "add", "README.md")
        git_ok(self.root, "commit", "-m", "base")
        self._readme_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

    def close(self) -> None:
        self._td.cleanup()

    def run(
        self,
        base_files: dict[str, str],
        head_files: dict[str, str],
        *,
        staged_files: dict[str, str] | None = None,
        untracked_files: dict[str, str] | None = None,
        remove_on_disk: tuple[str, ...] = (),
        commit_msg: str = "change",
        via_preflight: bool = False,
    ) -> subprocess.CompletedProcess[str]:
        if base_files == {"README.md": "ok\n"}:
            git_ok(self.root, "reset", "-q", "--hard", self._readme_sha)
            git_ok(self.root, "clean", "-qfd")
            base_sha = self._readme_sha
        else:
            git_ok(self.root, "reset", "-q", "--hard", self._scripts_sha)
            git_ok(self.root, "clean", "-qfd")
            for rel, txt in base_files.items():
                p = self.root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(txt, encoding="utf-8")
            if base_files:
                git_ok(self.root, "add", "-A")
                git_ok(self.root, "commit", "-m", "base")
            base_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

        for rel, txt in head_files.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")
        if head_files:
            git_ok(self.root, "add", "-A")
            git_ok(self.root, "commit", "-m", commit_msg)

        for rel, txt in (staged_files or {}).items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")
            git_ok(self.root, "add", rel)

        for rel, txt in (untracked_files or {}).items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")

        for rel in remove_on_disk:
            (self.root / rel).unlink()

        if via_preflight:
            return subprocess.run(
                ["bash", str(self.root / "scripts" / "preflight.sh"), base_sha],
                cwd=str(self.root),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )

        cnt_h, errs_h = li.run_preflight_lean_hygiene(self.root, base_sha)
        if errs_h:
            return subprocess.CompletedProcess(
                args=["inproc:preflight-hygiene", base_sha],
                returncode=1,
                stdout="",
                stderr="\n".join(f"FAIL: {e}" for e in errs_h[:40]) + "\n",
            )
        return subprocess.CompletedProcess(
            args=["inproc:preflight-hygiene", base_sha],
            returncode=0,
            stdout=f"preflight .lean hygiene: OK ({cnt_h} changed file(s))\n",
            stderr="",
        )


class TestPreflightAndGateParity(unittest.TestCase):
    """Covers P0-1 + P0-5 preflight hygiene, swap/slice flags, and unittest wiring."""

    _repo: _ReusablePreflightRepo

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        env_patch = mock.patch.dict(os.environ, _FAST_GIT_ENV)
        env_patch.start()
        cls.addClassCleanup(env_patch.stop)
        cls._repo = _ReusablePreflightRepo()
        cls.addClassCleanup(cls._repo.close)

    def _run_preflight_in_temp_repo(
        self,
        base_files: dict[str, str],
        head_files: dict[str, str],
        *,
        staged_files: dict[str, str] | None = None,
        untracked_files: dict[str, str] | None = None,
        remove_on_disk: tuple[str, ...] = (),
        commit_msg: str = "change",
        via_preflight: bool = False,
    ) -> subprocess.CompletedProcess[str]:
        return self._repo.run(
            base_files,
            head_files,
            staged_files=staged_files,
            untracked_files=untracked_files,
            remove_on_disk=remove_on_disk,
            commit_msg=commit_msg,
            via_preflight=via_preflight,
        )

    def test_preflight_catches_axiom_and_expose_on_theorem(self) -> None:
        res_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/BadAx.lean": "module\nprivate axiom badAx : False\n",
                "LeanQbe/T/BadExpose.lean": (
                    "module\n@[expose]\nprivate lemma bad_lem : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_bad.returncode, 0)
        self.assertIn("LeanQbe/T/BadAx.lean:", res_bad.stderr)
        self.assertIn("forbidden token", res_bad.stderr)
        self.assertIn("LeanQbe/T/BadExpose.lean:", res_bad.stderr)
        self.assertIn("@[expose] on theorem/lemma", res_bad.stderr)

        # Comments, strings, @[expose] def, and bv_decide_qbe/ must NOT fail.
        res_ok = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Clean.lean": (
                    "module\n"
                    "-- axiom ignored in comment\n"
                    "/- @[expose] theorem ignored_block : True := trivial -/\n"
                    '@[expose] def msg : String := "axiom @[expose] theorem"\n'
                    "@[simp] theorem clean_ok : True := trivial\n"
                ),
                "bv_decide_qbe/TestSkip.lean": "axiom ignoredHere : False\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_preflight_2500_loc_and_grandfathered_handling(self) -> None:
        new_2500 = "\n".join(["-- line"] * 2500) + "\n"
        res_new = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {"LeanQbe/T/TooBig.lean": new_2500},
        )
        self.assertNotEqual(res_new.returncode, 0)
        self.assertIn("2500 LOC >= 2500", res_new.stderr)

        grand_base = "\n".join(["-- line"] * 2600) + "\n"
        grand_same = "\n".join(["-- ok"] * 2600) + "\n"
        res_same = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Grand.lean": grand_base},
            {"LeanQbe/T/Grand.lean": grand_same},
        )
        self.assertEqual(res_same.returncode, 0, res_same.stdout + res_same.stderr)

        grand_grown = "\n".join(["-- ok"] * 2601) + "\n"
        res_grown = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Grand.lean": grand_base},
            {"LeanQbe/T/Grand.lean": grand_grown},
        )
        self.assertNotEqual(res_grown.returncode, 0)
        self.assertIn("grandfathered file grew 2600 -> 2601", res_grown.stderr)

    def test_preflight_p0_5_proof_shard_rules_and_no_false_positives(self) -> None:
        # 1. `import all`, `@[expose] public section` over theorems, and single theorem > 450 lines
        long_thm = (
            "module\npublic section\ntheorem mega_wp : True := by\n"
            + "\n".join(["  have h := True.intro"] * 449)
            + "\n  exact h\n"
        )
        res_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Proof/Sub.lean": (
                    "module\nimport all Kraken.Mem\n"
                ),
                "LeanQbe/T/Examples/Bitblast/Proof/BadSec.lean": (
                    "module\n@[expose] public section\ntheorem bad : True := trivial\n"
                ),
                "LeanQbe/T/Examples/Kissat/Proof/Mega.lean": long_thm,
            },
        )
        self.assertNotEqual(res_bad.returncode, 0)
        self.assertIn("forbidden `import all` in Proof/ shard", res_bad.stderr)
        self.assertIn("@[expose] public section", res_bad.stderr)
        self.assertIn("451 lines > 450", res_bad.stderr)

        # <= 450 lines + trailing doc comment + non-theorem data defs in Proof/Spec must pass
        ok_450 = (
            "module\npublic section\ntheorem ok_wp : True := by\n"
            + "\n".join(["  have h := True.intro"] * 448)
            + "\n  exact h\n\n/-- trailing doc comment for next decl -/\n"
            + "\n".join(["-- comment"] * 10)
            + "\ntheorem tiny : True := trivial\n"
        )
        res_ok = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Bitblast/Proof/Ok450.lean": ok_450,
                "LeanQbe/T/Examples/Kissat/Proof/Spec/DataOnly.lean": (
                    "module\n@[expose] public section\n"
                    "structure SpecHdr where\n  x : Nat\n"
                    "def specFn (h : SpecHdr) : Nat := h.x\n"
                ),
                "LeanQbe/T/Examples/Bitblast/Proof/SpecAndProof.lean": (
                    "module\n@[expose] public section\n"
                    "def localSpec : Nat := 1\n"
                    "end\n"
                    "public section\n"
                    "@[expose] def exposedData : Nat := 2\n"
                    "theorem proof_ok : localSpec = 1 := rfl\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_preflight_450_decl_guard_all_kinds_and_diff_scoping(self) -> None:
        # 1-3. >450L `private meta def`, non-Proof `theorem`, `Src/Full.lean`, and Kissat/Full* FAIL;
        #      450L exact & `archive/` PASS.
        big_meta_def = (
            "module\nprivate meta def slabCommands (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 498)
            + "\n  return x\n"
        )
        big_nonproof_thm = (
            "module\npublic theorem big_logic_thm : True := by\n"
            + "\n".join(["  have h := True.intro"] * 449)
            + "\n  exact h\n"
        )
        big_src_full = (
            "module\ndef bigData : Nat :=\n"
            + "\n".join(["  1 +"] * 450)
            + "\n  0\n"
        )
        res_new_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Logic/SlabLayoutElab.lean": big_meta_def,
                "LeanQbe/T/Logic/BigThm.lean": big_nonproof_thm,
                "LeanQbe/T/Examples/Kissat/Src/Full.lean": big_src_full,
                "LeanQbe/T/Examples/Kissat/FullLegacyProof.lean": big_meta_def,
            },
        )
        self.assertNotEqual(res_new_bad.returncode, 0)
        self.assertIn("def `slabCommands` is 500 lines > 450", res_new_bad.stderr)
        self.assertIn("theorem `big_logic_thm` is 451 lines > 450", res_new_bad.stderr)
        self.assertIn("def `bigData` is 452 lines > 450", res_new_bad.stderr)
        self.assertIn("LeanQbe/T/Examples/Kissat/FullLegacyProof.lean:", res_new_bad.stderr)

        ok_meta_450 = (
            "module\nprivate meta def okCommands (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 448)
            + "\n  return x\n"
        )
        res_new_ok = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Logic/OkElab.lean": ok_meta_450,
                "archive/ParkedOld.lean": big_meta_def,
            },
        )
        self.assertEqual(res_new_ok.returncode, 0, res_new_ok.stdout + res_new_ok.stderr)

        # 4. Existing file: untouched pre-existing 480L decl & shrunk grandfathered decl pass;
        #    growing grandfathered decl or growing <=450L decl past 450L MUST fail!
        old_big = (
            "module\ndef tiny : Nat := 1\n\n"
            "def legacyBig (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 478)
            + "\n  return x\n"
        )
        old_big_edit_tiny = old_big.replace("def tiny : Nat := 1", "def tiny : Nat := 2")
        old_big_shrunk = (
            "module\ndef tiny : Nat := 1\n\n"
            "def legacyBig (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 468)
            + "\n  return x\n"
        )
        res_untouched_and_shrunk = self._run_preflight_in_temp_repo(
            {
                "LeanQbe/T/OldFile.lean": old_big,
                "LeanQbe/T/OldShrunkFile.lean": old_big,
            },
            {
                "LeanQbe/T/OldFile.lean": old_big_edit_tiny,
                "LeanQbe/T/OldShrunkFile.lean": old_big_shrunk,
            },
        )
        self.assertEqual(
            res_untouched_and_shrunk.returncode,
            0,
            res_untouched_and_shrunk.stdout + res_untouched_and_shrunk.stderr,
        )

        old_big_grown = (
            "module\ndef tiny : Nat := 1\n\n"
            "def legacyBig (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 483)
            + "\n  return x\n"
        )
        old_small = (
            "module\ndef normalDef (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 398)
            + "\n  return x\n"
        )
        old_small_blown = (
            "module\ndef normalDef (n : Nat) : Nat := Id.run do\n"
            + "\n".join(["  let x := n"] * 458)
            + "\n  return x\n"
        )
        res_existing_bad = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/OldFile.lean": old_big, "LeanQbe/T/GrowFile.lean": old_small},
            {
                "LeanQbe/T/OldFile.lean": old_big_grown,
                "LeanQbe/T/GrowFile.lean": old_small_blown,
            },
        )
        self.assertNotEqual(res_existing_bad.returncode, 0)
        self.assertIn("grandfathered def `legacyBig` grew 480 -> 485", res_existing_bad.stderr)
        self.assertIn("def `normalDef` is 460 lines > 450", res_existing_bad.stderr)

    def test_preflight_100_col_guard_including_comments_and_docstrings(self) -> None:
        # 1. New file: 105c doc-comment (`SlabLayout.lean:92` blind spot), `--` comment, `/-` comment
        doc_105 = "/-- " + ("a" * 98) + " -/"
        self.assertEqual(len(doc_105), 105)
        line_108 = "-- " + ("b" * 105)
        self.assertEqual(len(line_108), 108)
        block_104 = "/- " + ("c" * 98) + " -/"
        self.assertEqual(len(block_104), 104)
        res_new_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Logic/SlabLayout.lean": f"module\n{doc_105}\ndef x : Nat := 1\n",
                "LeanQbe/T/Logic/WideComment.lean": f"module\n{line_108}\ndef x : Nat := 1\n",
                "LeanQbe/T/Logic/WideBlock.lean": f"module\n{block_104}\ndef x : Nat := 1\n",
            },
        )
        self.assertNotEqual(res_new_bad.returncode, 0)
        self.assertIn("line width 105 > 100", res_new_bad.stderr)
        self.assertIn("line width 108 > 100", res_new_bad.stderr)
        self.assertIn("line width 104 > 100", res_new_bad.stderr)

        # 2-3. Exact 100c doc-comment + untouched pre-existing 105c doc-comment pass; adding one fails
        doc_100 = "/-- " + ("d" * 93) + " -/"
        self.assertEqual(len(doc_100), 100)
        old_wide = f"module\n{doc_105}\ndef x : Nat := 1\n"
        res_ok_both = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Logic/Existing.lean": old_wide},
            {
                "LeanQbe/T/Logic/Exact100.lean": f"module\n{doc_100}\ndef x : Nat := 1\n",
                "LeanQbe/T/Logic/Existing.lean": f"module\n{doc_105}\ndef x : Nat := 2\n",
            },
        )
        self.assertEqual(res_ok_both.returncode, 0, res_ok_both.stdout + res_ok_both.stderr)

        res_old_bad = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Logic/Existing.lean": old_wide},
            {
                "LeanQbe/T/Logic/Existing.lean": (
                    f"module\n{doc_105}\n{line_108}\ndef x : Nat := 2\n"
                )
            },
        )
        self.assertNotEqual(res_old_bad.returncode, 0)
        self.assertIn("Existing.lean:3: line width 108 > 100", res_old_bad.stderr)

    def test_preflight_rejects_untracked_and_missing_local_imports(self) -> None:
        # 1-3. Untracked FrameCalc.lean, untracked LeanQbeTest.* import, and missing local module -> MUST FAIL
        res_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Proof/PropSearch/WpInnerBin.lean": (
                    "module\nimport LeanQbe.T.Logic.FrameCalc\ndef ok : Nat := 1\n"
                ),
                "LeanQbeTest/T/MyTest.lean": (
                    "module\npublic meta import LeanQbeTest.T.DraftHelper\n"
                ),
                "LeanQbe/T/Logic/UsesMissing.lean": (
                    "module\npublic import LeanQbe.T.Logic.DoesNotExist\n"
                ),
            },
            untracked_files={
                "LeanQbe/T/Logic/FrameCalc.lean": "module\ndef fc : Nat := 0\n",
                "LeanQbeTest/T/DraftHelper.lean": "module\ndef h : Nat := 1\n",
            },
        )
        self.assertNotEqual(res_bad.returncode, 0)
        self.assertIn("LeanQbe.T.Logic.FrameCalc", res_bad.stderr)
        self.assertIn("is untracked", res_bad.stderr)
        self.assertIn("LeanQbeTest.T.DraftHelper", res_bad.stderr)
        self.assertIn("LeanQbe.T.Logic.DoesNotExist", res_bad.stderr)
        self.assertIn("is missing / not git-tracked", res_bad.stderr)

        # 4. Tracked-in-index but deleted from disk -> MUST FAIL
        res_deleted = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Logic/Gone.lean": "module\ndef g : Nat := 1\n"},
            {
                "LeanQbe/T/Logic/UsesGone.lean": (
                    "module\nimport LeanQbe.T.Logic.Gone\n"
                )
            },
            remove_on_disk=("LeanQbe/T/Logic/Gone.lean",),
        )
        self.assertNotEqual(res_deleted.returncode, 0)
        self.assertIn("missing from working tree", res_deleted.stderr)

        # 5. Tracked + staged-in-index + external Std/Lean + commented-out imports -> MUST PASS
        res_ok = self._run_preflight_in_temp_repo(
            {"LeanQbe/T/Logic/TrackedBase.lean": "module\ndef b : Nat := 1\n"},
            {
                "LeanQbe/T/Logic/ValidUser.lean": (
                    "module\n"
                    "-- import LeanQbe.T.Logic.FrameCalc\n"
                    "public import LeanQbe.T.Logic.TrackedBase\n"
                    "import LeanQbe.T.Logic.StagedHelper\n"
                    "public meta import Lean.Elab.Command\n"
                    "import Std.Data.HashMap\n"
                    "def u : Nat := 1\n"
                )
            },
            staged_files={
                "LeanQbe/T/Logic/StagedHelper.lean": "module\ndef s : Nat := 2\n"
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_preflight_hygiene_end_to_end_wiring_smoke(self) -> None:
        res_bad = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {"LeanQbe/T/BadWiring.lean": "module\n@[expose] theorem bad : True := trivial\n"},
            via_preflight=True,
        )
        self.assertNotEqual(res_bad.returncode, 0)
        self.assertIn("@[expose] on theorem/lemma", res_bad.stderr)

        res_ok = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {"LeanQbe/T/OkWiring.lean": "module\ndef okVal : Nat := 1\n"},
            via_preflight=True,
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)
        self.assertIn("== preflight: ALL PASSED ==", res_ok.stdout)

    def test_preflight_commit_msg_issue_ref_guard(self) -> None:
        ok_merge = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {"README.md": "ok2\n"},
            commit_msg="Merge PR #163: clean merge (20#64 bv literal)",
            via_preflight=True,
        )
        self.assertEqual(ok_merge.returncode, 0, ok_merge.stdout + ok_merge.stderr)

        bad_msg = self._run_preflight_in_temp_repo(
            {"README.md": "ok\n"},
            {"README.md": "bad\n"},
            commit_msg="fix: address Gap #4 (#12)",
            via_preflight=True,
        )
        self.assertNotEqual(bad_msg.returncode, 0)
        self.assertIn("GitHub auto-link", bad_msg.stderr)

    def test_gate_scripts_swap_slice_and_unittest_wiring(self) -> None:
        common_sh = (SCRIPTS_DIR / "common.sh").read_text(encoding="utf-8")
        self.assertIn("--slice=", common_sh)
        self.assertIn("MemorySwapMax=0", common_sh)
        self.assertIn("OOMPolicy=kill", common_sh)

        check_txt = (SCRIPTS_DIR / "check.sh").read_text(encoding="utf-8")
        self.assertIn("common.sh", check_txt)
        self.assertIn("run_cgroup", check_txt)
        self.assertIn("unittest discover", check_txt)

        fast_txt = (SCRIPTS_DIR / "fast_land.sh").read_text(encoding="utf-8")
        self.assertIn("common.sh", fast_txt)
        self.assertIn("run_cgroup", fast_txt)

    def test_common_sh_build_and_run_cgroup(self) -> None:
        common_sh = SCRIPTS_DIR / "common.sh"
        script = (
            f'source "{common_sh}"\n'
            'LEANQBE_FORCE_SCOPE=1 build_cgroup_cmd c_on 12G u1 leanqbe-builds.slice '
            '-- lake build\n'
            'printf "ON:%s\\n" "${c_on[*]}"\n'
            'CHECK_NO_SCOPE=1 LEANQBE_FORCE_SCOPE=0 build_cgroup_cmd c_off 12G u1 '
            'leanqbe-builds.slice -- lake build\n'
            'printf "OFF:%s\\n" "${c_off[*]}"\n'
            'CHECK_NO_SCOPE=1 run_cgroup --mem 8G --timeout 10 -- echo cgroup-ok\n'
        )
        res = subprocess.run(
            ["timeout", "15", "bash", "-c", script],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn(
            "ON:systemd-run --user --scope --quiet --unit=u1 "
            "--slice=leanqbe-builds.slice -p MemoryMax=12G "
            "-p MemorySwapMax=0 -p OOMPolicy=kill lake build",
            res.stdout,
        )
        self.assertIn("OFF:lake build", res.stdout)
        self.assertIn("cgroup-ok", res.stdout)

    def test_common_sh_run_bounded_and_common_py_helpers(self) -> None:
        common_sh = SCRIPTS_DIR / "common.sh"
        script = (
            f'source "{common_sh}"\n'
            'CHECK_NO_SCOPE=1 run_bounded --mem 6G --timeout 10 -- echo bounded-timed\n'
            'CHECK_NO_SCOPE=1 run_bounded echo bounded-untimed\n'
        )
        res = subprocess.run(
            ["timeout", "15", "bash", "-c", script],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertIn("bounded-timed", res.stdout)
        self.assertIn("bounded-untimed", res.stdout)

        head = _common.git_ok(REPO_ROOT, "rev-parse", "HEAD").stdout.strip()
        self.assertEqual(len(head), 40)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            elan = Path(td) / "elan"
            tc_dir = elan / "toolchains" / "leanprover--lean4-nightly---nightly-2026-11-08"
            (tc_dir / "include" / "lean").mkdir(parents=True)
            (tc_dir / "include" / "lean" / "lean.h").write_text("// stub\n", encoding="utf-8")
            root.mkdir()
            (root / "lean-toolchain").write_text(
                "leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8"
            )
            with mock.patch.dict(
                os.environ, {"PATH": "", "ELAN_HOME": str(elan)}, clear=False
            ):
                self.assertEqual(_common.find_lean_toolchain_dir(root), tc_dir)

    def test_consolidated_rdeps_closure_and_scope_classification(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "A.lean").write_text("def a : Nat := 1\n", encoding="utf-8")
            (root / "B.lean").write_text(
                "import A\ndef b : Nat := a + 1\n", encoding="utf-8"
            )
            (root / "LeanQbe.lean").write_text("import B\n", encoding="utf-8")
            (root / "Test.lean").write_text(
                "import B\ndef t : Nat := b\n", encoding="utf-8"
            )
            closure = li.compute_import_closure(["LeanQbe"], root)
            self.assertEqual(closure, {"LeanQbe", "A", "B"})

            rdeps = li.collect_lean_rdeps(
                root,
                ["A"],
                lean_rel_paths=["A.lean", "B.lean", "LeanQbe.lean", "Test.lean"],
                barrels={"LeanQbe"},
            )
            self.assertEqual(rdeps, ["A", "B", "Test"])

        self.assertEqual(li.classify_scope_paths(["README.md"]), "class0")
        self.assertEqual(li.classify_scope_paths(["scripts/common.sh"]), "full")
        self.assertEqual(li.classify_scope_paths(["scripts/_common.py"]), "full")
        self.assertEqual(
            li.classify_scope_paths(["LeanQbe/T/Amd64/Foo.lean"]), "x64"
        )
        self.assertEqual(
            li.classify_scope_paths(["LeanQbe/T/Examples/Kissat/Build/Oracle/Amd64/Float64.lean"]),
            "x64",
        )
        self.assertEqual(
            li.classify_scope_paths(["LeanQbe/T/Examples/Kissat/Build/Oracle/Arm64/Float64.lean"]),
            "arm64",
        )

    def test_audit_batches_rdeps_filter_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            tmp_dir = Path(td) / "tmp"
            (root / "LeanQbe" / "T").mkdir(parents=True)
            tmp_dir.mkdir()
            (root / "LeanQbe" / "T" / "ModA.lean").write_text(
                "theorem thm_a : True := trivial\n", encoding="utf-8"
            )
            (root / "LeanQbe" / "T" / "ModB.lean").write_text(
                "theorem thm_b : True := trivial\n", encoding="utf-8"
            )
            (tmp_dir / "closure_LeanQbe.txt").write_text(
                "LeanQbe.T.ModA\nLeanQbe.T.ModB\n", encoding="utf-8"
            )
            (tmp_dir / "headlines_all.txt").write_text(
                "LeanQbe.T.ModA thm_a\nLeanQbe.T.ModB thm_b\n", encoding="utf-8"
            )
            rf = tmp_dir / "rdeps_headlines_filter.txt"
            rf.write_text("LeanQbe.T.ModA\n", encoding="utf-8")

            rc = _common.main(
                ["audit-batches", str(root), str(tmp_dir), "rdeps", str(rf)]
            )
            self.assertEqual(rc, 0)
            selected = (tmp_dir / "selected_headlines.txt").read_text(encoding="utf-8")
            manifest = (tmp_dir / "audit_manifest.txt").read_text(encoding="utf-8")
            self.assertEqual(selected, "LeanQbe.T.ModA thm_a\n")
            self.assertIn("thm_a", manifest)
            self.assertNotIn("thm_b", manifest)

            rc_full = _common.main(
                ["audit-batches", str(root), str(tmp_dir), "full", ""]
            )
            self.assertEqual(rc_full, 0)
            self.assertEqual(
                (tmp_dir / "selected_headlines.txt").read_text(encoding="utf-8"),
                "LeanQbe.T.ModA thm_a\nLeanQbe.T.ModB thm_b\n",
            )


class TestLakeExactRdepsAndM5(unittest.TestCase):
    """Covers exact Lean 4.37 / Lake 5.0 trace propagation and M5 `import all` checks."""

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        _install_repo_import_cache(cls)
        env_patch = mock.patch.dict(os.environ, _FAST_GIT_ENV)
        env_patch.start()
        cls.addClassCleanup(env_patch.stop)

    def test_lake_trace_propagation_all_import_kinds(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            files = {
                "Seed.lean": "module\npublic def x : Nat := 1\n",
                "PrivHop.lean": "module\nimport Seed\n",
                "AfterPriv.lean": "module\npublic import PrivHop\n",
                "PubHop.lean": "module\npublic import Seed\n",
                "AfterPub.lean": "module\nimport PubHop\n",
                "MetaConsumer.lean": "module\nmeta import PrivHop\n",
                "AfterMeta.lean": "module\nimport MetaConsumer\n",
                "PubMetaPoison.lean": "module\npublic meta import PrivHop\n",
                "AfterPubMeta.lean": "module\nimport PubMetaPoison\n",
                "AllConsumer.lean": "module\nimport all Seed\n",
                "AfterAll.lean": "module\nimport all AllConsumer\n",
                "LegacyFile.lean": "import PrivHop\n",
            }
            for rel, body in files.items():
                (root / rel).write_text(body, encoding="utf-8")
            rel_paths = list(files)

            # 1. proof-body-only edit: ONLY Seed + import all chain + legacy non-module!
            r_proof = li.collect_lean_rdeps(
                root,
                ["Seed"],
                lean_rel_paths=rel_paths,
                barrels=frozenset(),
                trace_mode="lake",
                edit_kind="proof",
            )
            self.assertEqual(
                r_proof,
                ["AfterAll", "AllConsumer", "LegacyFile", "Seed"],
            )

            # 2. ir-only edit: walks private `import` via `metaTransTrace`, rebuilds
            # `meta import` and `public meta import` (plus normal consumers of `public meta`),
            # while plain `import` / `public import` do NOT rebuild!
            r_ir = li.collect_lean_rdeps(
                root,
                ["Seed"],
                lean_rel_paths=rel_paths,
                barrels=frozenset(),
                trace_mode="lake",
                edit_kind="ir",
            )
            self.assertEqual(
                r_ir,
                [
                    "AfterAll",
                    "AfterPubMeta",
                    "AllConsumer",
                    "LegacyFile",
                    "MetaConsumer",
                    "PubMetaPoison",
                    "Seed",
                ],
            )

            # 3. olean edit: private `import` is a 1-hop barrier (`PrivHop` rebuilds,
            # `AfterPriv` does NOT), `public import` propagates (`PubHop` + `AfterPub`),
            # `metaTransTrace` still walks `PrivHop` -> `MetaConsumer` & `PubMetaPoison`.
            r_olean = li.collect_lean_rdeps(
                root,
                ["Seed"],
                lean_rel_paths=rel_paths,
                barrels=frozenset(),
                trace_mode="lake",
                edit_kind="olean",
            )
            self.assertEqual(
                r_olean,
                [
                    "AfterAll",
                    "AfterPub",
                    "AfterPubMeta",
                    "AllConsumer",
                    "LegacyFile",
                    "MetaConsumer",
                    "PrivHop",
                    "PubHop",
                    "PubMetaPoison",
                    "Seed",
                ],
            )
            # Compare against legacy uniform graph mode (includes AfterPriv and AfterMeta)
            r_graph = li.collect_lean_rdeps(
                root,
                ["Seed"],
                lean_rel_paths=rel_paths,
                barrels=frozenset(),
                trace_mode="graph",
            )
            self.assertIn("AfterPriv", r_graph)
            self.assertIn("AfterMeta", r_graph)

    def test_classify_lean_diff_edit_kind_and_auto_rdeps(self) -> None:
        base_src = (
            "module\n"
            "public import LeanQbe.T.IL\n\n"
            "public section\n"
            "theorem foo (n : Nat) : n = n := by\n"
            "  rfl\n\n"
            "def helper : Nat := 1\n"
        )
        proof_edit = base_src.replace("  rfl", "  -- comment\n  exact Eq.refl n")
        self.assertEqual(li.classify_lean_diff_edit_kind(base_src, proof_edit), "proof")

        sig_edit = base_src.replace("n = n", "n + 0 = n")
        self.assertEqual(li.classify_lean_diff_edit_kind(base_src, sig_edit), "olean")

        def_edit = base_src.replace("def helper : Nat := 1", "def helper : Nat := 2")
        self.assertEqual(li.classify_lean_diff_edit_kind(base_src, def_edit), "olean")

        imp_edit = base_src.replace("public import LeanQbe.T.IL", "import LeanQbe.T.IL")
        self.assertEqual(li.classify_lean_diff_edit_kind(base_src, imp_edit), "olean")

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / "A.lean").write_text(
                "module\npublic section\ntheorem t : True := by\n  trivial\n",
                encoding="utf-8",
            )
            (repo / "B.lean").write_text("module\npublic import A\n", encoding="utf-8")
            git_ok(repo, "init")
            git_ok(repo, "config", "user.name", "Test")
            git_ok(repo, "config", "user.email", "test@example.com")
            git_ok(repo, "config", "commit.gpgsign", "false")
            git_ok(repo, "add", "-A")
            git_ok(repo, "commit", "-m", "base")
            base_sha = git_ok(repo, "rev-parse", "HEAD").stdout.strip()

            # Proof-body-only edit -> auto mode rebuilds ONLY A
            (repo / "A.lean").write_text(
                "module\npublic section\ntheorem t : True := by\n  exact True.intro\n",
                encoding="utf-8",
            )
            self.assertEqual(
                rs.compute_rdeps(repo, ["A.lean"], base=base_sha, edit_kind="auto"),
                ["A"],
            )
            # Signature edit -> auto mode rebuilds A and B
            (repo / "A.lean").write_text(
                "module\npublic section\ntheorem t : True ∧ True := by\n  exact ⟨trivial, trivial⟩\n",
                encoding="utf-8",
            )
            self.assertEqual(
                rs.compute_rdeps(repo, ["A.lean"], base=base_sha, edit_kind="auto"),
                ["A", "B"],
            )

    def test_real_repo_lake_exact_rdeps_cli_c0step_proof_vs_olean(self) -> None:
        proof_mods = rs.compute_rdeps(
            REPO_ROOT,
            ["LeanQbe/T/Logic/C0Switch.lean"],
            trace_mode="lake",
            edit_kind="proof",
        )
        self.assertEqual(proof_mods, ["LeanQbe.T.Logic.C0Switch"])

        res = subprocess.run(
            [
                sys.executable,
                "-B",
                str(SCRIPTS_DIR / "rdeps_scope.py"),
                "--root",
                str(REPO_ROOT),
                "--changed",
                "-",
                "--trace-mode",
                "lake",
                "--edit-kind",
                "proof",
            ],
            input="LeanQbe/T/Logic/C0Switch.lean\n",
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stderr)
        self.assertEqual(res.stdout.strip().splitlines(), ["LeanQbe.T.Logic.C0Switch"])

    def test_hygiene_per_file_allowlists(self) -> None:
        long_src = "module\ndef x : Nat :=" + " 1 +" * 30 + " 1\n"
        tok_src = "module\ntheorem t : 1 = 1 := by native_decide\n"
        for path, src, needle in [
            ("examples/wordloop/WordLoop.lean", long_src, "line width"),
            ("examples/wordloop/WordLoopExec.lean", tok_src, "forbidden token"),
        ]:
            rep = li.audit_lean_source(path, src)
            self.assertEqual(li.collect_hygiene_violations(path, rep), [])
            other = "examples/other/Other.lean"
            errs = li.collect_hygiene_violations(other, li.audit_lean_source(other, src))
            self.assertTrue(any(needle in e for e in errs), errs)
        # The allowlist is per token: another banned token in the same file still fails.
        path = "examples/wordloop/WordLoopExec.lean"
        rep = li.audit_lean_source(path, "module\ntheorem t : True := by sorry\n")
        self.assertEqual(len(li.collect_hygiene_violations(path, rep)), 1)
        self.assertFalse(li.is_allowed_banned_line(path, "by native_decide; sorry"))

    def test_m5_hygiene_ban_all_import_all_and_allowlist(self) -> None:
        src = "module\nimport all Kraken.Mem\ndef x : Nat := 1\n"
        rep = li.audit_lean_source("LeanQbe/T/Example.lean", src)
        self.assertEqual(rep["import_all_lines"], [2])
        self.assertEqual(li.collect_hygiene_violations("LeanQbe/T/Example.lean", rep), [])
        errs = li.collect_hygiene_violations(
            "LeanQbe/T/Example.lean", rep, ban_all_import_all=True
        )
        self.assertEqual(len(errs), 1)
        self.assertIn("M5", errs[0])
        self.assertEqual(
            li.collect_hygiene_violations(
                "LeanQbe/T/Example.lean",
                rep,
                ban_all_import_all=True,
                import_all_allowlist={"LeanQbe/T/Example.lean"},
            ),
            [],
        )

    def test_tier1_headlines_static_and_active_partition(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "LeanQbe" / "T").mkdir(parents=True)
            (root / "LeanQbe" / "T" / "Sample.lean").write_text("module\n", encoding="utf-8")
            (root / "tier1" / "Tier1").mkdir(parents=True)
            (root / "tier1" / "Tier1" / "PostKit.lean").write_text("module\n", encoding="utf-8")
            (root / "tier1" / "Test").mkdir(parents=True)
            (root / "tier1" / "Test" / "Tier1Test.lean").write_text("module\n", encoding="utf-8")
            (root / "scripts" / "headlines.d" / "tier1").mkdir(parents=True)
            (root / "scripts" / "headlines.d" / "core.txt").write_text(
                "LeanQbe.T.Sample LeanQbe.T.Sample.ok\n", encoding="utf-8"
            )
            (root / "scripts" / "headlines.d" / "tier1" / "tier1_core.txt").write_text(
                "GROUP tier1_postkit TIER1_ATTEST_OBS\n"
                "Tier1.PostKit Tier1.PostKit.sizedInputs_getElem_zero\n"
                "Tier1Test Tier1Test.postkit_addMod25519_interp_ok\n",
                encoding="utf-8",
            )
            self.assertEqual(li.check_headlines_static(root), [])
            self.assertEqual(
                li.collect_active_headlines(root),
                [("LeanQbe.T.Sample", "LeanQbe.T.Sample.ok")],
            )

            # Reject missing GROUP header and Tier-0 namespace in Tier-1 manifests.
            (root / "scripts" / "headlines.d" / "tier1" / "bad.txt").write_text(
                "Tier1.PostKit Tier1.PostKit.other\n"
                "GROUP bad_t0 TIER1_ATTEST_OBS\n"
                "LeanQbe.T.Sample LeanQbe.T.Sample.leaked\n",
                encoding="utf-8",
            )
            errs = li.check_headlines_static(root)
            self.assertTrue(any("missing preceding" in e for e in errs), errs)
            self.assertTrue(any("Tier-0 module" in e for e in errs), errs)

    def test_scan_forbidden_subdir_filter(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "LeanQbe" / "T").mkdir(parents=True)
            (root / "LeanQbe" / "T" / "BadOutside.lean").write_text(
                "module\ntheorem bad : True := by sorry\n", encoding="utf-8"
            )
            (root / "tier1" / "Tier1").mkdir(parents=True)
            (root / "tier1" / "Tier1" / "Clean.lean").write_text(
                "module\ndef ok : Nat := 1\n", encoding="utf-8"
            )
            n_t1, hits_t1 = li.scan_forbidden_tokens_with_count(root, subdir="tier1")
            self.assertEqual(n_t1, 1)
            self.assertEqual(hits_t1, [])
            _, hits_all = li.scan_forbidden_tokens_with_count(root)
            self.assertEqual(len(hits_all), 1)
            self.assertIn("BadOutside.lean", hits_all[0])

    def test_r197_p2_audit_axioms_cache_key_includes_ir_and_std3guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "scripts").mkdir(parents=True)
            (root / "LeanQbe" / "T" / "Native").mkdir(parents=True)
            (root / "lean-toolchain").write_text("v4.38.0\n", encoding="utf-8")
            (root / "scripts" / "AuditAxioms.lean").write_text("-- main v1\n", encoding="utf-8")
            (root / "scripts" / "AuditAxiomsIR.lean").write_text("-- ir v1\n", encoding="utf-8")
            (root / "LeanQbe" / "T" / "Native" / "Std3GuardElab.lean").write_text(
                "-- std3 v1\n", encoding="utf-8"
            )
            k0 = _common.audit_axioms_cache_key(root)
            self.assertIsNotNone(k0)
            cli_k0 = subprocess.check_output(
                ["python3", "-B", str(REPO_ROOT / "scripts" / "_common.py"), "audit-axioms-key", str(root)],
                text=True,
            ).strip()
            self.assertEqual(k0, cli_k0)

            (root / "scripts" / "AuditAxiomsIR.lean").write_text("-- ir v2\n", encoding="utf-8")
            k_ir = _common.audit_axioms_cache_key(root)
            self.assertNotEqual(k0, k_ir)

            (root / "LeanQbe" / "T" / "Native" / "Std3GuardElab.lean").write_text(
                "-- std3 v2\n", encoding="utf-8"
            )
            k_std3 = _common.audit_axioms_cache_key(root)
            self.assertNotEqual(k_ir, k_std3)
            self.assertNotEqual(k0, k_std3)


if __name__ == "__main__":
    unittest.main()
