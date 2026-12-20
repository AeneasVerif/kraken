#!/usr/bin/env python3
"""Unit tests for `scripts/lean_imports.py` C191 `preflight-hygiene` legacy proof ratchets."""

from __future__ import annotations

import contextlib
import io
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from _common import git_ok  # noqa: E402
import lean_imports as li  # noqa: E402

_FAST_GIT_ENV: dict[str, str] = {
    "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_AUTHOR_NAME": "Test",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_EMAIL": "test@example.com",
}


class _RatchetGitRepo:
    """Reusable temporary git repo for fast `run_preflight_lean_hygiene` tests."""

    def __init__(self) -> None:
        self._td = tempfile.TemporaryDirectory()
        self.root = Path(self._td.name)
        git_ok(self.root, "init", "-q")
        (self.root / "README.md").write_text("ok\n", encoding="utf-8")
        git_ok(self.root, "add", "README.md")
        git_ok(self.root, "commit", "-m", "init")
        self._init_sha = git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

    def close(self) -> None:
        self._td.cleanup()

    def setup_base(self, base_files: dict[str, str]) -> str:
        git_ok(self.root, "reset", "-q", "--hard", self._init_sha)
        git_ok(self.root, "clean", "-qfd")
        if not base_files:
            return self._init_sha
        for rel, body in base_files.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8")
        git_ok(self.root, "add", "-A")
        git_ok(self.root, "commit", "-m", "base")
        return git_ok(self.root, "rev-parse", "HEAD").stdout.strip()

    def apply_head(
        self,
        head_files: dict[str, str],
        *,
        delete_files: tuple[str, ...] = (),
        rename_files: tuple[tuple[str, str], ...] = (),
        untracked_files: dict[str, str] | None = None,
        commit: bool = True,
    ) -> str:
        for old_rel, new_rel in rename_files:
            dst = self.root / new_rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            git_ok(self.root, "mv", old_rel, new_rel)
        for rel, body in head_files.items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8")
        for rel in delete_files:
            p = self.root / rel
            if p.exists():
                p.unlink()
        if commit and (head_files or delete_files or rename_files):
            git_ok(self.root, "add", "-A")
            git_ok(self.root, "commit", "-m", "head")
        for rel, body in (untracked_files or {}).items():
            p = self.root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8")
        return git_ok(self.root, "rev-parse", "HEAD").stdout.strip()


class TestLegacyProofRatchetScanner(unittest.TestCase):
    """Covers pure single-file scanning across all 5 ratchet categories and allowlists."""

    def test_cat1_pure_math_ac_rfl_allowed_and_sep_ac_counted(self) -> None:
        pure_math = (
            "module\n"
            "theorem nat_comm (a b c : Nat) : a + (b + c) = (c + a) + b := by\n"
            "  ac_rfl\n"
            "theorem bv_xor (x y : BitVec 64) : x ^^^ y = y ^^^ x := by ac_rfl\n"
            "theorem cast_non_ac (P Q : Prop) (h : P) (heq : P = Q) : Q :=\n"
            "  sep_cast h (by exact heq)\n"
        )
        counts_pure = li.count_legacy_proof_ratchet("LeanQbe/T/DomainMath.lean", pure_math)
        self.assertEqual(counts_pure["legacy-sep-ac"], 0)

        legacy_sep = (
            "module\n"
            "theorem t1 : True := by sep_ac\n"
            "theorem t2 : True := by sep_cast_ac\n"
            "theorem t3 : True := by sep_cast h1; ac_rfl\n"
            "theorem t4 : True := sep_cast h2 (by ac_rfl)\n"
        )
        counts_leg = li.count_legacy_proof_ratchet("LeanQbe/T/DomainSep.lean", legacy_sep)
        self.assertEqual(counts_leg["legacy-sep-ac"], 4)

    def test_cat2_legacy_wp_stepper_tokens(self) -> None:
        src = (
            "module\n"
            "theorem wp1 : True := by\n"
            "  t_wp_unfold\n"
            "  c0_hstraight\n"
            "def unrelated_ident := my_t_wp_unfold_helper + foo.c0_hstraight\n"
        )
        counts = li.count_legacy_proof_ratchet("LeanQbe/T/DomainWp.lean", src)
        self.assertEqual(counts["legacy-wp-stepper"], 2)

    def test_cat3_heartbeats_recdepth_thresholds_underscores_and_escape_hatch(self) -> None:
        allowed_src = (
            "module\n"
            "set_option maxHeartbeats 400000\n"
            "set_option maxHeartbeats 799_999\n"
            "set_option maxRecDepth 99_999\n"
            "-- preflight: allow-maxhb: deep mutual structural induction over 64 cases\n"
            "set_option maxHeartbeats 1_600_000\n"
            "set_option maxRecDepth 200000 -- preflight: allow-maxhb: deeply nested AST\n"
        )
        self.assertEqual(
            li.count_legacy_proof_ratchet("LeanQbe/T/BudgetsOk.lean", allowed_src)[
                "high-heartbeats-recdepth"
            ],
            0,
        )

        rejected_src = (
            "module\n"
            "set_option maxHeartbeats 800000\n"
            "set_option maxHeartbeats 800_000 in\n"
            "set_option maxRecDepth 100000\n"
            "-- preflight: allow-maxhb:   \n"
            "set_option maxHeartbeats 900_000\n"
            "set_option maxRecDepth 120_000 -- preflight: allow-maxhb:\n"
        )
        self.assertEqual(
            li.count_legacy_proof_ratchet("LeanQbe/T/BudgetsBad.lean", rejected_src)[
                "high-heartbeats-recdepth"
            ],
            5,
        )

    def test_cat4_peel_macros_and_allowlisted_tactic_and_test_modules(self) -> None:
        peel_src = (
            "module\n"
            'macro "peel_loop" : tactic => `(tactic| trivial)\n'
            'local macro "peel_step " x:ident : tactic => `(tactic| trivial)\n'
            'scoped macro "peel_grp" : tactic => `(tactic| trivial)\n'
            'elab "peel_custom" : tactic => pure ()\n'
        )
        self.assertEqual(
            li.count_legacy_proof_ratchet("LeanQbe/T/DomainPeel.lean", peel_src)[
                "ad-hoc-peel-macro"
            ],
            4,
        )

        giant_body = "first " + " | (simp only [Nat.add_zero, Nat.zero_add]; done)" * 14
        everything_src = (
            peel_src
            + "set_option maxHeartbeats 1200000\n"
            + f'macro "big_tac" : tactic => `(tactic| ({giant_body}))\n'
            + "theorem u : True := by sep_ac; t_wp_unfold; c0_hstraight\n"
        )
        allowlisted_paths = (
            "LeanQbe/T/Logic/PeelTactics.lean",
            "LeanQbe/T/Logic/FrameCalc.lean",
            "LeanQbe/T/Logic/FrameCalc/C0StepperTactics.lean",
            "LeanQbe/T/Logic/FrameCalcExt/SimpRecipeTactics.lean",
            "LeanQbe/T/Logic/C0StepRules.lean",
            "LeanQbe/T/Logic/C0StepAttr.lean",
            "LeanQbe/T/Logic/Rep/FrameCalcTactics.lean",
            "Kraken/SeparationTactics.lean",
            "LeanQbeTest/T/FrameCalc/ToyTest.lean",
            "LeanQbeTest/T/FrameCalc/Bedrock2/Swap.lean",
            "LeanQbeTest/T/FrameCalcWnfTest.lean",
        )
        for rel in allowlisted_paths:
            with self.subTest(rel=rel):
                self.assertTrue(li.is_legacy_ratchet_allowlisted_path(rel))
                counts = li.count_legacy_proof_ratchet(rel, everything_src)
                self.assertEqual(sum(counts.values()), 0, counts)

    def test_cat5_giant_tactic_macro_vs_small_alias_and_non_tactic_macro(self) -> None:
        small_tactic = (
            "module\n"
            'local macro "tiny_step" : tactic =>\n'
            "  `(tactic| (dsimp only [Nat.add_zero] at *; omega))\n"
        )
        non_tactic_giant = (
            "module\n"
            'macro "big_term" : term => `('
            + " + ".join(f"Nat.succ {i}" for i in range(70))
            + ")\n"
        )
        self.assertGreaterEqual(len(non_tactic_giant), 650)
        self.assertEqual(
            li.count_legacy_proof_ratchet("LeanQbe/T/SmallTac.lean", small_tactic)[
                "giant-tactic-macro-quotation"
            ],
            0,
        )
        self.assertEqual(
            li.count_legacy_proof_ratchet("LeanQbe/T/BigTerm.lean", non_tactic_giant)[
                "giant-tactic-macro-quotation"
            ],
            0,
        )

        clauses = "\n  | ".join(
            f"(repeat' split <;> simp only [List.getD_cons_zero, Nat.add_zero] at *; omega)"
            for _ in range(9)
        )
        giant_tactic = (
            "module\n"
            'scoped macro "giant_wp_close"\n'
            "    h:ident : tactic => `(tactic| (\n"
            f"  first\n  | {clauses}))\n"
            "theorem after_macro : True := trivial\n"
        )
        hits = li.scan_legacy_proof_ratchet_file("LeanQbe/T/GiantTac.lean", giant_tactic)
        self.assertEqual(len(hits["giant-tactic-macro-quotation"]), 1)
        lineno, snip = hits["giant-tactic-macro-quotation"][0]
        self.assertEqual(lineno, 2)
        self.assertIn("chars)", snip)

    def test_comments_docstrings_and_string_literals_ignored(self) -> None:
        giant_pad = "simp only [Nat.add_zero]; " * 30
        commented = (
            "module\n"
            "-- t_wp_unfold\n"
            "-- c0_hstraight\n"
            "-- sep_ac\n"
            "-- sep_cast h; ac_rfl\n"
            "-- set_option maxHeartbeats 1600000\n"
            '-- local macro "peel_fake" : tactic => `(tactic| trivial)\n'
            "/- sep_ac\n"
            "   sep_cast_ac\n"
            "   set_option maxRecDepth 500000\n"
            '   macro "peel_blk" : tactic => `(tactic| ' + giant_pad + ")\n"
            "-/\n"
            'def s : String := "t_wp_unfold c0_hstraight sep_ac sep_cast ac_rfl"\n'
            'local macro "short_with_big_comment" : tactic =>\n'
            "  /- " + ("comment padding " * 60) + " -/\n"
            "  `(tactic| trivial)\n"
        )
        counts = li.count_legacy_proof_ratchet("LeanQbe/T/CleanComments.lean", commented)
        self.assertEqual(sum(counts.values()), 0, counts)


class TestLegacyProofRatchetGitNetDelta(unittest.TestCase):
    """Covers git `net_delta <= 0` semantics across moves, coalescing, renames, and CLI."""

    _repo: _RatchetGitRepo

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        p = mock.patch.dict(os.environ, _FAST_GIT_ENV)
        p.start()
        cls.addClassCleanup(p.stop)
        cls._repo = _RatchetGitRepo()
        cls.addClassCleanup(cls._repo.close)

    def test_rejects_net_positive_each_category_with_self_teaching_hints(self) -> None:
        giant_rhs = "first\n" + "".join(
            "  | (simp only [Nat.add_zero, Nat.zero_add]; done)\n" for _ in range(14)
        )
        cases = [
            (
                "legacy-sep-ac",
                "module\ntheorem t : True := by sep_cast h; ac_rfl\n",
                "fperm",
            ),
            (
                "legacy-wp-stepper",
                "module\ntheorem t : True := by t_wp_unfold\n",
                "sym => fsteps",
            ),
            (
                "high-heartbeats-recdepth",
                "module\nset_option maxHeartbeats 800_000\n",
                "allow-maxhb:",
            ),
            (
                "ad-hoc-peel-macro",
                'module\nlocal macro "peel_loop" : tactic => `(tactic| trivial)\n',
                "LeanQbe.T.Logic.PeelTactics",
            ),
            (
                "giant-tactic-macro-quotation",
                f'module\nlocal macro "big_q" : tactic => `(tactic| ({giant_rhs}))\n',
                "fc_simp_set!",
            ),
        ]
        for cat, body, expected_hint_substr in cases:
            with self.subTest(cat=cat):
                base_sha = self._repo.setup_base({})
                self._repo.apply_head({"LeanQbe/T/Added.lean": body})
                _, errs = li.run_preflight_lean_hygiene(self._repo.root, base_sha)
                joined = "\n".join(errs)
                self.assertIn(f"[{cat}]", joined)
                self.assertIn("net_delta=+1", joined)
                self.assertIn(expected_hint_substr, joined)

    def test_coalesce_deleted_files_rename_and_net_reduction_pass(self) -> None:
        giant_rhs = "first\n" + "".join(
            "  | (simp only [Nat.add_zero, Nat.zero_add]; done)\n" for _ in range(14)
        )
        shard1 = (
            "module\n"
            "set_option maxHeartbeats 900_000\n"
            "theorem s1 : True := by sep_ac\n"
        )
        shard2 = (
            "module\n"
            'local macro "peel_shard" : tactic => `(tactic| trivial)\n'
            "theorem s2 : True := by t_wp_unfold; c0_hstraight\n"
        )
        shard3 = f'module\nmacro "big_m" : tactic => `(tactic| ({giant_rhs}))\n'

        # 1. 3 -> 1 micro-module coalescing (D + A) with exact net_delta == 0 passes.
        base_sha = self._repo.setup_base(
            {
                "LeanQbe/T/Micro1.lean": shard1,
                "LeanQbe/T/Micro2.lean": shard2,
                "LeanQbe/T/Micro3.lean": shard3,
            }
        )
        coalesced = (
            "module\n"
            "set_option maxHeartbeats 900_000\n"
            'local macro "peel_shard" : tactic => `(tactic| trivial)\n'
            f'macro "big_m" : tactic => `(tactic| ({giant_rhs}))\n'
            "theorem s1 : True := by sep_ac\n"
            "theorem s2 : True := by t_wp_unfold; c0_hstraight\n"
        )
        self._repo.apply_head(
            {"LeanQbe/T/Coalesced.lean": coalesced},
            delete_files=(
                "LeanQbe/T/Micro1.lean",
                "LeanQbe/T/Micro2.lean",
                "LeanQbe/T/Micro3.lean",
            ),
        )
        _, errs_zero = li.run_preflight_lean_hygiene(self._repo.root, base_sha)
        self.assertEqual(errs_zero, [])

        # 2. Git rename (`R`) + net reduction (`net_delta < 0`) passes.
        base_sha2 = git_ok(self._repo.root, "rev-parse", "HEAD").stdout.strip()
        reduced = (
            "module\n"
            "theorem s1 : True := trivial\n"
            "theorem s2 : True := by t_wp_unfold\n"
        )
        self._repo.apply_head(
            {"LeanQbe/T/RenamedCoalesced.lean": reduced},
            rename_files=(("LeanQbe/T/Coalesced.lean", "LeanQbe/T/RenamedCoalesced.lean"),),
        )
        _, errs_neg = li.run_preflight_lean_hygiene(self._repo.root, base_sha2)
        self.assertEqual(errs_neg, [])

        # 3. Unstaged working-tree move (`rm` + untracked file) with net_delta == 0 passes,
        #    while adding one extra occurrence in untracked file fails with net_delta == +1.
        base_sha3 = git_ok(self._repo.root, "rev-parse", "HEAD").stdout.strip()
        (self._repo.root / "LeanQbe/T/RenamedCoalesced.lean").unlink()
        untracked_p = self._repo.root / "LeanQbe/T/UntrackedMoved.lean"
        untracked_p.write_text(reduced, encoding="utf-8")
        _, errs_untr_ok = li.run_preflight_lean_hygiene(self._repo.root, base_sha3)
        self.assertEqual(errs_untr_ok, [])

        untracked_p.write_text(
            reduced + "theorem extra_bad : True := by c0_hstraight\n", encoding="utf-8"
        )
        _, errs_untr_bad = li.run_preflight_lean_hygiene(self._repo.root, base_sha3)
        self.assertEqual(len(errs_untr_bad), 1)
        self.assertIn("UntrackedMoved.lean:", errs_untr_bad[0])
        self.assertIn("[legacy-wp-stepper]", errs_untr_bad[0])
        self.assertIn("net_delta=+1", errs_untr_bad[0])

    def test_cli_base_and_head_flags_and_50_file_coalesce_speed(self) -> None:
        base_files = {
            f"LeanQbe/T/Shard{i:02d}.lean": (
                "module\n"
                "set_option maxHeartbeats 400000\n"
                f"theorem thm_{i} (a b : Nat) : a + b = b + a := by ac_rfl\n"
                + ("theorem leg : True := by sep_ac\n" if i < 25 else "")
            )
            for i in range(45)
        }
        base_sha = self._repo.setup_base(base_files)
        head_files = {
            f"LeanQbe/T/Merged{j:02d}.lean": (
                "module\n"
                "set_option maxHeartbeats 400000\n"
                + "".join("theorem leg : True := by sep_ac\n" for _ in range(5))
            )
            for j in range(5)
        }
        head_sha = self._repo.apply_head(
            head_files,
            delete_files=tuple(f"LeanQbe/T/Shard{i:02d}.lean" for i in range(45)),
        )

        # Warm and time 50-file (`45 D + 5 A`) coalescing diff (< 100 ms budget).
        li.check_legacy_proof_ratchet(self._repo.root, base_sha)
        t0 = time.perf_counter()
        errs = li.check_legacy_proof_ratchet(self._repo.root, base_sha)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(errs, [])
        self.assertLess(elapsed_ms, 100.0, f"50-file ratchet took {elapsed_ms:.2f} ms")

        out_buf = io.StringIO()
        err_buf = io.StringIO()
        with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
            rc = li._cli_main(
                [
                    "preflight-hygiene",
                    "--base",
                    base_sha,
                    "--head",
                    head_sha,
                    "--root",
                    str(self._repo.root),
                ]
            )
        self.assertEqual(rc, 0, err_buf.getvalue())
        self.assertIn("OK", out_buf.getvalue())

    def test_real_coalescing_merges_c186_to_c189_have_zero_false_positives(self) -> None:
        merges = (
            ("C186", "d9790c1ae"),
            ("C187", "4af23c950"),
            ("C188", "8eeb41d0e"),
            ("C189", "6df37b416"),
        )
        for label, sha in merges:
            if li.run_git(REPO_ROOT, "rev-parse", "--verify", f"{sha}^{{commit}}").returncode != 0:
                continue
            with self.subTest(merge=label, sha=sha):
                errs = li.check_legacy_proof_ratchet(REPO_ROOT, f"{sha}~1", head_ref=sha)
                self.assertEqual(errs, [], f"{label} ({sha}) unexpected errors: {errs}")


class TestSingleImportLongLineHardening(unittest.TestCase):
    """Audit R192 P2-1 regression tests for `_SINGLE_IMPORT_LINE_RE` and header scoping."""

    def test_exempts_legitimate_long_single_line_header_imports(self) -> None:
        long_mod = "LeanQbe.T.Examples.VeryLongSubsystemName." + "SubmoduleSegment." * 4 + "Core"
        src = (
            "module\n"
            f"import {long_mod}\n"
            f"public import {long_mod}\n"
            f"private import {long_mod}\n"
            f"public meta import {long_mod}\n"
            f"private meta import {long_mod}\n"
            f"import LeanQbe.«{'QuotedSeg' * 11}».Leaf\n"
            "def ok : Nat := 1\n"
        )
        for line in src.splitlines()[1:-1]:
            self.assertGreater(len(line), 100)
        rep = li.audit_lean_source("LeanQbe/T/LongImpOk.lean", src)
        self.assertEqual(rep["long_lines"], [])

    def test_rejects_comment_attached_and_non_header_import_lines_over_100_cols(self) -> None:
        # 1. `--` attached with no space (`import Foo--<100-chars>`)
        dash_nospace = "module\nimport Foo--" + ("x" * 100) + "\ndef ok : Nat := 1\n"
        rep1 = li.audit_lean_source("LeanQbe/T/BadDash.lean", dash_nospace)
        self.assertEqual([x["line"] for x in rep1["long_lines"]], [2])

        # 2. `/- ... -/` attached with no space (`import Foo/-<100-chars>-/`)
        blk_nospace = "module\nimport Foo/-" + ("y" * 100) + "-/\ndef ok : Nat := 1\n"
        rep2 = li.audit_lean_source("LeanQbe/T/BadBlk.lean", blk_nospace)
        self.assertEqual([x["line"] for x in rep2["long_lines"]], [2])

        # 3. Non-header block-comment line (`import https://...` and valid-looking `import Mod...`)
        long_url = "https://example.com/" + ("a" * 95)
        long_mod = "LeanQbe.T." + ("VeryLongSegment." * 6) + "Mod"
        non_hdr_blk = (
            "module\n"
            "def ok : Nat := 1\n"
            "/-\n"
            f"import {long_url}\n"
            f"import {long_mod}\n"
            "-/\n"
        )
        rep3 = li.audit_lean_source("LeanQbe/T/BadNonHdrBlk.lean", non_hdr_blk)
        self.assertEqual([x["line"] for x in rep3["long_lines"]], [4, 5])

        # 4. Non-header multiline string literal starting with `import ...`
        non_hdr_str = (
            "module\n"
            'def s : String := "\n'
            f"import {long_mod}\n"
            '"\n'
        )
        rep4 = li.audit_lean_source("LeanQbe/T/BadNonHdrStr.lean", non_hdr_str)
        self.assertEqual([x["line"] for x in rep4["long_lines"]], [3])

        # 5. Header import with spaced trailing `--` comment >100 cols is NOT exempted
        spaced_cmt = "module\nimport Foo.Bar -- " + ("z" * 95) + "\ndef ok : Nat := 1\n"
        rep5 = li.audit_lean_source("LeanQbe/T/BadSpacedCmt.lean", spaced_cmt)
        self.assertEqual([x["line"] for x in rep5["long_lines"]], [2])


class TestBareRepoReadFileGuard(unittest.TestCase):
    """Regression guard rejecting bare CWD-relative `IO.FS.read[Bin]File` in `LeanQbe/`."""

    def test_rejects_bare_repo_relative_reads_in_leanqbe(self) -> None:
        bad_cases = (
            'let s ← IO.FS.readFile "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"\n',
            'let b ← IO.FS.readBinFile "tier1/foo.bin"\n',
            'let s ← IO.FS.readFile ("native/foo.h")\n',
            'let s ← IO.FS.readFile <| "attest/a.txt"\n',
            'let s ← IO.FS.readFile (System.FilePath.mk "examples/a.c")\n',
            'let s ← IO.FS.readFile\n  "tools/config.json"\n',
        )
        for idx, snippet in enumerate(bad_cases):
            with self.subTest(case=idx, snippet=snippet):
                errs = li.check_bare_repo_read_file("LeanQbe/T/Demo.lean", f"module\n{snippet}")
                self.assertEqual(len(errs), 1, f"expected 1 error for {snippet!r}, got {errs}")
                self.assertIn("resolveRepoFilePath", errs[0])

    def test_allows_resolved_paths_comments_strings_and_non_leanqbe(self) -> None:
        ok_src = (
            "module\n"
            '-- IO.FS.readFile "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"\n'
            '/- IO.FS.readBinFile "tier1/foo.bin" -/\n'
            'def doc : String := "IO.FS.readFile \\"LeanQbe/a.h\\""\n'
            'def f := do\n'
            '  let p ← resolveRepoFilePath "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"\n'
            '  let _ ← IO.FS.readFile p\n'
            '  let _ ← IO.FS.readFile "/proc/cpuinfo"\n'
            '  pure ()\n'
        )
        self.assertEqual(li.check_bare_repo_read_file("LeanQbe/T/Ok.lean", ok_src), [])
        # Files outside LeanQbe/ (e.g., LeanQbeTest/) are not flagged by this guard.
        self.assertEqual(
            li.check_bare_repo_read_file(
                "LeanQbeTest/T/Ok.lean",
                'module\ndef f := IO.FS.readFile "native/Test/VerifiedKernelTest.lean"\n',
            ),
            [],
        )

    def test_preflight_hygiene_wires_bare_repo_read_guard(self) -> None:
        repo = _RatchetGitRepo()
        try:
            base = repo.setup_base({"LeanQbe/T/A.lean": "module\ndef ok : Nat := 1\n"})
            repo.apply_head(
                {
                    "LeanQbe/T/A.lean": (
                        "module\n"
                        'def bad : IO String := IO.FS.readFile "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"\n'
                    )
                }
            )
            _, errs = li.run_preflight_lean_hygiene(repo.root, base)
            self.assertTrue(
                any("resolveRepoFilePath" in e for e in errs),
                f"expected bare repo read error, got: {errs}",
            )
        finally:
            repo.close()

    def test_repo_wide_leanqbe_has_zero_bare_repo_reads(self) -> None:
        errs = li.scan_bare_repo_read_files(REPO_ROOT)
        self.assertEqual(errs, [], f"unexpected bare CWD-relative reads in LeanQbe/: {errs}")


class TestScanCacheAllowlistKeying(unittest.TestCase):
    """R3 P1-2: scan cache must path-key LCNF_EXT_TCB_FILES / LCNF_SNAP_RESTORE_FILES."""

    def test_evil_scan_cache_r3_lcnf_tcb_copy_detected(self) -> None:
        with tempfile.TemporaryDirectory(prefix="r3_scancache_test_") as td:
            tdir = Path(td)
            cache_home = tdir / "xdg_cache"
            repo_sim = tdir / "repo"
            (repo_sim / "scripts").mkdir(parents=True)
            (repo_sim / "LeanQbe").mkdir(parents=True)
            tcb_src = (REPO_ROOT / "scripts" / "AuditAxiomsIR.lean").read_text(encoding="utf-8")
            (repo_sim / "scripts" / "AuditAxiomsIR.lean").write_text(tcb_src, encoding="utf-8")
            git_ok(repo_sim, "init", "-q")
            git_ok(repo_sim, "add", "scripts/AuditAxiomsIR.lean")
            env_patch = {"XDG_CACHE_HOME": str(cache_home)}
            with mock.patch.dict(os.environ, env_patch, clear=False):
                os.environ.pop("LEANQBE_NO_SCAN_CACHE", None)
                n1, hits1 = li.scan_forbidden_tokens_with_count(repo_sim)
                self.assertEqual(n1, 1)
                self.assertEqual(hits1, [])
                # Copy identical blob to a non-allowlisted path with warm cache.
                (repo_sim / "LeanQbe" / "EvilCopy.lean").write_text(tcb_src, encoding="utf-8")
                git_ok(repo_sim, "add", "LeanQbe/EvilCopy.lean")
                n2, hits2 = li.scan_forbidden_tokens_with_count(repo_sim)
                self.assertEqual(n2, 2)
                self.assertGreater(len(hits2), 0, "warm scan cache bypassed banned token scan!")
                with mock.patch.dict(os.environ, {"LEANQBE_NO_SCAN_CACHE": "1"}):
                    n3, hits3 = li.scan_forbidden_tokens_with_count(repo_sim)
                self.assertEqual((n2, hits2), (n3, hits3))

    def test_scan_cache_version_hashes_lcnf_allowlists(self) -> None:
        v0 = li._scan_cache_version()
        with mock.patch.object(li, "LCNF_EXT_TCB_FILES", li.LCNF_EXT_TCB_FILES | {"X.lean"}):
            self.assertNotEqual(li._scan_cache_version(), v0)
        with mock.patch.object(li, "LCNF_EXT_TCB_TOKENS", li.LCNF_EXT_TCB_TOKENS | {"xTok"}):
            self.assertNotEqual(li._scan_cache_version(), v0)
        with mock.patch.object(
            li, "LCNF_SNAP_RESTORE_FILES", li.LCNF_SNAP_RESTORE_FILES | {"Y.lean"}
        ):
            self.assertNotEqual(li._scan_cache_version(), v0)


if __name__ == "__main__":
    unittest.main()
