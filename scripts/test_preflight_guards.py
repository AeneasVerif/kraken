#!/usr/bin/env python3
"""Unit tests for P0-1 TCB, `@[expose]`, and Kissat `Proofs/`/`Spec/` guards in `preflight.sh`."""

from __future__ import annotations

import dataclasses
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import c0_layout  # noqa: E402
import check_readme_claims as crc  # noqa: E402
import l2_audit  # noqa: E402
import lean_imports as li  # noqa: E402
from lean_imports import parse_imports_text, strip_lean_code  # noqa: E402


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )


def _run_preflight(
    base_files: dict[str, str],
    head_files: dict[str, str],
    *,
    untracked_files: dict[str, str] | None = None,
    delete_files: tuple[str, ...] = (),
    commit_msg: str = "change",
) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        scripts = root / "scripts"
        scripts.mkdir()
        for name in (
            "preflight.sh",
            "lean_imports.py",
            "c0_layout.py",
        ):
            shutil.copy2(SCRIPTS_DIR / name, scripts / name)
        for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
            shutil.copytree(SCRIPTS_DIR / dname, scripts / dname)
        (scripts / "check_firewall.py").write_text(
            "import sys\nsys.exit(0)\n", encoding="utf-8"
        )
        (scripts / "sync_hubs.py").write_text(
            "import sys\nsys.exit(0)\n", encoding="utf-8"
        )
        for rel, txt in base_files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")
        _git(root, "init")
        _git(root, "config", "user.name", "Test")
        _git(root, "config", "user.email", "test@example.com")
        _git(root, "config", "commit.gpgsign", "false")
        _git(root, "add", "-A")
        _git(root, "commit", "-m", "base")
        base_sha = _git(root, "rev-parse", "HEAD").stdout.strip()

        for rel, txt in head_files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")
        for rel in delete_files:
            p = root / rel
            if p.exists():
                p.unlink()
        if head_files or delete_files:
            _git(root, "add", "-A")
            _git(root, "commit", "-m", commit_msg)

        for rel, txt in (untracked_files or {}).items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(txt, encoding="utf-8")

        return subprocess.run(
            ["timeout", "30", "bash", str(scripts / "preflight.sh"), base_sha],
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=35,
            check=False,
        )


class TestPreflightGuards(unittest.TestCase):
    """Covers P0-1 TCB tokens, `@[expose]` on theorems, and Kissat `Proofs/`/`Spec/` guards."""

    def test_tcb_guard_rejects_added_tokens_and_avoids_false_positives(self) -> None:
        bad_snippets = [
            ("axiom", "module\naxiom badAx : False\n"),
            ("sorry", "module\ntheorem bad : True := by sorry\n"),
            ("admit", "module\ntheorem bad : True := by admit\n"),
            ("unsafe", "module\nunsafe def badUnsafe : Nat := 1\n"),
            ("unsafe_meta", "module\nmeta unsafe def badMeta : Nat := 1\n"),
            ("unsafe_eval", "module\ndef f : IO Nat := unsafe evalExpr Nat (Lean.mkConst ``Nat) d\n"),
            ("implemented_by", "module\n@[implemented_by fooImpl]\nopaque foo : Nat\n"),
            ("native_decide", "module\ntheorem bad : 1 = 1 := by native_decide\n"),
            ("bv_decide", "module\ntheorem bad (x : BitVec 8) : x = x := by bv_decide\n"),
        ]
        for label, src in bad_snippets:
            with self.subTest(label=label):
                res = _run_preflight(
                    {"README.md": "ok\n"},
                    {"LeanQbe/T/BadTcb.lean": src},
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("FAIL:", res.stderr)

        # `unsafe` is allowlisted for `examples/wordloop/WordLoopExec.lean` only.
        unsafe_src = "module\nunsafe def u : Nat := 0\n"
        res_allowed = _run_preflight(
            {"README.md": "ok\n"},
            {"examples/wordloop/WordLoopExec.lean": unsafe_src},
        )
        self.assertNotIn("forbidden TCB token `unsafe`", res_allowed.stderr)
        res_other = _run_preflight(
            {"README.md": "ok\n"},
            {"examples/wordloop/WordLoopCollatz.lean": unsafe_src},
        )
        self.assertIn("forbidden TCB token `unsafe`", res_other.stderr)

        # Untracked file introducing `unsafe` must also fail.
        res_untracked = _run_preflight(
            {"README.md": "ok\n"},
            {},
            untracked_files={"LeanQbeTest/T/NewUnsafe.lean": "module\nunsafe def u : Nat := 0\n"},
        )
        self.assertNotEqual(res_untracked.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_untracked.stderr)

        # Existing untouched `unsafe` in a modified file (plus mid-block-comment edit,
        # string literals, identifiers, `bv_decide_qbe/`, `archive/`) must NOT fail.
        base_existing = (
            "module\n"
            "/- multi-line block comment\n"
            "line 1\n"
            "-/\n"
            "unsafe def existingElab : Nat := 1\n"
            "def ok : Nat := 2\n"
        )
        head_existing = (
            "module\n"
            "/- multi-line block comment\n"
            "edited comment line mentioning unsafe sorry admit axiom bv_decide native_decide\n"
            "-/\n"
            "unsafe def existingElab : Nat := 1\n"
            "def ok : Nat := 3\n"
        )
        res_ok = _run_preflight(
            {
                "LeanQbe/T/SomeElab.lean": base_existing,
                "scripts/AuditAxioms.lean": (
                    "module\n"
                    "def helper : Nat := 1\n"
                    "unsafe enableInitializersExecution\n"
                ),
            },
            {
                "LeanQbe/T/SomeElab.lean": head_existing,
                "scripts/AuditAxioms.lean": (
                    "module\n"
                    "def helper : Nat := 2\n"
                    "unsafe enableInitializersExecution\n"
                ),
                "LeanQbe/T/CleanNames.lean": (
                    "module\n"
                    'def msg : String := s!"unsafe sorry admit axiom bv_decide native_decide"\n'
                    "def unsafeMod : Nat := 1\n"
                    "theorem unsafe_selfRec : True := trivial\n"
                    "theorem bv_decide_eq_ext : True := trivial\n"
                    "def isUnsafe : Bool := false\n"
                ),
                "bv_decide_qbe/Harness.lean": "unsafe def skip : Nat := 1\n",
                "archive/Old.lean": "unsafe def skip2 : Nat := 1\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

        res_audit_bad = _run_preflight(
            {"scripts/AuditAxioms.lean": "module\nunsafe enableInitializersExecution\n"},
            {
                "scripts/AuditAxioms.lean": (
                    "module\nunsafe enableInitializersExecution\nunsafe def bad : Nat := 1\n"
                )
            },
        )
        self.assertNotEqual(res_audit_bad.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_audit_bad.stderr)

    def test_expose_on_theorem_variants_rejected(self) -> None:
        bad_cases = [
            ("plain", "module\n@[expose] theorem bad1 : True := trivial\n"),
            ("private", "module\n@[expose] private theorem bad2 : True := trivial\n"),
            ("public", "module\n@[expose] public theorem bad3 : True := trivial\n"),
            ("public_first", "module\npublic @[expose] theorem bad4 : True := trivial\n"),
            ("multiline", "module\n@[expose]\npublic theorem bad5 : True := trivial\n"),
        ]
        for label, src in bad_cases:
            with self.subTest(label=label):
                res = _run_preflight(
                    {"README.md": "ok\n"},
                    {"LeanQbe/T/BadExpose.lean": src},
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("@[expose] on theorem/lemma", res.stderr)

        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/OkExpose.lean": (
                    "module\n"
                    "@[expose] def okVal : Nat := 1\n"
                    "public theorem ok_thm : okVal = 1 := rfl\n"
                )
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_proofs_public_section_guard(self) -> None:
        for path, body in (
            (
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean",
                "module\npublic section\ntheorem ok : True := trivial\nend\n",
            ),
            (
                "LeanQbe/T/Examples/Kissat/Proofs/Arena/Basic.lean",
                "module\n@[expose] public section\ndef h : Nat := 1\nend\n",
            ),
            (
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers.lean",
                "module\npublic section\ntheorem cert : True := trivial\nend\n",
            ),
        ):
            with self.subTest(path=path):
                res = _run_preflight({"README.md": "ok\n"}, {path: body})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("module-wide `public section` forbidden", res.stderr)

        # Clean Proofs/ leaf using `public theorem` + `private def`, comment mention,
        # Spec/ files, legacy Proof/ files, and grandfathered Config/Dimacs files must pass.
        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "-- Do not use `public section` here.\n"
                    "private def helper : Nat := 1\n"
                    "public theorem kissat_tiers_init_wp : helper = 1 := rfl\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean": (
                    "module\npublic section\n@[expose] def tiersInitSpec : Nat := 1\nend\n"
                ),
                "LeanQbe/T/Examples/Kissat/Proof/Arena/Wp0.lean": (
                    "module\npublic section\ntheorem legacy_ok : True := trivial\nend\n"
                ),
                "LeanQbe/T/Examples/Kissat/Proofs/Dimacs/kissat_is_digit.lean": (
                    "module\npublic section\ntheorem ok_dimacs : True := trivial\nend\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_base_no_spec_contracts(self) -> None:
        bad_specs = [
            (
                "expose_def",
                "module\n@[expose] def fooSpec : Spec [i64] [] := fun _ _ _ _ => True\n",
            ),
            (
                "public_def",
                "module\npublic def barSpec : Spec [] [] := fun _ _ _ _ => True\n",
            ),
            (
                "plain_def",
                "module\ndef bazSpec (x : Nat) : Spec [i64] [] := fun _ _ _ _ => True\n",
            ),
            (
                "multiline_def",
                "module\n@[expose] def wrapSpec\n    (x : Nat) : Spec [i64] [] :=\n  fun _ _ _ _ => True\n",
            ),
        ]
        for label, src in bad_specs:
            with self.subTest(label=label):
                res = _run_preflight(
                    {"README.md": "ok\n"},
                    {"LeanQbe/T/Examples/Kissat/Spec/Tiers/Base.lean": src},
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("not Base.lean", res.stderr)

        # Adding a `: Spec` (including former `wmGetSpec`) in Config/Base.lean must fail.
        res_cfg_new = _run_preflight(
            {"LeanQbe/T/Examples/Kissat/Spec/Config/Base.lean": "module\n"},
            {
                "LeanQbe/T/Examples/Kissat/Spec/Config/Base.lean": (
                    "module\n"
                    "@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n"
                    "@[expose] def newUnexpectedSpec : Spec [] [] := id\n"
                )
            },
        )
        self.assertNotEqual(res_cfg_new.returncode, 0)
        self.assertIn("newUnexpectedSpec", res_cfg_new.stderr)
        self.assertIn("wmGetSpec", res_cfg_new.stderr)

        # Valid Base.lean helpers (including `(s : Spec ...)` param) and per-fn Spec files must pass.
        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/Base.lean": (
                    "module\n"
                    "public section\n"
                    "@[expose] def tiersOk (n : Nat) : Prop := n > 0\n"
                    "@[expose] def specPred (s : Spec [i64] []) : Prop := True\n"
                    "@[expose] def specRec : SpecRec := default\n"
                    "end\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Config/Base.lean": (
                    "module\npublic section\n@[expose] def cfgOk (n : Nat) : Prop := n > 0\nend\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "@[expose] def tiersInitSpec : Spec [i64] [] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_get_watermark.lean": (
                    "module\n"
                    "@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_set_watermark.lean": (
                    "module\n"
                    "@[expose] def wmSetSpec : Spec [i64, i64, i64] [] := id\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_hub_no_spec_contracts(self) -> None:
        for label, src in (
            (
                "def_spec",
                "module\n@[expose] def tiersInitSpec : Spec [i64] [] := id\n",
            ),
            (
                "abbrev_spec",
                "module\nabbrev tiersAbbrevSpec : Spec [] [] := id\n",
            ),
        ):
            with self.subTest(label=label):
                res = _run_preflight(
                    {"README.md": "ok\n"},
                    {"LeanQbe/T/Examples/Kissat/Spec/Tiers.lean": src},
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("Spec/<Subsys>.lean hub", res.stderr)

        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Spec/Tiers.lean": (
                    "module\n"
                    "@[expose] def specs : List SpecEntry := []\n"
                    "def helper (s : Spec [i64] []) : Prop := True\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/UnsatPkg.lean": (
                    "module\n@[expose] def solveBytesSpec : Spec [i64, i64] [.bool] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/HdrRecord.lean": "module\ndef h : Nat := 1\n",
                "LeanQbe/T/Examples/Kissat/Spec/HdrFrame.lean": "module\ndef f : Nat := 1\n",
                "LeanQbe/T/Examples/Kissat/Spec/Ref.lean": "module\ndef r : Nat := 1\n",
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_no_grab_bag_filenames(self) -> None:
        for fname in (
            "Spec.lean",
            "Specs.lean",
            "Contracts.lean",
            "Contracts0.lean",
            "Contracts12.lean",
            "All.lean",
        ):
            with self.subTest(fname=fname):
                res = _run_preflight(
                    {"README.md": "ok\n"},
                    {f"LeanQbe/T/Examples/Kissat/Spec/Tiers/{fname}": ""},
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("grab-bag Spec filename", res.stderr)

        # Shared combinator library Spec/Lib/Contracts.lean is explicitly exempted.
        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Spec/Lib/Contracts.lean": (
                    "module\n"
                    "@[expose] def PureContract.toSpec : Spec [] [] := id\n"
                    "@[expose] def PureContract.det : Spec [] [] := id\n"
                    "@[expose] def StateContract.toSpec : Spec [] [] := id\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_spec_per_fn_naming_and_cardinality(self) -> None:
        bad_cases = [
            (
                "wp_filename",
                "LeanQbe/T/Examples/Kissat/Spec/Kitten/WpInit.lean",
                "module\n@[expose] def kittenInitSpec : Spec [i64] [] := id\n",
                "lowercase snake_case C fn name",
            ),
            (
                "helper_filename_with_spec",
                "LeanQbe/T/Examples/Kissat/Spec/Kitten/Layout.lean",
                "module\n@[expose] def straySpec : Spec [] [] := id\n",
                "lowercase snake_case C fn name",
            ),
            (
                "private_filename_with_spec",
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/Private.lean",
                "module\n@[expose] def privSpec : Spec [] [] := id\n",
                "lowercase snake_case C fn name",
            ),
            (
                "nested_subdir_with_spec",
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/Sub/kissat_tiers_init.lean",
                "module\n@[expose] def tiersInitSpec : Spec [] [] := id\n",
                "lowercase snake_case C fn name",
            ),
            (
                "two_unrelated_specs",
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean",
                (
                    "module\n"
                    "@[expose] def tiersInitSpec : Spec [i64] [] := id\n"
                    "@[expose] def tiersUpdateSpec : Spec [i64] [] := id\n"
                ),
                "at most 1 `: Spec` contract",
            ),
            (
                "three_specs_even_if_related",
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean",
                (
                    "module\n"
                    "@[expose] def tiersInitImplSpec : Spec [i64] [] := id\n"
                    "@[expose] def tiersInitAuxSpec : Spec [i64] [] := id\n"
                    "@[expose] def tiersInitSpec : Spec [i64] [] := tiersInitImplSpec\n"
                ),
                "at most 1 `: Spec` contract",
            ),
        ]
        for label, path, body, expected_msg in bad_cases:
            with self.subTest(label=label):
                res = _run_preflight({"README.md": "ok\n"}, {path: body})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn(expected_msg, res.stderr)

        res_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Spec/Kitten/Layout.lean": (
                    "module\n@[expose] def k6Words : Nat := 32\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Kitten/State.lean": (
                    "module\nstructure K6State where\n  nv : Nat\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Kitten/Mem.lean": (
                    "module\n@[expose] def k6Mem : Prop := True\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Ref/Sweep.lean": (
                    "module\n@[expose] def refOnlySpec : Spec [] [] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Float64/f64u_add.lean": (
                    "module\n@[expose] def f64uAddSpec : Spec [i64, i64] [i64] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Decide/kissat_next_random_decision.lean": (
                    "module\n"
                    "@[expose] def nextRandomDecisionLevelSpec : Spec [i64, i64] [i64] := id\n"
                    "@[expose] def nextRandomDecisionSpec : Spec [i64] [i64] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "@[expose] def tiersHelperSpec : Spec [i64] [] := id\n"
                    "@[expose] def kissatTiersInitSpec : Spec [i64] [] := tiersHelperSpec\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_kissat_proofs_no_wp_grab_bags_and_no_legacy_proof_imports(self) -> None:
        for wp_path in (
            "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Wp0.lean",
            "LeanQbe/T/Examples/Kissat/Proofs/Kitten/WpAddClause.lean",
            "LeanQbe/T/Examples/Kissat/Proofs/Sub/Nested/WpFinish.lean",
        ):
            with self.subTest(wp_path=wp_path):
                res = _run_preflight({"README.md": "ok\n"}, {wp_path: ""})
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("legacy `Wp*.lean` grab-bag filename forbidden", res.stderr)

        base_with_legacy = {
            "LeanQbe/T/Examples/Kissat/Proof/Arena/Wp0.lean": "module\ndef legacy : Nat := 1\n",
            "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Basic.lean": "module\ndef h : Nat := 1\n",
        }
        for label, bad_path in (
            ("spec_imports_legacy_proof", "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean"),
            ("proofs_imports_legacy_proof", "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean"),
        ):
            with self.subTest(label=label):
                res = _run_preflight(
                    base_with_legacy,
                    {
                        bad_path: (
                            "module\n"
                            "import LeanQbe.T.Examples.Kissat.Proof.Arena.Wp0\n"
                            "def ok : Nat := 1\n"
                        )
                    },
                )
                self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
                self.assertIn("forbidden legacy `Kissat.Proof.*` import", res.stderr)

        res_ok = _run_preflight(
            base_with_legacy,
            {
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/Basic1.lean": "module\ndef h1 : Nat := 1\n",
                "LeanQbe/T/Examples/Kissat/Proofs/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic\n"
                    "public theorem kissat_tiers_init_wp : True := trivial\n"
                ),
                "LeanQbe/T/Examples/Kissat/Proof/Kitten/WpAddClause.lean": (
                    "module\ndef legacy_ok : Nat := 1\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_arisca_spec_cardinality_and_ar_build_r_universe(self) -> None:
        # (a) Arisca Spec/Parse/ar_pnum.lean with 2 unrelated specs -> FAIL.
        res_bad = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Arisca/Spec/Parse/ar_pnum.lean": (
                    "module\n"
                    "@[expose] def arPnumSpec : Spec [i64] [i64] := id\n"
                    "@[expose] def arPchSpec : Spec [i64] [i64] := id\n"
                ),
            },
        )
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("at most 1 `: Spec` contract", res_bad.stderr)

        # Uppercase C-fn stem `ar_build_R` must PASS when present in Arisca/Src/Poly.lean.
        res_ok = _run_preflight(
            {
                "LeanQbe/T/Examples/Arisca/Src/Poly.lean": (
                    'module\narisca_c0! poly "\nvoid ar_build_R(u64 x) { }\n"\n'
                ),
            },
            {
                "LeanQbe/T/Examples/Arisca/Spec/Poly/ar_build_R.lean": (
                    "module\n@[expose] def arBuildRSpec : Spec [i64] [] := id\n"
                ),
                "LeanQbe/T/Examples/Arisca/Proofs/Poly/ar_build_R.lean": (
                    "module\npublic theorem ar_build_R_wp : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

        # Unknown C fn stem in Spec/Poly when Src/Poly.lean exists -> FAIL.
        res_unknown_fn = _run_preflight(
            {
                "LeanQbe/T/Examples/Arisca/Src/Poly.lean": (
                    'module\narisca_c0! poly "\nvoid ar_build_R(u64 x) { }\n"\n'
                ),
            },
            {
                "LeanQbe/T/Examples/Arisca/Spec/Poly/ar_not_a_fn.lean": (
                    "module\n@[expose] def arNotAFnSpec : Spec [i64] [] := id\n"
                ),
            },
        )
        self.assertNotEqual(res_unknown_fn.returncode, 0)
        self.assertIn("is not a C function", res_unknown_fn.stderr)

    def test_bitblast_proofs_no_wp_grab_bag(self) -> None:
        # (b) Bitblast/Proofs/OpsCore/Wp0.lean -> FAIL.
        res = _run_preflight(
            {"README.md": "ok\n"},
            {"LeanQbe/T/Examples/Bitblast/Proofs/OpsCore/Wp0.lean": "module\ndef x : Nat := 1\n"},
        )
        self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("legacy `Wp*.lean` grab-bag filename forbidden in Bitblast/Proofs/", res.stderr)

    def test_lcnf_and_cross_scope_legacy_proof_imports_rejected(self) -> None:
        # (c) LeanLCNF/Runtime/Proofs/Strings/lcnf_string_push.lean importing LcnfC0ContainersProof2 -> FAIL.
        res_lcnf = _run_preflight(
            {"LeanQbe/T/LeanLCNF/LcnfC0ContainersProof2.lean": "module\ndef x : Nat := 1\n"},
            {
                "LeanQbe/T/LeanLCNF/Runtime/Proofs/Strings/lcnf_string_push.lean": (
                    "module\n"
                    "import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof2\n"
                    "public theorem lcnf_string_push_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_lcnf.returncode, 0, res_lcnf.stdout + res_lcnf.stderr)
        self.assertIn("forbidden legacy `LeanLCNF.LcnfC0*Proof/Spec` import", res_lcnf.stderr)

        # Cross-scope legacy import (Arisca/Spec importing Bitblast.Proof.*) -> FAIL.
        res_cross = _run_preflight(
            {"LeanQbe/T/Examples/Bitblast/Proof/Aig.lean": "module\ndef x : Nat := 1\n"},
            {
                "LeanQbe/T/Examples/Arisca/Spec/Parse/ar_pnum.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Bitblast.Proof.Aig\n"
                    "@[expose] def arPnumSpec : Spec [i64] [i64] := id\n"
                ),
            },
        )
        self.assertNotEqual(res_cross.returncode, 0, res_cross.stdout + res_cross.stderr)
        self.assertIn("forbidden legacy `Bitblast.Proof.*` import", res_cross.stderr)

    def test_r7_framecalc_check_required_and_gf_touch_fails(self) -> None:
        # (d) FC file with framecalc.check false -> FAIL; unset -> FAIL; true -> PASS.
        fc_path = "LeanQbe/T/Examples/Arisca/Proofs/Parse/ar_pnum.lean"
        res_false = _run_preflight(
            {"README.md": "ok\n"},
            {
                fc_path: (
                    "module\n"
                    "set_option framecalc.check false\n"
                    "public theorem ar_pnum_wp : True := by\n"
                    "  fsteps\n"
                ),
            },
        )
        self.assertNotEqual(res_false.returncode, 0, res_false.stdout + res_false.stderr)
        self.assertIn("framecalc.check false", res_false.stderr)

        res_unset = _run_preflight(
            {"README.md": "ok\n"},
            {
                fc_path: (
                    "module\n"
                    "public theorem ar_pnum_wp : True := by\n"
                    "  framecalc\n"
                ),
            },
        )
        self.assertNotEqual(res_unset.returncode, 0, res_unset.stdout + res_unset.stderr)
        self.assertIn("missing `set_option framecalc.check true`", res_unset.stderr)

        res_true = _run_preflight(
            {"README.md": "ok\n"},
            {
                fc_path: (
                    "module\n"
                    "set_option framecalc.check true\n"
                    "public theorem ar_pnum_wp : True := by\n"
                    "  fsteps\n"
                ),
            },
        )
        self.assertEqual(res_true.returncode, 0, res_true.stdout + res_true.stderr)

        # Touching a grandfathered Kissat file without flipping to `framecalc.check true` -> FAIL.
        if c0_layout.KISSAT_GF_FC_CHECK_OFF:
            gf_path = sorted(c0_layout.KISSAT_GF_FC_CHECK_OFF)[0]
            gf_thm = f"{Path(gf_path).stem}_wp"
            res_gf_bad = _run_preflight(
                {
                    gf_path: (
                        "module\n"
                        "set_option framecalc.check false\n"
                        f"public theorem {gf_thm} : True := by\n"
                        "  fsteps\n"
                    ),
                },
                {
                    gf_path: (
                        "module\n"
                        "set_option framecalc.check false\n"
                        f"public theorem {gf_thm} : True := by\n"
                        "  fsteps -- touched\n"
                    ),
                },
            )
            self.assertNotEqual(res_gf_bad.returncode, 0, res_gf_bad.stdout + res_gf_bad.stderr)
            self.assertIn("grandfathered file modified", res_gf_bad.stderr)

            res_gf_fixed = _run_preflight(
                {
                    gf_path: (
                        "module\n"
                        "set_option framecalc.check false\n"
                        f"public theorem {gf_thm} : True := by\n"
                        "  fsteps\n"
                    ),
                },
                {
                    gf_path: (
                        "module\n"
                        "set_option framecalc.check true\n"
                        f"public theorem {gf_thm} : True := by\n"
                        "  fsteps\n"
                    ),
                },
            )
            self.assertEqual(res_gf_fixed.returncode, 0, res_gf_fixed.stdout + res_gf_fixed.stderr)
        else:
            syn_gf = "LeanQbe/T/Examples/Kissat/Proofs/Arena/kissat_arena_next.lean"
            syn_scope = dataclasses.replace(c0_layout.KISSAT, gf_fc_check_off=frozenset({syn_gf}))
            bad_src = (
                "module\n"
                "set_option framecalc.check false\n"
                "public theorem kissat_arena_next_wp : True := by\n"
                "  fsteps\n"
            )
            good_src = (
                "module\n"
                "set_option framecalc.check true\n"
                "public theorem kissat_arena_next_wp : True := by\n"
                "  fsteps\n"
            )
            with tempfile.TemporaryDirectory() as td, mock.patch.object(
                c0_layout, "SCOPES", (syn_scope,)
            ):
                bad_errs = c0_layout.check_changed_file(
                    syn_gf, bad_src, strip_lean_code(bad_src).splitlines(), {4}, Path(td),
                    fail_on_gf_r7=True,
                )
                self.assertTrue(any("grandfathered file modified" in e for e in bad_errs), bad_errs)
                good_errs = c0_layout.check_changed_file(
                    syn_gf, good_src, strip_lean_code(good_src).splitlines(), {2}, Path(td),
                    fail_on_gf_r7=True,
                )
                self.assertEqual(good_errs, [])

    def test_r10_legacy_ratchet_and_new_legacy_wp_ban(self) -> None:
        # (e) Self-contained legacy ratchet fixture: +1 line above baseline -> FAIL; -10 lines -> PASS.
        legacy_path = "LeanQbe/T/Examples/Arisca/Proof/SynthLegacy.lean"
        baseline_entry = "scripts/c0_legacy_baseline.d/" + c0_layout.sanitize_baseline_path(legacy_path)
        base_loc = 120
        base_lines = ["module"] + [f"-- line {i}" for i in range(base_loc - 1)]
        synth_baseline_txt = f"{base_loc}\n"
        res_grow = _run_preflight(
            {
                legacy_path: "\n".join(base_lines) + "\n",
                baseline_entry: synth_baseline_txt,
            },
            {legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n"},
        )
        self.assertNotEqual(res_grow.returncode, 0, res_grow.stdout + res_grow.stderr)
        self.assertIn(f"legacy file grew from {base_loc} to {base_loc + 1} LOC", res_grow.stderr)

        res_shrink = _run_preflight(
            {
                legacy_path: "\n".join(base_lines) + "\n",
                baseline_entry: synth_baseline_txt,
            },
            {legacy_path: "\n".join(base_lines[:-10]) + "\n"},
        )
        self.assertEqual(res_shrink.returncode, 0, res_shrink.stdout + res_shrink.stderr)

        # (f) New Cec/Proof/Foo.lean with `theorem cec_x_wp` -> FAIL.
        res_cec = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Cec/Proof/Foo.lean": (
                    "module\n"
                    "public theorem cec_x_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_cec.returncode, 0, res_cec.stdout + res_cec.stderr)
        self.assertIn("forbidden from defining public C-fn WP theorem `cec_x_wp`", res_cec.stderr)

        # New Bitblast/Proof/NewFoo.lean defining a known C-fn `_wp` -> FAIL.
        res_bb_wp = _run_preflight(
            {"LeanQbe/T/Examples/Bitblast/Src/Aig.lean": 'module\nbitblast_c0! aig "\nu32 bv_aig_not(u32 x) { return x ^ 1u; }\n"\n'},
            {
                "LeanQbe/T/Examples/Bitblast/Proof/NewFoo.lean": (
                    "module\n"
                    "public theorem bv_aig_not_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_bb_wp.returncode, 0, res_bb_wp.stdout + res_bb_wp.stderr)
        self.assertIn("forbidden from defining public C-fn WP theorem `bv_aig_not_wp`", res_bb_wp.stderr)

        # New Kissat/Proof/Reduce/ShimTest.lean defining `*_legacy_le` (no `_wp`) -> PASS.
        res_shim = _run_preflight(
            {"README.md": "ok\n"},
            {
                "LeanQbe/T/Examples/Kissat/Proof/Reduce/ShimTest.lean": (
                    "module\n"
                    "public theorem kissat_reduce_legacy_le : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_shim.returncode, 0, res_shim.stdout + res_shim.stderr)

        # Bumping baseline entry without `C0-Legacy-Growth:` commit trailer -> FAIL; with trailer -> PASS.
        bumped_txt = f"{base_loc + 1}\n"
        res_no_trailer = _run_preflight(
            {
                legacy_path: "\n".join(base_lines) + "\n",
                baseline_entry: synth_baseline_txt,
            },
            {
                legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n",
                baseline_entry: bumped_txt,
            },
        )
        self.assertNotEqual(res_no_trailer.returncode, 0)
        self.assertIn("C0-Legacy-Growth:", res_no_trailer.stderr)

        res_with_trailer = _run_preflight(
            {
                legacy_path: "\n".join(base_lines) + "\n",
                baseline_entry: synth_baseline_txt,
            },
            {
                legacy_path: "\n".join(base_lines + ["-- extra"]) + "\n",
                baseline_entry: bumped_txt,
            },
            commit_msg="chore: temporary growth\n\nC0-Legacy-Growth: test approved growth\n",
        )
        self.assertEqual(res_with_trailer.returncode, 0, res_with_trailer.stdout + res_with_trailer.stderr)

    def test_r8_one_home_and_r9_one_way_hubs(self) -> None:
        # (g) Leaf importing Spec.Parse hub -> FAIL; exempt Spec.Ctx or leaf Spec.Parse.ar_pnum -> PASS.
        res_hub = _run_preflight(
            {"LeanQbe/T/Examples/Arisca/Spec/Parse.lean": "module\ndef h : Nat := 1\n"},
            {
                "LeanQbe/T/Examples/Arisca/Proofs/Poly/ar_mcmp.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Arisca.Spec.Parse\n"
                    "public theorem ar_mcmp_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_hub.returncode, 0, res_hub.stdout + res_hub.stderr)
        self.assertIn("one-way hub violation", res_hub.stderr)

        res_ok_leaf = _run_preflight(
            {
                "LeanQbe/T/Examples/Arisca/Spec/Ctx.lean": "module\ndef ctx : Nat := 1\n",
                "LeanQbe/T/Examples/Arisca/Spec/Parse/ar_pnum.lean": (
                    "module\n@[expose] def arPnumSpec : Spec [i64] [i64] := id\n"
                ),
            },
            {
                "LeanQbe/T/Examples/Arisca/Proofs/Poly/ar_mcmp.lean": (
                    "module\n"
                    "import LeanQbe.T.Examples.Arisca.Spec.Ctx\n"
                    "import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pnum\n"
                    "public theorem ar_mcmp_wp : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_ok_leaf.returncode, 0, res_ok_leaf.stdout + res_ok_leaf.stderr)

        # R8: public `<c_fn>_wp` in wrong home -> FAIL; `-- c0-scc:` -> PASS.
        src_parse = 'module\narisca_c0! parse "\nu32 ar_pnum(u64 x) { return 0; }\nu32 ar_pch(u64 x) { return 0; }\n"\n'
        res_wrong_home = _run_preflight(
            {"LeanQbe/T/Examples/Arisca/Src/Parse.lean": src_parse},
            {
                "LeanQbe/T/Examples/Arisca/Proofs/Parse/Helpers.lean": (
                    "module\n"
                    "public theorem ar_pnum_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_wrong_home.returncode, 0, res_wrong_home.stdout + res_wrong_home.stderr)
        self.assertIn("may live only in", res_wrong_home.stderr)

        res_scc = _run_preflight(
            {"LeanQbe/T/Examples/Arisca/Src/Parse.lean": src_parse},
            {
                "LeanQbe/T/Examples/Arisca/Proofs/Parse/ar_pnum.lean": (
                    "module\n"
                    "-- c0-scc: ar_pnum ar_pch\n"
                    "public theorem ar_pnum_wp : True := trivial\n"
                    "public theorem ar_pch_wp : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_scc.returncode, 0, res_scc.stdout + res_scc.stderr)

    def test_r11_ported_function_lock(self) -> None:
        # (h) Proofs/Parse/ar_pnum.lean present + legacy ParseBase.lean with >3L ar_pnum_wp -> FAIL.
        parse_base = "LeanQbe/T/Examples/Arisca/Proof/ParseBase.lean"
        full_wp = (
            "module\n"
            "public theorem ar_pnum_wp : True := by\n"
            "  have h1 : True := trivial\n"
            "  have h2 : True := trivial\n"
            "  have h3 : True := trivial\n"
            "  exact h3\n"
        )
        res_bad = _run_preflight(
            {parse_base: full_wp},
            {
                "LeanQbe/T/Examples/Arisca/Proofs/Parse/ar_pnum.lean": (
                    "module\npublic theorem ar_pnum_wp : True := trivial\n"
                ),
            },
        )
        self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
        self.assertIn("R11 ported-function lock", res_bad.stderr)

        # Replacing legacy ar_pnum_wp with <= 3-line shell -> PASS.
        shell_wp = (
            "module\n"
            "public theorem ar_pnum_wp : True :=\n"
            "  trivial\n"
        )
        res_ok = _run_preflight(
            {parse_base: full_wp},
            {
                parse_base: shell_wp,
                "LeanQbe/T/Examples/Arisca/Proofs/Parse/ar_pnum.lean": (
                    "module\npublic theorem ar_pnum_wp : True := trivial\n"
                ),
            },
        )
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

    def test_large_file_git_history_guard(self) -> None:
        # Step 1c: (1) 105 KiB non-.lean -> FAIL; (2) 260 KiB .lean -> FAIL;
        # (3) 50 KiB .txt / 120 KiB .lean -> PASS; (4) deleting/shrinking >100 KiB -> PASS.
        res_big_data = _run_preflight(
            {"README.md": "ok\n"},
            {"docs/big.xml": "x" * (105 * 1024)},
        )
        self.assertNotEqual(res_big_data.returncode, 0, res_big_data.stdout + res_big_data.stderr)
        self.assertIn("large non-.lean file", res_big_data.stderr)

        big_lean_line = "-- " + ("a" * 77) + "\n"  # 80 bytes/line
        res_big_lean = _run_preflight(
            {"README.md": "ok\n"},
            {"LeanQbe/T/BigBlob.lean": "module\n" + (big_lean_line * 3330)},
        )
        self.assertNotEqual(res_big_lean.returncode, 0, res_big_lean.stdout + res_big_lean.stderr)
        self.assertIn("large .lean file", res_big_lean.stderr)

        res_small_ok = _run_preflight(
            {"README.md": "ok\n"},
            {
                "docs/ok.txt": "x" * (50 * 1024),
                "LeanQbe/T/OkSize.lean": "module\n" + (big_lean_line * 1500),
            },
        )
        self.assertEqual(res_small_ok.returncode, 0, res_small_ok.stdout + res_small_ok.stderr)

        res_shrink_ok = _run_preflight(
            {"third_party/old_big.txt": "x" * (150 * 1024)},
            {"third_party/old_big.txt": "x" * (110 * 1024)},
        )
        self.assertEqual(res_shrink_ok.returncode, 0, res_shrink_ok.stdout + res_shrink_ok.stderr)

        res_grow_existing_bad = _run_preflight(
            {"third_party/old_big.txt": "x" * (150 * 1024)},
            {"third_party/old_big.txt": "x" * (160 * 1024)},
        )
        self.assertNotEqual(res_grow_existing_bad.returncode, 0)
        self.assertIn("large non-.lean file", res_grow_existing_bad.stderr)

        res_delete_ok = _run_preflight(
            {"third_party/old_big.txt": "x" * (150 * 1024)},
            {},
            delete_files=("third_party/old_big.txt",),
        )
        self.assertEqual(res_delete_ok.returncode, 0, res_delete_ok.stdout + res_delete_ok.stderr)

    def test_baseline_cli_shrink_only_prune_and_allow_growth(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scripts").mkdir()
            poly1 = root / "LeanQbe/T/Examples/Arisca/Proof/Poly1.lean"
            poly1.parent.mkdir(parents=True, exist_ok=True)
            poly1.write_text("module\ndef x : Nat := 1\n", encoding="utf-8")

            self.assertEqual(
                c0_layout.main(["baseline", "--root", str(root), "--write"]),
                0,
            )
            bpath = root / c0_layout.BASELINE_REL_PATH
            self.assertEqual(c0_layout.load_legacy_baseline(bpath), {
                "LeanQbe/T/Examples/Arisca/Proof/Poly1.lean": 2,
            })

            # Growth rejected without --allow-growth.
            poly1.write_text("module\ndef x : Nat := 1\ndef y : Nat := 2\n", encoding="utf-8")
            self.assertNotEqual(
                c0_layout.main(["baseline", "--root", str(root), "--write"]),
                0,
            )
            # Allowed with --allow-growth "<reason>".
            self.assertEqual(
                c0_layout.main([
                    "baseline", "--root", str(root), "--write", "--allow-growth", "test reason"
                ]),
                0,
            )
            self.assertEqual(c0_layout.load_legacy_baseline(bpath)[
                "LeanQbe/T/Examples/Arisca/Proof/Poly1.lean"
            ], 3)

            # Deleting the file and running --prune removes it.
            poly1.unlink()
            self.assertEqual(
                c0_layout.main(["baseline", "--root", str(root), "--prune"]),
                0,
            )
            self.assertEqual(c0_layout.load_legacy_baseline(bpath), {})

    def test_grandfather_sets_self_pruning_and_repo_audit_clean(self) -> None:
        # Self-pruning: every gf_* entry in SCOPES must still exist AND still violate its rule.
        cfn_cache: dict[tuple[str, str], frozenset[str] | None] = {}
        for scope in c0_layout.SCOPES:
            for rel in sorted(scope.gf_public_section):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_public_section file: {rel}")
                cleaned = strip_lean_code(p.read_text(encoding="utf-8"))
                self.assertTrue(
                    any(c0_layout.PUBLIC_SECTION_RE.match(ln.strip()) for ln in cleaned.splitlines()),
                    f"Fixed gf_public_section entry should be pruned: {rel}",
                )

            for rel, defs in sorted(scope.gf_spec_base_defs.items()):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_spec_base_defs file: {rel}")
                raw = p.read_text(encoding="utf-8")
                raw_lines = raw.splitlines()
                cleaned_lines = strip_lean_code(raw).splitlines()
                while len(cleaned_lines) < len(raw_lines):
                    cleaned_lines.append("")
                found_names = {sd.name for sd in c0_layout.extract_spec_defs(raw_lines, cleaned_lines)}
                for d in defs:
                    self.assertIn(d, found_names, f"Fixed gf_spec_base_defs `{d}` in {rel} should be pruned")

            for rel in sorted(scope.gf_fc_check_off):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_fc_check_off file: {rel}")
                cleaned = strip_lean_code(p.read_text(encoding="utf-8"))
                self.assertRegex(cleaned, c0_layout.FC_TACTIC_RE, f"No FC tactics left in {rel}")
                has_true = bool(c0_layout.FC_CHECK_TRUE_RE.search(cleaned))
                has_false = bool(c0_layout.FC_CHECK_FALSE_RE.search(cleaned))
                self.assertFalse(
                    has_true and not has_false,
                    f"Fixed gf_fc_check_off entry should be pruned: {rel}",
                )

            for rel in sorted(scope.gf_spec_fn_universe):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_spec_fn_universe file: {rel}")
                subsys = p.relative_to(REPO_ROOT / scope.root / "Spec").parts[0]
                cfns = c0_layout.extract_subsys_cfns(scope, subsys, REPO_ROOT, cfn_cache)
                self.assertIsNotNone(cfns)
                self.assertNotIn(p.stem, cfns or (), f"Fixed gf_spec_fn_universe should be pruned: {rel}")

            for rel in sorted(scope.gf_proofs_fn_home):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_proofs_fn_home file: {rel}")
                subsys = p.relative_to(REPO_ROOT / scope.root / "Proofs").parts[0]
                cfns = c0_layout.extract_subsys_cfns(scope, subsys, REPO_ROOT, cfn_cache)
                self.assertIsNotNone(cfns)
                self.assertNotIn(p.stem, cfns or (), f"Fixed gf_proofs_fn_home should be pruned: {rel}")

            for rel, hubs in sorted(scope.gf_hub_imports.items()):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_hub_imports file: {rel}")
                _, imps = parse_imports_text(p.read_text(encoding="utf-8"))
                imp_mods = {imp.module for imp in imps}
                for h in hubs:
                    self.assertIn(h, imp_mods, f"Fixed gf_hub_imports `{h}` in {rel} should be pruned")

            ported = c0_layout._collect_ported_fns(scope, REPO_ROOT)
            for rel, thms in sorted(scope.gf_ported_lock.items()):
                p = REPO_ROOT / rel
                self.assertTrue(p.is_file(), f"Missing gf_ported_lock file: {rel}")
                raw = p.read_text(encoding="utf-8")
                raw_lines = raw.splitlines()
                cleaned_lines = strip_lean_code(raw).splitlines()
                while len(cleaned_lines) < len(raw_lines):
                    cleaned_lines.append("")
                uses_mod, _ = parse_imports_text(raw)
                wp_map = {
                    wt.name: wt.body_lines
                    for wt in c0_layout.extract_wp_theorems(raw_lines, cleaned_lines, uses_mod)
                }
                for thm in thms:
                    fn = thm[:-3]
                    self.assertIn(fn, ported, f"Ported proof missing for gf_ported_lock `{thm}`")
                    self.assertGreater(
                        wp_map.get(thm, 0), 3,
                        f"Fixed gf_ported_lock `{thm}` in {rel} should be pruned",
                    )

        audit = c0_layout.audit_scopes(REPO_ROOT)
        self.assertTrue(audit["ok"], f"Unexpected audit violations: {audit['violations']}")

    def test_preflight_triggers_claims_parity_when_claims_change(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            scripts = root / "scripts"
            scripts.mkdir()
            for name in (
                "preflight.sh",
                "lean_imports.py",
                "c0_layout.py",
                "check_claims_parity.py",
            ):
                shutil.copy2(SCRIPTS_DIR / name, scripts / name)
            for dname in ("c0_scopes.d", "c0_legacy_baseline.d"):
                shutil.copytree(SCRIPTS_DIR / dname, scripts / dname)
            (scripts / "check_firewall.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            (scripts / "sync_hubs.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
            (root / "LeanQbe/Claims/X64/Machine.lean").parent.mkdir(parents=True, exist_ok=True)
            (root / "LeanQbe/Claims/Arm64/Machine.lean").parent.mkdir(parents=True, exist_ok=True)
            (root / "LeanQbe/Claims/X64/Machine.lean").write_text("module\n", encoding="utf-8")
            (root / "LeanQbe/Claims/Arm64/Machine.lean").write_text("module\n", encoding="utf-8")
            _git(root, "init")
            _git(root, "config", "user.name", "Test")
            _git(root, "config", "user.email", "test@example.com")
            _git(root, "config", "commit.gpgsign", "false")
            _git(root, "add", "-A")
            _git(root, "commit", "-m", "base")
            base_sha = _git(root, "rev-parse", "HEAD").stdout.strip()

            (root / "LeanQbe/Claims/X64/OnlyX64.lean").write_text(
                "module\ntheorem bad_x64_only : True := trivial\n", encoding="utf-8"
            )
            res = subprocess.run(
                ["timeout", "30", "bash", str(scripts / "preflight.sh"), base_sha],
                cwd=str(root),
                capture_output=True,
                text=True,
                timeout=35,
                check=False,
            )
            self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("LeanQbe/Claims/ X64/Arm64 parity guard", res.stdout)
            self.assertIn("missing Arm64 counterpart", res.stderr)


class TestNativeStaticGuard(unittest.TestCase):
    """Positive and negative regression tests for `native/check.sh --static-only`."""

    def _run_native_static(self, files: dict[str, str]) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
            (root / "lean-toolchain").write_text("leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8")
            (root / "native" / "lean-toolchain").parent.mkdir(parents=True, exist_ok=True)
            (root / "native" / "lean-toolchain").write_text(
                "leanprover/lean4:nightly-2026-11-08\n", encoding="utf-8"
            )
            chk = root / "native" / "check.sh"
            chk.write_text((REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8"), encoding="utf-8")
            for rel, body in files.items():
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
            return subprocess.run(
                ["bash", str(chk), "--static-only"],
                cwd=root,
                capture_output=True,
                text=True,
                check=False,
            )

    def test_native_static_guard_rejects_violations(self) -> None:
        good_native = (
            "module\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        ok = self._run_native_static({"native/LeanQbeNative.lean": good_native})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)

        bad_imp = self._run_native_static(
            {"native/LeanQbeNative.lean": "module\nimport LeanQbe.T.IL\n" + good_native[7:]}
        )
        self.assertNotEqual(bad_imp.returncode, 0)
        self.assertIn("must import Init only", bad_imp.stderr)

        bad_pub = self._run_native_static(
            {
                "native/LeanQbeNative.lean": (
                    'module\n@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
                    "opaque badPub : IO Unit\n"
                )
            }
        )
        self.assertNotEqual(bad_pub.returncode, 0)
        self.assertIn("must be `private`", bad_pub.stderr)

        bad_rc = self._run_native_static(
            {
                "native/LeanQbeNative.lean": (
                    'module\n@[extern c inline "({ lean_dec_ref(#1); lean_io_result_mk_ok(lean_box(0)); })"]\n'
                    "private opaque badRc (x : ByteArray) : IO Unit\n"
                )
            }
        )
        self.assertNotEqual(bad_rc.returncode, 0)
        self.assertIn("forbidden refcount op", bad_rc.stderr)

        bad_digraph = self._run_native_static(
            {
                "native/LeanQbeNative.lean": (
                    'module\n@[extern c inline "({ %:if 1\\n lean_io_result_mk_ok(lean_box(0)); %:endif\\n })"]\n'
                    "private opaque badDg : IO Unit\n"
                )
            }
        )
        self.assertNotEqual(bad_digraph.returncode, 0)
        self.assertIn("forbidden `%:` digraph", bad_digraph.stderr)

        many_lines = "\n".join(f"  int x{i} = {i};" for i in range(42))
        bad_cap = self._run_native_static(
            {
                "native/LeanQbeNative.lean": (
                    f'module\n@[extern c inline "({{\n{many_lines}\n  lean_io_result_mk_ok(lean_box(0));\n}})"]\n'
                    "private opaque badCap : IO Unit\n"
                )
            }
        )
        self.assertNotEqual(bad_cap.returncode, 0)
        self.assertIn("exceeds <= 40 limit", bad_cap.stderr)

        bad_import_all = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "LeanQbeTest/T/Bypass.lean": "module\nimport all LeanQbeNative\n",
            }
        )
        self.assertNotEqual(bad_import_all.returncode, 0)
        self.assertIn("forbidden `import all LeanQbeNative`", bad_import_all.stderr)

        bad_root_collision = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/LeanQbe/Collision.lean": "module\ndef x : Nat := 1\n",
            }
        )
        self.assertNotEqual(bad_root_collision.returncode, 0)
        self.assertIn("collides with root LeanQbe", bad_root_collision.stderr)

        bad_extra_imp = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Extra.lean": "module\nimport LeanQbeNative\n",
            }
        )
        self.assertNotEqual(bad_extra_imp.returncode, 0)
        self.assertIn("must import Init only", bad_extra_imp.stderr)

        bad_test_imp = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Test/BadTest.lean": "module\nimport LeanQbe.T.IL\n",
            }
        )
        self.assertNotEqual(bad_test_imp.returncode, 0)
        self.assertIn("forbidden test import", bad_test_imp.stderr)

        ok_test_imp = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Test/VerifiedKernelTest.lean": "module\nimport Init\nimport LeanQbeNative\n",
                "native/Test/NativeTest.lean": (
                    "module\npublic import LeanQbeNative\npublic import Test.VerifiedKernelTest\n"
                ),
            }
        )
        self.assertEqual(ok_test_imp.returncode, 0, ok_test_imp.stdout + ok_test_imp.stderr)

    def test_attest_static_guard_rejects_violations(self) -> None:
        good_native = (
            "module\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        good_hook = (
            "module\n"
            "public import LeanQbe.T.Native.Portable\n"
            "public meta import Lean\n"
            "public meta import LeanQbeNative\n"
            "/-- Mentions of `unsafe`, `evalExpr` and `@[extern]` in comments are fine. -/\n"
            "meta def runAttestedWith : Nat := 0\n"
            "meta def mint : Nat := addDecl (.axiomDecl 0)\n"
        )
        good_test = "module\nmeta import LeanQbeAttest\ndef t := runAttestedWith (.axiomDecl 1)\n"
        tc = "leanprover/lean4:nightly-2026-11-08\n"

        def run(overrides: dict[str, str | None]) -> subprocess.CompletedProcess[str]:
            files: dict[str, str | None] = {
                "native/LeanQbeNative.lean": good_native,
                "attest/lean-toolchain": tc,
                "attest/LeanQbeAttest.lean": good_hook,
                "attest/Test/AttestTest.lean": good_test,
            }
            files.update(overrides)
            return self._run_native_static({k: v for k, v in files.items() if v is not None})

        ok = run({})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("attest static guard: OK", ok.stdout)
        self.assertIn("1 `.axiomDecl` mint site", ok.stdout)

        filler = "".join(f"def x{i} : Nat := {i}\n" for i in range(150))
        cases: list[tuple[dict[str, str | None], str]] = [
            ({"attest/LeanQbeAttest.lean": good_hook + filler}, "exceeds <= 150 limit"),
            (
                {"attest/LeanQbeAttest.lean": good_hook + '@[extern "f"]\nopaque bad : Nat\n'},
                "@[extern] only allowed in native/LeanQbeNative.lean",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def bad := evalExpr Nat\n"},
                "forbidden compiled evaluation",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def bad := evalConst Nat\n"},
                "forbidden compiled evaluation",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "unsafe def bad : Nat := 0\n"},
                "forbidden token",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook.replace(
                    "public meta import LeanQbeNative", "import all LeanQbeNative")},
                "forbidden `import all` in the hook",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook.replace(
                    "public meta import Lean\n",
                    "public meta import Lean\nimport LeanQbe.T.Amd64.Native.Realize\n")},
                "forbidden import `LeanQbe.T.Amd64.Native.Realize`",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def m2 := (.axiomDecl 1)\n"},
                "expected exactly 1 `.axiomDecl` mint site, found 2",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook.replace("(.axiomDecl 0)", "0")},
                "expected exactly 1 `.axiomDecl` mint site, found 0",
            ),
            ({"attest/LeanQbeAttest.lean": None}, "missing attest/LeanQbeAttest.lean"),
            (
                {"attest/Extra.lean": "module\ndef x : Nat := 1\n"},
                "attest/ holds one trusted file",
            ),
            (
                {"attest/lean-toolchain": "leanprover/lean4:v4.0.0\n"},
                "attest/lean-toolchain does not match",
            ),
            (
                {"attest/Test/AttestTest.lean": good_test + "-- " + "x" * 100 + "\n"},
                "line width",
            ),
            (
                {"LeanQbe/T/Bypass.lean": "module\ndef f := runAttestedWith\n"},
                "`runAttestedWith` may be referenced under attest/Test/ only",
            ),
            (
                {"examples/demo/Demo.lean": "module\ndef f := Lean.addDecl (.axiomDecl x)\n"},
                "`.axiomDecl` outside the allowlist",
            ),
            (
                {"LeanQbeTest/T/M.lean": "module\ndef f := addDecl <| Declaration.axiomDecl x\n"},
                "`.axiomDecl` outside the allowlist",
            ),
            (
                {"LeanQbeTest/T/Raw.lean": "module\ndef f := env.add (.axiomInfo v)\n"},
                "`axiomInfo` / `AxiomVal` / `addDeclWithoutChecking` outside the allowlist",
            ),
            (
                {"LeanQbe/T/Raw.lean": "module\ndef v : AxiomVal := sorry\n"},
                "`axiomInfo` / `AxiomVal` / `addDeclWithoutChecking` outside the allowlist",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def b := addDeclWithoutChecking\n"},
                "`axiomInfo` / `AxiomVal` / `addDeclWithoutChecking` outside the allowlist",
            ),
            (
                {"attest/LeanQbeAttest.lean": good_hook + "meta def badHook := setInterpHook none\n"},
                "forbidden sealed `.interp` hook identifier `setInterpHook`",
            ),
            (
                {"LeanQbe/T/BypassHook.lean": "module\ndef h : InterpHookFn := sorry\n"},
                "forbidden sealed `.interp` hook identifier `InterpHookFn`",
            ),
            (
                {"LeanQbeTest/T/CompilerCoverageFixture.lean": "def main : IO Unit := pure ()\n"},
                "stale `axiomInfo` allowlist entry",
            ),
            (
                {"LeanQbeTest/T/Bypass.lean": "module\nimport all LeanQbeAttest\n"},
                "forbidden `import all LeanQbeAttest`",
            ),
            (
                {"attest/Test/AttestTest.lean": "module\nmeta import LeanQbeAttest\n"},
                "stale `.axiomDecl` allowlist entry",
            ),
        ]
        for overrides, needle in cases:
            res = run(overrides)
            self.assertNotEqual(res.returncode, 0, f"{needle}: {res.stdout}{res.stderr}")
            self.assertIn(needle, res.stderr, f"{needle}: {res.stdout}{res.stderr}")

        # Allowlisted `.axiomDecl` sites and `axiomDeclRange?` identifiers stay accepted.
        ok_allow = run(
            {
                "bv_decide_qbe/BvDecideQbe/FFI.lean": "module\ndef f := addDecl <| .axiomDecl x\n",
                "bv_decide_qbe/BvDecideQbe/Prover.lean": "module\ndef g := ctx.axiomDeclRange?\n",
                "LeanQbeTest/T/CompilerCoverageFixture.lean": "def f := fun | .axiomInfo _ => 1 | _ => 0\n",
            }
        )
        self.assertEqual(ok_allow.returncode, 0, ok_allow.stdout + ok_allow.stderr)

    def test_tcb_sections_5_6_7_reject_violations(self) -> None:
        good_native = (
            "module\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        good_hook = (
            "module\n"
            "public import LeanQbe.T.Native.Portable\n"
            "public import LeanQbe.T.Native.InterpCodec\n"
            "public meta import Lean\n"
            "public meta import LeanQbeNative\n"
            "public meta import LeanQbe.T.Native.Std3GuardElab\n"
            "public meta import LeanQbe.T.Native.ExecConfig\n"
            "meta def runAttestedWith : Nat := 0\n"
            "meta def mint : Nat := addDecl (.axiomDecl 0)\n"
        )
        good_exec_elab = (
            "module\n"
            "-- BEGIN TCB_RUNTIME_ENCODE\n"
            "def kWhnf : Nat := 0\n"
            "def kNatLit : Nat := 0\n"
            "def mkSizedBytesArray : Nat := 0\n"
            "def mkInputsExpr : Nat := 0\n"
            "def mkObsExpr : Nat := 0\n"
            "def abiToExpr : Nat := 0\n"
            "def kCheckProbes : Nat := 0\n"
            "-- END TCB_RUNTIME_ENCODE\n"
        )
        good_std3 = (
            "module\n"
            "public meta import Lean\n"
            "def okSafety (s : DefinitionSafety) : Bool := s == .unsafe\n"
            "def ensureStd3Closed : Nat := 0\n"
            "def ensureStd3ClosedOfType : Nat := 0\n"
        )
        runtime_files = {
            f"LeanQbe/T/Native/{name}.lean": "module\ndef ok : Nat := 1\n"
            for name in (
                "Spec",
                "NatBytes",
                "Arena",
                "VerifiedImage",
                "Image",
                "Portable",
                "InterpArenaBytes",
                "InterpArena",
                "InterpVM",
                "Interp",
                "InterpCodecBytes",
                "InterpCodec",
            )
        }
        tc = "leanprover/lean4:nightly-2026-11-08\n"

        def run(overrides: dict[str, str | None]) -> subprocess.CompletedProcess[str]:
            files: dict[str, str | None] = {
                "native/LeanQbeNative.lean": good_native,
                "attest/lean-toolchain": tc,
                "attest/LeanQbeAttest.lean": good_hook,
                "LeanQbe/T/Native/ExecConfig.lean": "module\n",
                "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab,
                "LeanQbe/T/Native/Std3Guard.lean": "module\n",
                "LeanQbe/T/Native/Std3GuardElab.lean": good_std3,
                **runtime_files,
            }
            files.update(overrides)
            return self._run_native_static({k: v for k, v in files.items() if v is not None})

        ok = run({})
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("exec-config-elab TCB guard: OK", ok.stdout)
        self.assertIn("std3-guard TCB check: OK", ok.stdout)
        self.assertIn("native-runtime purity guard: OK (12 files", ok.stdout)

        cases: list[tuple[dict[str, str | None], str]] = [
            (
                {
                    "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab.replace(
                        "def mkInputsExpr : Nat := 0\n", ""
                    )
                },
                "expected exactly 1 `mkInputsExpr` declaration",
            ),
            (
                {
                    "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab.replace(
                        "def abiToExpr : Nat := 0\n", ""
                    )
                },
                "expected exactly 1 `abiToExpr` declaration",
            ),
            (
                {
                    "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab.replace(
                        "-- END TCB_RUNTIME_ENCODE",
                        "".join(f"-- c\n" + f"def kWhnf_{i} : Nat := 0\n" for i in range(42))
                        + "-- END TCB_RUNTIME_ENCODE",
                    )
                },
                "exceeds <= 40 limit",
            ),
            (
                {
                    "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab.replace(
                        "def kWhnf : Nat := 0", "def kWhnf : Nat := addDecl 0"
                    )
                },
                "forbidden token in TCB_RUNTIME_ENCODE",
            ),
            (
                {
                    "LeanQbe/T/Native/ExecConfigElab.lean": good_exec_elab.replace(
                        "-- END TCB_RUNTIME_ENCODE",
                        "def tryInterpHook : Nat := 0\n-- END TCB_RUNTIME_ENCODE",
                    )
                },
                "forbidden sealed `.interp` hook identifier `tryInterpHook`",
            ),
            (
                {
                    "LeanQbe/T/Native/Std3GuardElab.lean": good_std3.replace(
                        "public meta import Lean\n",
                        "public meta import Lean\nimport LeanQbe.T.Native.Spec\n",
                    )
                },
                "forbidden import `LeanQbe.T.Native.Spec`",
            ),
            (
                {"LeanQbe/T/Native/Std3GuardElab.lean": good_std3 + "unsafe def bad : Nat := 0\n"},
                "forbidden token",
            ),
            (
                {
                    "LeanQbe/T/Native/Std3GuardElab.lean": good_std3 + "def bad := addDecl 0\n"
                },
                "forbidden token",
            ),
            (
                {
                    "LeanQbe/T/Native/Std3GuardElab.lean": good_std3
                    + "@[implemented_by foo] def bad : Nat := 0\n"
                },
                "forbidden token",
            ),
            (
                {
                    "LeanQbe/T/Native/Interp.lean": "module\n@[implemented_by foo] def f := 0\n"
                },
                "forbidden token in compiled runtime",
            ),
            (
                {
                    "LeanQbe/T/Native/InterpCodec.lean": 'module\n@[extern "c_fn"] def f := 0\n'
                },
                "forbidden token in compiled runtime",
            ),
            (
                {"LeanQbe/T/Native/Portable.lean": "module\nunsafe def f : Nat := 0\n"},
                "forbidden token in compiled runtime",
            ),
            (
                {"LeanQbe/T/Native/Portable.lean": "module\nmeta import Lean\n"},
                "forbidden `meta import` in pure runtime",
            ),
        ]
        for overrides, needle in cases:
            res = run(overrides)
            self.assertNotEqual(res.returncode, 0, f"{needle}: {res.stdout}{res.stderr}")
            self.assertIn(needle, res.stderr, f"{needle}: {res.stdout}{res.stderr}")

    def test_verified_kernel_hex_static_guard(self) -> None:
        good_native = (
            "module\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        vk_src = (
            "module\nimport Init\nimport LeanQbeNative\n"
            "private def lratX64Hex : String := String.join\n"
            '  [ "deadbeef"\n'
            "  ]\n"
            "private def lratArm64Hex : String := String.join\n"
            '  [ "cafebabe"\n'
            "  ]\n"
            "private def lratImage : Arch → IO (ByteArray × Nat)\n"
            '  | .x86_64 => do return (← hexDecodeIO "lratX64Hex" lratX64Hex, 2)\n'
            '  | .aarch64 => do return (← hexDecodeIO "lratArm64Hex" lratArm64Hex, 1)\n'
            '  assertTrue "x64 lrat text.size == 4" (xText.size == 4)\n'
            '  assertTrue "x64 lrat fnv1a64 parity" (fnv1a64 xText == 0x2f158107e8c03343)\n'
            '  assertTrue "arm64 lrat text.size == 4" (aText.size == 4)\n'
            '  assertTrue "arm64 lrat fnv1a64 parity" (fnv1a64 aText == 0xbf07036bb66d5e67)\n'
        )
        # Check computed FNV-1a-64 directly in Python to keep test exact.
        def fnv(bs: bytes) -> int:
            h = 0xCBF29CE484222325
            for b in bs:
                h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
            return h

        vk_src = vk_src.replace("0x2f158107e8c03343", f"{fnv(bytes.fromhex('deadbeef')):#018x}")
        vk_src = vk_src.replace("0xbf07036bb66d5e67", f"{fnv(bytes.fromhex('cafebabe')):#018x}")
        bridge_stub = 'module\n-- native/Test/VerifiedKernelTest.lean\n'

        ok = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Test/VerifiedKernelTest.lean": vk_src,
                "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean": bridge_stub,
                "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean": bridge_stub,
            }
        )
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)
        self.assertIn("verified-kernel hex static guard: OK", ok.stdout)

        bad_fnv = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Test/VerifiedKernelTest.lean": vk_src.replace("deadbeef", "deadbeee"),
                "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean": bridge_stub,
                "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean": bridge_stub,
            }
        )
        self.assertNotEqual(bad_fnv.returncode, 0)
        self.assertIn("FNV-1a-64", bad_fnv.stderr)

        missing_hook = self._run_native_static(
            {
                "native/LeanQbeNative.lean": good_native,
                "native/Test/VerifiedKernelTest.lean": vk_src,
                "LeanQbeTest/T/AsmV2NativeBridgeX64Test.lean": "module\n",
                "LeanQbeTest/T/AsmV2NativeBridgeArm64Test.lean": bridge_stub,
            }
        )
        self.assertNotEqual(missing_hook.returncode, 0)
        self.assertIn("missing live VerifiedKernelTest.lean hex parity guard", missing_hook.stderr)


class TestL2AuditNativeExclusion(unittest.TestCase):
    """Covers `scripts/l2_audit.py` `native/` exemptions, target planning, and static checks."""

    def _init_repo(self, root: Path, files: dict[str, str]) -> str:
        _git(root, "init", "-b", "leanqbe/main")
        _git(root, "config", "user.name", "Test")
        _git(root, "config", "user.email", "test@example.com")
        _git(root, "config", "commit.gpgsign", "false")
        for rel, body in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8")
        _git(root, "add", "-A")
        _git(root, "commit", "-m", "base")
        return _git(root, "rev-parse", "HEAD").stdout.strip()

    def _commit_files(self, root: Path, files: dict[str, str], msg: str) -> str:
        for rel, body in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(body, encoding="utf-8")
        _git(root, "add", "-A")
        _git(root, "commit", "-m", msg)
        return _git(root, "rev-parse", "HEAD").stdout.strip()

    def test_audit_lean_text_exempts_native_extern_only(self) -> None:
        clean_native = (
            "module\n"
            "import Init\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        rep_ok = l2_audit.audit_lean_text("native/LeanQbeNative.lean", clean_native)
        self.assertEqual(rep_ok["banned_hits"], [])

        # Real banned tokens, @[implemented_by], and width violations in native/ still fail.
        bad_mixed = (
            "module\n"
            '@[extern "foo", implemented_by bar] private opaque p1 : Nat\n'
            '@[extern "bar"] private def p2 : Nat := sorry\n'
            "axiom badAx : False\n"
            f"def wide : String := \"{'x' * 105}\"\n"
        )
        rep_bad = l2_audit.audit_lean_text("native/LeanQbeNative.lean", bad_mixed)
        hit_lines = [h["line"] for h in rep_bad["banned_hits"]]
        self.assertEqual(hit_lines, [2, 3, 4])
        self.assertEqual(len(rep_bad["long_lines"]), 1)

        # Non-native files still ban @[extern].
        rep_root = l2_audit.audit_lean_text(
            "LeanQbe/T/BadExtern.lean",
            'module\n@[extern "foo"] private opaque bad : Nat\n',
        )
        self.assertEqual([h["line"] for h in rep_root["banned_hits"]], [2])

    def test_run_audit_excludes_native_targets_and_runs_native_check(self) -> None:
        tc = "leanprover/lean4:nightly-2026-11-08\n"
        native_check_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        good_native = (
            "module\n"
            "import Init\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )

        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base_sha = self._init_repo(
                repo,
                {
                    "lean-toolchain": tc,
                    "LeanQbe.lean": "module\n",
                    "scripts/sync_hubs.py": "import sys\nsys.exit(0)\n",
                    "scripts/check_firewall.py": "import sys\nprint('{}')\nsys.exit(0)\n",
                },
            )

            # 1. Clean native-only change: ok=True, native_check=pass, build_targets=[].
            native_only_sha = self._commit_files(
                repo,
                {
                    "native/lean-toolchain": tc,
                    "native/check.sh": native_check_src,
                    "native/lakefile.toml": 'name = "leanqbe_native"\n',
                    "native/LeanQbeNative.lean": good_native,
                    "native/Test/NativeTest.lean": "module\nimport LeanQbeNative\n",
                },
                "add native package",
            )
            rep_native = l2_audit.run_audit(
                repo,
                base_sha,
                native_only_sha,
                main_ref=base_sha,
                worktree_pool=None,
                dry_run=True,
            )
            self.assertTrue(rep_native["ok"], rep_native)
            st_n = rep_native["steps"]
            self.assertEqual(st_n["static_hygiene"]["status"], "pass")
            self.assertEqual(st_n["native_check"]["status"], "pass")
            self.assertEqual(st_n["rdeps_canary"]["build_targets"], [])

            # 2. Mixed native/ + root LeanQbe/ change: only root targets planned.
            mixed_sha = self._commit_files(
                repo,
                {"LeanQbe/T/Native/Spec.lean": "module\ndef ok : Nat := 1\n"},
                "add root spec",
            )
            rep_mixed = l2_audit.run_audit(
                repo,
                base_sha,
                mixed_sha,
                main_ref=base_sha,
                worktree_pool=None,
                dry_run=True,
            )
            self.assertTrue(rep_mixed["ok"], rep_mixed)
            self.assertEqual(
                rep_mixed["steps"]["rdeps_canary"]["build_targets"],
                ["LeanQbe.T.Native.Spec"],
            )

            # 3. Non-native change: native_check is skipped.
            rep_non_native = l2_audit.run_audit(
                repo,
                native_only_sha,
                mixed_sha,
                main_ref=native_only_sha,
                worktree_pool=None,
                dry_run=True,
            )
            self.assertTrue(rep_non_native["ok"], rep_non_native)
            self.assertEqual(rep_non_native["steps"]["native_check"]["status"], "skip")

            # 4. Illicit @[extern] in native/Test/*.lean passes root exemption but fails native_check.
            bad_extern_sha = self._commit_files(
                repo,
                {
                    "native/Test/NativeTest.lean": (
                        'module\n@[extern c inline "0"] private opaque illicit : Nat\n'
                    )
                },
                "bad extern outside Native.lean",
            )
            rep_bad_native = l2_audit.run_audit(
                repo,
                native_only_sha,
                bad_extern_sha,
                main_ref=native_only_sha,
                worktree_pool=None,
                dry_run=True,
            )
            self.assertFalse(rep_bad_native["ok"])
            self.assertEqual(rep_bad_native["failed_steps"], ["native_check"])
            self.assertIn("only allowed in native/LeanQbeNative.lean", rep_bad_native["steps"]["native_check"]["output"])

    def test_run_audit_treats_attest_as_standalone_package(self) -> None:
        tc = "leanprover/lean4:nightly-2026-11-08\n"
        native_check_src = (REPO_ROOT / "native" / "check.sh").read_text(encoding="utf-8")
        good_native = (
            "module\n"
            "import Init\n"
            '@[extern c inline "lean_io_result_mk_ok(lean_box(0))"]\n'
            "private opaque okPrim : IO Unit\n"
        )
        good_hook = (
            "module\n"
            "public meta import Lean\n"
            "public meta import LeanQbeNative\n"
            "meta def runAttestedWith : Nat := 0\n"
            "meta def mint : Nat := addDecl (.axiomDecl 0)\n"
        )

        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base_sha = self._init_repo(
                repo,
                {
                    "lean-toolchain": tc,
                    "LeanQbe.lean": "module\n",
                    "scripts/sync_hubs.py": "import sys\nsys.exit(0)\n",
                    "scripts/check_firewall.py": "import sys\nprint('{}')\nsys.exit(0)\n",
                    "native/lean-toolchain": tc,
                    "native/check.sh": native_check_src,
                    "native/lakefile.toml": 'name = "leanqbe_native"\n',
                    "native/LeanQbeNative.lean": good_native,
                },
            )

            # 1. attest/-only change: native/check.sh runs, and no root Lake target is planned.
            attest_sha = self._commit_files(
                repo,
                {
                    "attest/lean-toolchain": tc,
                    "attest/lakefile.toml": 'name = "leanqbe_attest"\n',
                    "attest/LeanQbeAttest.lean": good_hook,
                    "attest/Test/AttestTest.lean": (
                        "module\nmeta import LeanQbeAttest\n"
                        "def t := runAttestedWith (.axiomDecl 1)\n"
                    ),
                },
                "add attest package",
            )
            rep_attest = l2_audit.run_audit(
                repo, base_sha, attest_sha, main_ref=base_sha, worktree_pool=None, dry_run=True
            )
            self.assertTrue(rep_attest["ok"], rep_attest)
            st_a = rep_attest["steps"]
            self.assertEqual(st_a["native_check"]["status"], "pass")
            self.assertIn("attest static guard: OK", st_a["native_check"]["output"])
            self.assertEqual(st_a["rdeps_canary"]["build_targets"], [])

            # 2. Compiled evaluation in the hook fails native_check.
            bad_sha = self._commit_files(
                repo,
                {"attest/LeanQbeAttest.lean": good_hook + "meta def bad := evalExpr Nat\n"},
                "bad hook",
            )
            rep_bad = l2_audit.run_audit(
                repo, attest_sha, bad_sha, main_ref=attest_sha, worktree_pool=None, dry_run=True
            )
            self.assertFalse(rep_bad["ok"])
            self.assertEqual(rep_bad["failed_steps"], ["native_check"])
            self.assertIn(
                "forbidden compiled evaluation", rep_bad["steps"]["native_check"]["output"]
            )

    def test_claims_dir_bans_opaque_partial_extern_implemented_by_reducebool_macro(self) -> None:
        bad_cases = [
            ("opaque", "opaque hidden : Nat", "forbidden token 'opaque'"),
            ("partial", "partial def loop : Nat := loop", "forbidden token 'partial'"),
            ("implemented_by", "@[implemented_by fooImpl] def foo : Nat := 0", "forbidden attribute '@[implemented_by'"),
            ("extern", '@[extern "c_fn"] def bar : Nat := 0', "forbidden attribute '@[extern'"),
            ("ofReduceBool", "theorem t : True := Lean.ofReduceBool true rfl", "forbidden token 'ofReduceBool'"),
            ("trustCompiler", "theorem t : True := Lean.trustCompiler", "forbidden token 'trustCompiler'"),
            ("macro", 'macro "my_tac" : tactic => `(tactic| trivial)', "forbidden token 'macro'"),
        ]
        for label, snippet, expected in bad_cases:
            with self.subTest(label=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    p = root / "LeanQbe" / "Claims" / "Core" / "Bad.lean"
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(
                        "section KeyDefinitions\nend KeyDefinitions\n"
                        f"{snippet}\n"
                        "#guard_msgs in #print axioms t\n",
                        encoding="utf-8",
                    )
                    errs = crc.check_claims_dir_hygiene(root)
                    self.assertTrue(any(expected in e for e in errs), errs)

        # Partial bare #print axioms mixed with #guard_msgs must also be rejected.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / "LeanQbe" / "Claims" / "Core" / "Mixed.lean"
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(
                "section KeyDefinitions\nend KeyDefinitions\n"
                "theorem a : True := trivial\n"
                "theorem b : True := trivial\n"
                "#guard_msgs in #print axioms a\n"
                "#print axioms b\n",
                encoding="utf-8",
            )
            errs = crc.check_claims_dir_hygiene(root)
            self.assertTrue(any("bare '#print axioms'" in e for e in errs), errs)


class TestByteArrayLEPolyfillAllowlist(unittest.TestCase):
    """Covers `EXTERN_C_INLINE_POLYFILL_ALLOWLIST` in `lean_imports.py`."""

    _POLYFILL_REL = "LeanQbe/T/FastInterp/ByteArrayLE.lean"
    _GOOD_SRC = (
        "module\n"
        "public import Init\n"
        "namespace ByteArray\n"
        "@[expose, extern c inline\n"
        '  "({ uint32_t _v; __builtin_memcpy(&_v, #1, 4); _v; })"]\n'
        "public def okUget32 (a : @& ByteArray) : UInt32 := 0\n"
        "@[expose, inline, extern c inline\n"
        '  "({ lean_object *_r = lean_sarray_ensure_exclusive(#1); _r; })"]\n'
        "public def okUset32 (a : ByteArray) : ByteArray := a\n"
        "end ByteArray\n"
    )

    def test_allowlisted_extern_c_inline_passes_audits(self) -> None:
        rep = li.audit_lean_source(self._POLYFILL_REL, self._GOOD_SRC)
        self.assertEqual(rep["banned_hits"], [])
        self.assertEqual(li.collect_hygiene_violations(self._POLYFILL_REL, rep), [])

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / self._POLYFILL_REL
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(self._GOOD_SRC, encoding="utf-8")
            self.assertEqual(li.scan_forbidden_tokens(root), [])

        res = _run_preflight({"README.md": "ok\n"}, {self._POLYFILL_REL: self._GOOD_SRC})
        self.assertEqual(res.returncode, 0, res.stderr + res.stdout)

    def test_polyfill_file_still_rejects_banned_constructs(self) -> None:
        bad_audit_cases = [
            (
                "implemented_by",
                "module\n@[implemented_by c_impl]\ndef f : UInt32 := 0\n",
            ),
            (
                "bare_extern",
                'module\n@[extern "foo"]\ndef f : UInt32 := 0\n',
            ),
            (
                "mixed_extern_c_inline_and_implemented_by",
                'module\n@[expose, extern c inline "0", implemented_by c_impl]\n'
                "def f : UInt32 := 0\n",
            ),
            (
                "mixed_extern_c_inline_and_bare_extern",
                'module\n@[extern c inline "0", extern "bar"]\ndef f : UInt32 := 0\n',
            ),
            (
                "opaque",
                'module\n@[expose, extern c inline "0"]\nopaque f : UInt32\n',
            ),
            (
                "axiom",
                "module\naxiom bad : False\n",
            ),
            (
                "sorry",
                "module\ntheorem bad : True := by sorry\n",
            ),
        ]
        for label, src in bad_audit_cases:
            with self.subTest(label=label):
                rep = li.audit_lean_source(self._POLYFILL_REL, src)
                self.assertTrue(rep["banned_hits"], f"expected banned_hits for {label}")
                self.assertTrue(
                    li.collect_hygiene_violations(self._POLYFILL_REL, rep),
                    f"expected hygiene violations for {label}",
                )
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    p = root / self._POLYFILL_REL
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(src, encoding="utf-8")
                    self.assertTrue(
                        li.scan_forbidden_tokens(root),
                        f"expected scan_forbidden_tokens hit for {label}",
                    )
                res = _run_preflight({"README.md": "ok\n"}, {self._POLYFILL_REL: src})
                self.assertNotEqual(res.returncode, 0, label)

        # `unsafe` in ByteArrayLE.lean must still be rejected by preflight TCB guard.
        unsafe_src = "module\nunsafe def badUnsafe : UInt32 := 0\n"
        res_unsafe = _run_preflight({"README.md": "ok\n"}, {self._POLYFILL_REL: unsafe_src})
        self.assertNotEqual(res_unsafe.returncode, 0)
        self.assertIn("forbidden TCB token `unsafe`", res_unsafe.stderr)

    def test_other_file_with_extern_c_inline_fails(self) -> None:
        other_rel = "LeanQbe/T/FastInterp/Other.lean"
        rep = li.audit_lean_source(other_rel, self._GOOD_SRC)
        self.assertTrue(rep["banned_hits"])
        self.assertTrue(li.collect_hygiene_violations(other_rel, rep))

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            p = root / other_rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(self._GOOD_SRC, encoding="utf-8")
            self.assertTrue(li.scan_forbidden_tokens(root))

        res = _run_preflight({"README.md": "ok\n"}, {other_rel: self._GOOD_SRC})
        self.assertNotEqual(res.returncode, 0)


if __name__ == "__main__":
    unittest.main()
