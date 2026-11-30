#!/usr/bin/env python3
"""Unit tests for P0-1 TCB, `@[expose]`, and Kissat `Proofs/`/`Spec/` guards in `preflight.sh`."""

from __future__ import annotations

import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent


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
) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        scripts = root / "scripts"
        scripts.mkdir()
        for name in ("preflight.sh", "lean_imports.py"):
            shutil.copy2(SCRIPTS_DIR / name, scripts / name)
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
        if head_files:
            _git(root, "add", "-A")
            _git(root, "commit", "-m", "change")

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

        # Adding a NEW `: Spec` in Config/Base.lean must still fail.
        res_cfg_new = _run_preflight(
            {
                "LeanQbe/T/Examples/Kissat/Spec/Config/Base.lean": (
                    "module\n@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n"
                )
            },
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

        # Valid Base.lean helpers (including `(s : Spec ...)` param), grandfathered
        # `wmGetSpec`/`wmSetSpec` in Spec/Config/Base.lean, and per-fn Spec files must pass.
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
                    "module\n"
                    "@[expose] def wmGetSpec : Spec [i64, i64] [i64] := id\n"
                    "@[expose] def wmSetSpec : Spec [i64, i64, i64] [] := id\n"
                ),
                "LeanQbe/T/Examples/Kissat/Spec/Tiers/kissat_tiers_init.lean": (
                    "module\n"
                    "@[expose] def tiersInitSpec : Spec [i64] [] := id\n"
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


if __name__ == "__main__":
    unittest.main()
