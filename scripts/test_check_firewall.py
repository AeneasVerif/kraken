#!/usr/bin/env python3
"""Unit tests for `scripts/check_firewall.py` including `--data-proof` (`N1`)."""

from __future__ import annotations

import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import c0_layout  # noqa: E402
import check_firewall as cf  # noqa: E402
from lean_imports import ANY_ATTR_RE, strip_lean_code  # noqa: E402


class TestDataProofFirewall(unittest.TestCase):
    """Covers `check_firewall.py --require-isa --data-proof` (`L1-L4`, `D1`, `D2`)."""

    def test_repo_data_proof_firewall_is_clean(self) -> None:
        groups = cf.run_audit(REPO_ROOT, require_isa=True, data_proof=True)
        by_id = {g.leak_id: g for g in groups}
        self.assertIn("D1", by_id)
        self.assertIn("D2", by_id)
        self.assertIn(
            "LeanQbe/T/Examples/Kissat/Src/Full.lean",
            by_id["D1"].files,
        )
        self.assertIn(
            "LeanQbe/T/Examples/Kissat/Src/InlPolicy.lean",
            by_id["D1"].files,
        )
        for gid in ("L1", "L2", "L3", "L4", "D1", "D2"):
            self.assertEqual(by_id[gid].violations, [], f"{gid}: {by_id[gid].violations}")

    def test_data_proof_firewall_catches_proof_and_meta_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sdir = root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Src"
            sdir.mkdir(parents=True)
            (sdir / "LeafA.lean").write_text(
                "module\n"
                "public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec\n"
                "meta import LeanQbe.T.PrintCpp\n",
                encoding="utf-8",
            )
            (sdir / "Full.lean").write_text(
                "module\n"
                "public import LeanQbe.T.Examples.Kissat.Src.LeafA\n"
                "meta import LeanQbe.T.Legal\n",
                encoding="utf-8",
            )
            dp_files = cf.discover_data_proof_files(root)
            d1, d2 = cf.check_data_proof_files(root, dp_files, {})
            d1_kinds = {(v.file, v.kind, v.module) for v in d1}
            d2_mods = {(v.file, v.module) for v in d2}
            self.assertIn(
                (
                    "LeanQbe/T/Examples/Kissat/Src/LeafA.lean",
                    "data-to-proof",
                    "LeanQbe.T.Examples.Kissat.Proof.Float64.Spec",
                ),
                d1_kinds,
            )
            self.assertIn(
                (
                    "LeanQbe/T/Examples/Kissat/Src/Full.lean",
                    "transitive-data-to-proof",
                    "LeanQbe.T.Examples.Kissat.Proof.Float64.Spec",
                ),
                d1_kinds,
            )
            self.assertIn(
                ("LeanQbe/T/Examples/Kissat/Src/LeafA.lean", "LeanQbe.T.PrintCpp"),
                d2_mods,
            )
            self.assertIn(
                ("LeanQbe/T/Examples/Kissat/Src/Full.lean", "LeanQbe.T.Legal"),
                d2_mods,
            )


class TestPurityFirewalls(unittest.TestCase):
    """Covers opt-in `--purity-ref` (`P-Ref`) and `--purity-spec` (`P-Spec`) rules."""

    def test_purity_ref_accepts_clean_and_catches_all_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rdir = root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Ref"
            rdir.mkdir(parents=True)
            (rdir / "Clean.lean").write_text(
                "module\n"
                "public import LeanQbe.T.Examples.Kissat.Ref.Base\n"
                "def helper (x : Nat) : Nat := x + 1\n",
                encoding="utf-8",
            )
            (rdir / "Dirty.lean").write_text(
                "module\n"
                "public import Kraken.Mem\n"
                "public import LeanQbe.T.Frontend.C0.Ast\n"
                "public import LeanQbe.T.Logic.SpecTable\n"
                "public import LeanQbe.T.Examples.Kissat.Src.Arena\n"
                "public import LeanQbe.T.Examples.Kissat.Spec.Core\n"
                "public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec\n"
                "meta import Lean.Elab.Command\n"
                "theorem bad : True := trivial\n"
                "lemma bad2 : True := trivial\n"
                "axiom badAx : False\n"
                "macro \"m\" : tactic => `(tactic| trivial)\n"
                "elab \"e\" : tactic => pure ()\n"
                "syntax \"s\" : term\n",
                encoding="utf-8",
            )
            files = cf.discover_purity_ref_files(root)
            self.assertEqual(
                files,
                [
                    "LeanQbe/T/Examples/Kissat/Ref/Clean.lean",
                    "LeanQbe/T/Examples/Kissat/Ref/Dirty.lean",
                ],
            )
            viols = cf.check_purity_ref_files(root, files, {})
            self.assertFalse(any(v.file.endswith("Clean.lean") for v in viols))
            dirty_kinds = [(v.kind, v.module, v.line) for v in viols]
            self.assertIn(("ref-forbidden-import", "Kraken.Mem", 2), dirty_kinds)
            self.assertIn(("ref-forbidden-import", "LeanQbe.T.Frontend.C0.Ast", 3), dirty_kinds)
            self.assertIn(("ref-forbidden-import", "LeanQbe.T.Logic.SpecTable", 4), dirty_kinds)
            self.assertIn(
                ("ref-forbidden-import", "LeanQbe.T.Examples.Kissat.Src.Arena", 5),
                dirty_kinds,
            )
            self.assertIn(
                ("ref-forbidden-import", "LeanQbe.T.Examples.Kissat.Spec.Core", 6),
                dirty_kinds,
            )
            self.assertIn(
                ("ref-forbidden-import", "LeanQbe.T.Examples.Kissat.Proof.Arena.Spec", 7),
                dirty_kinds,
            )
            self.assertIn(("ref-meta-import", "Lean.Elab.Command", 8), dirty_kinds)
            decl_lines = {v.line for v in viols if v.kind == "ref-forbidden-decl"}
            self.assertEqual(decl_lines, {9, 10, 11, 12, 13, 14})

    def test_purity_spec_accepts_clean_and_catches_all_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sdir = root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Spec"
            sdir.mkdir(parents=True)
            (sdir / "Clean.lean").write_text(
                "module\n"
                "public import LeanQbe.T.Logic.SpecTable\n"
                "public import LeanQbe.T.Logic.C0StepRules\n"
                "public import LeanQbe.T.Examples.Kissat.Spec.Core\n"
                "public import LeanQbe.T.Examples.Kissat.Spec.Layout\n"
                "public import LeanQbe.T.Examples.Kissat.Ref.Base\n"
                "public import Kraken.Mem\n"
                "public import Kraken.Separation\n"
                "@[expose] def cleanSpec : Spec [i64] [] :=\n"
                "  FullContract.toSpec (W := Unit)\n"
                "    { pre  := fun _ _ _ () => True\n"
                "      post := fun _ _ _ () _ _ => a ∧ b ∧ c }\n",
                encoding="utf-8",
            )
            bad_pre_conj = " ∧ ".join(f"p{i}" for i in range(13))
            pdir = root / "LeanQbe" / "T" / "Examples" / "Kissat" / "Proof" / "Watch"
            pdir.mkdir(parents=True)
            (pdir / "Spec.lean").write_text(
                "module\n"
                "public import LeanQbe.T.Logic.C0Step\n"
                "public import LeanQbe.T.Logic.SlabChain\n"
                "public import Kraken.SeparationTactics\n"
                "public import LeanQbe.T.Examples.Kissat.Spec.Arena\n"
                "public import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas\n"
                "import all LeanQbe.T.Examples.Kissat.Ref.Base\n"
                "meta import Lean.Elab.Command\n"
                "@[expose] def deps : List SpecEntry := []\n"
                "abbrev deps2 := 0\n"
                "theorem bad_thm : True := trivial\n"
                "@[expose] def badSafetySliceSpec := 0\n"
                "@[expose] def badStep13 := 0\n"
                "@[expose] def rawIdx (ws' : List Nat) := ws'[0]? = some 1 ∧ hdr[17]? = some 2\n"
                "@[expose] def tooMany : Spec [i64] [] :=\n"
                "  FullContract.toSpec (W := Unit)\n"
                f"    {{ pre  := fun _ _ _ () => {bad_pre_conj}\n"
                "      post := fun _ _ _ () _ _ => True }\n",
                encoding="utf-8",
            )
            files = cf.discover_purity_spec_files(root)
            self.assertEqual(
                files,
                [
                    "LeanQbe/T/Examples/Kissat/Proof/Watch/Spec.lean",
                    "LeanQbe/T/Examples/Kissat/Spec/Clean.lean",
                ],
            )
            viols = cf.check_purity_spec_files(root, files, {})
            self.assertEqual([v for v in viols if v.file.endswith("Clean.lean")], [])
            kinds = {(v.kind, v.module, v.line) for v in viols}
            self.assertIn(("spec-forbidden-import", "LeanQbe.T.Logic.C0Step", 2), kinds)
            self.assertIn(("spec-forbidden-import", "LeanQbe.T.Logic.SlabChain", 3), kinds)
            self.assertIn(("spec-forbidden-import", "Kraken.SeparationTactics", 4), kinds)
            self.assertIn(
                ("spec-cross-spec-import", "LeanQbe.T.Examples.Kissat.Spec.Arena", 5),
                kinds,
            )
            self.assertIn(
                (
                    "spec-proof-import",
                    "LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas",
                    6,
                ),
                kinds,
            )
            self.assertIn(
                ("spec-import-all", "LeanQbe.T.Examples.Kissat.Ref.Base", 7),
                kinds,
            )
            self.assertIn(("spec-meta-import", "Lean.Elab.Command", 8), kinds)
            self.assertTrue(any(v.kind == "spec-deps-decl" and v.line == 9 for v in viols))
            self.assertTrue(any(v.kind == "spec-forbidden-decl" and v.line == 11 for v in viols))
            legacy_lines = {v.line for v in viols if v.kind == "spec-legacy-ident"}
            self.assertEqual(legacy_lines, {12, 13})
            raw_lines = [v for v in viols if v.kind == "spec-raw-index"]
            self.assertGreaterEqual(len(raw_lines), 1)
            conj_viols = [v for v in viols if v.kind == "spec-conjunct-cap"]
            self.assertEqual(len(conj_viols), 1)
            self.assertIn("13 > 12", conj_viols[0].detail)

    def test_default_check_firewall_stays_clean(self) -> None:
        groups = cf.run_audit(REPO_ROOT, require_isa=True, purity_ref=True)
        by_id = {g.leak_id: g for g in groups}
        ref_files = set(by_id["P-Ref"].files)
        for expected_ref in (
            "LeanQbe/T/Examples/Kissat/Ref/Base.lean",
            "LeanQbe/T/Examples/Vibesat/Ref/XorF2.lean",
            "LeanQbe/T/Examples/Bitblast/Ref/Aig.lean",
            "LeanQbe/T/Examples/Bitblast/Ref/BVProg.lean",
            "LeanQbe/T/Examples/Bitblast/Ref/Tseitin.lean",
        ):
            self.assertIn(expected_ref, ref_files)
        self.assertNotIn("LeanQbe/T/Examples/Kissat/Proof/Ref/Base.lean", ref_files)
        for g in groups:
            self.assertEqual(g.violations, [], f"{g.leak_id}: {g.violations}")

        spec_files = set(cf.discover_purity_spec_files(REPO_ROOT))
        self.assertIn("LeanQbe/T/Examples/Bitblast/Spec/HdrRecord.lean", spec_files)
        self.assertNotIn("LeanQbe/T/Examples/Xed/Spec/Ast.lean", spec_files)
        self.assertNotIn("LeanQbe/T/LeanLCNF/Sem/SpecNorm.lean", spec_files)
        self.assertEqual(
            cf.check_purity_spec_files(
                REPO_ROOT, ["LeanQbe/T/Examples/Bitblast/Spec/HdrRecord.lean"], {}
            ),
            [],
        )

    def test_purity_path_regexes_cover_all_c0_scopes(self) -> None:
        expected_names = {
            "Kissat",
            "Arisca",
            "Bitblast",
            "BoringSsl",
            "LeanLCNF/Runtime",
            "LratBytes",
            "Cec",
            "Vibesat",
        }
        self.assertEqual({s.name for s in c0_layout.SCOPES}, expected_names)
        for scope in c0_layout.SCOPES:
            root = scope.root.rstrip("/")
            ref_path = f"{root}/Ref/Mod.lean"
            proof_ref_path = f"{root}/Proof/Ref/Mod.lean"
            self.assertRegex(ref_path, cf.PURITY_REF_PATH_RE)
            self.assertNotRegex(proof_ref_path, cf.PURITY_REF_PATH_RE)
            self.assertNotRegex(ref_path, cf.PURITY_SPEC_PATH_RE)
            for spec_path in (
                f"{root}/Spec/HdrRecord.lean",
                f"{root}/Spec/Sub/fn.lean",
                f"{root}/Proof/Spec/Core.lean",
                f"{root}/Proof/Sub/Spec.lean",
                f"{root}/Proof/Sub/SpecHelpers.lean",
            ):
                self.assertRegex(spec_path, cf.PURITY_SPEC_PATH_RE)

        for non_c0_path in (
            "LeanQbe/T/Examples/Xed/Spec/Ast.lean",
            "LeanQbe/T/LeanLCNF/Sem/SpecNorm.lean",
            "Kraken/Ref/Foo.lean",
            "LeanQbe/T/Examples/Arisca/WasmFull/Spec.lean",
        ):
            self.assertNotRegex(non_c0_path, cf.PURITY_REF_PATH_RE)
            self.assertNotRegex(non_c0_path, cf.PURITY_SPEC_PATH_RE)

    def test_multi_scope_purity_ref_and_spec_enforcement(self) -> None:
        scope_cases = (
            ("Kissat", "LeanQbe/T/Examples/Kissat", "LeanQbe.T.Examples.Kissat"),
            ("Arisca", "LeanQbe/T/Examples/Arisca", "LeanQbe.T.Examples.Arisca"),
            ("Bitblast", "LeanQbe/T/Examples/Bitblast", "LeanQbe.T.Examples.Bitblast"),
            ("LeanLCNF/Runtime", "LeanQbe/T/LeanLCNF/Runtime", "LeanQbe.T.LeanLCNF.Runtime"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            for _, rel_root, mod_pfx in scope_cases:
                wf(
                    f"{rel_root}/Ref/Clean.lean",
                    "module\n"
                    f"public import {mod_pfx}.Ref.Base\n"
                    "def pureFn (x : Nat) : Nat := x + 1\n",
                )
                wf(
                    f"{rel_root}/Ref/Dirty.lean",
                    "module\n"
                    "public import Kraken.Mem\n"
                    f"public import {mod_pfx}.Src.Core\n"
                    f"public import {mod_pfx}.Spec.Core\n"
                    "meta import Lean.Elab.Command\n"
                    "theorem bad_ref : True := trivial\n",
                )
                wf(
                    f"{rel_root}/Spec/Core.lean",
                    "module\n"
                    "public import LeanQbe.T.Logic.SpecTable\n"
                    f"public import {mod_pfx}.Ref.Clean\n"
                    "@[expose] def sharedInv : Prop := True\n",
                )
                wf(
                    f"{rel_root}/Spec/Sub/DirtyFn.lean",
                    "module\n"
                    "public import LeanQbe.T.Logic.C0Step\n"
                    f"public import {mod_pfx}.Spec.OtherSub\n"
                    f"public import {mod_pfx}.Proof.Helper\n"
                    f"import all {mod_pfx}.Ref.Clean\n"
                    "meta import Lean.Elab.Command\n"
                    "@[expose] def deps : List SpecEntry := []\n"
                    "theorem bad_spec : True := trivial\n",
                )

            # Non-C0 directories must not be matched by P-Ref / P-Spec.
            wf(
                "LeanQbe/T/LeanLCNF/Sem/SpecNorm.lean",
                "module\ntheorem sem_ok : True := trivial\n",
            )
            wf(
                "LeanQbe/T/Examples/Xed/Spec/Ast.lean",
                "module\ntheorem xed_ok : True := trivial\n",
            )

            groups = cf.run_audit(root, purity_ref=True, purity_spec=True)
            by_id = {g.leak_id: g for g in groups}
            p_ref = by_id["P-Ref"]
            p_spec = by_id["P-Spec"]

            for _, rel_root, mod_pfx in scope_cases:
                clean_ref = f"{rel_root}/Ref/Clean.lean"
                dirty_ref = f"{rel_root}/Ref/Dirty.lean"
                clean_spec = f"{rel_root}/Spec/Core.lean"
                dirty_spec = f"{rel_root}/Spec/Sub/DirtyFn.lean"

                self.assertIn(clean_ref, p_ref.files)
                self.assertIn(dirty_ref, p_ref.files)
                self.assertFalse(any(v.file == clean_ref for v in p_ref.violations))
                ref_hits = {(v.kind, v.module) for v in p_ref.violations if v.file == dirty_ref}
                self.assertEqual(
                    ref_hits,
                    {
                        ("ref-forbidden-import", "Kraken.Mem"),
                        ("ref-forbidden-import", f"{mod_pfx}.Src.Core"),
                        ("ref-forbidden-import", f"{mod_pfx}.Spec.Core"),
                        ("ref-meta-import", "Lean.Elab.Command"),
                        ("ref-forbidden-decl", ""),
                    },
                )

                self.assertIn(clean_spec, p_spec.files)
                self.assertIn(dirty_spec, p_spec.files)
                self.assertFalse(any(v.file == clean_spec for v in p_spec.violations))
                spec_hits = {(v.kind, v.module) for v in p_spec.violations if v.file == dirty_spec}
                self.assertEqual(
                    spec_hits,
                    {
                        ("spec-forbidden-import", "LeanQbe.T.Logic.C0Step"),
                        ("spec-cross-spec-import", f"{mod_pfx}.Spec.OtherSub"),
                        ("spec-proof-import", f"{mod_pfx}.Proof.Helper"),
                        ("spec-import-all", f"{mod_pfx}.Ref.Clean"),
                        ("spec-meta-import", "Lean.Elab.Command"),
                        ("spec-deps-decl", ""),
                        ("spec-forbidden-decl", ""),
                    },
                )

            self.assertNotIn("LeanQbe/T/LeanLCNF/Sem/SpecNorm.lean", p_spec.files)
            self.assertNotIn("LeanQbe/T/Examples/Xed/Spec/Ast.lean", p_spec.files)

    def test_bitblast_ref_grandfather_shrink_only_and_self_pruning(self) -> None:
        self.assertEqual(cf.PURITY_REF_GF_THEOREMS, {})
        aig_rel = "LeanQbe/T/Examples/Bitblast/Ref/Aig.lean"
        self.assertEqual(cf.check_purity_ref_files(REPO_ROOT, [aig_rel], {}, gf_theorems={}), [])

        # Strict P-Ref: adding a theorem, duplicate grandfathered theorem, lemma, or bad
        # import into Bitblast/Ref/Aig.lean MUST fail P-Ref.
        aig_text = (REPO_ROOT / aig_rel).read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            aig_path = root / aig_rel
            aig_path.parent.mkdir(parents=True, exist_ok=True)

            aig_path.write_text(
                aig_text + "\ntheorem new_bad : True := trivial\n", encoding="utf-8"
            )
            viols_new = cf.check_purity_ref_files(root, [aig_rel], {})
            self.assertEqual([(v.kind, v.detail) for v in viols_new], [
                ("ref-forbidden-decl", "forbidden `theorem` declaration in pure `Ref/` module")
            ])

            # Even with an explicit synthetic grandfather set, duplicates must still fail.
            aig_path.write_text(
                aig_text
                + "\ntheorem extends_rfl : True := trivial\n"
                + "theorem extends_rfl : True := trivial\n",
                encoding="utf-8",
            )
            viols_dup = cf.check_purity_ref_files(
                root, [aig_rel], {}, gf_theorems={aig_rel: frozenset({"extends_rfl"})}
            )
            self.assertEqual(len(viols_dup), 1)
            self.assertEqual(viols_dup[0].kind, "ref-forbidden-decl")

            aig_path.write_text(
                aig_text.replace("module\n", "module\npublic import Kraken.Mem\n", 1)
                + "\nlemma bad_lem : True := trivial\n",
                encoding="utf-8",
            )
            viols_imp = cf.check_purity_ref_files(root, [aig_rel], {})
            self.assertEqual(
                {v.kind for v in viols_imp},
                {"ref-forbidden-import", "ref-forbidden-decl"},
            )

    def test_purity_spec_grandfather_ratchet_and_19_group_repo_clean(self) -> None:
        groups = cf.run_audit(
            REPO_ROOT,
            require_isa=True,
            data_proof=True,
            purity_ref=True,
            purity_spec=True,
            modsys=True,
        )
        self.assertEqual(len(groups), 19)
        for grp in groups:
            self.assertEqual(grp.violations, [], f"{grp.leak_id}: {grp.violations}")
        for rel, cap in cf.PURITY_SPEC_GF_MAX_VIOLS.items():
            self.assertGreaterEqual(cap, 1, rel)
            self.assertRegex(rel, cf.PURITY_SPEC_PATH_RE)

        gf_rel = "LeanQbe/T/Examples/Arisca/Spec/Module/arisca_full_solve_and_check_aig.lean"
        with (
            tempfile.TemporaryDirectory() as tmp,
            unittest.mock.patch.dict(cf.PURITY_SPEC_GF_MAX_VIOLS, {gf_rel: 1}),
        ):
            root = Path(tmp)
            gf_p = root / gf_rel
            new_p = root / "LeanQbe/T/Examples/Arisca/Spec/Module/ar_new_fn.lean"
            gf_p.parent.mkdir(parents=True, exist_ok=True)
            # At ceiling (1) and shrunk (0) both pass; exceeding ceiling (2) or any new file fails.
            gf_p.write_text("module\ntheorem ok_gf : True := trivial\n", encoding="utf-8")
            self.assertEqual(cf.check_purity_spec_files(root, [gf_rel], {}), [])
            gf_p.write_text("module\ndef pureSpec : Nat := 1\n", encoding="utf-8")
            self.assertEqual(cf.check_purity_spec_files(root, [gf_rel], {}), [])
            gf_p.write_text(
                "module\ntheorem t1 : True := trivial\ntheorem t2 : True := trivial\n",
                encoding="utf-8",
            )
            over = cf.check_purity_spec_files(root, [gf_rel], {})
            self.assertEqual(len(over), 2)
            self.assertIn("[P-Spec ratchet: 2 > 1 grandfathered]", over[0].detail)
            new_p.write_text("module\ntheorem new_bad : True := trivial\n", encoding="utf-8")
            new_v = cf.check_purity_spec_files(root, [new_p.relative_to(root).as_posix()], {})
            self.assertEqual(len(new_v), 1)


class TestModsysFirewalls(unittest.TestCase):
    """Covers Wave M0 `--modsys` / `--modsys-report-only` rules (`M1`-`M6`)."""

    def test_m1_through_m6_catch_violations_and_accept_clean(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            # M1: MainFlat privately reaches a Lemmas file; MainCertSegElab meta-imports
            # a proof-bearing module; Amd64.Isa is clean.
            wf("LeanQbe/T/MainFlat.lean", "module\npublic import LeanQbe.T.LegalFlat\n")
            wf("LeanQbe/T/LegalFlat.lean", "module\nimport LeanQbe.T.MainLemmas\n")
            wf("LeanQbe/T/MainLemmas.lean", "module\n")
            wf("LeanQbe/T/Amd64/Isa.lean", "module\n")
            wf("LeanQbe/T/MainCertSeg.lean", "module\nimport LeanQbe.T.Logic.C0Step\n")
            wf("LeanQbe/T/Logic/C0Step.lean", "module\n")
            wf(
                "LeanQbe/T/MainCertSegElab.lean",
                "module\npublic meta import LeanQbe.T.MainCertSeg\n",
            )

            # M2: Build/Amd64 dirty vs clean
            wf(
                "LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean",
                "module\n"
                "meta import LeanQbe.T.MainCertSegElab\n"
                "meta import LeanQbe.T.Amd64.Targ\n",
            )
            wf(
                "LeanQbe/T/Examples/Kissat/Build/Amd64/Clean.lean",
                "module\n"
                "import LeanQbe.T.MainCertSegElab\n"
                "meta import LeanQbe.T.Amd64.Isa\n",
            )

            # M3: public meta import allowlist vs hard-deny paths
            wf(
                "LeanQbe/T/Examples/Kissat/Src/Header.lean",
                "module\npublic meta import Lean.Elab.Tactic\n",
            )
            wf(
                "LeanQbe/T/Examples/Kissat/Proof/Sub/Tactics.lean",
                "module\npublic meta import Lean.Elab.Tactic\n",
            )
            wf(
                "LeanQbe/T/FooElab.lean",
                "module\npublic meta import Lean.Elab.Command\n",
            )

            # M4: Proof-only public import in Proof/ and *Lemmas*
            wf(
                "LeanQbe/T/Examples/Kissat/Proof/Sub/WpBad.lean",
                "module\n"
                "public import LeanQbe.T.Logic.C0Step\n"
                "public import LeanQbe.T.Logic.ProofKit\n"
                "public import LeanQbe.T.Logic.ControlComb\n"
                "public import Kraken.SeparationTactics\n"
                "public import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas\n"
                "import LeanQbe.T.Logic.ProofKitTactics\n",
            )
            wf(
                "LeanQbe/T/BadLemmas.lean",
                "module\npublic import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics\n",
            )

            # M5: import all (both BAD_IMPORT_ALL and Kraken import all)
            wf(
                "LeanQbe/T/Bedrock2/BadAll.lean",
                "module\nimport all LeanQbe.T.FlatLemmas\nimport all Kraken.Mem\n",
            )

            # M6: hub import + leaf test vs shared fixture test
            wf(
                "LeanQbeTest/T/SharedFixture.lean",
                "module\npublic import LeanQbe.T.Amd64.Isa\n",
            )
            wf(
                "LeanQbeTest/T/LeafBad.lean",
                "module\n"
                "public import LeanQbe.T.CoreHub\n"
                "public import LeanQbeTest.T.SharedFixture\n"
                "public meta import Lean.Elab.Term\n",
            )
            wf(
                "LeanQbeTest/T/LeafClean.lean",
                "module\nimport LeanQbeTest.T.SharedFixture\nmeta import Lean.Elab.Term\n",
            )

            groups = cf.run_audit(root, modsys=True)
            by_id = {g.leak_id: g for g in groups}
            for mid in ("M1", "M2", "M3", "M4", "M5", "M6", "M7"):
                self.assertIn(mid, by_id)
                self.assertFalse(by_id[mid].report_only)

            m1_hits = {(v.file, v.kind, v.module) for v in by_id["M1"].violations}
            self.assertIn(
                ("LeanQbe/T/MainFlat.lean", "m1-exec-proof-leak", "LeanQbe.T.MainLemmas"),
                m1_hits,
            )
            self.assertIn(
                (
                    "LeanQbe/T/MainCertSegElab.lean",
                    "m1-cert-elab-meta-proof-leak",
                    "LeanQbe.T.Logic.C0Step",
                ),
                m1_hits,
            )
            self.assertFalse(any(v.file == "LeanQbe/T/Amd64/Isa.lean" for v in by_id["M1"].violations))

            m2_hits = {(v.file, v.kind, v.module) for v in by_id["M2"].violations}
            self.assertEqual(
                m2_hits,
                {
                    (
                        "LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean",
                        "m2-meta-elab-import",
                        "LeanQbe.T.MainCertSegElab",
                    ),
                    (
                        "LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean",
                        "m2-meta-targ-import",
                        "LeanQbe.T.Amd64.Targ",
                    ),
                },
            )

            m3_files = {v.file for v in by_id["M3"].violations}
            self.assertIn("LeanQbe/T/Examples/Kissat/Src/Header.lean", m3_files)
            self.assertIn("LeanQbe/T/Examples/Kissat/Proof/Sub/Tactics.lean", m3_files)
            self.assertIn("LeanQbeTest/T/LeafBad.lean", m3_files)
            self.assertNotIn("LeanQbe/T/FooElab.lean", m3_files)
            self.assertNotIn("LeanQbe/T/MainCertSegElab.lean", m3_files)

            m4_hits = {(v.file, v.module) for v in by_id["M4"].violations}
            self.assertIn(
                ("LeanQbe/T/Examples/Kissat/Proof/Sub/WpBad.lean", "LeanQbe.T.Logic.C0Step"),
                m4_hits,
            )
            self.assertIn(
                ("LeanQbe/T/Examples/Kissat/Proof/Sub/WpBad.lean", "Kraken.SeparationTactics"),
                m4_hits,
            )
            self.assertNotIn(
                ("LeanQbe/T/Examples/Kissat/Proof/Sub/WpBad.lean", "LeanQbe.T.Logic.ProofKitTactics"),
                m4_hits,
            )
            self.assertIn(
                ("LeanQbe/T/BadLemmas.lean", "LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics"),
                m4_hits,
            )

            m5_hits = {(v.file, v.kind, v.module) for v in by_id["M5"].violations}
            self.assertEqual(
                m5_hits,
                {
                    ("LeanQbe/T/Bedrock2/BadAll.lean", "bad-import-all", "LeanQbe.T.FlatLemmas"),
                    ("LeanQbe/T/Bedrock2/BadAll.lean", "import-all", "Kraken.Mem"),
                },
            )
            # Ratcheting allowlist hides only allowlisted entry
            groups_al = cf.run_audit(
                root,
                modsys=True,
                m5_allowlist={"LeanQbe/T/Bedrock2/BadAll.lean": {"Kraken.Mem"}},
            )
            m5_al = {g.leak_id: g for g in groups_al}["M5"].violations
            self.assertEqual([(v.kind, v.module) for v in m5_al], [("bad-import-all", "LeanQbe.T.FlatLemmas")])

            m6_hits = {(v.file, v.kind, v.module) for v in by_id["M6"].violations}
            self.assertIn(("LeanQbeTest/T/LeafBad.lean", "m6-hub-import", "LeanQbe.T.CoreHub"), m6_hits)
            self.assertIn(
                ("LeanQbeTest/T/LeafBad.lean", "m6-leaf-test-public-import", "LeanQbeTest.T.SharedFixture"),
                m6_hits,
            )
            self.assertIn(
                ("LeanQbeTest/T/LeafBad.lean", "m6-leaf-test-public-meta-import", "Lean.Elab.Term"),
                m6_hits,
            )
            self.assertFalse(any(v.file == "LeanQbeTest/T/SharedFixture.lean" for v in by_id["M6"].violations))
            self.assertFalse(any(v.file == "LeanQbeTest/T/LeafClean.lean" for v in by_id["M6"].violations))
            self.assertIn("LeanQbe.T.FastInterp.Hub", cf.BARRELS)

            # M1/M2/M4/M5/M6 are strict latches even under --modsys-report-only
            self.assertEqual(cf.main(["--root", str(root), "--modsys-report-only"]), 1)

        # M1..M6 are strict latches even under --modsys-report-only
        with tempfile.TemporaryDirectory() as tmp2:
            r2 = Path(tmp2)
            (r2 / "LeanQbe/T/Examples/Kissat/Src").mkdir(parents=True)
            (r2 / "LeanQbe/T/Bedrock2").mkdir(parents=True)
            # Narrow M3_EXACT_PAIR_ALLOWLIST permits only FlatLemmas -> Lean.Elab.Tactic.Basic.
            (r2 / "LeanQbe/T/FlatLemmas.lean").write_text(
                "module\npublic meta import Lean.Elab.Tactic.Basic\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 0)
            # Disallow Lean or non-allowlisted public meta import in FlatLemmas.lean.
            (r2 / "LeanQbe/T/FlatLemmas.lean").write_text(
                "module\npublic meta import Lean.Elab.Tactic\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 1)
            (r2 / "LeanQbe/T/FlatLemmas.lean").write_text(
                "module\npublic meta import Lean.Elab.Tactic.Basic\n", encoding="utf-8"
            )
            # Strict M3 fails even under --modsys-report-only on Header.lean or *Lemmas*.lean.
            (r2 / "LeanQbe/T/Examples/Kissat/Src/Header.lean").write_text(
                "module\npublic meta import Lean.Elab.Tactic\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 1)
            (r2 / "LeanQbe/T/Examples/Kissat/Src/Header.lean").write_text(
                "module\nmeta import Lean.Elab.Tactic\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 0)
            (r2 / "LeanQbe/T/OtherLemmas.lean").write_text(
                "module\npublic meta import Lean.Elab.Tactic.Basic\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 1)
            (r2 / "LeanQbe/T/OtherLemmas.lean").unlink()
            # Strict M5 fails even under --modsys-report-only when BadAll.lean is present
            (r2 / "LeanQbe/T/Bedrock2/BadAll.lean").write_text(
                "module\nimport all Kraken.Mem\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 1)
            (r2 / "LeanQbe/T/Bedrock2/BadAll.lean").write_text("module\n", encoding="utf-8")
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 0)
            (r2 / "LeanQbe/T/MainLemmas.lean").write_text(
                "module\npublic import LeanQbe.T.OptLemmas\n", encoding="utf-8"
            )
            self.assertEqual(cf.main(["--root", str(r2), "--modsys-report-only"]), 1)

    def test_m5_strict_allowlist_and_bypass_prevention(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            # Exact allowlisted read-only Kraken.* sites pass strict default CLI.
            wf(
                "LeanQbe/T/Amd64/PrintAsm0Lemmas.lean",
                "module\nimport all Kraken.X64.PrintATT\nimport all Kraken.X64.PrintIntel\n",
            )
            wf(
                "LeanQbe/T/Logic/MemLemmas.lean",
                "module\nimport all Kraken.Separation\n",
            )
            wf("LeanQbe/T/OpsLemmas.lean", "module\nimport all Kraken.Mem\n")
            self.assertEqual(cf.main(["--root", str(root)]), 0)

            # Retired allowlist entry (`MemLemmas -> Kraken.Mem`) now fails strict mode.
            wf(
                "LeanQbe/T/Logic/MemLemmas.lean",
                "module\nimport all Kraken.Separation\nimport all Kraken.Mem\n",
            )
            self.assertEqual(cf.main(["--root", str(root)]), 1)
            wf("LeanQbe/T/Logic/MemLemmas.lean", "module\nimport all Kraken.Separation\n")

            # Any new import all in LeanQbe or LeanQbeTest fails default strict mode.
            wf("LeanQbeTest/T/NewTest.lean", "module\nimport all Std.Data.HashMap\n")
            self.assertEqual(cf.main(["--root", str(root)]), 1)
            (root / "LeanQbeTest/T/NewTest.lean").unlink()

            # Allowlist never permits another target or public/meta import all in allowlisted file.
            wf(
                "LeanQbe/T/OpsLemmas.lean",
                "module\nimport all Kraken.Mem\nimport all Kraken.Core\n",
            )
            self.assertEqual(cf.main(["--root", str(root)]), 1)
            wf("LeanQbe/T/OpsLemmas.lean", "module\npublic import all Kraken.Mem\n")
            self.assertEqual(cf.main(["--root", str(root)]), 1)
            wf("LeanQbe/T/OpsLemmas.lean", "module\nmeta import all Kraken.Mem\n")
            self.assertEqual(cf.main(["--root", str(root)]), 1)

    def test_m7_hub_fqn_collision_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            # Clean hub: distinct public FQNs, same-name private/default-private decls,
            # prime/question-mark siblings, and private-imported helper all PASS.
            wf(
                "LeanQbe/T/CoreHub.lean",
                "module\n"
                "public import LeanQbe.T.WrapA\n"
                "public import LeanQbe.T.WrapB\n",
            )
            wf(
                "LeanQbe/T/PrivOnly.lean",
                "module\nnamespace LeanQbe.T.Demo\npublic def dupFn : Nat := 99\nend LeanQbe.T.Demo\n",
            )
            wf(
                "LeanQbe/T/LeafA.lean",
                "module\n"
                "import LeanQbe.T.PrivOnly\n"
                "namespace LeanQbe.T.Demo\n"
                "private def sharedHelper : Nat := 1\n"
                "def defaultPrivHelper : Nat := 1\n"
                "public def foo : Nat := 1\n"
                "public def listGet? : Nat := 1\n"
                "public section\n"
                "mutual\n"
                "  def mutA : Nat := 1\n"
                "end\n"
                "def afterMut : Nat := 1\n"
                "end\n"
                "end LeanQbe.T.Demo\n",
            )
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "namespace LeanQbe.T.Demo\n"
                "private def sharedHelper : Nat := 2\n"
                "def defaultPrivHelper : Nat := 2\n"
                "public def foo' : Nat := 2\n"
                "public theorem listGet?_spec : True := trivial\n"
                "end LeanQbe.T.Demo\n",
            )
            wf("LeanQbe/T/WrapA.lean", "module\npublic import LeanQbe.T.LeafA\n")
            wf("LeanQbe/T/WrapB.lean", "module\npublic import LeanQbe.T.LeafB\n")

            groups = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            by_id = {g.leak_id: g for g in groups}
            self.assertEqual(by_id["M7"].violations, [])
            self.assertEqual(cf.main(["--root", str(root), "--modsys"]), 0)

            # Transitive public FQN collision (including post-`mutual ... end` decl in public section).
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "namespace LeanQbe.T.Demo\n"
                "@[expose] public section\n"
                "def afterMut : Nat := 2\n"
                "private def sharedHelper : Nat := 2\n"
                "end\n"
                "end LeanQbe.T.Demo\n",
            )
            groups_bad = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            m7_bad = {g.leak_id: g for g in groups_bad}["M7"].violations
            self.assertEqual(len(m7_bad), 1, m7_bad)
            self.assertEqual(m7_bad[0].kind, "m7-hub-fqn-collision")
            self.assertEqual(m7_bad[0].module, "LeanQbe.T.Demo.afterMut")
            self.assertEqual(m7_bad[0].file, "LeanQbe/T/LeafA.lean")
            self.assertIn("LeanQbe/T/LeafB.lean:", m7_bad[0].detail)
            self.assertIn("LeanQbe.T.CoreHub", m7_bad[0].detail)
            self.assertEqual(cf.main(["--root", str(root), "--modsys"]), 1)
            self.assertEqual(cf.main(["--root", str(root), "--modsys-report-only"]), 1)

            # Allowlist suppresses only the allowlisted FQN.
            groups_al = cf.run_audit(
                root, modsys=True, m7_allowlist=frozenset({"LeanQbe.T.Demo.afterMut"})
            )
            self.assertEqual({g.leak_id: g for g in groups_al}["M7"].violations, [])

            # Adversarial R206-P1-1 / P1-2 / P2-3 checks:
            # 1) `end` pops `namespace` and `public section` (not dead code!),
            # 2) `unsafe` decls and named `instance`s are extracted,
            # 3) `--` or unmatched `"` inside `/- ... -/` and char literal `'"'` do NOT swallow
            #    subsequent public decls.
            wf(
                "LeanQbe/T/LeafA.lean",
                "module\n"
                "namespace Outer\n"
                "public section\n"
                "def insidePub : Nat := 1\n"
                "end\n"
                "def privateAfterEnd : Nat := 1\n"
                "end Outer\n"
                "/- doc with --opt-flags and unmatched \" quote -/\n"
                "public def afterDocComment : Nat := 1\n"
                "private def quoteChar : Char := '\"'\n"
                "public def afterCharLit : Nat := 1\n"
                "public unsafe def unsafeCollision : Nat := 1\n"
                "public instance namedInst : Inhabited Nat := ⟨0⟩\n",
            )
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "namespace Outer\n"
                "def privateAfterEnd : Nat := 2\n"
                "end Outer\n"
                "public def afterDocComment : Nat := 2\n"
                "public def afterCharLit : Nat := 2\n"
                "public def unsafeCollision : Nat := 2\n"
                "public instance namedInst : Inhabited Nat := ⟨1⟩\n",
            )
            groups_r206 = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            m7_r206 = {g.leak_id: g for g in groups_r206}["M7"].violations
            m7_fqns = {v.module for v in m7_r206}
            self.assertEqual(
                m7_fqns,
                {"afterDocComment", "afterCharLit", "unsafeCollision", "namedInst"},
                m7_r206,
            )

    def test_m7_r207_adversarial_lexer_and_decl_extraction(self) -> None:
        """Regression suite for Audit R207-P1-1: all 12 lexical & declaration-extraction cases."""
        from firewall.rules_modsys import extract_public_fqns

        # 1. Interpolated strings (`s!"{"/-"}"`, `m!"{"/-"}"`) must NOT leak `/-` into comment mode.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                'module\n'
                'private def s1 := s!"{"/-"}"\n'
                'private def s2 := m!"{"/-"}"\n'
                'public def afterInterp : Nat := 1\n'
            )],
            ["afterInterp"],
        )

        # 2. Raw strings (`r#"\"#`, `r##"\"#"##`) must NOT escape the closing quote.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                'module\n'
                'private def raw1 := r#"\\"#\n'
                'private def raw2 := r##"\\"# "##\n'
                'public def afterRaw : Nat := 1\n'
            )],
            ["afterRaw"],
        )

        # 3 & 4. Same-line `/- ... -/` strips to space (never gluing tokens) and leading
        # inline/multiline block comments keep column-0 visibility for decls and `end`.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public/-c-/def gluedCmt : Nat := 1\n"
                "/- doc -/ public def leadCmt : Nat := 1\n"
                "/- multi\n"
                "   line -/ public def afterMultiCmt : Nat := 1\n"
                "public section\n"
                "def insidePub : Nat := 1\n"
                "/- doc -/ end\n"
                "def privAfterCmtEnd : Nat := 1\n"
            )],
            ["gluedCmt", "leadCmt", "afterMultiCmt", "insidePub"],
        )

        # 5. Universe-polymorphic decls (`foo.{u}`, `Bar.baz.{u, v}`) drop `.{...}` cleanly.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public def polyFn.{u} : Type u := PUnit\n"
                "public theorem Bar.polyThm.{u, v} : True := trivial\n"
                "public structure PolyStruct.{u} where\n"
            )],
            ["polyFn", "Bar.polyThm", "PolyStruct"],
        )

        # 6 & 7. Named `instance` with `(priority := ...)`, multiline signature, or strict-implicit
        # `⦃...⦄` binders are extracted; anonymous instances (including with priority) are skipped.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public instance (priority := low) namedPrio : Inhabited Nat := ⟨0⟩\n"
                "public instance (priority := (default + 1)) namedNested : Inhabited Nat := ⟨0⟩\n"
                "public instance instMulti\n"
                "    : Inhabited Nat := ⟨0⟩\n"
                "public instance instStrict ⦃α : Type⦄ : Inhabited α := ⟨default⟩\n"
                "public instance : Inhabited Nat := ⟨0⟩\n"
                "public instance [Inhabited α] : Inhabited α := ⟨default⟩\n"
                "public instance (x : Nat) : Inhabited Nat := ⟨x⟩\n"
                "public instance {α : Type} : Inhabited α := ⟨default⟩\n"
                "public instance ⦃α : Type⦄ : Inhabited α := ⟨default⟩\n"
                "public instance (priority := low) : Inhabited Nat := ⟨0⟩\n"
                "public instance (priority := low) (P : Prop) : Inhabited Nat := ⟨0⟩\n"
            )],
            ["namedPrio", "namedNested", "instMulti", "instStrict"],
        )

        # 8, 9, 10. `open ... in` / `set_option ... in`, nested `@[simp [foo]]`, and
        # `(public|meta) mutual` are handled cleanly.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "open Foo (a b) in public def afterOpen : Nat := 1\n"
                "set_option maxHeartbeats 0 in public def afterOpt : Nat := 1\n"
                "@[simp [foo, bar [baz]]] public def nestedAttr : Nat := 1\n"
                "public mutual\n"
                "  def inPubMut : Nat := 1\n"
                "end\n"
                "def privAfterPubMut : Nat := 1\n"
                "meta mutual\n"
                "  public def inMetaMut : Nat := 1\n"
                "  def privInMetaMut : Nat := 1\n"
                "end\n"
            )],
            ["afterOpen", "afterOpt", "nestedAttr", "inPubMut", "inMetaMut"],
        )

        # 11 & 12. Primed-middle identifiers (`a'b'` vs `a'c'`) stay distinct, and indented `end`
        # closes `public section` / `namespace`.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public def a'b' : Nat := 1\n"
                "public def a'c' : Nat := 2\n"
                "public section\n"
                "def inPubSec : Nat := 1\n"
                "  end\n"
                "def privAfterIndentedEnd : Nat := 1\n"
            )],
            ["a'b'", "a'c'", "inPubSec"],
        )

        # End-to-end hub collision test combining all bypass vectors across two leaves.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            wf(
                "LeanQbe/T/CoreHub.lean",
                "module\npublic import LeanQbe.T.LeafA\npublic import LeanQbe.T.LeafB\n",
            )
            wf(
                "LeanQbe/T/LeafA.lean",
                'module\n'
                'private def s1 := s!"{"/-"}"\n'
                'private def raw1 := r#"\\"#\n'
                'public/-c-/def dupGlued : Nat := 1\n'
                '/- doc -/ public def dupLead : Nat := 1\n'
                'public def dupPoly.{u} : Type u := PUnit\n'
                'public instance (priority := low) dupPrioInst : Inhabited Nat := ⟨0⟩\n'
                'public instance dupMultiInst\n'
                '    : Inhabited Nat := ⟨0⟩\n'
                'public instance dupStrictInst ⦃α : Type⦄ : Inhabited α := ⟨default⟩\n'
                'open Foo in public def dupOpen : Nat := 1\n'
                'set_option linter.unusedVariables false in public def dupOpt : Nat := 1\n'
                '@[simp [foo]] public def dupAttr : Nat := 1\n'
                'public mutual\n'
                '  def dupMut : Nat := 1\n'
                'end\n'
                "public def a'b' : Nat := 1\n"
                "public section\n"
                "  end\n"
                "def notPublic : Nat := 1\n",
            )
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "public def dupGlued : Nat := 2\n"
                "public def dupLead : Nat := 2\n"
                "public def dupPoly : Nat := 2\n"
                "public instance dupPrioInst : Inhabited Nat := ⟨1⟩\n"
                "public instance dupMultiInst : Inhabited Nat := ⟨1⟩\n"
                "public instance dupStrictInst : Inhabited Nat := ⟨1⟩\n"
                "public def dupOpen : Nat := 2\n"
                "public def dupOpt : Nat := 2\n"
                "public def dupAttr : Nat := 2\n"
                "public def dupMut : Nat := 2\n"
                "public def a'c' : Nat := 2\n"
                "public def notPublic : Nat := 2\n"
                "public instance (priority := low) : Inhabited Nat := ⟨1⟩\n",
            )
            groups = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            m7_fqns = {v.module for v in {g.leak_id: g for g in groups}["M7"].violations}
            self.assertEqual(
                m7_fqns,
                {
                    "dupGlued",
                    "dupLead",
                    "dupPoly",
                    "dupPrioInst",
                    "dupMultiInst",
                    "dupStrictInst",
                    "dupOpen",
                    "dupOpt",
                    "dupAttr",
                    "dupMut",
                },
            )

        # Live-repo spot checks: MainLemmas `(priority := low)` named instances & no trailing dots.
        ml_fqns = dict(extract_public_fqns((REPO_ROOT / "LeanQbe/T/MainLemmas.lean").read_text()))
        self.assertIn("LeanQbe.T.postPairOk_id", ml_fqns)
        self.assertIn("LeanQbe.T.postPairOkTables_id", ml_fqns)
        sc_fqns = extract_public_fqns(
            (REPO_ROOT / "LeanQbe/T/Examples/LeanKernel/SoundnessCert.lean").read_text()
        )
        self.assertEqual([n for n, _ in sc_fqns if n.endswith(".")], [])

    def test_m7_r208_adversarial_multiline_guillemets_and_scopes(self) -> None:
        """Regression suite for Audit R208-P1-1: standalone modifiers, guillemets, class inductive,
        multi-segment sections, include/omit/local/scoped, multiline attrs/instances, initialize."""
        from firewall.rules_modsys import extract_public_fqns

        # 1. Standalone modifier lines (`public\ntheorem`, `private\ndef`, `protected\nnoncomputable\ndef`).
        self.assertEqual(
            extract_public_fqns(
                "module\n"
                "public\n"
                "theorem splitPub : True := trivial\n"
                "public section\n"
                "private\n"
                "def secret : Nat := 1\n"
                "protected\n"
                "noncomputable\n"
                "def protNoncomp : Nat := 2\n"
                "end\n"
            ),
            [("splitPub", 3), ("protNoncomp", 9)],
        )

        # 2. Guillemet normalization (`«foo»` == `foo`, `namespace «Foo»` == `namespace Foo`)
        #    AND distinct punctuation (`«a-b»` != `«a_b»`, not collapsed by sanitizer).
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "namespace «Foo»\n"
                "public def «bar» : Nat := 1\n"
                "end «Foo»\n"
                "public def «a-b» : Nat := 1\n"
                "public def «a_b» : Nat := 2\n"
            )],
            ["Foo.bar", "a-b", "a_b"],
        )

        # 3. `class inductive` extracts the type name, NOT `inductive`.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public class inductive MyDec (p : Prop) : Type where\n"
                "  | isFalse : ¬ p → MyDec p\n"
            )],
            ["MyDec"],
        )

        # 4. Multi-segment `section S.T ... end T` must NOT pop enclosing `namespace Foo`.
        self.assertEqual(
            extract_public_fqns(
                "module\n"
                "public section\n"
                "namespace Foo\n"
                "section S.T\n"
                "def x : Nat := 1\n"
                "end T\n"
                "def y : Nat := 2\n"
                "end S\n"
                "end Foo\n"
                "end\n"
            ),
            [("Foo.x", 5), ("Foo.y", 7)],
        )

        # 5. `include`/`omit`/`local`/`scoped ... in` prefixes (without breaking `local def ... let ... in`).
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "include x in public def afterInclude : Nat := 1\n"
                "omit [BEq α] in public def afterOmit : Nat := 1\n"
                "local attribute [simp] foo in public def afterLocalAttr : Nat := 1\n"
                'scoped notation "myx" => 1 in public def afterScopedNot : Nat := 1\n'
                "public section\n"
                "local def keepLocalDef : Nat := let y := 1 in y\n"
                "end\n"
            )],
            ["afterInclude", "afterOmit", "afterLocalAttr", "afterScopedNot", "keepLocalDef"],
        )

        # 6. Indented decls inside `namespace`/`section` (while macro syntax quotes are skipped),
        #    multiline `@[...]` attrs, multiline/nested-prio/no-space `instance`, and named `initialize`.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "namespace Ns\n"
                "  public def indentedInNs : Nat := 1\n"
                "end Ns\n"
                "@[simp,\n"
                "  inline] public def multiAttr : Nat := 1\n"
                "public instance\n"
                "  instNextLine : Inhabited Nat := ⟨0⟩\n"
                "public instance\n"
                "  : Inhabited Nat := ⟨0⟩\n"
                "public instance (priority := (1 + (2))) instNestedPrio : Inhabited Nat := ⟨0⟩\n"
                "public instance(priority := high) instNoSpace : Inhabited Nat := ⟨0⟩\n"
                "public initialize myRef : IO.Ref Nat ← IO.mkRef 0\n"
                "public initialize do pure ()\n"
                "public initialize registerHook foo\n"
                "macro \"gen\" : command => `(\n"
                "  public def insideSyntaxQuote : Nat := 1\n"
                ")\n"
            )],
            [
                "Ns.indentedInNs",
                "multiAttr",
                "instNextLine",
                "instNestedPrio",
                "instNoSpace",
                "myRef",
            ],
        )

        # End-to-end hub collision test: `«foo»` collides with `foo`, `«a-b»` does NOT collide
        # with `«a_b»`, `public\ntheorem` collides, `private\ndef` in public section does NOT.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            wf(
                "LeanQbe/T/CoreHub.lean",
                "module\npublic import LeanQbe.T.LeafA\npublic import LeanQbe.T.LeafB\n",
            )
            wf(
                "LeanQbe/T/LeafA.lean",
                "module\n"
                "public\n"
                "theorem dupSplit : True := trivial\n"
                "public section\n"
                "private\n"
                "def notLeaked : Nat := 1\n"
                "end\n"
                "namespace «NsG»\n"
                "public def «guil» : Nat := 1\n"
                "end «NsG»\n"
                "public def «a-b» : Nat := 1\n"
                "public class inductive DupCI : Type where\n"
                "include x in public def dupInc : Nat := 1\n"
                "public initialize dupInit : IO.Ref Nat ← IO.mkRef 0\n",
            )
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "public theorem dupSplit : True := trivial\n"
                "public def notLeaked : Nat := 2\n"
                "namespace NsG\n"
                "public def guil : Nat := 2\n"
                "end NsG\n"
                "public def «a_b» : Nat := 2\n"
                "public def DupCI : Nat := 2\n"
                "public def dupInc : Nat := 2\n"
                "public def dupInit : Nat := 2\n",
            )
            groups = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            m7_fqns = {v.module for v in {g.leak_id: g for g in groups}["M7"].violations}
            self.assertEqual(
                m7_fqns,
                {"dupSplit", "NsG.guil", "DupCI", "dupInc", "dupInit"},
            )

        # Live-repo spot checks: BvAigOps.lean standalone `public\ntheorem` decls are extracted.
        bvaig = dict(
            extract_public_fqns((REPO_ROOT / "LeanQbe/T/Examples/Cec/BvAigOps.lean").read_text())
        )
        self.assertEqual(bvaig.get("LeanQbe.T.Examples.Cec.blastReplicateVec_ok"), 306)
        self.assertEqual(bvaig.get("LeanQbe.T.Examples.Cec.blastSubBorrow_ok"), 731)

    def test_m7_r210_adversarial_coinductive_anon_inst_and_multiline(self) -> None:
        """Regression suite for Audit R210-P2-1: `coinductive`, anonymous-instance paren FP,
        multiline `instance (priority := ...)`, split keyword/name, and indented top-level decls."""
        from firewall.rules_modsys import extract_public_fqns

        # 1. `coinductive` keyword (including live ITree.lean `Specr.SafeSteps{,IO}`).
        self.assertEqual(
            extract_public_fqns(
                "module\n"
                "namespace Demo\n"
                "public coinductive StreamPred : Nat → Prop where\n"
                "  | step : StreamPred n → StreamPred n\n"
                "private coinductive PrivStream : Nat → Prop where\n"
                "end Demo\n"
            ),
            [("Demo.StreamPred", 3)],
        )
        itree = dict(
            extract_public_fqns(
                (REPO_ROOT / "LeanQbe/T/Frontend/MiniRustSpec/Upstream/Specr/ITree.lean").read_text()
            )
        )
        self.assertEqual(itree.get("Specr.SafeSteps"), 313)
        self.assertEqual(itree.get("Specr.SafeStepsIO"), 332)

        # 2. Anonymous instances with parenthesized type args must NOT be misclassified as named,
        #    while genuine named instances with binders remain extracted.
        self.assertEqual(
            [n for n, _ in extract_public_fqns(
                "module\n"
                "public instance Inhabited (List Nat) where\n"
                "  default := []\n"
                "public instance Inhabited (List Nat)\n"
                "  where\n"
                "  default := []\n"
                "public instance Inhabited (List Nat) := ⟨[]⟩\n"
                "public instance namedArg (x : Nat) : Inhabited Nat := ⟨x⟩\n"
                "public instance namedArgMulti (x : Nat)\n"
                "  : Inhabited Nat := ⟨x⟩\n"
                "public instance namedMulti\n"
                "  : Inhabited Nat := ⟨0⟩\n"
            )],
            ["namedArg", "namedArgMulti", "namedMulti"],
        )

        # 3. Multiline `instance` with `(priority := ...)` on line 2 or split across lines.
        self.assertEqual(
            extract_public_fqns(
                "module\n"
                "public instance\n"
                "  (priority := high)\n"
                "  myInstA : Inhabited Nat := ⟨0⟩\n"
                "public instance (priority :=\n"
                "  high)\n"
                "  myInstB : Inhabited Nat := ⟨0⟩\n"
                "public instance (priority :=\n"
                "  high) myInstC : Inhabited Nat := ⟨0⟩\n"
                "public instance\n"
                "  (priority :=\n"
                "    high)\n"
                "  Inhabited (List Nat) where\n"
                "  default := []\n"
            ),
            [("myInstA", 4), ("myInstB", 7), ("myInstC", 9)],
        )

        # 4. Split keyword/name and top-level indented decl after `open ... in`, modifier, or attr.
        self.assertEqual(
            extract_public_fqns(
                "module\n"
                "public theorem\n"
                "  splitThm : True := trivial\n"
                "public coinductive\n"
                "  SplitCoind : Prop where\n"
                "open Foo in\n"
                "  public def afterIn : Nat := 1\n"
                "public\n"
                "  def afterPub : Nat := 1\n"
                "@[inline]\n"
                "  public def afterAttr : Nat := 1\n"
                "@[simp,\n"
                "  inline]\n"
                "  public def afterMultiAttr : Nat := 1\n"
            ),
            [
                ("splitThm", 3),
                ("SplitCoind", 5),
                ("afterIn", 7),
                ("afterPub", 9),
                ("afterAttr", 11),
                ("afterMultiAttr", 14),
            ],
        )

        # End-to-end hub collision test: anonymous `Inhabited (List Nat) where` across two leaves
        # does NOT spuriously collide, while coinductive + multiline priority + indented decls DO.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            wf(
                "LeanQbe/T/CoreHub.lean",
                "module\npublic import LeanQbe.T.LeafA\npublic import LeanQbe.T.LeafB\n",
            )
            wf(
                "LeanQbe/T/LeafA.lean",
                "module\n"
                "public instance Inhabited (List Nat) where\n"
                "  default := []\n"
                "public coinductive DupCoind : Prop where\n"
                "public instance\n"
                "  (priority := high)\n"
                "  dupPrioLine2 : Inhabited Nat := ⟨0⟩\n"
                "public theorem\n"
                "  dupSplitThm : True := trivial\n"
                "open Foo in\n"
                "  public def dupAfterIn : Nat := 1\n",
            )
            wf(
                "LeanQbe/T/LeafB.lean",
                "module\n"
                "public instance Inhabited (List Nat) where\n"
                "  default := []\n"
                "public coinductive DupCoind : Prop where\n"
                "public instance dupPrioLine2 : Inhabited Nat := ⟨1⟩\n"
                "public theorem dupSplitThm : True := trivial\n"
                "public def dupAfterIn : Nat := 2\n",
            )
            groups = cf.run_audit(root, modsys=True, m7_allowlist=frozenset())
            m7_fqns = {v.module for v in {g.leak_id: g for g in groups}["M7"].violations}
            self.assertEqual(
                m7_fqns,
                {"DupCoind", "dupPrioLine2", "dupSplitThm", "dupAfterIn"},
            )

    def test_real_repo_m0_modsys_invariants_and_report_only_cli(self) -> None:
        groups = cf.run_audit(
            REPO_ROOT,
            require_isa=True,
            data_proof=True,
            purity_ref=True,
            modsys_report_only=True,
        )
        by_id = {g.leak_id: g for g in groups}
        for mid in ("M1", "M2", "M3", "M4", "M5", "M6", "M7"):
            self.assertIn(mid, by_id)
            self.assertFalse(by_id[mid].report_only, f"{mid} should be strict (report_only=False)")
            self.assertEqual(
                by_id[mid].violations, [], f"unexpected {mid} leaks: {by_id[mid].violations}"
            )
        # Wave M0 guarantees: 0 BAD_IMPORT_ALL, 0 hub imports, 0 demo-cert public meta imports
        bad_all = [v for v in by_id["M5"].violations if v.kind == "bad-import-all"]
        self.assertEqual(bad_all, [], f"unexpected BAD_IMPORT_ALL: {bad_all}")
        demo_m3 = [
            v for v in by_id["M3"].violations if "LcnfC0LoopDemoCert" in v.file
        ]
        self.assertEqual(demo_m3, [], f"unexpected demo-cert M3 violations: {demo_m3}")
        fc_m3 = [
            v for v in by_id["M3"].violations if "FrameCalc" in v.file
        ]
        self.assertEqual(fc_m3, [], f"unexpected FrameCalc M3 violations: {fc_m3}")
        self.assertIn("LeanQbe/T/Logic/FrameCalc/Tactic.lean", cf.M3_ALLOWLIST_EXACT_PATHS)
        self.assertNotIn("LeanQbe/T/Logic/FrameCalc.lean", cf.M3_ALLOWLIST_EXACT_PATHS)
        # CLI exits 0 under --modsys-report-only when strict checks pass
        rc = cf.main(
            [
                "--root",
                str(REPO_ROOT),
                "--require-isa",
                "--data-proof",
                "--purity-ref",
                "--modsys-report-only",
                "--max-per-group",
                "3",
            ]
        )
        self.assertEqual(rc, 0)


class TestHintsFirewall(unittest.TestCase):
    """Covers `H1` hints-firewall isolation (`Build/*`, `Vibesat/Link/*`, `MainCert*`, `Claims/*`)."""

    def test_repo_hints_firewall_is_clean(self) -> None:
        groups = cf.run_audit(REPO_ROOT)
        by_id = {g.leak_id: g for g in groups}
        self.assertIn("H1", by_id)
        h1 = by_id["H1"]
        self.assertFalse(h1.report_only)
        self.assertEqual(h1.violations, [], f"unexpected H1 violations: {h1.violations}")
        scoped = set(h1.files)
        for expected in (
            "LeanQbe/T/MainCertCore.lean",
            "LeanQbe/T/MainCertMeta.lean",
            "LeanQbe/T/MainCertScc.lean",
            "LeanQbe/T/MainCertSeg.lean",
            "LeanQbe/T/MainCertSegElab.lean",
            "LeanQbe/T/MainCertSegStaged.lean",
            "LeanQbe/T/MainCertFlat.lean",
            "LeanQbe/T/MainCertProof.lean",
            "LeanQbe/T/MainCertSlices.lean",
            "LeanQbe/T/Examples/Kissat/Build/Amd64/Analyze.lean",
            "LeanQbe/T/Examples/Vibesat/Link/Amd64.lean",
            "LeanQbe/Claims/Core/Bitblast.lean",
            "LeanQbe/Claims/X64/Vibesat.lean",
        ):
            self.assertIn(expected, scoped)

    def test_hints_firewall_gf_shrink_only_and_self_pruning(self) -> None:
        expected_gf = {
            "LeanQbe/Claims/X64/LcnfRuntime.lean",
        }
        self.assertEqual(set(cf.H1_CLAIMS_GF), expected_gf)
        cache: dict[str, list[cf.ImportStmt]] = {}
        all_files = cf._discover_modsys_files(REPO_ROOT)
        for rel in sorted(cf.H1_CLAIMS_GF):
            self.assertTrue((REPO_ROOT / rel).is_file(), f"missing H1_CLAIMS_GF file: {rel}")
            _, raw_viols = cf.check_h1_hints_firewall(
                REPO_ROOT, all_files, cache, scoped_files=[rel], gf_claims=frozenset()
            )
            self.assertTrue(
                raw_viols,
                f"migrated legacy Claims module {rel} should be pruned from H1_CLAIMS_GF",
            )

    def test_hints_firewall_catches_direct_and_transitive_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            wf("LeanQbe/T/Live.lean", "module\n")
            wf("LeanQbe/T/Spill.lean", "module\npublic import LeanQbe.T.Live\n")
            wf("LeanQbe/T/Main.lean", "module\n")
            wf("LeanQbe/T/MainHints.lean", "module\npublic import LeanQbe.T.Spill\n")
            wf("LeanQbe/T/Helper.lean", "module\nimport LeanQbe.T.MainHints\n")
            wf("LeanQbe/T/MainCertCore.lean", "module\npublic import LeanQbe.T.Main\n")
            wf(
                "LeanQbe/T/Examples/Kissat/Build/Amd64/Clean.lean",
                "module\nimport LeanQbe.T.MainCertCore\n",
            )
            wf(
                "LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean",
                "module\nimport LeanQbe.T.Helper\n",
            )
            wf("LeanQbe/T/MainCertSegElab.lean", "module\nmeta import LeanQbe.T.MainHints\n")
            wf(
                "LeanQbe/T/Examples/Vibesat/Link/Amd64.lean",
                "module\nimport LeanQbe.T.Spill\n",
            )
            wf(
                "LeanQbe/Claims/X64/NewBad.lean",
                "module\nmeta import LeanQbe.T.MainHints\n",
            )

            groups = cf.run_audit(root, modsys_report_only=True)
            h1 = {g.leak_id: g for g in groups}["H1"]
            self.assertFalse(h1.report_only)
            hit_files = {v.file: v for v in h1.violations}
            self.assertNotIn("LeanQbe/T/MainCertCore.lean", hit_files)
            self.assertNotIn("LeanQbe/T/Examples/Kissat/Build/Amd64/Clean.lean", hit_files)
            self.assertEqual(
                set(hit_files),
                {
                    "LeanQbe/Claims/X64/NewBad.lean",
                    "LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean",
                    "LeanQbe/T/Examples/Vibesat/Link/Amd64.lean",
                    "LeanQbe/T/MainCertSegElab.lean",
                },
            )
            self.assertIn(
                "LeanQbe.T.Helper -> LeanQbe.T.MainHints -> LeanQbe.T.Spill",
                hit_files["LeanQbe/T/Examples/Kissat/Build/Amd64/Dirty.lean"].detail,
            )
            self.assertEqual(cf.main(["--root", str(root), "--modsys-report-only"]), 1)
            self.assertEqual(cf.main(["--root", str(root)]), 1)

    def test_m1_compiler_spec_isolation(self) -> None:
        """Compiler `LeanQbe.T.*Spec` PHOAS models are blocked from executable roots (`M1`)."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def wf(rel: str, body: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")

            wf("LeanQbe/T/JumpThreadSpec.lean", "module\n")
            wf("LeanQbe/T/Opt.lean", "module\nimport LeanQbe.T.JumpThreadSpec\n")
            wf("LeanQbe/T/Main.lean", "module\npublic import LeanQbe.T.Opt\n")
            wf("LeanQbe/T/CompileGuard.lean", "module\nimport LeanQbe.T.JumpThreadSpec\n")
            wf("LeanQbe/T/JumpThreadLemmas.lean", "module\nimport LeanQbe.T.JumpThreadSpec\n")

            groups = cf.run_audit(root, modsys=True)
            m1 = {g.leak_id: g for g in groups}["M1"]
            m1_hits = {(v.file, v.module) for v in m1.violations}
            self.assertEqual(
                m1_hits,
                {
                    ("LeanQbe/T/Main.lean", "LeanQbe.T.JumpThreadSpec"),
                    ("LeanQbe/T/CompileGuard.lean", "LeanQbe.T.JumpThreadSpec"),
                },
            )


class TestFirewallStrCacheHelpers(unittest.TestCase):
    """Regression tests for `str`-keyed import/existence caches and path-to-module helpers."""

    def test_load_imports_shares_str_key_for_str_and_path(self) -> None:
        import firewall.models as fm

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean_file = root / "Sample.lean"
            lean_file.write_text("module\npublic import LeanQbe.T.Main\n", encoding="utf-8")

            cache: dict[str, list[cf.ImportStmt]] = {}
            first = fm.load_imports(str(lean_file), cache)
            self.assertIn(str(lean_file), cache)
            self.assertTrue(all(isinstance(k, str) for k in cache))

            with mock.patch("firewall.models.parse_imports", side_effect=AssertionError("re-parsed")):
                second = fm.load_imports(lean_file, cache)
            self.assertIs(first, second)

    def test_load_module_imports_caches_missing_and_hits_prewarmed(self) -> None:
        import firewall.models as fm

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pfx = fm.root_prefix(root)
            mod_path = root / "LeanQbe" / "T" / "Hit.lean"
            mod_path.parent.mkdir(parents=True, exist_ok=True)
            mod_path.write_text("module\nimport Init\n", encoding="utf-8")

            cache: dict[str, list[cf.ImportStmt]] = {
                str(mod_path): [cf.ImportStmt(line=2, module="Init", is_public=False)]
            }
            path_exists: dict[str, bool] = {}

            with mock.patch("firewall.models.os.path.isfile", return_value=False) as mock_isfile:
                hit = fm.load_module_imports(pfx, "LeanQbe.T.Hit", cache, path_exists)
                self.assertEqual([i.module for i in hit or ()], ["Init"])
                mock_isfile.assert_not_called()

                miss1 = fm.load_module_imports(pfx, "Init.Missing.Mod", cache, path_exists)
                miss2 = fm.load_module_imports(pfx, "Init.Missing.Mod", cache, path_exists)
                self.assertIsNone(miss1)
                self.assertIsNone(miss2)
                self.assertEqual(mock_isfile.call_count, 1)

    def test_rel_path_to_mod_and_list_lean_file_strs_parity(self) -> None:
        import lean_imports as li

        cases = (
            "Main.lean",
            "LeanQbe/T/Main.lean",
            "LeanQbe/T/A.B/Foo.Bar.lean",
            "a.b/c",
            "foo/bar.txt",
            ".hidden",
        )
        for s in cases:
            self.assertEqual(li.rel_path_to_mod(s), li.rel_path_to_mod(Path(s)))

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in ("LeanQbe/A.lean", "LeanQbe/B/C.lean", ".lake/Ignored.lean"):
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("module\n", encoding="utf-8")
            self.assertEqual(
                li.list_lean_file_strs(root, "LeanQbe", excludes=(".lake",)),
                [p.as_posix() for p in li.list_lean_files(root, "LeanQbe", excludes=(".lake",))],
            )


class TestJ1bBlobShaCache(unittest.TestCase):
    """Fail-closed unit tests for `_check_j1b_tokens` git-blob-SHA caching."""

    @staticmethod
    def _init_git(root: Path) -> None:
        import subprocess

        for cmd in (
            ["git", "-C", str(root), "init", "-q"],
            ["git", "-C", str(root), "config", "user.name", "Test"],
            ["git", "-C", str(root), "config", "user.email", "test@example.com"],
            ["git", "-C", str(root), "config", "commit.gpgsign", "false"],
        ):
            subprocess.run(cmd, check=True, capture_output=True)

    @staticmethod
    def _commit_all(root: Path, msg: str) -> None:
        import subprocess

        subprocess.run(["git", "-C", str(root), "add", "-A"], check=True, capture_output=True)
        subprocess.run(
            ["git", "-C", str(root), "commit", "-q", "-m", msg],
            check=True,
            capture_output=True,
        )

    def test_j1b_cache_warm_hit_dirty_untracked_violation_and_allowlist_safety(self) -> None:
        import os
        import subprocess
        from firewall import rules_jit_tier as rjt

        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            xdg = base / "xdg"
            repo.mkdir()
            (repo / "LeanQbe" / "T").mkdir(parents=True)
            (repo / "LeanQbe" / "T" / "Clean.lean").write_text(
                "module\ndef ok : Nat := 1\n", encoding="utf-8"
            )
            (repo / "LeanQbe" / "T" / "AllowNd.lean").write_text(
                "module\ntheorem nd : 1 = 1 := by native_decide\n", encoding="utf-8"
            )
            self._init_git(repo)
            self._commit_all(repo, "init")

            files = ["LeanQbe/T/Clean.lean", "LeanQbe/T/AllowNd.lean"]
            env_patch = {"XDG_CACHE_HOME": str(xdg), "LEANQBE_NO_SCAN_CACHE": "0"}
            with mock.patch.dict(os.environ, env_patch):
                # 1. Cold run populates cache outside repo; git status stays completely clean.
                v_cold = rjt._check_j1b_tokens(repo, files, frozenset({"LeanQbe/T/AllowNd.lean"}))
                self.assertEqual(v_cold, [])
                cache_file = xdg / "lean-qbe" / "firewall_j1b_scan_v1.json"
                self.assertTrue(cache_file.is_file())
                st = subprocess.run(
                    ["git", "-C", str(repo), "status", "--porcelain"],
                    check=True,
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(st.stdout, "")

                # 2. Warm run hits cache (zero calls to `_scan_j1_tokens_one`).
                with mock.patch.object(
                    rjt, "_scan_j1_tokens_one", side_effect=AssertionError("should hit cache")
                ):
                    v_warm = rjt._check_j1b_tokens(
                        repo, files, frozenset({"LeanQbe/T/AllowNd.lean"})
                    )
                self.assertEqual(v_warm, [])

                # 3. Removing `AllowNd.lean` from `allowlist` must NOT reuse `nd=1` cache hit.
                v_disallowed = rjt._check_j1b_tokens(repo, files, frozenset())
                self.assertEqual(len(v_disallowed), 1)
                self.assertEqual(v_disallowed[0].file, "LeanQbe/T/AllowNd.lean")
                # Violating blobs are never persisted as clean; re-run still reports it.
                v_disallowed_2 = rjt._check_j1b_tokens(repo, files, frozenset())
                self.assertEqual(len(v_disallowed_2), 1)

                # 4. Unstaged dirty modification introducing `sorry` is caught immediately.
                (repo / "LeanQbe" / "T" / "Clean.lean").write_text(
                    "module\ntheorem bad : True := by sorry\n", encoding="utf-8"
                )
                v_dirty = rjt._check_j1b_tokens(
                    repo, files, frozenset({"LeanQbe/T/AllowNd.lean"})
                )
                self.assertEqual(len(v_dirty), 1)
                self.assertEqual(v_dirty[0].file, "LeanQbe/T/Clean.lean")

                # 5. Untracked file with `native_decide` is scanned live.
                (repo / "LeanQbe" / "T" / "Untracked.lean").write_text(
                    "module\ntheorem bad2 : 1 = 1 := by native_decide\n", encoding="utf-8"
                )
                v_untr = rjt._check_j1b_tokens(
                    repo,
                    ["LeanQbe/T/Untracked.lean"],
                    frozenset({"LeanQbe/T/AllowNd.lean"}),
                )
                self.assertEqual(len(v_untr), 1)
                self.assertEqual(v_untr[0].file, "LeanQbe/T/Untracked.lean")

    def test_j1b_cache_version_invalidation_and_disable_flag(self) -> None:
        import os
        from firewall import rules_jit_tier as rjt

        v_cur = rjt._j1b_cache_version()
        self.assertEqual(len(v_cur), 16)
        orig_read_bytes = Path.read_bytes
        allowlists_path = (Path(rjt.__file__).resolve().parent / "allowlists.py").resolve()

        def patched_read_bytes(self_p: Path) -> bytes:
            data = orig_read_bytes(self_p)
            return data + b"\n# rule change\n" if self_p.resolve() == allowlists_path else data

        with mock.patch.object(Path, "read_bytes", patched_read_bytes):
            v_next = rjt._j1b_cache_version()
        self.assertNotEqual(v_cur, v_next)

        with mock.patch.dict(os.environ, {"LEANQBE_NO_SCAN_CACHE": "1"}):
            self.assertIsNone(rjt._j1b_cache_path())

        # Audit R192 P2-3: both `lean_imports.py` AND `_lean_lexer.py` must affect cache version.
        scripts_dir = Path(rjt.__file__).resolve().parent.parent
        for dep_name in ("lean_imports.py", "_lean_lexer.py"):
            dep_path = (scripts_dir / dep_name).resolve()
            with self.subTest(dep=dep_name):
                def _bump_dep(self_p: Path, target: Path = dep_path) -> bytes:
                    data = orig_read_bytes(self_p)
                    return data + b"\n# dep change\n" if self_p.resolve() == target else data

                with mock.patch.object(Path, "read_bytes", _bump_dep):
                    v_dep = rjt._j1b_cache_version()
                self.assertNotEqual(v_cur, v_dep, f"mutating {dep_name} did not invalidate cache")

    def test_j1b_assume_unchanged_and_skip_worktree_marked_dirty_and_scanned_live(self) -> None:
        """Audit R192 P2-3: `--assume-unchanged` (`h`) and `--skip-worktree` (`S`) bypass cache."""
        import os
        import subprocess
        from firewall import rules_jit_tier as rjt

        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            repo = base / "repo"
            xdg = base / "xdg"
            repo.mkdir()
            (repo / "LeanQbe" / "T").mkdir(parents=True)
            f_assume = repo / "LeanQbe" / "T" / "AssumeUnchanged.lean"
            f_skip = repo / "LeanQbe" / "T" / "SkipWorktree.lean"
            f_normal = repo / "LeanQbe" / "T" / "Normal.lean"
            for f in (f_assume, f_skip, f_normal):
                f.write_text("module\ndef ok : Nat := 1\n", encoding="utf-8")
            self._init_git(repo)
            self._commit_all(repo, "init")

            files = [
                "LeanQbe/T/AssumeUnchanged.lean",
                "LeanQbe/T/SkipWorktree.lean",
                "LeanQbe/T/Normal.lean",
            ]
            env_patch = {"XDG_CACHE_HOME": str(xdg), "LEANQBE_NO_SCAN_CACHE": "0"}
            with mock.patch.dict(os.environ, env_patch):
                # Warm cache while all three files are clean.
                self.assertEqual(rjt._check_j1b_tokens(repo, files, frozenset()), [])

                # Mark two files assume-unchanged / skip-worktree and smuggle `sorry` into both.
                subprocess.run(
                    ["git", "-C", str(repo), "update-index", "--assume-unchanged", files[0]],
                    check=True,
                    capture_output=True,
                )
                subprocess.run(
                    ["git", "-C", str(repo), "update-index", "--skip-worktree", files[1]],
                    check=True,
                    capture_output=True,
                )
                f_assume.write_text("module\ntheorem bad1 : True := by sorry\n", encoding="utf-8")
                f_skip.write_text("module\ntheorem bad2 : True := by sorry\n", encoding="utf-8")

                # Verify `git diff-files` alone does NOT report them, yet `_j1b_git_blob_index` does!
                git_info = rjt._j1b_git_blob_index(repo)
                self.assertIsNotNone(git_info)
                assert git_info is not None
                blob_by_rel, dirty_rels = git_info
                self.assertIn(files[0], dirty_rels)
                self.assertIn(files[1], dirty_rels)
                self.assertNotIn(files[0], blob_by_rel)
                self.assertNotIn(files[1], blob_by_rel)
                self.assertIn(files[2], blob_by_rel)
                self.assertNotIn(files[2], dirty_rels)

                viols = rjt._check_j1b_tokens(repo, files, frozenset())
                self.assertEqual({v.file for v in viols}, {files[0], files[1]})


if __name__ == "__main__":
    unittest.main()
