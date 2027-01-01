#!/usr/bin/env python3
"""Unit tests for `scripts/firewall/` covering rule groups `L1`-`L5`, `D1`-`D2`, `P-*`, `H1`, `M1`-`M6`."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_firewall as cf  # noqa: E402
import firewall as fw  # noqa: E402
import l2_audit  # noqa: E402
import rdeps_scope  # noqa: E402
from firewall import allowlists as fw_allowlists  # noqa: E402
from firewall import rules_data_purity as rdp  # noqa: E402
from firewall import rules_modsys as rm  # noqa: E402

REPO_ROOT = SCRIPTS_DIR.parent


def _write_files(root: Path, files: dict[str, str]) -> Path:
    for rel, content in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    return root


def _by_id(reports: list[fw.LeakGroupReport]) -> dict[str, fw.LeakGroupReport]:
    return {r.leak_id: r for r in reports}


class TestFirewallRuleGroups(unittest.TestCase):
    """Verify every rule group (`L1`-`L5`, `D1`-`D2`, `P-Ref`, `P-Spec`, `H1`, `M1`-`M6`)."""

    def test_l1_l2_l3_boundary_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/MainLemmas.lean": (
                        "module\npublic import LeanQbe.T.AuxLemmas\nimport LeanQbe.T.PrivateLemmas\n"
                    ),
                    "LeanQbe/T/Amd64/Targ.lean": (
                        "module\npublic import LeanQbe.T.Amd64Spec\nimport LeanQbe.T.Amd64.TargLemmas\n"
                    ),
                    "LeanQbe/T/Arm64/Targ.lean": "module\npublic import LeanQbe.T.Arm64.Isa\n",
                    "LeanQbe/T/Amd64/TargLemmas.lean": (
                        "module\n"
                        "public import LeanQbe.T.MainLemmas\n"
                        "public import LeanQbe.T.Amd64.BadLemmas\n"
                    ),
                    "LeanQbe/T/Arm64/TargLemmas.lean": (
                        "module\npublic import LeanQbe.T.MainLemmas\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root))
            self.assertEqual([v.module for v in by_id["L1"].violations], ["LeanQbe.T.AuxLemmas"])
            self.assertEqual([v.module for v in by_id["L2"].violations], ["LeanQbe.T.Amd64Spec"])
            # `LeanQbe.T.MainLemmas` is allowlisted in `L3`, `BadLemmas` is flagged.
            self.assertEqual([v.module for v in by_id["L3"].violations], ["LeanQbe.T.Amd64.BadLemmas"])

    def test_l4_main_isa_and_require_isa(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "Main.lean": (
                        "module\n"
                        "public import LeanQbe.T.Driver\n"
                        "public import LeanQbe.T.Amd64.Targ\n"
                    ),
                    "MainArm64.lean": (
                        "module\n"
                        "public import LeanQbe.T.Driver\n"
                        "public import LeanQbe.T.Arm64.Helper\n"
                    ),
                    "LeanQbe/T/Driver.lean": "module\npublic import LeanQbe.T.DriverLemmas\n",
                    "LeanQbe/T/DriverLemmas.lean": "module\n",
                    "LeanQbe/T/Arm64/Helper.lean": "module\npublic import LeanQbe.T.Arm64.HiddenLemmas\n",
                    "LeanQbe/T/Arm64/HiddenLemmas.lean": "module\n",
                    "LeanQbe/T/Amd64/Isa.lean": "module\npublic import LeanQbe.T.Driver\n",
                },
            )
            by_id = _by_id(fw.run_audit(root, require_isa=True))
            l4 = by_id["L4"]
            kinds = sorted((v.file, v.kind, v.module) for v in l4.violations)
            self.assertEqual(
                kinds,
                [
                    # `Main.lean` flags `targ-boundary` (and skips `Driver` prefix).
                    ("LeanQbe/T/Amd64/Isa.lean", "transitive-lemmas", "LeanQbe.T.DriverLemmas"),
                    ("LeanQbe/T/Arm64/Isa.lean", "missing-isa", ""),
                    ("Main.lean", "targ-boundary", "LeanQbe.T.Amd64.Targ"),
                    ("MainArm64.lean", "transitive-lemmas", "LeanQbe.T.Arm64.HiddenLemmas"),
                ],
            )

    def test_l5_param_and_compile_guard_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Amd64/FooParam.lean": (
                        "module\n"
                        "import LeanQbe.T.Amd64.SomeCertMod\n"
                        "import LeanQbe.T.Examples.Kissat.FullInl0\n"
                        "import LeanQbe.T.Arm64.Base\n"
                        "meta import Lean\n"
                        "import LeanQbe.T.Logic.C0Grind\n"
                    ),
                    "LeanQbe/T/Amd64/SomeCertMod.lean": "module\n",
                    "LeanQbe/T/Examples/Kissat/FullInl0.lean": "module\n",
                    "LeanQbe/T/Arm64/Base.lean": "module\n",
                    "LeanQbe/T/Logic/C0Grind.lean": "module\nmeta import Lean\n",
                    "LeanQbe/T/CompileGuard.lean": "module\nimport LeanQbe.T.MainInline\n",
                    "LeanQbeTest/T/CompileGuardX64.lean": (
                        "module\n"
                        "public import LeanQbe.T.Amd64.Base\n"
                        "meta import LeanQbe.T.MainCert\n"
                        "meta import LeanQbe.T.Arm64.Extra\n"
                        "meta import HelperLeanBridge\n"
                    ),
                    "HelperLeanBridge.lean": "module\npublic import Lean\n",
                    "LeanQbe/T/Amd64/OkParam.lean": (
                        "module\npublic import LeanQbe.T.Examples.Kissat.Src.Full\n"
                    ),
                    "LeanQbe/T/Examples/Kissat/Src/Full.lean": (
                        "module\npublic import Kraken.Attribute\n"
                    ),
                    "Kraken/Attribute.lean": "module\npublic meta import Lean\n",
                },
            )
            by_id = _by_id(fw.run_audit(root))
            l5 = by_id["L5"]
            kinds = {v.kind for v in l5.violations}
            self.assertEqual(
                kinds,
                {
                    "param-cert-leak",
                    "param-inl-leak",
                    "param-cross-arch",
                    "param-lean-meta",
                    "compile-guard-core-leak",
                    "guard-public-import",
                    "guard-direct-forbidden",
                    "guard-transitive-leak",
                    "guard-cross-arch",
                    "guard-lean-meta",
                },
            )
            self.assertNotIn("LeanQbe/T/Amd64/OkParam.lean", {v.file for v in l5.violations})

    def test_real_repo_l1_through_l5_rdeps_and_frontier_metadata(self) -> None:
        reports = cf.run_audit(REPO_ROOT, require_isa=True)
        by_id = _by_id(reports)
        self.assertIn("L5", by_id)
        for gid, grp in by_id.items():
            self.assertEqual(
                grp.violations,
                [],
                f"{gid} reported unexpected violations: {grp.violations}",
            )
        expected_l5 = {
            "LeanQbe/T/Amd64/KissatFidelityParam.lean",
            "LeanQbe/T/Arm64/KissatFidelityParam.lean",
            "LeanQbe/T/CompileGuard.lean",
            "LeanQbeTest/T/KissatFidelityCompileGuardX64.lean",
            "LeanQbeTest/T/KissatFidelityCompileGuardArm64.lean",
        }
        self.assertTrue(expected_l5.issubset(set(by_id["L5"].files)))

        direct_rdeps = rdeps_scope.compute_rdeps(REPO_ROOT, ["LeanQbe/T/CompileGuard.lean"])
        assert direct_rdeps is not None
        self.assertIn("LeanQbeTest.T.KissatFidelityCompileGuardX64", direct_rdeps)
        self.assertIn("LeanQbeTest.T.KissatFidelityCompileGuardArm64", direct_rdeps)
        for changed in ("LeanQbe/T/Main.lean", "LeanQbe/T/Amd64/Isa.lean", "LeanQbe/T/Arm64/Isa.lean"):
            rdeps = rdeps_scope.compute_rdeps(REPO_ROOT, [changed], max_rdeps=None)
            assert rdeps is not None
            if "Arm64" not in changed:
                self.assertIn("LeanQbeTest.T.KissatFidelityCompileGuardX64", rdeps)
            if "Amd64" not in changed:
                self.assertIn("LeanQbeTest.T.KissatFidelityCompileGuardArm64", rdeps)

        for mod in (
            "LeanQbe.T.Amd64.KissatFidelityParam",
            "LeanQbe.T.Arm64.KissatFidelityParam",
            "LeanQbeTest.T.KissatFidelityCompileGuardX64",
            "LeanQbeTest.T.KissatFidelityCompileGuardArm64",
        ):
            self.assertIn(mod, l2_audit.CANARY_FRONTIER)

        lakefile = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('name = "LeanQbeCompileGuards"', lakefile)
        self.assertLess(
            lakefile.index('name = "LeanQbeCompileGuards"'),
            lakefile.rindex('name = "LeanQbe"'),
        )
        headlines_path = REPO_ROOT / "scripts" / "headlines.d" / "kissat_fidelity_param.txt"
        self.assertTrue(headlines_path.is_file())
        entries = [
            line.strip().split()
            for line in headlines_path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        ]
        self.assertEqual(len(entries), 60)
        for pair in entries:
            self.assertEqual(len(pair), 2)

    def test_d1_d2_data_proof_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Examples/Kissat/Src/Ast.lean": (
                        "module\n"
                        "public import LeanQbe.T.MainLemmas\n"
                        "public import LeanQbe.T.Examples.Kissat.Src.Mid\n"
                        "meta import LeanQbe.T.PrintQbe\n"
                        "meta import LeanQbe.T.Examples.Kissat.Src.AstAudit\n"
                    ),
                    "LeanQbe/T/Examples/Kissat/Src/Mid.lean": (
                        "module\n"
                        "public import LeanQbe.T.Examples.Kissat.Src.MidProof\n"
                    ),
                    "LeanQbe/T/Examples/Kissat/Src/MidProof.lean": "module\n",
                    "LeanQbe/T/Examples/Kissat/Src/AstAudit.lean": "module\n",
                    "LeanQbe/T/Examples/Kissat/Src/HelperLemmas.lean": (
                        "module\npublic import LeanQbe.T.BadProof\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root, data_proof=True))
            self.assertEqual(
                {(v.file, v.kind, v.module) for v in by_id["D1"].violations},
                {
                    (
                        "LeanQbe/T/Examples/Kissat/Src/Ast.lean",
                        "data-to-proof",
                        "LeanQbe.T.Examples.Kissat.Src.AstAudit",
                    ),
                    (
                        "LeanQbe/T/Examples/Kissat/Src/Ast.lean",
                        "transitive-data-to-proof",
                        "LeanQbe.T.Examples.Kissat.Src.MidProof",
                    ),
                    (
                        "LeanQbe/T/Examples/Kissat/Src/Mid.lean",
                        "data-to-proof",
                        "LeanQbe.T.Examples.Kissat.Src.MidProof",
                    ),
                },
            )
            self.assertEqual(
                {(v.kind, v.module) for v in by_id["D2"].violations},
                {("spurious-meta-import", "LeanQbe.T.PrintQbe")},
            )

    def test_purity_ref_and_spec_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            conjuncts = " ∧ ".join(f"h{i}" for i in range(13))
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Examples/Bitblast/Ref/Clean.lean": (
                        "module\n"
                        "public import LeanQbe.T.Examples.Bitblast.Ref.Helper\n"
                        "def ok : Nat := 1\n"
                        "theorem allowed_gf : True := trivial\n"
                    ),
                    "LeanQbe/T/Examples/Bitblast/Ref/Dirty.lean": (
                        "module\n"
                        "meta import Lean\n"
                        "public import Kraken.Core\n"
                        "theorem forbidden_thm : True := trivial\n"
                    ),
                    "LeanQbe/T/Examples/Bitblast/Spec/BadSpec.lean": (
                        "module\n"
                        "meta import Lean\n"
                        "import all Init.Data.Nat.Basic\n"
                        "public import LeanQbe.T.Logic.C0Step\n"
                        "public import LeanQbe.T.Examples.Bitblast.Spec.Layout\n"
                        "public import LeanQbe.T.Examples.Bitblast.Spec.PrivateLeaf\n"
                        "public import LeanQbe.T.Examples.Bitblast.Proof.Foo\n"
                        "theorem bad_spec_thm : True := trivial\n"
                        "def deps : Nat := 0\n"
                        "def legacyStep13 : Nat := ws[0]?\n"
                        f"def bigFn : Prop := {{ pre := {conjuncts} }}\n"
                    ),
                },
            )
            gf = {
                "LeanQbe/T/Examples/Bitblast/Ref/Clean.lean": frozenset({"allowed_gf"}),
            }
            by_id = _by_id(
                fw.run_audit(root, purity_ref=True, purity_spec=True, ref_gf_theorems=gf)
            )
            self.assertEqual(
                {v.kind for v in by_id["P-Ref"].violations},
                {"ref-meta-import", "ref-forbidden-import", "ref-forbidden-decl"},
            )
            self.assertEqual(
                {v.kind for v in by_id["P-Spec"].violations},
                {
                    "spec-meta-import",
                    "spec-import-all",
                    "spec-forbidden-import",
                    "spec-cross-spec-import",
                    "spec-proof-import",
                    "spec-forbidden-decl",
                    "spec-deps-decl",
                    "spec-legacy-ident",
                    "spec-raw-index",
                    "spec-conjunct-cap",
                },
            )

    def test_h1_and_modsys_m1_through_m6_rules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    # H1
                    "LeanQbe/T/Spill.lean": "module\n",
                    "LeanQbe/T/MainHints.lean": "module\npublic import LeanQbe.T.Spill\n",
                    "LeanQbe/Claims/X64/Bad.lean": "module\nimport LeanQbe.T.MainHints\n",
                    "LeanQbe/Claims/X64/Grandfathered.lean": "module\nimport LeanQbe.T.MainHints\n",
                    # M1
                    "LeanQbe/T/Main.lean": "module\nimport LeanQbe.T.PrivateHelper\n",
                    "LeanQbe/T/PrivateHelper.lean": "module\nimport LeanQbe.T.FooCheck\n",
                    "LeanQbe/T/FooCheck.lean": "module\n",
                    "LeanQbe/T/MainCertSegStaged.lean": (
                        "module\n"
                        "meta import LeanQbe.T.Logic.C0Step\n"
                        "import LeanQbe.T.OkProof\n"
                    ),
                    # M2
                    "LeanQbe/T/Examples/Kissat/Build/Amd64/Bad.lean": (
                        "module\n"
                        "meta import LeanQbe.T.FooElab\n"
                        "meta import LeanQbe.T.Amd64.Targ\n"
                        "import LeanQbe.T.OkElab\n"
                    ),
                    # M3
                    "LeanQbe/T/Normal.lean": "module\npublic meta import Lean\n",
                    "LeanQbe/T/FlatLemmas.lean": (
                        "module\n"
                        "public meta import Lean.Elab.Tactic.Basic\n"
                        "public meta import Lean\n"
                    ),
                    # M4
                    "LeanQbe/T/Examples/Kissat/Proof/Stage.lean": (
                        "module\n"
                        "public import LeanQbe.T.Logic.C0Step\n"
                        "import LeanQbe.T.Logic.ControlComb\n"
                    ),
                    # M5
                    "LeanQbe/T/OpsLemmas.lean": (
                        "module\n"
                        "import all Kraken.Mem\n"
                        "import all Kraken.Core\n"
                        "public import all Kraken.X64\n"
                    ),
                    # M6
                    "LeanQbe/T/UsesHub.lean": "module\nimport LeanQbe.T.CoreHub\n",
                    "LeanQbeTest/T/LeafBad.lean": (
                        "module\n"
                        "public import LeanQbe.T.Normal\n"
                        "public meta import Lean\n"
                    ),
                    "LeanQbeTest/T/NonLeafHelper.lean": "module\npublic import LeanQbe.T.Normal\n",
                    "LeanQbeTest/T/LeafCaller.lean": "module\nimport LeanQbeTest.T.NonLeafHelper\n",
                },
            )
            by_id = _by_id(
                fw.run_audit(
                    root,
                    modsys=True,
                    hints_gf_claims=frozenset({"LeanQbe/Claims/X64/Grandfathered.lean"}),
                )
            )
            self.assertEqual([v.file for v in by_id["H1"].violations], ["LeanQbe/Claims/X64/Bad.lean"])
            self.assertEqual(
                {(v.file, v.kind) for v in by_id["M1"].violations},
                {
                    ("LeanQbe/T/Main.lean", "m1-exec-proof-leak"),
                    ("LeanQbe/T/MainCertSegStaged.lean", "m1-cert-elab-meta-proof-leak"),
                },
            )
            self.assertEqual(
                {(v.module, v.kind) for v in by_id["M2"].violations},
                {
                    ("LeanQbe.T.FooElab", "m2-meta-elab-import"),
                    ("LeanQbe.T.Amd64.Targ", "m2-meta-targ-import"),
                },
            )
            self.assertEqual(
                {(v.file, v.module) for v in by_id["M3"].violations},
                {
                    ("LeanQbe/T/Normal.lean", "Lean"),
                    ("LeanQbe/T/FlatLemmas.lean", "Lean"),
                    ("LeanQbeTest/T/LeafBad.lean", "Lean"),
                },
            )
            self.assertEqual(
                [(v.file, v.module) for v in by_id["M4"].violations],
                [("LeanQbe/T/Examples/Kissat/Proof/Stage.lean", "LeanQbe.T.Logic.C0Step")],
            )
            self.assertEqual(
                {(v.module, v.kind) for v in by_id["M5"].violations},
                {
                    ("Kraken.Core", "import-all"),
                    ("Kraken.X64", "bad-import-all"),
                },
            )
            self.assertEqual(
                {(v.file, v.kind) for v in by_id["M6"].violations},
                {
                    ("LeanQbe/T/UsesHub.lean", "m6-hub-import"),
                    ("LeanQbeTest/T/LeafBad.lean", "m6-leaf-test-public-import"),
                    ("LeanQbeTest/T/LeafBad.lean", "m6-leaf-test-public-meta-import"),
                },
            )

    def test_m3_forbids_public_elab_import_outside_elab_and_hub(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Amd64/Examples/NativeLeak.lean": (
                        "module\n"
                        "public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab\n"
                        "import LeanQbe.T.Amd64.AsmV2.OtherElab\n"
                    ),
                    "LeanQbe/T/Amd64/Native/WrapperElab.lean": (
                        "module\npublic import LeanQbe.T.Amd64.AsmV2.ImageCheckElab\n"
                    ),
                    "LeanQbe/T/Amd64/Examples/CustomHub.lean": (
                        "module\npublic import LeanQbe.T.Amd64.AsmV2.ImageCheckElab\n"
                    ),
                    "LeanQbe/T/Amd64/Examples/CleanNative.lean": (
                        "module\n"
                        "import LeanQbe.T.Amd64.AsmV2.ImageCheckElab\n"
                        "meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root, modsys=True))
            self.assertEqual(
                [(v.file, v.kind, v.module) for v in by_id["M3"].violations],
                [
                    (
                        "LeanQbe/T/Amd64/Examples/NativeLeak.lean",
                        "m3-public-elab-import",
                        "LeanQbe.T.Amd64.AsmV2.ImageCheckElab",
                    )
                ],
            )

    def test_m3_forbids_non_meta_public_lean_meta_imports_in_leanqbe(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean": (
                        "module\n"
                        "public import Lean.Meta.Tactic.Grind.Main\n"
                        "public import Lean.Elab.Command\n"
                        "public import Lean.Compiler.LCNF\n"
                        "public import Lean.Server.Utils\n"
                        "public import Lean.Widget.UserWidget\n"
                        "public import Lean.Linter.Basic\n"
                        "public import Lean.PrettyPrinter.Delaborator\n"
                        "public import Lean\n"
                    ),
                    "LeanQbe/T/FooElab.lean": "module\npublic import Lean.Meta.Basic\n",
                    "LeanQbe/T/Target.lean": "module\npublic import Lean.ToExpr\n",
                    "LeanQbe/T/Logic/FrameCalc/FastPropBv.lean": (
                        "module\npublic meta import Lean.Meta.Tactic.Grind.Main\n"
                    ),
                    "LeanQbeTest/T/FrameCalc/Budget.lean": (
                        "module\npublic import Lean.Elab.Command\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root, modsys=True))
            self.assertEqual(
                {(v.file, v.kind, v.module) for v in by_id["M3"].violations},
                {
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Meta.Tactic.Grind.Main",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Elab.Command",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Compiler.LCNF",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Server.Utils",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Widget.UserWidget",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Linter.Basic",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean.PrettyPrinter.Delaborator",
                    ),
                    (
                        "LeanQbe/T/Logic/FrameCalc/LeakyBv.lean",
                        "m3-public-lean-meta-import",
                        "Lean",
                    ),
                    (
                        "LeanQbe/T/FooElab.lean",
                        "m3-public-lean-meta-import",
                        "Lean.Meta.Basic",
                    ),
                },
            )

    def test_cli_wrapper_parity_flags_and_json(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/MainLemmas.lean": "module\npublic import LeanQbe.T.FooLemmas\n",
                    "LeanQbe/T/Amd64/Targ.lean": "module\n",
                    "LeanQbe/T/Arm64/Targ.lean": "module\n",
                    "LeanQbe/T/Amd64/TargLemmas.lean": "module\n",
                    "LeanQbe/T/Arm64/TargLemmas.lean": "module\n",
                    "Main.lean": "module\n",
                    "MainArm64.lean": "module\n",
                    "LeanQbe/T/Amd64/Isa.lean": "module\n",
                    "LeanQbe/T/Arm64/Isa.lean": "module\n",
                    "LeanQbe/T/Normal.lean": "module\npublic meta import Lean\n",
                },
            )
            wrapper = str(SCRIPTS_DIR / "check_firewall.py")
            base_args = [
                "--root",
                str(root),
                "--require-isa",
                "--data-proof",
                "--purity-ref",
                "--purity-spec",
                "--modsys",
            ]
            res_strict = subprocess.run(
                [sys.executable, "-B", wrapper, *base_args, "--json"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_strict.returncode, 1, res_strict.stderr)
            payload = json.loads(res_strict.stdout)
            self.assertEqual(payload["mode"], "strict")
            self.assertEqual(payload["leak_groups"], 2)
            self.assertEqual(payload["total_violations"], 2)
            self.assertEqual(payload["strict_violations"], 2)
            ids = [g["leak_id"] for g in payload["groups"]]
            self.assertEqual(
                ids,
                [
                    "L1",
                    "L2",
                    "L3",
                    "L4",
                    "L5",
                    "D1",
                    "D2",
                    "P-Ref",
                    "P-Spec",
                    "H1",
                    "M1",
                    "M2",
                    "M3",
                    "M4",
                    "M5",
                    "M6",
                    "M7",
                    "A7",
                    "J1",
                ],
            )

            res_ro = subprocess.run(
                [sys.executable, "-B", wrapper, *base_args, "--report-only", "--max-per-group", "1"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res_ro.returncode, 0, res_ro.stderr)
            self.assertIn("firewall lint (report-only,", res_ro.stdout)
            self.assertIn("[L1] REPORT (1):", res_ro.stdout)
            self.assertIn("[M3] REPORT (1):", res_ro.stdout)

        # Public symbol compatibility re-exported on `check_firewall.py`.
        for sym in (
            "Violation",
            "LeakGroupReport",
            "run_audit",
            "format_human_report",
            "main",
            "PURITY_REF_GF_THEOREMS",
            "PURITY_SPEC_GF_MAX_VIOLS",
            "H1_CLAIMS_GF",
            "check_j1_jit_tier_firewall",
            "J1_TIER0_ROOTS",
            "J1_TIER1_ROOTS",
            "J1_TIER0_EXCLUDED_SUBDIRS",
        ):
            self.assertIs(getattr(cf, sym), getattr(fw, sym))

    def test_rb64_a7_firewall_accepts_repo_and_bridge_allowlist_and_catches_leaks(self) -> None:
        # Real repository must pass A7 with 0 violations and scope RB64/ modules.
        repo_root = SCRIPTS_DIR.parent
        repo_by_id = _by_id(fw.run_audit(repo_root, modsys=True))
        self.assertIn("A7", repo_by_id)
        a7_repo = repo_by_id["A7"]
        self.assertFalse(a7_repo.report_only)
        self.assertEqual(a7_repo.violations, [], f"unexpected A7 leaks: {a7_repo.violations}")
        self.assertIn("LeanQbe/T/FastInterp/RB64/BlockOptCheck.lean", a7_repo.files)
        self.assertIn("LeanQbe/T/FastInterp/RB64/ToFI.lean", a7_repo.files)
        self.assertNotIn("LeanQbe/T/FastInterp/RB64.lean", a7_repo.files)

        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    # Top-level RB64.lean outside RB64/ is allowed to import VM/Fuse/etc.
                    "LeanQbe/T/FastInterp/RB64.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.RB64.VM\n"
                    ),
                    # Bridge allowlist modules are permitted to import FastInterp.{Instr,Fuse*,Pack64*}.
                    "LeanQbe/T/FastInterp/RB64/ToFI.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.Instr\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/VM.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.Fuse\n"
                        "public import LeanQbe.T.FastInterp.Pack64\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/E2ELemmas.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.FuseLemmas\n"
                        "public import LeanQbe.T.FastInterp.Pack64Lemmas\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/KernelParityLemmas.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.Pack64StdKernel\n"
                    ),
                    # Non-bridge clean RB64 module importing Core/Descr/FrontendCommon passes.
                    "LeanQbe/T/FastInterp/RB64/CleanOpt.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.RB64.Isa\n"
                        "public import LeanQbe.T.FastInterp.Core.Slot\n"
                        "public import LeanQbe.T.FastInterp.FrontendCommon\n"
                        "public import LeanQbe.T.FastInterp.Descr\n"
                    ),
                    # Non-bridge dirty RB64 modules importing forbidden FastInterp layers fail.
                    "LeanQbe/T/FastInterp/RB64/DirtyInstr.lean": (
                        "module\nimport LeanQbe.T.FastInterp.Instr\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/DirtyCallBank.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.CallBank\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/DirtyFuse.lean": (
                        "module\nmeta import LeanQbe.T.FastInterp.FuseAmode\n"
                    ),
                    "LeanQbe/T/FastInterp/RB64/Sub/DirtyPack64.lean": (
                        "module\npublic import LeanQbe.T.FastInterp.Pack64VMStep\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root))
            self.assertIn("A7", by_id)
            a7 = by_id["A7"]
            self.assertFalse(a7.report_only)
            self.assertEqual(
                {(v.file, v.kind, v.module) for v in a7.violations},
                {
                    (
                        "LeanQbe/T/FastInterp/RB64/DirtyInstr.lean",
                        "rb64-a7-leak",
                        "LeanQbe.T.FastInterp.Instr",
                    ),
                    (
                        "LeanQbe/T/FastInterp/RB64/DirtyCallBank.lean",
                        "rb64-a7-leak",
                        "LeanQbe.T.FastInterp.CallBank",
                    ),
                    (
                        "LeanQbe/T/FastInterp/RB64/DirtyFuse.lean",
                        "rb64-a7-leak",
                        "LeanQbe.T.FastInterp.FuseAmode",
                    ),
                    (
                        "LeanQbe/T/FastInterp/RB64/Sub/DirtyPack64.lean",
                        "rb64-a7-leak",
                        "LeanQbe.T.FastInterp.Pack64VMStep",
                    ),
                },
            )
            wrapper = str(SCRIPTS_DIR / "check_firewall.py")
            res = subprocess.run(
                [sys.executable, "-B", wrapper, "--root", str(root), "--modsys"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            self.assertIn("[A7] FAIL (4):", res.stdout)

    def test_modsys_walks_prune_excluded_dirs_and_symlinks(self) -> None:
        modsys_src = Path(rm.__file__).read_text(encoding="utf-8")
        self.assertNotIn(".rglob(", modsys_src)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            outside = root / "outside"
            outside.mkdir()
            outside_cert = outside / "EscapedCertElab.lean"
            outside_cert.write_text("module\nmeta import LeanQbe.T.BadLemmas\n", encoding="utf-8")
            outside_caller = outside / "OutsideCaller.lean"
            outside_caller.write_text("module\nimport LeanQbeTest.T.HiddenLeaf\n", encoding="utf-8")

            _write_files(
                root,
                {
                    "LeanQbe/T/BadLemmas.lean": "module\n",
                    "LeanQbe/T/MainCertElab.lean": "module\nmeta import LeanQbe.T.BadLemmas\n",
                    "LeanQbe/T/Normal.lean": "module\n",
                    "LeanQbeTest/T/HiddenLeaf.lean": "module\npublic import LeanQbe.T.Normal\n",
                    "LeanQbeTest/T/ScriptCaller.lean": "module\npublic import LeanQbe.T.Normal\n",
                    "scripts/RealCaller.lean": "module\nimport LeanQbeTest.T.ScriptCaller\n",
                },
            )
            for skip_dir in (".lake/build", ".git/work", "native", "third_party/pkg"):
                _write_files(
                    root,
                    {
                        f"LeanQbe/T/{skip_dir}/IgnoredCertElab.lean": (
                            "module\nmeta import LeanQbe.T.BadLemmas\n"
                        ),
                        f"scripts/{skip_dir}/IgnoredScript.lean": (
                            "module\nimport LeanQbeTest.T.HiddenLeaf\n"
                        ),
                    },
                )

            (root / "LeanQbe" / "T" / "SymDir").symlink_to(outside, target_is_directory=True)
            (root / "LeanQbe" / "T" / "SymCertElab.lean").symlink_to(outside_cert)
            (root / "scripts" / "SymDir").symlink_to(outside, target_is_directory=True)
            (root / "scripts" / "SymScript.lean").symlink_to(outside_caller)

            visited_dirs: list[str] = []
            orig_walk = os.walk

            def spy_walk(top, *args, **kwargs):
                for dirpath, dirnames, filenames in orig_walk(top, *args, **kwargs):
                    visited_dirs.append(Path(dirpath).name)
                    yield dirpath, dirnames, filenames

            with mock.patch.object(rdp.os, "walk", side_effect=spy_walk):
                m1_files, m1_viols = rm.check_m1_exec_meta_firewall(root, {}, all_files=None)
                m6_viols = rm.check_m6_hub_and_leaf_tests(
                    root,
                    [
                        "LeanQbe/T/Normal.lean",
                        "LeanQbeTest/T/HiddenLeaf.lean",
                        "LeanQbeTest/T/ScriptCaller.lean",
                    ],
                    {},
                )

            self.assertEqual(m1_files, ["LeanQbe/T/MainCertElab.lean"])
            self.assertEqual([v.file for v in m1_viols], ["LeanQbe/T/MainCertElab.lean"])
            # Ignored scripts under .lake/symlinks must NOT mark HiddenLeaf as non-leaf;
            # RealCaller.lean marks ScriptCaller as non-leaf (0 violations for ScriptCaller).
            self.assertEqual(
                [(v.file, v.kind) for v in m6_viols],
                [("LeanQbeTest/T/HiddenLeaf.lean", "m6-leaf-test-public-import")],
            )
            for forbidden in (".lake", ".git", "native", "third_party", "SymDir"):
                self.assertNotIn(forbidden, visited_dirs)

    def test_bao1x_netlist_modsys_exclusion_boundary_and_m5(self) -> None:
        self.assertEqual(fw_allowlists.J1_TIER0_EXCLUDED_SUBDIRS, ())
        repo_root = SCRIPTS_DIR.parent
        tier1_jit = "tier1/Bao1xNetlist/JitCecCore.lean"
        in_pkg_align = "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/WholeChipAlign.lean"
        in_pkg_audit = "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/CellLibAudit.lean"
        out_arch = "LeanQbe/T/Examples/Quartz/Bao1x/Arch/Baochip1x.lean"
        out_verify = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean"
        for rel in (tier1_jit, in_pkg_align, in_pkg_audit, out_arch, out_verify):
            self.assertTrue((repo_root / rel).is_file(), f"missing repo fixture {rel}")
        repo_modsys = set(rm._discover_modsys_files(repo_root))
        self.assertNotIn(tier1_jit, repo_modsys)
        self.assertIn(in_pkg_align, repo_modsys)
        self.assertIn(in_pkg_audit, repo_modsys)
        self.assertIn(out_arch, repo_modsys)
        self.assertIn(out_verify, repo_modsys)
        repo_audit = _by_id(fw.run_audit(repo_root, modsys=True))
        self.assertIn(tier1_jit, set(repo_audit["M5"].files))
        self.assertIn(in_pkg_align, set(repo_audit["M5"].files))
        self.assertIn(in_pkg_audit, set(repo_audit["M5"].files))
        self.assertNotIn(tier1_jit, set(repo_audit["M3"].files))
        self.assertIn(in_pkg_align, set(repo_audit["M3"].files))
        self.assertIn(in_pkg_audit, set(repo_audit["M3"].files))
        self.assertEqual(repo_audit["M5"].violations, [])

        expected_modsys = [
            "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Sub/Nested.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/Netlist.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/NetlistExtra/Outside.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/Sibling.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/Verify/Clean.lean",
            "LeanQbe/T/Examples/Quartz/Other/Netlist/Outside.lean",
        ]
        expected_m5 = {
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean",
                "LeanQbe.T.Core",
                "bad-import-all",
            ),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Sub/Nested.lean",
                "Init.Data.Nat.Basic",
                "import-all",
            ),
        }
        expected_m3 = {
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean",
                "m3-public-meta-import",
                "Lean",
            ),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist.lean",
                "m3-public-meta-import",
                "Lean",
            ),
            (
                "LeanQbe/T/Examples/Quartz/Bao1x/NetlistExtra/Outside.lean",
                "m3-public-meta-import",
                "Lean",
            ),
        }

        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean": (
                        "module\n"
                        "public meta import Lean\n"
                        "import all LeanQbe.T.Core\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Sub/Nested.lean": (
                        "module\n"
                        "import all Init.Data.Nat.Basic\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist.lean": (
                        "module\n"
                        "public meta import Lean\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/NetlistExtra/Outside.lean": (
                        "module\n"
                        "public meta import Lean\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Sibling.lean": "module\n",
                    "LeanQbe/T/Examples/Quartz/Bao1x/Verify/Clean.lean": "module\n",
                    "LeanQbe/T/Examples/Quartz/Other/Netlist/Outside.lean": "module\n",
                },
            )

            def assert_boundary_and_m5() -> None:
                discovered = rm._discover_modsys_files(root)
                self.assertEqual(
                    discovered,
                    sorted(expected_modsys, key=lambda s: s.split("/")),
                )
                m5_viols = rm.check_m5_import_all_repo_wide(root)
                self.assertEqual(
                    {(v.file, v.module, v.kind) for v in m5_viols},
                    expected_m5,
                )
                m3_viols = rm.check_m3_public_meta_allowlist(root, discovered, {})
                self.assertEqual(
                    {(v.file, v.kind, v.module) for v in m3_viols},
                    expected_m3,
                )
                audit_modsys = _by_id(fw.run_audit(root, modsys=True))
                self.assertEqual(
                    {(v.file, v.module, v.kind) for v in audit_modsys["M5"].violations},
                    expected_m5,
                )
                self.assertEqual(
                    {(v.file, v.kind, v.module) for v in audit_modsys["M3"].violations},
                    expected_m3,
                )
                self.assertIn(
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean",
                    audit_modsys["M5"].files,
                )
                self.assertIn(
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Sub/Nested.lean",
                    audit_modsys["M5"].files,
                )
                self.assertIn(
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean",
                    audit_modsys["M3"].files,
                )
                audit_default = _by_id(fw.run_audit(root))
                self.assertEqual(
                    {(v.file, v.module, v.kind) for v in audit_default["M5"].violations},
                    expected_m5,
                )

            # Non-git `rglob` fallback path.
            assert_boundary_and_m5()
            # Git untracked `git ls-files` path.
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            assert_boundary_and_m5()
            # Git tracked `git ls-files` path.
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            assert_boundary_and_m5()

        # CLI `check_firewall.py` enforces BOTH M5 and M3 inside Tier-0 `Bao1x/Netlist/` now.
        with tempfile.TemporaryDirectory() as td:
            cli_root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean": (
                        "module\n"
                        "public meta import Lean\n"
                        "import all LeanQbe.T.Core\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/.lake/Ignored.lean": (
                        "module\n"
                        "import all LeanQbe.T.ShouldIgnore\n"
                    ),
                },
            )
            wrapper = str(SCRIPTS_DIR / "check_firewall.py")
            for extra_args in (["--modsys"], []):
                res = subprocess.run(
                    [sys.executable, "-B", wrapper, "--root", str(cli_root), *extra_args, "--json"],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
                payload = json.loads(res.stdout)
                cli_by_id = {g["leak_id"]: g for g in payload["groups"]}
                self.assertEqual(
                    [(v["file"], v["module"], v["kind"]) for v in cli_by_id["M5"]["violations"]],
                    [("LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean", "LeanQbe.T.Core", "bad-import-all")],
                )
                if extra_args:
                    self.assertEqual(
                        [(v["file"], v["kind"], v["module"]) for v in cli_by_id["M3"]["violations"]],
                        [("LeanQbe/T/Examples/Quartz/Bao1x/Netlist/InPkg.lean", "m3-public-meta-import", "Lean")],
                    )

        # `tier1/` standalone Lake sub-package: M5 enforced, M3 excluded.
        with tempfile.TemporaryDirectory() as td:
            st_root = _write_files(
                Path(td),
                {
                    "tier1/SundanceTactic/InPkg.lean": (
                        "module\n"
                        "public meta import Lean\n"
                        "import all LeanQbe.T.Core\n"
                    ),
                    "tier1/.lake/Ignored.lean": (
                        "module\n"
                        "import all LeanQbe.T.ShouldIgnore\n"
                    ),
                },
            )
            wrapper = str(SCRIPTS_DIR / "check_firewall.py")
            res = subprocess.run(
                [sys.executable, "-B", wrapper, "--root", str(st_root), "--modsys", "--json"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
            payload = json.loads(res.stdout)
            st_by_id = {g["leak_id"]: g for g in payload["groups"]}
            self.assertEqual(
                [(v["file"], v["module"], v["kind"]) for v in st_by_id["M5"]["violations"]],
                [("tier1/SundanceTactic/InPkg.lean", "LeanQbe.T.Core", "bad-import-all")],
            )
            self.assertEqual(st_by_id["M3"]["violations"], [])

    def test_kraken_split_lakefile_ownership_and_isolation(self) -> None:
        import tomllib
        import heavy_singleflight as hs
        import lean_imports as li

        repo_root = SCRIPTS_DIR.parent
        doc = tomllib.loads((repo_root / "lakefile.toml").read_text(encoding="utf-8"))
        libs = [x for x in doc.get("lean_lib", []) if isinstance(x, dict)]
        by_name = {x["name"]: x for x in libs}
        for req in (
            "KrakenCore",
            "KrakenFloat",
            "KrakenFloatExamples",
            "KrakenX64",
            "KrakenAArch64",
            "Kraken",
            "KrakenRISCV",
            "KrakenTest",
        ):
            self.assertIn(req, by_name)

        umbrella = by_name["Kraken"]
        self.assertEqual(umbrella.get("roots"), [])
        self.assertEqual(umbrella.get("globs"), [])
        self.assertEqual(umbrella.get("needs"), ["KrakenCore", "KrakenX64", "KrakenAArch64"])
        self.assertEqual(umbrella.get("defaultFacets"), ["extraDep"])
        self.assertEqual(by_name["KrakenCore"].get("roots"), [])
        self.assertEqual(by_name["KrakenFloat"].get("roots"), [])
        self.assertEqual(by_name["KrakenFloatExamples"].get("roots"), [])
        self.assertEqual(by_name["KrakenX64"].get("roots"), [])

        rev_libs = list(reversed(libs))

        def owner_of(mod: str) -> str | None:
            for entry in rev_libs:
                for r in entry.get("roots", [entry["name"]]):
                    if mod == r or mod.startswith(r + "."):
                        return str(entry["name"])
                if hs._lean_lib_matches_mod(entry, mod):
                    return str(entry["name"])
            return None

        kraken_files = li.list_lean_file_strs(
            repo_root, "Kraken", "Kraken.lean", "KrakenAArch64.lean", "KrakenRISCV.lean"
        )
        self.assertTrue(kraken_files)
        for rel in kraken_files:
            mod = li.rel_path_to_mod(rel)
            owner = owner_of(mod)
            self.assertIsNotNone(owner, f"unowned Kraken module: {mod} ({rel})")
            self.assertNotEqual(owner, "Kraken", f"umbrella Kraken must not own {mod}")
            if (
                rel.endswith("Tests.lean")
                or rel.startswith("Kraken/BugRepros/")
                or "/TacticsTests/" in rel
            ):
                self.assertIn(owner, ("KrakenTest", "KrakenRISCV"))
            elif rel == "Kraken.lean" or rel.startswith("Kraken/X64/"):
                self.assertIn(owner, ("KrakenX64", "KrakenX64WIP"))
            elif rel == "KrakenAArch64.lean" or rel.startswith("Kraken/AArch64/"):
                self.assertEqual(owner, "KrakenAArch64")
            elif rel == "KrakenRISCV.lean" or rel.startswith("Kraken/RISCV/"):
                self.assertEqual(owner, "KrakenRISCV")
            elif rel.startswith("Kraken/Float/Examples/"):
                self.assertEqual(owner, "KrakenFloatExamples")
            elif rel.startswith("Kraken/Float/"):
                self.assertEqual(owner, "KrakenFloat")
            else:
                self.assertIn(owner, ("KrakenCore", "KrakenFrameCalcDeps"))

        imp_cache: dict[str, list[li.ImportStmt]] = {}
        x64_cl = li.compute_import_closure(["LeanQbeAmd64"], repo_root, import_cache=imp_cache)
        arm_cl = li.compute_import_closure(["LeanQbeArm64"], repo_root, import_cache=imp_cache)
        x64_owners = {owner_of(m) for m in x64_cl if m.startswith("Kraken")}
        arm_owners = {owner_of(m) for m in arm_cl if m.startswith("Kraken")}
        self.assertNotIn("KrakenAArch64", x64_owners)
        self.assertNotIn("Kraken", x64_owners)
        self.assertNotIn("KrakenX64", arm_owners)
        self.assertNotIn("Kraken", arm_owners)

        core_mods = [g for g in by_name["KrakenCore"].get("globs", []) if isinstance(g, str)]
        float_mods = [
            li.rel_path_to_mod(rel)
            for rel in kraken_files
            if rel.startswith("Kraken/Float/") and not rel.startswith("Kraken/Float/Examples/")
        ]
        float_ex_mods = [
            li.rel_path_to_mod(rel)
            for rel in kraken_files
            if rel.startswith("Kraken/Float/Examples/")
        ]
        self.assertTrue(float_mods)
        self.assertTrue(float_ex_mods)
        core_cl = li.compute_import_closure(
            [*core_mods, *float_mods, *float_ex_mods], repo_root, import_cache=imp_cache
        )
        leaked_isa = [
            m for m in core_cl
            if m in ("Kraken", "KrakenAArch64", "KrakenRISCV")
            or m.startswith(("Kraken.X64.", "Kraken.AArch64.", "Kraken.RISCV."))
        ]
        self.assertEqual(leaked_isa, [])

        float_cl = li.compute_import_closure(float_mods, repo_root, import_cache=imp_cache)
        leaked_float_deps = [
            m for m in float_cl
            if m.startswith(("Kraken.Float.Examples.", "IEEEFloat.", "X86Float.", "AArch64Float."))
        ]
        self.assertEqual(leaked_float_deps, [])


if __name__ == "__main__":
    unittest.main()
