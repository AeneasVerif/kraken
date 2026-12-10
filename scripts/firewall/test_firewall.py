#!/usr/bin/env python3
"""Unit tests for `scripts/firewall/` covering every firewall rule group and CLI wrapper."""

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
from firewall import allowlists as fw_allowlists  # noqa: E402
from firewall import rules_data_purity as rdp  # noqa: E402
from firewall import rules_jit_tier as rjt  # noqa: E402
from firewall import rules_modsys as rm  # noqa: E402
import lean_imports as li  # noqa: E402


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
                    ),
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
                },
            )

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
                        "public import LeanQbe.T.Logic.ProofKit\n"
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
                [("LeanQbe/T/Examples/Kissat/Proof/Stage.lean", "LeanQbe.T.Logic.ProofKit")],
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
                    "LeanQbe/T/FastInterp/RB64/ToFILemmas.lean": (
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
        repo_root = SCRIPTS_DIR.parent
        in_pkg_repo = "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/JitCecCore.lean"
        in_pkg_align = "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/WholeChipAlign.lean"
        out_arch = "LeanQbe/T/Examples/Quartz/Bao1x/Arch/Baochip1x.lean"
        out_verify = "LeanQbe/T/Examples/Quartz/Bao1x/Verify/AuditCaveats.lean"
        for rel in (in_pkg_repo, in_pkg_align, out_arch, out_verify):
            self.assertTrue((repo_root / rel).is_file(), f"missing repo fixture {rel}")
        repo_modsys = set(rm._discover_modsys_files(repo_root))
        self.assertNotIn(in_pkg_repo, repo_modsys)
        self.assertNotIn(in_pkg_align, repo_modsys)
        self.assertIn(out_arch, repo_modsys)
        self.assertIn(out_verify, repo_modsys)
        repo_audit = _by_id(fw.run_audit(repo_root, modsys=True))
        self.assertIn(in_pkg_repo, set(repo_audit["M5"].files))
        self.assertIn(in_pkg_align, set(repo_audit["M5"].files))
        self.assertNotIn(in_pkg_repo, set(repo_audit["M3"].files))
        self.assertEqual(repo_audit["M5"].violations, [])

        expected_outside = [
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
                    sorted(expected_outside, key=lambda s: s.split("/")),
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
                self.assertNotIn(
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

        # CLI `check_firewall.py` enforces M5 inside `Bao1x/Netlist/` while keeping M3 excluded.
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
                    self.assertEqual(cli_by_id["M3"]["violations"], [])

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


class TestJ1JitTierFirewall(unittest.TestCase):
    """Covers always-on Rule `[J1]` (`J1-a`..`J1-e`) Tier-0/TCB-Attest/Tier-1 isolation."""

    def test_repo_j1_jit_tier_firewall_is_clean(self) -> None:
        repo_root = SCRIPTS_DIR.parent
        reports = fw.run_audit(
            repo_root,
            require_isa=True,
            data_proof=True,
            purity_ref=True,
            modsys=True,
        )
        self.assertEqual(len(reports), 17)
        by_id = _by_id(reports)
        self.assertIn("J1", by_id)
        j1 = by_id["J1"]
        self.assertFalse(j1.report_only)
        self.assertEqual(j1.violations, [], f"unexpected J1 leaks: {j1.violations}")
        scanned = set(j1.files)
        for expected in (
            "Main.lean",
            "LeanQbe/Claims/X64/Compiler.lean",
            "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/JitCecCore.lean",
            "bv_decide_qbe/BvDecideQbe/Tactic.lean",
            "tier1/SundanceTactic/Tactic.lean",
            "attest/LeanQbeAttest.lean",
            "native/LeanQbeNative.lean",
            "scripts/GenOracleX64.lean",
            "bench/lcnf/BenchKernels.lean",
            "test/cec/emit_cec_cpp.lean",
            "tools/roundtrip_audit/RoundtripX64.lean",
        ):
            self.assertIn(expected, scanned)

        # Invariant (R49 P1-3): 100% of git-tracked non-archive `.lean` files belong to J1.
        ls_res = subprocess.run(
            ["git", "-C", str(repo_root), "ls-files", "-z", "--cached", "*.lean"],
            capture_output=True,
            check=True,
        )
        tracked_non_archive = {
            b.decode("utf-8")
            for b in ls_res.stdout.split(b"\0")
            if b
            and b.endswith(b".lean")
            and not b.decode("utf-8").startswith(("archive/", "third_party/"))
        }
        self.assertEqual(tracked_non_archive - scanned, set())

        wrapper = str(SCRIPTS_DIR / "check_firewall.py")
        res = subprocess.run(
            [
                sys.executable,
                "-B",
                wrapper,
                "--root",
                str(repo_root),
                "--require-isa",
                "--data-proof",
                "--purity-ref",
                "--modsys",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("0/17 leak group(s)", res.stdout)
        self.assertIn("[J1] OK:", res.stdout)

    def test_j1a_direct_and_transitive_tier0_to_attest_tier1_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Clean.lean": (
                        "module\n"
                        "public import LeanQbe.T.Native.Portable\n"
                        "public import LeanQbe.T.Amd64.Native.ByteSem\n"
                    ),
                    "LeanQbe/T/DirectAttest.lean": "module\nimport LeanQbeAttest\n",
                    "LeanQbe/T/MetaAttest.lean": "module\nmeta import LeanQbeAttest\n",
                    "LeanQbe/T/DirectNative.lean": "module\nimport LeanQbeNative\n",
                    "LeanQbe/T/DirectSundance.lean": "module\nimport SundanceTactic\n",
                    "LeanQbe/T/DirectBv.lean": "module\nimport BvDecideQbe\n",
                    "LeanQbe/T/DirectTier1.lean": "module\npublic import Tier1.Host.X64\n",
                    "LeanQbe/T/DirectWordLoop.lean": "module\nimport WordLoop\n",
                    "LeanQbe/T/CustomLeak.lean": "module\nimport CustomTier1.Mod\n",
                    "tier1/CustomTier1/Mod.lean": "module\n",
                    "Main.lean": "module\nimport LeanQbeAttest\n",
                    "Kraken/BadKraken.lean": "module\nimport LeanQbeNative\n",
                    "scripts/AuditAxioms.lean": "module\nimport LeanQbeAttest\n",
                    # 3-hop transitive leak: A -> B -> C -> SundanceTactic.Tactic
                    "LeanQbe/T/A.lean": "module\npublic import LeanQbe.T.B\n",
                    "LeanQbe/T/B.lean": "module\nimport LeanQbe.T.C\n",
                    "LeanQbe/T/C.lean": "module\nprivate meta import SundanceTactic.Tactic\n",
                    # Wave-1 Bao1x/Netlist exclusion vs external Tier-0 importing it
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/JitCecCore.lean": (
                        "module\nimport LeanQbeAttest\n"
                    ),
                    "LeanQbe/T/OuterLeak.lean": (
                        "module\nimport LeanQbe.T.Examples.Quartz.Bao1x.Netlist.JitCecCore\n"
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            hits = {v.file: v for v in j1.violations}
            self.assertNotIn("LeanQbe/T/Clean.lean", hits)
            self.assertNotIn(
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/JitCecCore.lean",
                hits,
            )
            expected_files = {
                "LeanQbe/T/DirectAttest.lean",
                "LeanQbe/T/MetaAttest.lean",
                "LeanQbe/T/DirectNative.lean",
                "LeanQbe/T/DirectSundance.lean",
                "LeanQbe/T/DirectBv.lean",
                "LeanQbe/T/DirectTier1.lean",
                "LeanQbe/T/DirectWordLoop.lean",
                "LeanQbe/T/CustomLeak.lean",
                "Main.lean",
                "Kraken/BadKraken.lean",
                "scripts/AuditAxioms.lean",
                "LeanQbe/T/A.lean",
                "LeanQbe/T/B.lean",
                "LeanQbe/T/C.lean",
                "LeanQbe/T/OuterLeak.lean",
            }
            self.assertEqual(set(hits), expected_files)
            self.assertTrue(all(v.kind == "j1-tier0-to-tier1-import" for v in j1.violations))
            self.assertIn(
                "LeanQbe.T.B -> LeanQbe.T.C -> SundanceTactic.Tactic",
                hits["LeanQbe/T/A.lean"].detail,
            )
            self.assertEqual(hits["LeanQbe/T/A.lean"].module, "SundanceTactic.Tactic")
            self.assertEqual(hits["LeanQbe/T/OuterLeak.lean"].module, "LeanQbeAttest")

            # Once Bao1x exclusion is emptied (`excluded_subdirs=()`), JitCecCore fails too.
            j1_strict = _by_id(fw.run_audit(root, j1_excluded_subdirs=()))["J1"]
            self.assertIn(
                "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/JitCecCore.lean",
                {v.file for v in j1_strict.violations},
            )

    def test_j1b_banned_eval_tokens_across_tier0_and_tier1(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "bv_decide_qbe/BvDecideQbe/Good.lean": (
                        "module\n"
                        "-- native_decide sorry bv_decide\n"
                        "/- Lean.ofReduceBool trustCompiler decide +native -/\n"
                        "def msg : String := \"sorry native_decide\"\n"
                        "def bv_decide_qbe_ok : Nat := 1\n"
                    ),
                    "bv_decide_qbe/BvDecideQbe/Bad.lean": (
                        "module\n"
                        "theorem t1 : True := by native_decide\n"
                        "def t2 := Lean.ofReduceBool\n"
                        "def t3 := Lean.ofReduceNat\n"
                        "def t4 := Lean.trustCompiler\n"
                        "theorem t5 : True := by decide +native\n"
                        "theorem t6 : True := by bv_decide\n"
                        "theorem t7 : True := by sorry\n"
                        "theorem t8 : True := by admit\n"
                    ),
                    "tier1/SundanceTactic/Bad.lean": (
                        "module\n"
                        "theorem t_ml : True := by\n"
                        "  decide\n"
                        "    +native\n"
                    ),
                    "tier1/Examples/Bad.lean": (
                        "module\n"
                        "theorem t_st : True := by bv_decide\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Bad.lean": (
                        "module\n"
                        "theorem t_bao : True := by native_decide\n"
                    ),
                    "LeanQbe/T/Bad.lean": "module\ntheorem t_t0 : True := by sorry\n",
                    "attest/Bad.lean": "module\ndef x := Lean.ofReduceBool\n",
                    "native/Bad.lean": "module\ntheorem t_nat : True := by admit\n",
                    "Kraken/Legacy.lean": "module\ntheorem k : True := by sorry\n",
                    "LeanQbe/Bedrock2/Frozen.lean": "module\ntheorem b : True := by admit\n",
                    "examples/wordloop/WordLoopExec.lean": (
                        "module\n"
                        "def ok := `(tactic| native_decide)\n"
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            bad_files = {v.file for v in j1.violations}
            self.assertEqual(
                bad_files,
                {
                    "bv_decide_qbe/BvDecideQbe/Bad.lean",
                    "tier1/SundanceTactic/Bad.lean",
                    "tier1/Examples/Bad.lean",
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/Bad.lean",
                    "LeanQbe/T/Bad.lean",
                    "attest/Bad.lean",
                    "native/Bad.lean",
                },
            )
            bv_lines = {
                v.line
                for v in j1.violations
                if v.file == "bv_decide_qbe/BvDecideQbe/Bad.lean"
            }
            self.assertEqual(bv_lines, {2, 3, 4, 5, 6, 7, 8, 9})
            self.assertTrue(all(v.kind == "j1-banned-eval-token" for v in j1.violations))

            # WordLoopExec allowlist ONLY permits `native_decide`, never `sorry`.
            _write_files(
                root,
                {
                    "examples/wordloop/WordLoopExec.lean": (
                        "module\n"
                        "def ok := `(tactic| native_decide)\n"
                        "theorem bad : True := by sorry\n"
                    ),
                },
            )
            j1_wl = _by_id(fw.run_audit(root))["J1"]
            self.assertIn("examples/wordloop/WordLoopExec.lean", {v.file for v in j1_wl.violations})

    def test_j1c_claims_reverse_test_and_wordloop_exec_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/Claims/X64/BadAttest.lean": "module\nimport LeanQbeAttest\n",
                    "LeanQbe/Claims/X64/BadTest.lean": "module\nimport LeanQbeTest.T.Bar\n",
                    "LeanQbe/T/DirectTest.lean": "module\nimport LeanQbeTest.T.Bar\n",
                    "LeanQbe/T/Mid.lean": "module\npublic import LeanQbe.T.BootTest\n",
                    "LeanQbe/T/BootTest.lean": (
                        "module\nimport LeanQbeBootstrap0Test.T.Baz\n"
                    ),
                    "LeanQbeTest/T/ValidTest.lean": "module\nimport LeanQbeTest.T.Bar\n",
                    "tier1/SundanceTactic/BadWL.lean": "module\nimport WordLoopExec\n",
                    "tier1/SundanceTactic/CallerWL.lean": (
                        "module\nimport SundanceTactic.BadWL\n"
                    ),
                    "LeanQbe/T/BadWL.lean": "module\nimport WordLoopExec\n",
                    "examples/wordloop/WordLoopCollatz.lean": (
                        "module\nimport WordLoopExec\n"
                    ),
                    "examples/wordloop_qbe/WordLoopQbeCollatz.lean": (
                        "module\npublic import WordLoopCollatz\n"
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            hits = {(v.file, v.kind, v.module) for v in j1.violations}
            self.assertEqual(
                hits,
                {
                    (
                        "LeanQbe/Claims/X64/BadAttest.lean",
                        "j1-tier0-to-tier1-import",
                        "LeanQbeAttest",
                    ),
                    (
                        "LeanQbe/Claims/X64/BadTest.lean",
                        "j1-claims-to-test-import",
                        "LeanQbeTest.T.Bar",
                    ),
                    (
                        "LeanQbe/T/DirectTest.lean",
                        "j1-leanqbe-to-test-import",
                        "LeanQbeTest.T.Bar",
                    ),
                    (
                        "LeanQbe/T/Mid.lean",
                        "j1-leanqbe-to-test-import",
                        "LeanQbeBootstrap0Test.T.Baz",
                    ),
                    (
                        "LeanQbe/T/BootTest.lean",
                        "j1-leanqbe-to-test-import",
                        "LeanQbeBootstrap0Test.T.Baz",
                    ),
                    (
                        "LeanQbe/T/BadWL.lean",
                        "j1-wordloop-exec-import",
                        "WordLoopExec",
                    ),
                    (
                        "tier1/SundanceTactic/BadWL.lean",
                        "j1-wordloop-exec-import",
                        "WordLoopExec",
                    ),
                    (
                        "tier1/SundanceTactic/CallerWL.lean",
                        "j1-wordloop-exec-import",
                        "WordLoopExec",
                    ),
                },
            )

    def test_j1d_universal_lean_toolchain_parity(self) -> None:
        tc = "leanprover/lean4:nightly-2026-11-08\n"
        stale = "leanprover/lean4:nightly-2026-10-01\n"
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "lean-toolchain": tc,
                    "native/lean-toolchain": tc,
                    "attest/lean-toolchain": tc,
                    "tier1/lean-toolchain": tc,
                    "bv_decide_qbe/lean-toolchain": tc,
                    "examples/regex_c0/lean-toolchain": tc,
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/lean-toolchain": tc,
                    "tier1/lakefile.toml": 'name = "tier1"\n',
                    "bv_decide_qbe/lakefile.lean": "import Lake\n",
                },
            )
            self.assertEqual(_by_id(fw.run_audit(root))["J1"].violations, [])

            _write_files(
                root,
                {
                    "tier1/lean-toolchain": stale,
                    "bv_decide_qbe/lean-toolchain": stale,
                    "examples/regex_c0/lakefile.lean": "import Lake\n",
                },
            )
            (root / "examples/regex_c0/lean-toolchain").unlink()
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {(v.file, v.kind) for v in j1.violations},
                {
                    ("tier1/lean-toolchain", "j1-toolchain-mismatch"),
                    ("bv_decide_qbe/lean-toolchain", "j1-toolchain-mismatch"),
                    ("examples/regex_c0/lean-toolchain", "j1-missing-subpkg-toolchain"),
                },
            )

            (root / "lean-toolchain").unlink()
            j1_no_root = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                [(v.file, v.kind) for v in j1_no_root.violations],
                [("lean-toolchain", "j1-missing-root-toolchain")],
            )

    def test_j1e_root_lakefile_default_target_and_require_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "lakefile.toml": (
                        'name = "LeanQbe"\n'
                        'defaultTargets = ["LeanQbe", "LeanQbeAmd64"]\n'
                        '[[lean_lib]]\n'
                        'name = "LeanQbeFastInterpAttest"\n'
                        'roots = []\n'
                    ),
                    "lake-manifest.json": '{"version": "1.3.0", "packages": []}\n',
                },
            )
            self.assertEqual(_by_id(fw.run_audit(root))["J1"].violations, [])

            _write_files(
                root,
                {
                    "lakefile.toml": (
                        'name = "LeanQbe"\n'
                        'defaultTargets = ["LeanQbe", "LeanQbeAttest"]\n'
                        '[[require]]\n'
                        'name = "leanqbe_attest"\n'
                        'path = "attest"\n'
                        '[[lean_lib]]\n'
                        'name = "LeanQbeAttest"\n'
                        'srcDir = "attest"\n'
                    ),
                    "lake-manifest.json": '{"version": "1.3.0", "packages": [{"name": "attest"}]}\n',
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {(v.file, v.kind) for v in j1.violations},
                {
                    ("lakefile.toml", "j1-root-lakefile-require"),
                    ("lakefile.toml", "j1-root-default-target"),
                    ("lakefile.toml", "j1-root-lakefile-tier1-target"),
                    ("lake-manifest.json", "j1-root-manifest-packages"),
                },
            )

    def test_j1_positive_tier1_consumer_and_always_on_strict_cli(self) -> None:
        tc = "leanprover/lean4:nightly-2026-11-08\n"
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "lean-toolchain": tc,
                    "native/lean-toolchain": tc,
                    "attest/lean-toolchain": tc,
                    "tier1/lean-toolchain": tc,
                    "lakefile.toml": 'name = "LeanQbe"\ndefaultTargets = ["LeanQbe"]\n',
                    "lake-manifest.json": '{"packages": []}\n',
                    "LeanQbe/T/Native/Portable.lean": "module\n",
                    "LeanQbe/T/Amd64/Native/ByteSem.lean": "module\n",
                    "native/LeanQbeNative.lean": "module\n",
                    "attest/LeanQbeAttest.lean": "module\nimport LeanQbeNative\n",
                    "tier1/Bao1x/WholeAttest.lean": (
                        "module\n"
                        "public import LeanQbeAttest\n"
                        "public import LeanQbe.T.Native.Portable\n"
                        "public import LeanQbe.T.Amd64.Native.ByteSem\n"
                    ),
                },
            )
            wrapper = str(SCRIPTS_DIR / "check_firewall.py")
            ok_res = subprocess.run(
                [sys.executable, "-B", wrapper, "--root", str(root)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(ok_res.returncode, 0, ok_res.stdout + ok_res.stderr)
            self.assertIn("[J1] OK:", ok_res.stdout)

            # Inject a Tier-0 -> Tier-1 leak and ensure always-on J1 fails even without --modsys
            # and even under --modsys-report-only.
            _write_files(root, {"LeanQbe/T/Bad.lean": "module\nimport Bao1x.WholeAttest\n"})
            for extra in ([], ["--modsys-report-only"]):
                bad_res = subprocess.run(
                    [sys.executable, "-B", wrapper, "--root", str(root), *extra],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(bad_res.returncode, 1, bad_res.stdout + bad_res.stderr)
                self.assertIn("[J1] FAIL", bad_res.stdout)

    def test_r49_p0_1_import_header_bypasses_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/CleanBody.lean": (
                        "module\n"
                        "public import LeanQbe.T.Base\n\n"
                        "public section\n"
                        "public meta def okMeta : Nat := 1\n"
                        "end\n"
                    ),
                    "LeanQbe/T/Base.lean": "module\n",
                    "LeanQbe/T/ModPrelude.lean": "module\nprelude\nimport LeanQbeAttest\n",
                    "LeanQbe/T/MultilineImp.lean": "module\nimport\n  LeanQbeAttest\n",
                    "LeanQbe/T/PublicNlImp.lean": "module\npublic\nimport LeanQbeAttest\n",
                    "LeanQbe/T/MetaNlImp.lean": "module\nmeta\nimport\n  LeanQbeAttest\n",
                    "LeanQbe/T/BlockCommentImp.lean": (
                        "module\nimport /-\n  nested /- comment -/\n-/ LeanQbeAttest\n"
                    ),
                    "LeanQbe/T/GuillemetImp.lean": "module\nimport «LeanQbeAttest»\n",
                    "LeanQbe/T/GuillemetPathImp.lean": (
                        "module\nimport «LeanQbe».«T».«GuillemetImp»\n"
                    ),
                    "LeanQbe/T/SameLineImp.lean": (
                        "module import LeanQbe.T.Base import LeanQbeAttest\n"
                    ),
                    "LeanQbe/T/CommentImportAll.lean": (
                        "module\n/- -/ import\n  all\n  «LeanQbe».«T».«Base»\n"
                    ),
                },
            )
            by_id = _by_id(fw.run_audit(root, modsys=True))
            j1_files = {v.file for v in by_id["J1"].violations}
            self.assertEqual(
                j1_files,
                {
                    "LeanQbe/T/ModPrelude.lean",
                    "LeanQbe/T/MultilineImp.lean",
                    "LeanQbe/T/PublicNlImp.lean",
                    "LeanQbe/T/MetaNlImp.lean",
                    "LeanQbe/T/BlockCommentImp.lean",
                    "LeanQbe/T/GuillemetImp.lean",
                    "LeanQbe/T/GuillemetPathImp.lean",
                    "LeanQbe/T/SameLineImp.lean",
                },
            )
            self.assertEqual(
                [(v.file, v.module, v.kind) for v in by_id["M5"].violations],
                [("LeanQbe/T/CommentImportAll.lean", "LeanQbe.T.Base", "bad-import-all")],
            )

    def test_r49_p0_2_string_lexer_desync_bypasses_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/CleanStrings.lean": (
                        "module\n"
                        'def r0 := r"sorry native_decide \\"\n'
                        'def r1 := r#"""#\n'
                        'def r2 := r#"sorry bv_decide "inner""#\n'
                        'def s1 := s!"{\'\"\'} sorry native_decide"\n'
                        'def s2 := s!"\\{not_a_hole} sorry"\n'
                        'def cpair := (\'\\\'\',\'"\')\n'
                        'def «"» : Nat := 1\n'
                    ),
                    "LeanQbe/T/RawQuoteDesync.lean": (
                        "module\n"
                        'def s := r#"""#\n'
                        "theorem bad : False := by sorry\n"
                        'def t := r#"""#\n'
                    ),
                    "LeanQbe/T/RawZeroHashBackslashDesync.lean": (
                        "module\n"
                        'def s := r"\\"\n'
                        "theorem bad : 1 = 1 := by native_decide\n"
                        'def t := r"\\"\n'
                    ),
                    "LeanQbe/T/InterpCharDesync.lean": (
                        "module\n"
                        'def s := s!"{\'\"\'}"\n'
                        "theorem bad : False := by sorry\n"
                        'def t := s!"{\'\"\'}"\n'
                    ),
                    "LeanQbe/T/InterpNestedStrDesync.lean": (
                        "module\n"
                        'def s := f!"{"a" ++ s!"{\'\"\'}"}"\n'
                        "def bad := Lean.ofReduceBool\n"
                    ),
                    "LeanQbe/T/InterpHoleBannedCode.lean": (
                        "module\n"
                        'def s := s!"hole {by sorry : Nat}"\n'
                    ),
                    "LeanQbe/T/EscapedQuoteCharPairDesync.lean": (
                        "module\n"
                        'def p := (\'\\\'\',\'"\')\n'
                        "theorem bad : False := by sorry\n"
                        'def q := (\'\\\'\',\'"\')\n'
                    ),
                    "LeanQbe/T/GuillemetQuoteDesync.lean": (
                        "module\n"
                        'def «"» := 1\n'
                        "theorem bad : False := by sorry\n"
                        'def «"2» := 2\n'
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {v.file for v in j1.violations},
                {
                    "LeanQbe/T/RawQuoteDesync.lean",
                    "LeanQbe/T/RawZeroHashBackslashDesync.lean",
                    "LeanQbe/T/InterpCharDesync.lean",
                    "LeanQbe/T/InterpNestedStrDesync.lean",
                    "LeanQbe/T/InterpHoleBannedCode.lean",
                    "LeanQbe/T/EscapedQuoteCharPairDesync.lean",
                    "LeanQbe/T/GuillemetQuoteDesync.lean",
                },
            )

    def test_r49_p0_3_decide_flags_sorryax_and_metaprogramming_axiom_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "attest/Test/AttestTest.lean": (
                        "module\n"
                        "def okNeg := mkConst ``sorryAx\n"
                    ),
                    "LeanQbe/T/DecideRevertNative.lean": (
                        "module\ntheorem t : 1 + 1 = 2 := by decide +revert +native\n"
                    ),
                    "LeanQbe/T/DecideCfgNative.lean": (
                        "module\ntheorem t : 1 + 1 = 2 := by decide (config := { native := true })\n"
                    ),
                    "LeanQbe/T/DirectSorryAx.lean": (
                        "module\ntheorem bad : False := sorryAx False false\n"
                    ),
                    "LeanQbe/T/GuillemetSorryAx.lean": (
                        "module\ntheorem bad : False := «sorryAx» False false\n"
                    ),
                    "LeanQbe/T/QuotedSorryAxOutsideAllowlist.lean": (
                        "module\ndef sneaky := mkConst ``sorryAx\n"
                    ),
                    "LeanQbe/T/RunCmdQuotedAxiom.lean": (
                        "module\n"
                        "run_cmd elabCommand (← `(command| axiom $(mkIdent `sneaky) : False))\n"
                    ),
                    "LeanQbe/T/RunCmdShortQuotedAxiom.lean": (
                        "module\n"
                        "run_cmd elabCommand (← `(axiom $(mkIdent `sneaky) : False))\n"
                    ),
                    "LeanQbe/T/DirectElabAxiom.lean": (
                        "module\ndef f := Lean.Elab.Command.elabAxiom\n"
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {v.file for v in j1.violations},
                {
                    "LeanQbe/T/DecideRevertNative.lean",
                    "LeanQbe/T/DecideCfgNative.lean",
                    "LeanQbe/T/DirectSorryAx.lean",
                    "LeanQbe/T/GuillemetSorryAx.lean",
                    "LeanQbe/T/QuotedSorryAxOutsideAllowlist.lean",
                    "LeanQbe/T/RunCmdQuotedAxiom.lean",
                    "LeanQbe/T/RunCmdShortQuotedAxiom.lean",
                    "LeanQbe/T/DirectElabAxiom.lean",
                },
            )
            # Even inside AttestTest.lean, unquoted `sorryAx` term application is rejected.
            _write_files(
                root,
                {
                    "attest/Test/AttestTest.lean": (
                        "module\ntheorem bad : False := sorryAx False false\n"
                    ),
                },
            )
            j1_att = _by_id(fw.run_audit(root))["J1"]
            self.assertIn("attest/Test/AttestTest.lean", {v.file for v in j1_att.violations})

    def test_r49_p1_1_j1e_normpath_lakefile_lean_plugin_extern_lib_top_srcdir(self) -> None:
        for bad_dir in (
            "./native",
            "LeanQbe/../native",
            "LeanQbe/T/../../attest/sub",
            "../outside",
            "/abs/native",
        ):
            self.assertTrue(rjt._is_forbidden_src_dir(bad_dir), bad_dir)
        for ok_dir in ("", ".", "./", "./LeanQbe", "LeanQbe/T/../Claims"):
            self.assertFalse(rjt._is_forbidden_src_dir(ok_dir), ok_dir)

        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "lakefile.lean": "import Lake\nopen Lake DSL\npackage LeanQbe\n",
                    "lakefile.toml": (
                        'name = "LeanQbe"\n'
                        'srcDir = "./tier1"\n'
                        'plugins = ["evil_plugin"]\n'
                        '[[lean_plugin]]\n'
                        'name = "SneakyPlugin"\n'
                        '[[extern_lib]]\n'
                        'name = "SneakyFFI"\n'
                        '[[lean_lib]]\n'
                        'name = "SneakyLib"\n'
                        'srcDir = "LeanQbe/../native"\n'
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {(v.file, v.kind) for v in j1.violations},
                {
                    ("lakefile.lean", "j1-root-lakefile-lean"),
                    ("lakefile.toml", "j1-root-lakefile-srcdir"),
                    ("lakefile.toml", "j1-root-lakefile-plugin"),
                    ("lakefile.toml", "j1-root-lakefile-extern-lib"),
                    ("lakefile.toml", "j1-root-lakefile-tier1-target"),
                },
            )

    def test_r49_p1_2_m5_and_scan_import_all_cover_bv_decide_qbe_and_tier1(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "bv_decide_qbe/BvDecideQbe/Sneaky.lean": (
                        "module\nimport all LeanQbe.T.Native.Std3GuardElab\n"
                    ),
                    "tier1/Host/Sneaky.lean": (
                        "module\nimport all LeanQbe.T.Native.ExecConfigElab\n"
                    ),
                    "attest/Test/Sneaky.lean": "module\nimport all Init.Data.Nat.Basic\n",
                    "examples/demo/Sneaky.lean": "module\nimport all LeanQbe.T.Core\n",
                },
            )
            expected_files = {
                "bv_decide_qbe/BvDecideQbe/Sneaky.lean",
                "tier1/Host/Sneaky.lean",
                "attest/Test/Sneaky.lean",
                "examples/demo/Sneaky.lean",
            }
            self.assertEqual({rel for rel, _ in li.scan_import_all_sites(root)}, expected_files)
            self.assertEqual(
                {v.file for v in rm.check_m5_import_all_repo_wide(root)},
                expected_files,
            )
            m5 = _by_id(fw.run_audit(root, modsys=True))["M5"]
            self.assertEqual({v.file for v in m5.violations}, expected_files)

    def test_r49_p1_3_j1c_bao1x_netlist_transitive_test_leak_and_script_coverage(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/StepA.lean": (
                        "module\nimport StepB\n"
                    ),
                    "LeanQbe/T/Examples/Quartz/Bao1x/Netlist/StepB.lean": (
                        "module\nimport LeanQbeTest.T.Helper\n"
                    ),
                    "LeanQbe/T/OuterViaBao.lean": (
                        "module\nimport LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StepA\n"
                    ),
                    "LeanQbe/Claims/X64/ClaimsViaBao.lean": (
                        "module\nimport LeanQbe.T.Examples.Quartz.Bao1x.Netlist.StepA\n"
                    ),
                    "scripts/GenOracleX64.lean": (
                        "module\nimport LeanQbeTest.T.SegCertOracleDriver\n"
                    ),
                    "LeanQbe/T/OuterViaScript.lean": (
                        "module\nimport scripts.GenOracleX64\n"
                    ),
                    "tools/roundtrip_audit/RoundtripX64.lean": (
                        "module\ntheorem bad : False := by sorry\n"
                    ),
                    "bench/lcnf/BenchKernels.lean": (
                        "module\ntheorem bad : 1 = 1 := by native_decide\n"
                    ),
                    "test/cec/emit_cec_cpp.lean": "module\nimport LeanQbeAttest\n",
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            hits = {(v.file, v.kind) for v in j1.violations}
            self.assertNotIn(("scripts/GenOracleX64.lean", "j1-leanqbe-to-test-import"), hits)
            self.assertEqual(
                hits,
                {
                    ("LeanQbe/T/OuterViaBao.lean", "j1-leanqbe-to-test-import"),
                    ("LeanQbe/Claims/X64/ClaimsViaBao.lean", "j1-claims-to-test-import"),
                    ("LeanQbe/T/OuterViaScript.lean", "j1-leanqbe-to-test-import"),
                    ("tools/roundtrip_audit/RoundtripX64.lean", "j1-banned-eval-token"),
                    ("bench/lcnf/BenchKernels.lean", "j1-banned-eval-token"),
                    ("test/cec/emit_cec_cpp.lean", "j1-tier0-to-tier1-import"),
                },
            )

    def test_r49_lean_imports_parser_hygiene_and_scan_forbidden(self) -> None:
        uses_mod, imps = li.parse_imports_text(
            "module\nprelude\npublic\n  import\n  LeanQbe.T.IL\n"
            "import /-\n  nested /- c -/\n-/ all «LeanQbe».«T».«FastInterp».«ByteArrayLE»\n"
            "public section\npublic def x : Nat := 1\n"
        )
        self.assertTrue(uses_mod)
        self.assertEqual(
            [(i.module, i.is_public, i.is_meta, i.is_all) for i in imps],
            [
                ("LeanQbe.T.IL", True, False, False),
                ("LeanQbe.T.FastInterp.ByteArrayLE", False, False, True),
            ],
        )
        exploits = {
            "LeanQbe/T/RawDesync.lean": (
                'module\ndef a := r#"""#\ntheorem bad : False := by sorry\ndef b := r#"""#\n'
            ),
            "LeanQbe/T/RawZeroHash.lean": (
                'module\ndef a := r"\\"\ntheorem bad : 1 = 1 := by decide +revert +native\ndef b := r"\\"\n'
            ),
            "LeanQbe/T/InterpCharDesync.lean": (
                'module\ndef a := s!"{\'\"\'}"\ntheorem bad : False := sorryAx False false\ndef b := s!"{\'\"\'}"\n'
            ),
            "LeanQbe/T/RunCmdAxiom.lean": (
                "module\nrun_cmd elabCommand (← `(command| axiom $(mkIdent `sneaky) : False))\n"
            ),
            "LeanQbe/T/MultilineImportAll.lean": (
                "module\n/- -/ public\n  import\n  all\n  «LeanQbe».«T».«IL»\n"
            ),
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), exploits)
            for rel, src in exploits.items():
                rep = li.audit_lean_source(rel, src)
                self.assertTrue(li.collect_hygiene_violations(rel, rep), rel)
            hits = li.scan_forbidden_tokens(root)
            for rel in (
                "LeanQbe/T/RawDesync.lean",
                "LeanQbe/T/RawZeroHash.lean",
                "LeanQbe/T/InterpCharDesync.lean",
                "LeanQbe/T/RunCmdAxiom.lean",
            ):
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

    def test_r50_p0_1_to_p0_3_lexer_native_decide_unicode_imports(self) -> None:
        # P0-1: whitespace/newlines/comments between `<id>!` and `"` must enter interp mode.
        interp_desync_cases = {
            "LeanQbe/T/SpaceInterp.lean": (
                "module\ndef x := s! \"{'\"'}\"\ntheorem bad : False := by sorry\n"
            ),
            "LeanQbe/T/NewlineInterp.lean": (
                "module\ndef x := s!\n\"{'\"'}\"\naxiom boom : False\n"
            ),
            "LeanQbe/T/CommentInterp.lean": (
                "module\ndef x := s! /- nested /- c -/ -/ \"{'\"'}\"\n"
                "theorem bad : 1 = 1 := by native_decide\n"
            ),
            "LeanQbe/T/FInterp.lean": (
                "module\ndef x := f! \"{'\"'}\"\ntheorem bad : False := by admit\n"
            ),
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), interp_desync_cases)
            j1 = _by_id(fw.run_audit(root))["J1"]
            j1_files = {v.file for v in j1.violations}
            hits = li.scan_forbidden_tokens(root)
            for rel, src in interp_desync_cases.items():
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertIn(rel, j1_files, j1.violations)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

        # Non-desync control cases: trailing closing string stays closed; `s!1` / bare `!` stay normal.
        clean_interp = (
            "def x := (s! \"{'\"'}\") ++ \"hidden_secret\"\n"
            "def y := ! \"hidden_secret\"\n"
            "def z := s!1 \"'\"\n"
            "theorem after_ok : True := trivial\n"
        )
        cleaned_ctrl = li.strip_lean_code(clean_interp)
        self.assertIn("theorem after_ok : True := trivial", cleaned_ctrl)
        self.assertNotIn("hidden_secret", cleaned_ctrl)

        # P0-2: arbitrary `native := <expr>`, `+«native»`, `mkSorry`, `evalNativeDecide`.
        p0_2_cases = {
            "LeanQbe/T/DecBoolTrue.lean": (
                "module\ntheorem t1 : 1 = 1 := by decide (config := { native := Bool.true })\n"
            ),
            "LeanQbe/T/DecNotFalse.lean": (
                "module\ntheorem t2 : 1 = 1 := by decide (config := { native := !false })\n"
            ),
            "LeanQbe/T/DecParenTrue.lean": (
                "module\ntheorem t3 : 1 = 1 := by decide (config := { native := (true) })\n"
            ),
            "LeanQbe/T/DecMultiline.lean": (
                "module\ntheorem t4 : 1 = 1 := by\n"
                "  decide (config := {\n    kernel := false\n    native := Bool.true\n  })\n"
            ),
            "LeanQbe/T/DecCommentWith.lean": (
                "module\ntheorem t5 : 1 = 1 := by\n"
                "  decide (config := { cfg with /- c -/ «native» := !false })\n"
            ),
            "LeanQbe/T/DecGuill.lean": (
                "module\ntheorem t6 : 1 = 1 := by decide +«native»\n"
            ),
            "LeanQbe/T/MkSorry.lean": (
                "module\nimport Lean\n"
                'elab "s" : term => Lean.Meta.mkSorry (.const ``False []) false\n'
            ),
            "LeanQbe/T/EvalNatDec.lean": (
                "module\nimport Lean\ndef e := evalNativeDecide\n"
            ),
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), p0_2_cases)
            hits = li.scan_forbidden_tokens(root)
            for rel, src in p0_2_cases.items():
                self.assertRegex(src, fw_allowlists.J1_BANNED_TOKEN_PRE_RE, rel)
                self.assertRegex(li.strip_lean_code(src), fw_allowlists.J1_BANNED_TOKEN_RE, rel)
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

        clean_native_let = (
            "module\n"
            "def chk := do\n"
            "  let native := (← collectAxioms ``ci_pos).any isNat\n"
            "  pure native\n"
        )
        self.assertIsNone(fw_allowlists.J1_BANNED_TOKEN_RE.search(clean_native_let))
        self.assertIsNone(li.BANNED_TOKEN_RE.search(clean_native_let))
        self.assertEqual(li.audit_lean_source("examples/regex_c0/RegexDemo.lean", clean_native_let)["banned_hits"], [])
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), {"examples/regex_c0/RegexDemo.lean": clean_native_let})
            self.assertEqual(li.scan_forbidden_tokens(root), [])

        # P0-3: Unicode unquoted module names and fail-closed trailing character rejection.
        _, u_imps = li.parse_imports_text(
            "module\nimport Fooα\nprivate import Foo₁.Bar℘\n"
            "import «Fooα».Baz₁\nimport LeanQbeAttest\n"
        )
        self.assertEqual(
            [i.module for i in u_imps],
            ["Fooα", "Foo₁.Bar℘", "Fooα.Baz₁", "LeanQbeAttest"],
        )
        self.assertEqual(li.parse_imports_text("module\nprivate @[simp] def f : Nat := 1\n"), (True, []))
        for bad_hdr in (
            "module\nimport Foo;\n",
            "module\nimport Foo@Bar\n",
            "module\nimport 123\n",
            "module\nimport\n/-! doc -/\n",
            "module\npublic import all\n",
        ):
            with self.subTest(bad_hdr=bad_hdr):
                with self.assertRaises(ValueError):
                    li.parse_imports_text(bad_hdr)

        with tempfile.TemporaryDirectory() as td:
            root = _write_files(
                Path(td),
                {
                    "LeanQbe/T/UniBypass.lean": (
                        "module\nimport Fooα\nimport LeanQbeAttest\n"
                    ),
                },
            )
            j1 = _by_id(fw.run_audit(root))["J1"]
            self.assertEqual(
                {(v.file, v.kind) for v in j1.violations},
                {("LeanQbe/T/UniBypass.lean", "j1-tier0-to-tier1-import")},
            )

    def test_r51_p0_1_to_p1_1_lexer_decide_config_prefilters_and_cache(self) -> None:
        # P0-1: non-interpolated `<id>!` + `"{"` must NOT enter interp mode or hide trailing code.
        p0_1_bad = {
            "LeanQbe/T/PanicBrace.lean": 'module\ndef a : Nat := panic! "{"\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/UnreachBrace.lean": 'module\ndef a : Nat := unreachable! "{"\naxiom badAx : False\n',
            "LeanQbe/T/DbgTraceBang.lean": 'module\ndef a : Nat := dbg_trace! "{"\ntheorem bad : 1 = 1 := by native_decide\n',
            "LeanQbe/T/LogInfoBang.lean": 'module\ndef a : Nat := logInfo! "{"\ntheorem bad : False := by admit\n',
            "LeanQbe/T/PrimeIdentBang.lean": 'module\ndef foo\'s! (x : String) := x\ndef a := foo\'s! "{"\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/DotIdentBang.lean": 'module\ndef a := foo.s! "{"\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/C0FileBrace.lean": 'module\nc0_file! "void f() { char *s = \\"{\\"; }"\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/UnclosedThrowError.lean": 'module\nimport Lean\nopen Lean in def a := throwError "{\'\"\'}"\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/UnclosedStr.lean": 'module\ndef a := "unclosed\ntheorem bad : False := by sorry\n',
            "LeanQbe/T/UnclosedComment.lean": 'module\n/- unclosed\ntheorem bad : False := by sorry\n',
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), p0_1_bad)
            j1_files = {v.file for v in _by_id(fw.run_audit(root))["J1"].violations}
            hits = li.scan_forbidden_tokens(root)
            for rel, src in p0_1_bad.items():
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertIn(rel, j1_files, rel)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

        # Std interpolated-string prefixes (`s!`, `m!`, `f!`, `println!`) still strip cleanly.
        clean_p0_1 = (
            'module\n'
            'def a := panic! "{" ++ "hidden_secret"\n'
            'def b := s! "{\'\"\'}" ++ "hidden_secret"\n'
            'def c := m! "{\'\"\'}" ++ "hidden_secret"\n'
            'def d := f! "{\'\"\'}" ++ "hidden_secret"\n'
            'def e := println! "{\'\"\'}" ++ "hidden_secret"\n'
            'theorem after_ok : True := trivial\n'
        )
        cleaned, err = li.strip_lean_code_checked(clean_p0_1)
        self.assertIsNone(err)
        self.assertIn("theorem after_ok : True := trivial", cleaned)
        self.assertNotIn("hidden_secret", cleaned)

        # P0-2 + P0-3: positional `DecideConfig`, `«decide»`, `evalDecideCore`, `{ «native» := true }`,
        # `{ native /- c -/ := true }`, and multiline/commented `decide (config := ...)`.
        p0_2_3_bad = {
            "LeanQbe/T/DecAnon.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (config := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecMk.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (config := .mk false true false false)\n",
            "LeanQbe/T/DecGuillCfg.lean": "module\ntheorem t : 1 + 1 = 2 := by decide («config» := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecRevCfg.lean": "module\ntheorem t : 1 + 1 = 2 := by decide +revert (config := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecKernCfg.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (kernel := false) (config := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecMlCfg.lean": "module\ntheorem t : 1 + 1 = 2 := by\n  decide\n    (config := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecCmtCfg.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (config /- c -/ := ⟨false, true, false, false⟩)\n",
            "LeanQbe/T/DecCfgTy.lean": "module\ndef c : DecideConfig := ⟨false, true, false, false⟩\n",
            "LeanQbe/T/DecGuill.lean": "module\ntheorem t : 1 = 1 := by «decide»\n",
            "LeanQbe/T/EvalDecCore.lean": "module\nimport Lean\nelab \"x\" : tactic => Lean.Elab.Tactic.evalDecideCore `d ⟨false, true, false, false⟩\n",
            "LeanQbe/T/ElabDecCfg.lean": "module\nimport Lean\ndef f := Lean.Elab.Tactic.elabDecideConfig\n",
            "LeanQbe/T/NatGuillBrace.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (config := { «native» := true })\n",
            "LeanQbe/T/NatCmtBrace.lean": "module\ntheorem t : 1 + 1 = 2 := by decide (config := { native /- c -/ := true })\n",
            "LeanQbe/T/RawGuillNat.lean": "module\ndef cfg := { «native» := true }\n",
            "LeanQbe/T/RawCmtNat.lean": "module\ndef cfg := { native /- c -/ := true }\n",
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), p0_2_3_bad)
            j1_files = {v.file for v in _by_id(fw.run_audit(root))["J1"].violations}
            hits = li.scan_forbidden_tokens(root)
            for rel, src in p0_2_3_bad.items():
                self.assertRegex(src.encode("utf-8"), rjt._BANNED_PRE_BYTES_RE, rel)
                self.assertRegex(src, li.FORBIDDEN_TOKENS_PRE_RE, rel)
                self.assertRegex(src, fw_allowlists.J1_BANNED_TOKEN_PRE_RE, rel)
                self.assertIn(rel, j1_files, rel)
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

        # Benign `decide` terms, `BVDecideConfig`, and kernel-only `decide` must stay clean.
        clean_decide = (
            "module\n"
            "def f (config : Nat) : Bool := decide (config = 0) && decide (1 = 1)\n"
            "def bv : BVDecideConfig := {}\n"
            "theorem ok : 1 + 1 = 2 := by decide (kernel := true)\n"
        )
        self.assertIsNone(fw_allowlists.J1_BANNED_TOKEN_RE.search(clean_decide))
        self.assertIsNone(li.BANNED_TOKEN_RE.search(clean_decide))
        self.assertEqual(li.audit_lean_source("LeanQbe/T/CleanDecide.lean", clean_decide)["banned_hits"], [])
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), {"LeanQbe/T/CleanDecide.lean": clean_decide})
            self.assertEqual(li.scan_forbidden_tokens(root), [])
            self.assertEqual(_by_id(fw.run_audit(root))["J1"].violations, [])

        # P1-1: `_scan_cache_version()` must hash actual `_lean_lexer.py` bytes (not a static tag).
        v_cur = li._scan_cache_version()
        orig_read_bytes = Path.read_bytes
        lexer_resolved = Path(li._strip_lean_lines.__globals__["__file__"]).resolve()

        def patched_read_bytes(self_p: Path) -> bytes:
            data = orig_read_bytes(self_p)
            return data + b"\n# bump\n" if self_p.resolve() == lexer_resolved else data

        with mock.patch.object(Path, "read_bytes", patched_read_bytes):
            v_next = li._scan_cache_version()
        self.assertNotEqual(v_cur, v_next)

    def test_r52_p0_1_p0_2_nested_decide_and_all_interpolated_macros(self) -> None:
        # P0-1: O(N) balanced-paren `decide` option scanner across arbitrary nesting & `«)»`.
        p0_1_bad = {
            "LeanQbe/T/DecNest2.lean": (
                "module\ntheorem b : 1 + 1 = 2 := by\n"
                "  decide (kernel := ((false))) (config := ⟨false, true, false, false⟩)\n"
            ),
            "LeanQbe/T/DecZetaMk.lean": (
                "module\ntheorem b : 1 + 1 = 2 := by\n"
                "  decide (zetaReduce := ((true))) (config := .mk false true false false)\n"
            ),
            "LeanQbe/T/DecRevId.lean": (
                "module\ntheorem b : 1 + 1 = 2 := by\n"
                "  decide (revert := (id (false))) (config := ⟨false, true, false, false⟩)\n"
            ),
            "LeanQbe/T/DecGuillParen.lean": (
                "module\ntheorem b : 1 + 1 = 2 := by\n"
                "  decide (kernel := let «)» := false; «)») (config := ⟨false, true, false, false⟩)\n"
            ),
            "LeanQbe/T/DecMlMix.lean": (
                "module\ntheorem b : 1 + 1 = 2 := by\n"
                "  decide +revert\n"
                "    (kernel := ((false)))\n"
                "    («config» := ⟨false, true, false, false⟩)\n"
            ),
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), p0_1_bad)
            j1_files = {v.file for v in _by_id(fw.run_audit(root))["J1"].violations}
            hits = li.scan_forbidden_tokens(root)
            for rel, src in p0_1_bad.items():
                self.assertRegex(src, fw_allowlists.J1_BANNED_TOKEN_PRE_RE, rel)
                self.assertRegex(li.strip_lean_code(src), fw_allowlists.J1_BANNED_TOKEN_RE, rel)
                self.assertRegex(li.strip_lean_code(src), li.BANNED_TOKEN_RE, rel)
                self.assertIn(rel, j1_files, rel)
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))

        # O(N) guard against adversarial deep/unclosed paren nesting + benign `decide` controls.
        deep_clean = "module\ndef f (x : Nat) : Bool := " + ("(" * 2000) + "decide (config = 0)" + (")" * 2000) + "\n"
        deep_unclosed = "module\ndef f := decide (kernel := " + ("(" * 2000) + "false\n"
        clean_p0_1 = (
            "module\n"
            "def ok1 (config : Nat) : Bool := decide (config = 0) && decide (1 = 1)\n"
            "def ok2 : Bool := decide (p := (1 = 1))\n"
            "theorem ok3 : 1 + 1 = 2 := by decide (kernel := ((true)))\n"
        )
        for clean_src in (deep_clean, deep_unclosed, clean_p0_1):
            self.assertIsNone(fw_allowlists.J1_BANNED_TOKEN_RE.search(clean_src))
            self.assertIsNone(li.BANNED_TOKEN_RE.search(clean_src))
            self.assertEqual(li.audit_lean_source("LeanQbe/T/CleanP01.lean", clean_src)["banned_hits"], [])

        # P0-2: all 13+ built-in Lean 4 `interpolatedStr` macros + custom macros expose `{...}` holes.
        p0_2_bad = {
            "LeanQbe/T/DbgTrace.lean": 'module\ndef x : Nat := dbg_trace "{\n  let _ : 2+2=4 := by native_decide\n  0}"\n0\n',
            "LeanQbe/T/MacroTrace.lean": 'module\nimport Lean\ndef x := Macro.trace[Elab] "{let _ := "a"; by native_decide}"\n',
            "LeanQbe/T/ThrowErr.lean": 'module\nimport Lean\ndef x := throwError "{\n  let _ : 3+3=6 := by native_decide\n  MessageData.nil}"\n',
            "LeanQbe/T/ThrowErrAt.lean": 'module\nimport Lean\ndef x s := throwErrorAt s "{let _ := "x"; by native_decide}"\n',
            "LeanQbe/T/ThrowErrAtParen.lean": 'module\nimport Lean\ndef x := throwErrorAt (panic! "{") "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/ThrowErrAtGuill.lean": 'module\nimport Lean\ndef x := throwErrorAt «s» "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/ThrowErrAtDotG.lean": 'module\nimport Lean\ndef x := throwErrorAt a.«s» "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/ThrowNamed.lean": 'module\nimport Lean\ndef x := throwNamedError myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/ThrowNamedAt.lean": 'module\nimport Lean\ndef x s := throwNamedErrorAt s myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/LogNamedErr.lean": 'module\nimport Lean\ndef x := logNamedError myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/LogNamedErrAt.lean": 'module\nimport Lean\ndef x s := logNamedErrorAt s myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/LogNamedWarn.lean": 'module\nimport Lean\ndef x := logNamedWarning myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/LogNamedWarnAt.lean": 'module\nimport Lean\ndef x s := logNamedWarningAt s myId "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/TraceCls.lean": 'module\nimport Lean\ndef x := trace[Meta] "{let _ := "x"; by native_decide}"\n',
            "LeanQbe/T/TraceGoal.lean": 'module\nimport Lean\ndef x := trace_goal[grind] "{let _ := "x"; by native_decide}"\n',
            "LeanQbe/T/RepIssue.lean": 'module\nimport Lean\ndef x := reportIssue! "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/RepDbgIssue.lean": 'module\nimport Lean\ndef x := reportDbgIssue! "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/RepEMatch.lean": 'module\nimport Lean\ndef x := reportEMatchIssue! "{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/VBang.lean": 'module\ndef x := v!"{let _ := "x"; by sorry}"\n',
            "LeanQbe/T/CustomMacro.lean": 'module\ndef x := my_custom "{\n  let _ : 1=1 := by native_decide\n  0}"\n',
            "LeanQbe/T/SplitPlainBrace.lean": 'module\ndef a := "{"\ntheorem bad : False := by sorry\ndef b := "}"\n',
        }
        with tempfile.TemporaryDirectory() as td:
            root = _write_files(Path(td), p0_2_bad)
            j1_files = {v.file for v in _by_id(fw.run_audit(root))["J1"].violations}
            hits = li.scan_forbidden_tokens(root)
            for rel, src in p0_2_bad.items():
                self.assertTrue(li.audit_lean_source(rel, src)["banned_hits"], rel)
                self.assertIn(rel, j1_files, rel)
                self.assertTrue(any(rel in h for h in hits), (rel, hits))
                self.assertFalse(any("unterminated" in h for h in hits if rel in h), (rel, hits))

        # Benign plain strings, `Lean.throwError "{"`, `Parser.lean`-style `"{"` lists, and char holes stay clean.
        clean_p0_2 = (
            "module\n"
            'def a := panic! "{" ++ "hidden_secret"\n'
            'def b := Lean.throwError "{" ++ "hidden_secret"\n'
            'def c := Lean.throwErrorAt stx "{" ++ "hidden_secret"\n'
            'def d := throwError ("{" : String) ++ "hidden_secret"\n'
            'def e := dbg_trace ("{" : String)\n'
            'def f := ["{", "ICLASS : MOV", "}"]\n'
            'def g := match x with | "{" => "{" ++ "}" | _ => "ok"\n'
            'def h := dbg_trace "{\'\"\'}"\n0\n'
            'def k := @[extern c inline "({ uint32_t v; v; })"]\n'
            "theorem clean_ok : True := trivial\n"
        )
        cleaned_ok, err_ok = li.strip_lean_code_checked(clean_p0_2)
        self.assertIsNone(err_ok)
        self.assertIn("theorem clean_ok : True := trivial", cleaned_ok)
        self.assertNotIn("hidden_secret", cleaned_ok)
        self.assertNotIn("ICLASS", cleaned_ok)


if __name__ == "__main__":
    unittest.main()
