#!/usr/bin/env python3
"""Unit tests for scripts/check_claims_parity.py."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import check_claims_parity as ccp  # noqa: E402


def _write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


class CheckClaimsParityUnitTests(unittest.TestCase):
    def test_expand_braces(self) -> None:
        expanded = ccp.expand_braces("Claims/{X64,Arm64}/{Compiler,AsmV2}.lean")
        self.assertEqual(
            expanded,
            [
                "Claims/X64/Compiler.lean",
                "Claims/X64/AsmV2.lean",
                "Claims/Arm64/Compiler.lean",
                "Claims/Arm64/AsmV2.lean",
            ],
        )

    def test_normalize_decl_name(self) -> None:
        self.assertEqual(ccp.normalize_decl_name("compile_x64_sound"), "compile_ARCH_sound")
        self.assertEqual(ccp.normalize_decl_name("compile_arm64_sound"), "compile_ARCH_sound")
        self.assertEqual(ccp.normalize_decl_name("x64Target_FnSpec_def"), "arch_fnspec_def")
        self.assertEqual(ccp.normalize_decl_name("armFnSpec_def"), "arch_fnspec_def")
        self.assertEqual(ccp.normalize_decl_name("WasmMemInv_def"), "wasmmeminv_def")
        self.assertEqual(ccp.normalize_decl_name("wasmMemInv_def"), "wasmmeminv_def")
        self.assertEqual(ccp.normalize_decl_name("ba_x64_terminates_nv"), "ba_ARCH_terminates_nv")
        self.assertEqual(
            ccp.normalize_decl_name("ba_arm64_terminates_nv"), "ba_ARCH_terminates_nv"
        )

    def test_doc_refs_reject_missing_and_stale_stem(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(root / "LeanQbe/Claims/X64/AsmV2.lean", "/-! ok -/\n")
            _write(root / "LeanQbe/Claims/X64/ByteSem.lean", "/-! ok -/\n")
            _write(
                root / "LeanQbe/Claims/X64/Sample.lean",
                "/-! See `AsmV2.lean`, `ByteSem.lean`, `AsmAndJit.lean`, and `AsmAndJit`. -/\n",
            )
            errs = ccp.check_claims_doc_refs(root)
            self.assertEqual(len(errs), 1)
            self.assertIn("AsmAndJit.lean", errs[0])

            # Bare stale stem without `.lean` on its own line must also fail.
            _write(
                root / "LeanQbe/Claims/X64/Sample.lean",
                "/-! Static bridges live in `AsmAndJit`. -/\n",
            )
            errs2 = ccp.check_claims_doc_refs(root)
            self.assertEqual(len(errs2), 1)
            self.assertIn("stale removed Claims module reference 'AsmAndJit'", errs2[0])

    def test_doc_refs_brace_expansion_validates_all_branches(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(root / "LeanQbe/Claims/X64/Compiler.lean", "/-! ok -/\n")
            _write(root / "LeanQbe/Claims/Arm64/Compiler.lean", "/-! ok -/\n")
            _write(
                root / "LeanQbe/Claims/Core/Compiler.lean",
                "/-! See `Claims/{X64,Arm64}/{Compiler,Missing}.lean`. -/\n",
            )
            errs = ccp.check_claims_doc_refs(root)
            self.assertEqual(len(errs), 2)
            self.assertTrue(any("Claims/X64/Missing.lean" in e for e in errs))
            self.assertTrue(any("Claims/Arm64/Missing.lean" in e for e in errs))

    def test_line_limit_enforcement(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(root / "LeanQbe/Claims/X64/Ok.lean", "\n".join(["-- x"] * 400) + "\n")
            _write(root / "LeanQbe/Claims/Arm64/TooLong.lean", "\n".join(["-- x"] * 401) + "\n")
            errs = ccp.check_claims_line_limits(root, max_lines=400)
            self.assertEqual(len(errs), 1)
            self.assertIn("TooLong.lean", errs[0])
            self.assertIn("401 lines", errs[0])

    def test_isa_file_parity_catches_missing_counterpart(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(root / "LeanQbe/Claims/X64/A.lean", "theorem t_x64 : True := trivial\n")
            _write(root / "LeanQbe/Claims/Arm64/A.lean", "theorem t_arm64 : True := trivial\n")
            _write(root / "LeanQbe/Claims/X64/OnlyX.lean", "theorem u : True := trivial\n")
            errs = ccp.check_isa_file_parity(root)
            self.assertEqual(len(errs), 1)
            self.assertIn("Claims/Arm64/OnlyX.lean", errs[0])

    def test_isa_theorem_parity_detects_drift_and_stale_allowlist(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write(
                root / "LeanQbe/Claims/X64/Demo.lean",
                "theorem foo_x64 : True := trivial\n"
                "theorem extra_x64 : True := trivial\n"
                "private theorem hidden_x64 : True := trivial\n",
            )
            _write(
                root / "LeanQbe/Claims/Arm64/Demo.lean",
                "theorem foo_arm64 : True := trivial\n",
            )
            # Without allowlist, `extra_x64` fails; `hidden_x64` is ignored.
            errs = ccp.check_isa_theorem_parity(root, required_both={}, allowlist={})
            self.assertEqual(len(errs), 1)
            self.assertIn("extra_x64", errs[0])

            # With matching allowlist, passes.
            allow = {"Demo.lean": {"x64_only": {"extra_ARCH": "test"}, "arm64_only": {}}}
            errs_ok = ccp.check_isa_theorem_parity(
                root, required_both={"Demo.lean": ("foo_ARCH",)}, allowlist=allow
            )
            self.assertEqual(errs_ok, [])

            # Once Arm64 adds `extra_arm64`, the allowlist entry becomes stale and fails.
            _write(
                root / "LeanQbe/Claims/Arm64/Demo.lean",
                "theorem foo_arm64 : True := trivial\n"
                "theorem extra_arm64 : True := trivial\n",
            )
            errs_stale = ccp.check_isa_theorem_parity(root, required_both={}, allowlist=allow)
            self.assertEqual(len(errs_stale), 1)
            self.assertIn("stale x64_only allowlist entry", errs_stale[0])

    def test_live_repo_passes(self) -> None:
        res = subprocess.run(
            [sys.executable, "-B", str(SCRIPTS_DIR / "check_claims_parity.py"), "--root", str(REPO_ROOT), "--verbose"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(res.returncode, 0, msg=f"stdout={res.stdout}\nstderr={res.stderr}")
        self.assertIn("check_claims_parity: OK", res.stdout)


if __name__ == "__main__":
    unittest.main()
