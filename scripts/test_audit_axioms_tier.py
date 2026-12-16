#!/usr/bin/env python3
"""Unit and compiled-.olean tests for tiered `audit_axioms` and fail-closed `axiomsKind`."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import _common as common  # noqa: E402
import check_readme_claims as crc  # noqa: E402


def _write(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def _ensure_audit_axioms_bin() -> Path:
    found = common.resolve_audit_axioms_bin(REPO_ROOT)
    if found is not None:
        return found
    res = subprocess.run(
        [
            "bash",
            str(REPO_ROOT / "scripts" / "build_bounded.sh"),
            "-j",
            "4",
            "-m",
            "18G",
            "-t",
            "600",
            "--wfail",
            "audit_axioms",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        raise RuntimeError(
            f"failed to build audit_axioms (rc={res.returncode}):\n{res.stdout}\n{res.stderr}"
        )
    local_bin = REPO_ROOT / ".lake" / "build" / "bin" / "audit_axioms"
    key = common.audit_axioms_cache_key(REPO_ROOT)
    if key and local_bin.is_file():
        (REPO_ROOT / ".lake" / "build" / "bin" / "audit_axioms.key").write_text(
            f"{key}\n", encoding="utf-8"
        )
    if not (local_bin.is_file() and os.access(local_bin, os.X_OK)):
        raise RuntimeError(f"audit_axioms binary missing after build: {local_bin}")
    return local_bin


class TestFailClosedClaimsPython(unittest.TestCase):
    """Zero-Lake pure-Python tests for fail-closed `axioms` checks and Tier-1 docs."""

    def _make_repo(self, td: Path, claim_overrides: dict, *, headlines: dict | None = None) -> Path:
        _write(
            td / "LeanQbe" / "T" / "Sample.lean",
            "module\npublic theorem sample_thm : True := trivial\n",
        )
        _write(
            td / "tier1" / "Demo.lean",
            "module\npublic theorem tier1_thm : True := trivial\n",
        )
        hl_map = headlines if headlines is not None else {
            "scripts/headlines.d/sample.txt": "LeanQbe.T.Sample sample_thm\n",
            "scripts/headlines.d/tier1/demo.txt": (
                "GROUP tier1_demo TIER1_ATTEST_OBS\ntier1.Demo tier1_thm\n"
            ),
        }
        for rel, body in hl_map.items():
            _write(td / rel, body)
        _write(td / "LeanQbe-README.md", "# Sample\n")
        base_claim = {
            "id": "c1",
            "workstream": "Sample",
            "status": "landed",
            "level": "QBE",
            "arch": "core",
            "verdicts": ["ok"],
            "witness": "none",
            "file": "LeanQbe/T/Sample.lean",
            "theorems": ["sample_thm"],
            "headlines_file": "scripts/headlines.d/sample.txt",
        }
        base_claim.update(claim_overrides)
        _write(
            td / "docs" / "claims_meta.json",
            json.dumps({"schema_version": 2, "readme": "LeanQbe-README.md", "counts": {}}) + "\n",
        )
        _write(
            td / "docs" / "claims.d" / "sample.json",
            json.dumps({"claims": [base_claim]}) + "\n",
        )
        return td

    def test_unknown_and_non_string_axioms_fail_closed(self) -> None:
        for bad_val in ("custom", "trusted", "", "none", "std3_plus_obs", 42, None, ["std3"], False):
            with self.subTest(bad_val=bad_val), tempfile.TemporaryDirectory() as td:
                repo = self._make_repo(Path(td), {"axioms": bad_val})
                fast_errs = crc.run_checks(repo, fast=True, verify_headlines=False)
                hl_errs = crc.run_checks(repo, fast=False, verify_headlines=True)
                self.assertTrue(
                    any("invalid 'axioms'" in e for e in fast_errs),
                    f"expected fast rejection for {bad_val!r}, got {fast_errs}",
                )
                self.assertTrue(
                    any("invalid 'axioms'" in e for e in hl_errs),
                    f"expected verify-headlines rejection for {bad_val!r}, got {hl_errs}",
                )

    def test_attest_obs_rejected_on_tier0_namespaces(self) -> None:
        tier0_cases = [
            ("LeanQbe/T/Sample.lean", "LeanQbe.T.Sample"),
            ("LeanQbe/T/Sample.lean", "LeanQbeClaimsX64"),
            ("LeanQbe/T/Sample.lean", "LeanQbeTest.T.Foo"),
            ("LeanQbe/T/Sample.lean", "Kraken.X64.Semantics"),
            ("LeanQbe/T/Sample.lean", "Main"),
            ("LeanQbe/T/Sample.lean", "MainCustom"),
            ("LeanQbe/T/Sample.lean", "Claims.X64.Foo"),
            ("LeanQbe/T/Sample.lean", "Tier1.Fake"),
            ("./LeanQbe/T/Sample.lean", "Tier1.Fake"),
            ("tier1/../LeanQbe/T/Sample.lean", "Tier1.Fake"),
        ]
        for rel_file, mod in tier0_cases:
            with self.subTest(rel_file=rel_file, mod=mod), tempfile.TemporaryDirectory() as td:
                repo = self._make_repo(
                    Path(td),
                    {"file": rel_file, "module": mod, "axioms": "attest_obs", "headlines_file": ""},
                )
                fast_errs = crc.run_checks(repo, fast=True, verify_headlines=False)
                hl_errs = crc.run_checks(repo, fast=False, verify_headlines=True)
                self.assertTrue(any("forbidden on Tier-0 module" in e for e in fast_errs), fast_errs)
                self.assertTrue(any("forbidden on Tier-0 module" in e for e in hl_errs), hl_errs)

    def test_attest_obs_accepted_on_tier1_and_requires_headlines_file(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._make_repo(
                Path(td),
                {
                    "file": "tier1/Demo.lean",
                    "module": "tier1.Demo",
                    "theorems": ["tier1_thm"],
                    "axioms": "attest_obs",
                    "headlines_file": "scripts/headlines.d/tier1/demo.txt",
                },
            )
            self.assertEqual(crc.run_checks(repo, fast=True, verify_headlines=True), [])

        with tempfile.TemporaryDirectory() as td:
            repo_empty_hl = self._make_repo(
                Path(td),
                {
                    "file": "tier1/Demo.lean",
                    "module": "tier1.Demo",
                    "theorems": ["tier1_thm"],
                    "axioms": "attest_obs",
                    "headlines_file": "",
                },
            )
            empty_errs = crc.run_checks(repo_empty_hl, fast=False, verify_headlines=True)
            self.assertTrue(
                any("attest_obs claim has empty 'headlines_file'" in e for e in empty_errs),
                empty_errs,
            )

        with tempfile.TemporaryDirectory() as td:
            repo_missing = self._make_repo(
                Path(td),
                {
                    "file": "tier1/Demo.lean",
                    "module": "tier1.Demo",
                    "theorems": ["tier1_thm"],
                    "axioms": "attest_obs",
                    "headlines_file": "scripts/headlines.d/tier1/empty.txt",
                },
                headlines={
                    "scripts/headlines.d/tier1/empty.txt": "GROUP tier1_demo TIER1_ATTEST_OBS\n"
                },
            )
            errs = crc.run_checks(repo_missing, fast=False, verify_headlines=True)
            self.assertTrue(any("missing from scripts/headlines.d/tier1/empty.txt" in e for e in errs), errs)

    def test_split_brain_file_vs_module_rejected_for_std3_and_tier1(self) -> None:
        bad_pairs = [
            ("LeanQbe/T/Sample.lean", "LeanQbe.T.Other", "std3"),
            ("LeanQbe/T/Sample.lean", "Tier1.Fake", "std3"),
            ("tier1/Demo.lean", "tier1.Wrong", "attest_obs"),
            ("tier1/Demo.lean", "LeanQbe.T.Sample", "std3"),
        ]
        for rel_file, mod, ax in bad_pairs:
            with self.subTest(rel_file=rel_file, mod=mod, ax=ax), tempfile.TemporaryDirectory() as td:
                repo = self._make_repo(
                    Path(td),
                    {
                        "file": rel_file,
                        "module": mod,
                        "theorems": ["tier1_thm" if rel_file.startswith("tier1/") else "sample_thm"],
                        "axioms": ax,
                        "headlines_file": "scripts/headlines.d/tier1/demo.txt",
                    },
                )
                fast_errs = crc.run_checks(repo, fast=True, verify_headlines=False)
                hl_errs = crc.run_checks(repo, fast=False, verify_headlines=True)
                self.assertTrue(any("does not match file" in e for e in fast_errs), fast_errs)
                self.assertTrue(any("does not match file" in e for e in hl_errs), hl_errs)

    def test_tier1_headlines_readme_and_check_sh_strict_std3_wiring(self) -> None:
        tier1_readme = REPO_ROOT / "scripts" / "headlines.d" / "tier1" / "README.md"
        self.assertTrue(tier1_readme.is_file())
        text = tier1_readme.read_text(encoding="utf-8")
        self.assertEqual(crc.check_readme_links(REPO_ROOT, tier1_readme, text), [])
        self.assertEqual(crc.check_forbidden_doc_terms(REPO_ROOT, [tier1_readme]), [])

        check_sh = (REPO_ROOT / "scripts" / "check.sh").read_text(encoding="utf-8")
        self.assertIn('"$AUDIT_BIN" --strict-std3 "$TMP/audit_manifest.txt"', check_sh)


class TestAuditAxiomsCompiledTierVerifier(unittest.TestCase):
    """End-to-end compiled `.olean` positive and adversarial negative tests for `audit_axioms`."""

    _td: tempfile.TemporaryDirectory[str]
    _fx_dir: Path
    _audit_bin: Path
    _lean_bin: Path
    _lean_env: dict[str, str]

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        if os.environ.get("CHECK_NO_LAKE_TESTS") == "1":
            raise unittest.SkipTest("CHECK_NO_LAKE_TESTS=1")
        cls._audit_bin = _ensure_audit_axioms_bin()
        tc_dir = common.find_lean_toolchain_dir(REPO_ROOT)
        cls._lean_bin = tc_dir / "bin" / "lean"
        tc_lib_lean = tc_dir / "lib" / "lean"

        cls._td = tempfile.TemporaryDirectory(prefix="leanqbe_audit_tier_")
        cls._fx_dir = Path(cls._td.name)
        _write(
            cls._fx_dir / "lean-toolchain",
            (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8"),
        )
        env = dict(os.environ)
        env["LEAN_SYSROOT"] = str(tc_dir)
        env["LEAN_PATH"] = f"{cls._fx_dir}:{tc_lib_lean}"
        env["PATH"] = f"{tc_dir / 'bin'}:{env.get('PATH', '')}"
        cls._lean_env = env
        cls._build_fixture_modules()

    @classmethod
    def tearDownClass(cls) -> None:
        if hasattr(cls, "_td"):
            cls._td.cleanup()
        super().tearDownClass()

    @classmethod
    def _compile_mod(cls, rel_lean: str, src: str) -> None:
        src_path = cls._fx_dir / rel_lean
        olean_path = src_path.with_suffix(".olean")
        _write(src_path, src)
        res = subprocess.run(
            [
                str(cls._lean_bin),
                "-DwarningAsError=true",
                "-R",
                str(cls._fx_dir),
                "-o",
                str(olean_path),
                str(src_path),
            ],
            cwd=str(cls._fx_dir),
            env=cls._lean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            raise RuntimeError(f"failed compiling fixture {rel_lean}:\n{res.stdout}\n{res.stderr}")

    @classmethod
    def _build_fixture_modules(cls) -> None:
        # Stage A: independent base modules.
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(
                pool.map(
                    lambda item: cls._compile_mod(*item),
                    [
                        (
                            "LeanQbe/T/Native/Spec.lean",
                            """module
namespace LeanQbe.T.Native
public structure CodeImage where
  bytes : Nat
public structure NativeSem where
  mayReturn : CodeImage → String → Nat → Nat → Nat → Prop
@[expose] public def CodeImage.Returns (img : CodeImage) (sem : NativeSem)
    (entry : String) (abi ins obs : Nat) : Prop :=
  sem.mayReturn img entry abi ins obs
end LeanQbe.T.Native
""",
                        ),
                        (
                            "LeanQbe/T/Native/InterpVM.lean",
                            """module
namespace LeanQbe.T.Native
public inductive InterpCallResult where
  | ok (obs : Nat)
  | outOfFuel
  | ub
  | badAbi
  deriving DecidableEq
end LeanQbe.T.Native
""",
                        ),
                        (
                            "LeanQbe/T/Native/Portable.lean",
                            """module
public structure NativeProc where
  fn : String
  abi : Nat
""",
                        ),
                        (
                            "LeanQbe/T/PureTier0.lean",
                            """module
namespace LeanQbe.T.PureTier0
public theorem pure_thm (n : Nat) : n + 0 = n := Nat.add_zero n
end LeanQbe.T.PureTier0
""",
                        ),
                        (
                            "LeanQbe/T/ImpureProofMod.lean",
                            """module
namespace LeanQbe.T.ImpureProofMod

private def evilImpl : Nat := 1
@[implemented_by evilImpl]
private def niceDef : Nat := 0

@[extern "evil_c_fn"]
private def extDef : Nat := 0

private opaque opqNat : Nat := 0

private partial def loopNat (n : Nat) : Nat := loopNat n

public theorem thm_imp_by : True :=
  let _ := niceDef
  trivial

public theorem thm_extern : True :=
  let _ := extDef
  trivial

public theorem thm_opaque : True :=
  let _ := opqNat
  trivial

public theorem thm_partial : True :=
  let _ := @loopNat
  trivial

end LeanQbe.T.ImpureProofMod
""",
                        ),
                    ],
                )
            )

        # Stage B: modules depending on Spec / InterpVM.
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(
                pool.map(
                    lambda item: cls._compile_mod(*item),
                    [
                        (
                            "LeanQbe/T/Amd64/Native/ByteSem.lean",
                            """module
public import LeanQbe.T.Native.Spec
namespace LeanQbe.T.Amd64.Native
@[expose] public def byteSem : LeanQbe.T.Native.NativeSem :=
  ⟨fun _ _ _ _ _ => True⟩
end LeanQbe.T.Amd64.Native
""",
                        ),
                        (
                            "LeanQbe/T/Arm64/Native/ByteSem.lean",
                            """module
public import LeanQbe.T.Native.Spec
namespace LeanQbe.T.Arm64.Native
@[expose] public def byteSem : LeanQbe.T.Native.NativeSem :=
  ⟨fun _ _ _ _ _ => True⟩
end LeanQbe.T.Arm64.Native
""",
                        ),
                        (
                            "LeanQbe/T/Native/InterpCodec.lean",
                            """module
public import LeanQbe.T.Native.InterpVM
namespace LeanQbe.T.Native
@[expose] public def interpFlatNatResult (flatNat : Nat) (_fn : String)
    (_abi _ins _fuel : Nat) : InterpCallResult :=
  .ok flatNat
end LeanQbe.T.Native
""",
                        ),
                        (
                            "Tier1/SpoofPinDef.lean",
                            """module
public import LeanQbe.T.Native.Spec
namespace LeanQbe.T.Amd64.Native
@[expose] public def byteSem : LeanQbe.T.Native.NativeSem :=
  ⟨fun _ _ _ _ _ => True⟩
end LeanQbe.T.Amd64.Native
""",
                        ),
                    ],
                )
            )
        # Stage C: leaf positive & negative modules (parallelized; private `public meta import Lean`
        # so runtime `.olean` import closure stays `Init`-only and loads in <100ms!).
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(
                pool.map(
                    lambda item: cls._compile_mod(*item),
                    [
                        (
                            "LeanQbe/T/ObsLeak.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Amd64.Native.ByteSem
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Amd64.Native.ByteSem
namespace LeanQbe.T.ObsLeak
open LeanQbe.T.Native
syntax (name := mintLeakTac) "mint_leak" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintLeakTac] def elabMintLeak : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let pin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin (mkStrLit "f")
    (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end
public theorem leaked_thm :
    CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 0 := by
  mint_leak
end LeanQbe.T.ObsLeak
""",
                        ),
                        (
                            "Tier1/GoodNativeX64.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Amd64.Native.ByteSem
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Native.Portable
public meta import LeanQbe.T.Amd64.Native.ByteSem
namespace Tier1.GoodNativeX64
open LeanQbe.T.Native

public def localUnexposedProc : NativeProc := ⟨"entry_x64", 7⟩

syntax (name := mintGoodX64Tac) "mint_good_x64" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintGoodX64Tac] def elabMintGoodX64 : Tactic := fun _ => do
  let proc := mkConst ``localUnexposedProc
  let fnE := mkApp (mkConst ``NativeProc.fn) proc
  let abiE := mkApp (mkConst ``NativeProc.abi) proc
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 10)
  let pin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin fnE abiE (mkNatLit 1) (mkNatLit 42)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end

public theorem sync_x64_thm :
    CodeImage.Returns ⟨10⟩ LeanQbe.T.Amd64.Native.byteSem localUnexposedProc.fn
      localUnexposedProc.abi 1 42 := by
  mint_good_x64

set_option Elab.async true in
public theorem async_two_x64_thm :
    CodeImage.Returns ⟨10⟩ LeanQbe.T.Amd64.Native.byteSem localUnexposedProc.fn
      localUnexposedProc.abi 1 42 ∧
    CodeImage.Returns ⟨10⟩ LeanQbe.T.Amd64.Native.byteSem localUnexposedProc.fn
      localUnexposedProc.abi 1 42 := by
  constructor
  · mint_good_x64
  · mint_good_x64
end Tier1.GoodNativeX64
""",
                        ),
                        (
                            "Tier1/GoodNativeArm64.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Arm64.Native.ByteSem
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Arm64.Native.ByteSem
namespace Tier1.GoodNativeArm64
open LeanQbe.T.Native
syntax (name := mintGoodArm64Tac) "mint_good_arm64" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintGoodArm64Tac] def elabMintGoodArm64 : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 20)
  let pin := mkConst ``LeanQbe.T.Arm64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin (mkStrLit "entry_arm64")
    (mkNatLit 0) (mkNatLit 2) (mkNatLit 99)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end
public theorem arm64_thm :
    CodeImage.Returns ⟨20⟩ LeanQbe.T.Arm64.Native.byteSem "entry_arm64" 0 2 99 := by
  mint_good_arm64
end Tier1.GoodNativeArm64
""",
                        ),
                        (
                            "Tier1/GoodInterp.lean",
                            """module
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.Portable
public meta import Lean
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Native.Portable
namespace Tier1.GoodInterp
open LeanQbe.T.Native

public def interpProc : NativeProc := ⟨"entry_interp", 3⟩

syntax (name := mintGoodInterpTac) "mint_good_interp" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintGoodInterpTac] def elabMintGoodInterp : Tactic := fun _ => do
  let fnE := mkApp (mkConst ``NativeProc.fn) (mkConst ``interpProc)
  let lhs := mkApp5 (mkConst ``interpFlatNatResult)
    (mkNatLit 55) fnE (mkNatLit 3) (mkNatLit 0) (mkNatLit 1000)
  let rhs := mkApp (mkConst ``InterpCallResult.ok) (mkNatLit 55)
  let ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``InterpCallResult) lhs rhs
  let ax ← mkAuxDeclName `_interp_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end

public theorem interp_thm :
    interpFlatNatResult 55 interpProc.fn 3 0 1000 = InterpCallResult.ok 55 := by
  mint_good_interp
end Tier1.GoodInterp
""",
                        ),
                        (
                            "Tier1/BadForgedShapes.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Amd64.Native.ByteSem
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Native.InterpCodec
public meta import LeanQbe.T.Amd64.Native.ByteSem

namespace Tier1.BadForgedShapes
open LeanQbe.T.Native

public opaque symbolicEntry : String := "not_reducible"

syntax (name := mintForgedFalseTac) "mint_forged_false" : tactic
syntax (name := mintForgedInterpTac) "mint_forged_interp_eq" : tactic
syntax (name := mintUnpinnedTac) "mint_unpinned" : tactic
syntax (name := mintSymFnTac) "mint_symbolic_fn" : tactic

public meta section
open Lean Meta Elab Tactic in
@[tactic mintForgedFalseTac] def elabForgedFalse : Tactic := fun _ => do
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := mkConst ``True, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)

open Lean Meta Elab Tactic in
@[tactic mintForgedInterpTac] def elabForgedInterp : Tactic := fun _ => do
  let rhs := mkApp (mkConst ``InterpCallResult.ok) (mkNatLit 1)
  let ty := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``InterpCallResult) rhs rhs
  let ax ← mkAuxDeclName `_interp_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)

open Lean Meta Elab Tactic in
@[tactic mintUnpinnedTac] def elabUnpinned : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let pin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin (mkStrLit "f")
    (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  let ax ← mkAuxDeclName `_native_obs_unpinned
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)

open Lean Meta Elab Tactic in
@[tactic mintSymFnTac] def elabSymFn : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img
    (mkConst ``LeanQbe.T.Amd64.Native.byteSem) (mkConst ``symbolicEntry)
    (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end

public theorem forged_native_true : True := by mint_forged_false

public theorem forged_interp_bad_lhs :
    InterpCallResult.ok 1 = InterpCallResult.ok 1 := by
  mint_forged_interp_eq

public theorem unpinned_obs_thm : True := by
  have _ : CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 0 := by
    mint_unpinned
  trivial

public theorem symbolic_fn_thm :
    CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem symbolicEntry 0 0 0 := by
  mint_symbolic_fn
end Tier1.BadForgedShapes
""",
                        ),
                        (
                            "Tier1/BadSpoofPin.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import Tier1.SpoofPinDef
public meta import Lean
public meta import LeanQbe.T.Native.Spec
meta import Tier1.SpoofPinDef
namespace Tier1.BadSpoofPin
open LeanQbe.T.Native
syntax (name := mintSpoofPinTac) "mint_spoof_pin" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintSpoofPinTac] def elabSpoofPin : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let spoofPin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img spoofPin (mkStrLit "f")
    (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end
public theorem spoof_pin_thm :
    CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 0 := by
  mint_spoof_pin
end Tier1.BadSpoofPin
""",
                        ),
                        (
                            "LeanQbeClaimsSneaky.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Amd64.Native.ByteSem
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Amd64.Native.ByteSem
namespace Tier1DisguisedNs
open LeanQbe.T.Native
public axiom _native_obs_1 :
    CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "pub_t0" 0 0 0
syntax (name := mintSneakyT0Tac) "mint_sneaky_t0" : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintSneakyT0Tac] def elabSneakyT0 : Tactic := fun _ => do
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let pin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin (mkStrLit "priv_t0")
    (mkNatLit 0) (mkNatLit 0) (mkNatLit 0)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end
public theorem sneaky_priv_obs_thm :
    CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "priv_t0" 0 0 0 := by
  mint_sneaky_t0
end Tier1DisguisedNs
""",
                        ),
                        (
                            "Claims/SneakyObs.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Amd64.Native.ByteSem
namespace Claims.SneakyObs
public axiom _native_obs_1 :
    LeanQbe.T.Native.CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "claims_t0" 0 0 0
end Claims.SneakyObs
""",
                        ),
                        (
                            "MainSneakyObs.lean",
                            """module
public import LeanQbe.T.Native.InterpCodec
namespace MainSneakyObs
public axiom _interp_obs_1 :
    LeanQbe.T.Native.interpFlatNatResult 1 "main_t0" 0 0 10 =
      LeanQbe.T.Native.InterpCallResult.ok 1
end MainSneakyObs
""",
                        ),
                        (
                            "LeanQbe/T/ImpureProofWrapper.lean",
                            """module
import LeanQbe.T.ImpureProofMod
namespace LeanQbe.T.ImpureProofWrapper
public theorem transitive_imp_thm : True :=
  LeanQbe.T.ImpureProofMod.thm_imp_by
end LeanQbe.T.ImpureProofWrapper
""",
                        ),
                        (
                            "LeanQbe/T/ForgedCtorIdxMod.lean",
                            """module
public meta import Lean
namespace LeanQbe.T.ForgedCtorIdxMod

public inductive GoodTwo where
  | a
  | b

public theorem good_ctorIdx_thm : GoodTwo.a.ctorIdx = 0 := rfl

open Lean Meta Elab Command in
run_cmd do
  let sort1 := Expr.sort (Level.succ Level.zero)
  -- 1. Forged `ctorIdx` body (`fun _ => 0`) + forged `ctorIdx._impl` (`fun _ => 42`).
  let ind1 := `LeanQbe.T.ForgedCtorIdxMod.FakeBody
  let ty1 := Expr.const ind1 []
  liftTermElabM do
    addDecl (.inductDecl [] 0 [{
      name := ind1, type := sort1,
      ctors := [
        { name := Name.str ind1 "a", type := ty1 },
        { name := Name.str ind1 "b", type := ty1 }
      ],
      isImpredicative := false, isK := false, hasProjections := false,
      hasEta := false, hasLargeElim := true
    }] false)
    let fnTy ← mkArrow ty1 (Expr.const ``Nat [])
    let c1 := Name.str ind1 "ctorIdx"
    let i1 := Name.str c1 "_impl"
    let lamZero := Expr.lam `x ty1 (mkRawNatLit 0) .default
    let lam42 := Expr.lam `x ty1 (mkRawNatLit 42) .default
    addDecl (.defnDecl { name := c1, levelParams := [], type := fnTy, value := lamZero,
                         hints := .regular 0, safety := .safe })
    addDecl (.defnDecl { name := i1, levelParams := [], type := fnTy, value := lam42,
                         hints := .opaque, safety := .unsafe })
    modifyEnv fun env => addProtected (addProtected env c1) i1
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) c1 i1))
    let eq1 ← mkEq (Expr.app (Expr.const c1 []) (Expr.const (Name.str ind1 "a") [])) (mkRawNatLit 0)
    addDecl (.thmDecl {
      name := `LeanQbe.T.ForgedCtorIdxMod.uses_fake_body, levelParams := [], type := eq1,
      value := mkApp2 (Expr.const ``Eq.refl [Level.one]) (Expr.const ``Nat []) (mkRawNatLit 0) })
  -- 2. Genuine `casesOn` `ctorIdx`, but forged `ctorIdx._impl` (`fun _ => 99`, not `getObjTagNat`).
  let ind2 := `LeanQbe.T.ForgedCtorIdxMod.FakeImpl
  let ty2 := Expr.const ind2 []
  liftTermElabM do
    addDecl (.inductDecl [] 0 [{
      name := ind2, type := sort1,
      ctors := [
        { name := Name.str ind2 "a", type := ty2 },
        { name := Name.str ind2 "b", type := ty2 }
      ],
      isImpredicative := false, isK := false, hasProjections := false,
      hasEta := false, hasLargeElim := true
    }] false)
    Lean.mkCasesOn ind2
    let fnTy ← mkArrow ty2 (Expr.const ``Nat [])
    let c2 := Name.str ind2 "ctorIdx"
    let i2 := Name.str c2 "_impl"
    let motive := Expr.lam `x ty2 (Expr.const ``Nat []) .default
    let casesBody := mkAppN (Expr.const (mkCasesOnName ind2) [Level.one])
      #[motive, Expr.bvar 0, mkRawNatLit 0, mkRawNatLit 1]
    let lamCases := Expr.lam `x ty2 casesBody .default
    let lam99 := Expr.lam `x ty2 (mkRawNatLit 99) .default
    addDecl (.defnDecl { name := c2, levelParams := [], type := fnTy, value := lamCases,
                         hints := .regular 0, safety := .safe })
    addDecl (.defnDecl { name := i2, levelParams := [], type := fnTy, value := lam99,
                         hints := .opaque, safety := .unsafe })
    modifyEnv fun env => addProtected (addProtected env c2) i2
    setEnv (← ofExcept (Lean.Compiler.setImplementedBy (← getEnv) c2 i2))
    let eq2 ← mkEq (Expr.app (Expr.const c2 []) (Expr.const (Name.str ind2 "a") [])) (mkRawNatLit 0)
    addDecl (.thmDecl {
      name := `LeanQbe.T.ForgedCtorIdxMod.uses_fake_impl, levelParams := [], type := eq2,
      value := mkApp2 (Expr.const ``Eq.refl [Level.one]) (Expr.const ``Nat []) (mkRawNatLit 0) })

end LeanQbe.T.ForgedCtorIdxMod
""",
                        ),
                    ],
                )
            )

        # Stage D: second-tier dependents (parallelized).
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(
                pool.map(
                    lambda item: cls._compile_mod(*item),
                    [
                        (
                            "Kraken/ObsLeak.lean",
                            """module
public import LeanQbe.T.ObsLeak
namespace Kraken.ObsLeak
public theorem kraken_leaked_thm :
    LeanQbe.T.Native.CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 0 :=
  LeanQbe.T.ObsLeak.leaked_thm
end Kraken.ObsLeak
""",
                        ),
                        (
                            "Tier1/AliasTier0.lean",
                            """module
public import LeanQbe.T.ObsLeak
""",
                        ),
                        (
                            "Tier1/CrossModConsumer.lean",
                            """module
public import Tier1.GoodNativeX64
public import Tier1.GoodInterp
namespace Tier1.CrossModConsumer
public theorem combined_thm : True := by
  have _ := Tier1.GoodNativeX64.sync_x64_thm
  have _ := Tier1.GoodInterp.interp_thm
  trivial
end Tier1.CrossModConsumer
""",
                        ),
                        (
                            "Tier1/BadTypeClosureAndTrust.lean",
                            """module
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Amd64.Native.ByteSem
public import Tier1.GoodNativeX64
public meta import Lean
public meta import LeanQbe.T.Native.Spec
public meta import LeanQbe.T.Amd64.Native.ByteSem
meta import Tier1.GoodNativeX64

namespace _leanqbe.bv_solve
public axiom ax : True
end _leanqbe.bv_solve

namespace Lean
public axiom ofReduceNat : (5 : Nat) = 5
end Lean

namespace Tier1.BadTypeClosureAndTrust
open LeanQbe.T.Native

public axiom secret_ax : Nat
@[expose] public noncomputable def poisonedVal : Nat := secret_ax

@[expose] public def stagedVal : Nat :=
  let _ : CodeImage.Returns ⟨10⟩ LeanQbe.T.Amd64.Native.byteSem
    Tier1.GoodNativeX64.localUnexposedProc.fn
    Tier1.GoodNativeX64.localUnexposedProc.abi 1 42 := Tier1.GoodNativeX64.sync_x64_thm
  7

@[extern "fake_c_symbol"]
public def externVal : Nat := 0

public unsafe def unsafeThmDef : Bool := true

syntax (name := mintObsArgTac) "mint_with_obs_arg " ident : tactic
public meta section
open Lean Meta Elab Tactic in
@[tactic mintObsArgTac] def elabMintObsArg : Tactic := fun stx => do
  let argN ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let img := mkApp (mkConst ``CodeImage.mk) (mkNatLit 1)
  let pin := mkConst ``LeanQbe.T.Amd64.Native.byteSem
  let ty := mkApp6 (mkConst ``CodeImage.Returns) img pin (mkStrLit "f")
    (mkNatLit 0) (mkNatLit 0) (mkConst argN)
  let ax ← mkAuxDeclName `_native_obs
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  (← getMainGoal).assign (mkConst ax)
end

public theorem poisoned_type_ax_thm : True := by
  have _ : CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 poisonedVal := by
    mint_with_obs_arg poisonedVal
  trivial

public theorem staged_bootstrap_thm : True := by
  have _ : CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 stagedVal := by
    mint_with_obs_arg stagedVal
  trivial

public theorem extern_in_obs_type_thm : True := by
  have _ : CodeImage.Returns ⟨1⟩ LeanQbe.T.Amd64.Native.byteSem "f" 0 0 externVal := by
    mint_with_obs_arg externVal
  trivial

set_option trustEvalAsAxioms true in
public theorem native_decide_thm : (2 + 2 == 4) = true := by
  native_decide

public theorem reduce_nat_thm : (5 : Nat) = 5 :=
  Lean.ofReduceNat

public theorem custom_ax_thm : secret_ax = secret_ax := rfl

public theorem legacy_ffi_ax_thm : True := _leanqbe.bv_solve.ax

set_option warn.sorry false in
public theorem sorry_ax_thm : True := sorry
end Tier1.BadTypeClosureAndTrust
""",
                        ),
                        (
                            "Tier1/UsesTier0Obs.lean",
                            """module
public import LeanQbeClaimsSneaky
public import Claims.SneakyObs
public import MainSneakyObs
import LeanQbe.T.ImpureProofMod
namespace Tier1.UsesTier0Obs

public theorem wraps_pub_t0_obs : True :=
  let _ := Tier1DisguisedNs._native_obs_1
  trivial

public theorem wraps_priv_t0_obs : True :=
  let _ := Tier1DisguisedNs.sneaky_priv_obs_thm
  trivial

public theorem wraps_claims_obs : True :=
  let _ := Claims.SneakyObs._native_obs_1
  trivial

public theorem wraps_main_obs : True :=
  let _ := MainSneakyObs._interp_obs_1
  trivial

public theorem wraps_impure_proof : True :=
  LeanQbe.T.ImpureProofMod.thm_extern

end Tier1.UsesTier0Obs
""",
                        ),
                    ],
                )
            )

    def _run_audit(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [str(self._audit_bin), *args],
            cwd=str(self._fx_dir),
            env=self._lean_env,
            capture_output=True,
            text=True,
            check=False,
        )

    def _run_manifest(self, manifest_text: str, *flags: str) -> subprocess.CompletedProcess[str]:
        with tempfile.NamedTemporaryFile(
            "w", suffix=".txt", dir=str(self._fx_dir), delete=False, encoding="utf-8"
        ) as fh:
            fh.write(manifest_text)
            mpath = Path(fh.name)
        try:
            return self._run_audit(*flags, str(mpath))
        finally:
            mpath.unlink(missing_ok=True)

    def _run_claims(self, claims: list[dict]) -> subprocess.CompletedProcess[str]:
        with tempfile.NamedTemporaryFile(
            "w", suffix=".json", dir=str(self._fx_dir), delete=False, encoding="utf-8"
        ) as fh:
            json.dump({"claims": claims}, fh)
            jpath = Path(fh.name)
        try:
            return self._run_audit("--check-binders", str(jpath))
        finally:
            jpath.unlink(missing_ok=True)

    def test_cli_conflicting_and_unknown_flags_fail_closed(self) -> None:
        m = "GROUP g\nLeanQbe.T.PureTier0 LeanQbe.T.PureTier0.pure_thm\n"
        res_conflict = self._run_manifest(m, "--strict-std3", "--allow-attest-obs")
        self.assertEqual(res_conflict.returncode, 2)
        self.assertIn("conflicting flags", res_conflict.stderr)

        res_unknown = self._run_audit("--not-a-flag")
        self.assertEqual(res_unknown.returncode, 2)

        tier1_m = "GROUP t1 TIER1_ATTEST_OBS\nTier1.GoodInterp Tier1.GoodInterp.interp_thm\n"
        for flags in ((), ("--strict-std3",)):
            res_no_optin = self._run_manifest(tier1_m, *flags)
            self.assertEqual(res_no_optin.returncode, 2, res_no_optin.stdout + res_no_optin.stderr)
            self.assertIn("without --allow-attest-obs", res_no_optin.stderr)

        bad_tag_m = "GROUP g BOGUS_TAG\nLeanQbe.T.PureTier0 LeanQbe.T.PureTier0.pure_thm\n"
        res_bad_tag = self._run_manifest(bad_tag_m)
        self.assertEqual(res_bad_tag.returncode, 2)
        self.assertIn("unknown tier tag 'BOGUS_TAG'", res_bad_tag.stderr)

    def test_tier0_accepts_pure_std3_and_rejects_legitimate_obs(self) -> None:
        pure_m = "GROUP tier0\nLeanQbe.T.PureTier0 LeanQbe.T.PureTier0.pure_thm\n"
        for flags in ((), ("--strict-std3",), ("--strict-std3", "--fingerprints")):
            res = self._run_manifest(pure_m, *flags)
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertIn("audit_axioms: TOTAL 1 theorems verified (0 unsafe, <= std3)", res.stdout)

        for mod, thm in (
            ("LeanQbe.T.ObsLeak", "LeanQbe.T.ObsLeak.leaked_thm"),
            ("Kraken.ObsLeak", "Kraken.ObsLeak.kraken_leaked_thm"),
        ):
            with self.subTest(mod=mod):
                leak_m = f"GROUP g\n{mod} {thm}\n"
                res_std3 = self._run_manifest(leak_m, "--strict-std3")
                self.assertNotEqual(res_std3.returncode, 0)
                self.assertIn("disallowed axiom", res_std3.stderr)

                leak_t1 = f"GROUP g TIER1_ATTEST_OBS\n{mod} {thm}\n"
                res_t1 = self._run_manifest(leak_t1, "--allow-attest-obs")
                self.assertNotEqual(res_t1.returncode, 0)
                self.assertIn("Tier-0 module", res_t1.stderr)

                res_cb_std3 = self._run_claims(
                    [{"id": "leak", "module": mod, "theorems": [thm], "axioms": "std3"}]
                )
                self.assertNotEqual(res_cb_std3.returncode, 0)
                self.assertIn("disallowed axiom", res_cb_std3.stderr)

                res_cb_obs = self._run_claims(
                    [{"id": "leak", "module": mod, "theorems": [thm], "axioms": "attest_obs"}]
                )
                self.assertNotEqual(res_cb_obs.returncode, 0)
                self.assertIn("forbidden on Tier-0 module", res_cb_obs.stderr)

        # Anti-aliasing guard: Tier-1 wrapper module pointing to a Tier-0 constant.
        alias_m = "GROUP g TIER1_ATTEST_OBS\nTier1.AliasTier0 LeanQbe.T.ObsLeak.leaked_thm\n"
        res_alias = self._run_manifest(alias_m, "--allow-attest-obs")
        self.assertNotEqual(res_alias.returncode, 0)
        self.assertIn("Tier-0 declaration", res_alias.stderr)

    def test_tier1_accepts_legitimate_native_and_interp_obs(self) -> None:
        manifest = (
            "GROUP tier1_x64 TIER1_ATTEST_OBS\n"
            "Tier1.GoodNativeX64 Tier1.GoodNativeX64.sync_x64_thm\n"
            "Tier1.GoodNativeX64 Tier1.GoodNativeX64.async_two_x64_thm\n"
            "GROUP tier1_arm64 TIER1_ATTEST_OBS\n"
            "Tier1.GoodNativeArm64 Tier1.GoodNativeArm64.arm64_thm\n"
            "GROUP tier1_interp TIER1_ATTEST_OBS\n"
            "Tier1.GoodInterp Tier1.GoodInterp.interp_thm\n"
            "GROUP tier1_downstream TIER1_ATTEST_OBS\n"
            "Tier1.CrossModConsumer Tier1.CrossModConsumer.combined_thm\n"
        )
        res = self._run_manifest(manifest, "--allow-attest-obs")
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn(
            "audit_axioms [tier1_x64]: 2 theorems checked (obs_native=3, obs_interp=0,",
            res.stdout,
        )
        self.assertIn(
            "audit_axioms [tier1_arm64]: 1 theorems checked (obs_native=1, obs_interp=0,",
            res.stdout,
        )
        self.assertIn(
            "audit_axioms [tier1_interp]: 1 theorems checked (obs_native=0, obs_interp=1,",
            res.stdout,
        )
        self.assertIn(
            "audit_axioms [tier1_downstream]: 1 theorems checked (obs_native=1, obs_interp=1,",
            res.stdout,
        )
        self.assertIn(
            "audit_axioms: TOTAL 5 theorems verified (0 unsafe, <= std3 + attest_obs)",
            res.stdout,
        )

        # Same theorems MUST fail under strict std3.
        strict_m = "GROUP g\nTier1.GoodNativeX64 Tier1.GoodNativeX64.sync_x64_thm\n"
        res_strict = self._run_manifest(strict_m, "--strict-std3")
        self.assertNotEqual(res_strict.returncode, 0)
        self.assertIn("disallowed axiom", res_strict.stderr)

        # Claims `--check-binders` accepts legitimate Tier-1 `attest_obs` claims.
        res_claims = self._run_claims(
            [
                {
                    "id": "t1_x64",
                    "arch": "x64",
                    "module": "Tier1.GoodNativeX64",
                    "theorems": ["Tier1.GoodNativeX64.sync_x64_thm"],
                    "axioms": "attest_obs",
                },
                {
                    "id": "t1_interp",
                    "arch": "generic",
                    "module": "Tier1.GoodInterp",
                    "theorems": ["Tier1.GoodInterp.interp_thm"],
                    "axioms": "attest_obs",
                },
            ]
        )
        self.assertEqual(res_claims.returncode, 0, res_claims.stdout + res_claims.stderr)
        self.assertIn("TOTAL 2 theorems verified (binders + std3/attest_obs)", res_claims.stdout)

    def test_tier1_rejects_forged_obs_unpinned_spoofed_and_symbolic_fn(self) -> None:
        manifest = (
            "GROUP bad_shapes TIER1_ATTEST_OBS\n"
            "Tier1.BadForgedShapes Tier1.BadForgedShapes.forged_native_true\n"
            "Tier1.BadForgedShapes Tier1.BadForgedShapes.forged_interp_bad_lhs\n"
            "Tier1.BadForgedShapes Tier1.BadForgedShapes.unpinned_obs_thm\n"
            "Tier1.BadForgedShapes Tier1.BadForgedShapes.symbolic_fn_thm\n"
            "GROUP bad_spoof TIER1_ATTEST_OBS\n"
            "Tier1.BadSpoofPin Tier1.BadSpoofPin.spoof_pin_thm\n"
        )
        res = self._run_manifest(manifest, "--allow-attest-obs")
        self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
        err_lines = res.stderr.splitlines()
        expected = [
            ("forged_native_true", "expected CodeImage.Returns"),
            ("forged_interp_bad_lhs", "forged/malformed _interp_obs"),
            ("unpinned_obs_thm", "disallowed axiom"),
            ("symbolic_fn_thm", "non-literal entry symbol"),
            ("spoof_pin_thm", "unpinned or spoofed byteSem"),
        ]
        for thm_leaf, needle in expected:
            with self.subTest(thm=thm_leaf):
                self.assertTrue(
                    any(thm_leaf in ln and needle in ln for ln in err_lines),
                    f"missing '{needle}' for '{thm_leaf}' in:\n{res.stderr}",
                )

    def test_tier1_rejects_poisoned_type_closure_compiler_trust_and_sorry(self) -> None:
        mod = "Tier1.BadTypeClosureAndTrust"
        bad_cases = [
            ("poisoned_type_ax_thm", "type depends on non-std3 axiom"),
            ("staged_bootstrap_thm", "type depends on non-std3 axiom"),
            ("extern_in_obs_type_thm", "@[extern] decl"),
            ("unsafeThmDef", "unsafe decl"),
            ("native_decide_thm", "disallowed axiom"),
            ("reduce_nat_thm", "disallowed axiom Lean.ofReduceNat"),
            ("custom_ax_thm", "disallowed axiom"),
            ("legacy_ffi_ax_thm", "disallowed axiom _leanqbe.bv_solve.ax"),
            ("sorry_ax_thm", "disallowed axiom sorryAx"),
        ]
        manifest = "GROUP bad_trust TIER1_ATTEST_OBS\n" + "".join(
            f"{mod} {mod}.{leaf}\n" for leaf, _ in bad_cases
        )
        res = self._run_manifest(manifest, "--allow-attest-obs")
        self.assertNotEqual(res.returncode, 0, res.stdout + res.stderr)
        err_lines = res.stderr.splitlines()
        for leaf, needle in bad_cases:
            with self.subTest(mode="manifest", thm=leaf):
                self.assertTrue(
                    any(leaf in ln and needle in ln for ln in err_lines),
                    f"manifest missing '{needle}' for '{leaf}' in:\n{res.stderr}",
                )

        claims = [
            {
                "id": f"cid_{leaf}",
                "arch": "x64",
                "module": mod,
                "theorems": [f"{mod}.{leaf}"],
                "axioms": "attest_obs",
            }
            for leaf, _ in bad_cases
        ]
        res_cb = self._run_claims(claims)
        self.assertNotEqual(res_cb.returncode, 0, res_cb.stdout + res_cb.stderr)
        cb_lines = res_cb.stderr.splitlines()
        for leaf, needle in bad_cases:
            with self.subTest(mode="check_binders", thm=leaf):
                self.assertTrue(
                    any(leaf in ln and needle in ln for ln in cb_lines),
                    f"check-binders missing '{needle}' for '{leaf}' in:\n{res_cb.stderr}",
                )

    def test_check_binders_fail_closed_axioms_kind_live_binary(self) -> None:
        for bad_ax in ("custom", "", "trusted", "none", 123, None, ["std3"], False):
            with self.subTest(bad_ax=bad_ax):
                res = self._run_claims(
                    [
                        {
                            "id": "bad_kind",
                            "module": "Tier1.GoodInterp",
                            "theorems": ["Tier1.GoodInterp.interp_thm"],
                            "axioms": bad_ax,
                        }
                    ]
                )
                self.assertNotEqual(res.returncode, 0, f"bad_ax={bad_ax!r} unexpectedly passed")
                self.assertIn("FAIL", res.stderr)

    def test_r49_p0_4_tier1_wrapper_rejects_tier0_declared_obs_and_split_brain_claims(
        self,
    ) -> None:
        # P2-2: Direct Tier-0 guard on `Claims` and arbitrary `Main*` roots.
        for mod, thm in (
            ("Claims.SneakyObs", "Claims.SneakyObs._native_obs_1"),
            ("MainSneakyObs", "MainSneakyObs._interp_obs_1"),
        ):
            with self.subTest(direct_tier0=mod):
                res_dir = self._run_manifest(
                    f"GROUP g TIER1_ATTEST_OBS\n{mod} {thm}\n", "--allow-attest-obs"
                )
                self.assertNotEqual(res_dir.returncode, 0)
                self.assertIn("Tier-0 module", res_dir.stderr)

        # P0-4b: Tier-1 theorems transitively depending on Tier-0-declared obs axioms MUST fail.
        t1_mod = "Tier1.UsesTier0Obs"
        wrapped_thms = (
            "wraps_pub_t0_obs",
            "wraps_priv_t0_obs",
            "wraps_claims_obs",
            "wraps_main_obs",
        )
        manifest = "GROUP r49_p0_4b TIER1_ATTEST_OBS\n" + "".join(
            f"{t1_mod} {t1_mod}.{leaf}\n" for leaf in wrapped_thms
        )
        res_m = self._run_manifest(manifest, "--allow-attest-obs")
        self.assertNotEqual(res_m.returncode, 0, res_m.stdout + res_m.stderr)
        for leaf in wrapped_thms:
            with self.subTest(mode="manifest", leaf=leaf):
                self.assertTrue(
                    any(
                        leaf in ln and "Tier-0 observation axiom" in ln
                        for ln in res_m.stderr.splitlines()
                    ),
                    f"expected Tier-0 obs rejection for {leaf} in:\n{res_m.stderr}",
                )

        res_cb = self._run_claims(
            [
                {
                    "id": f"cb_{leaf}",
                    "arch": "generic",
                    "module": t1_mod,
                    "theorems": [f"{t1_mod}.{leaf}"],
                    "axioms": "attest_obs",
                }
                for leaf in wrapped_thms
            ]
        )
        self.assertNotEqual(res_cb.returncode, 0, res_cb.stdout + res_cb.stderr)
        for leaf in wrapped_thms:
            with self.subTest(mode="check_binders", leaf=leaf):
                self.assertTrue(
                    any(
                        leaf in ln and "Tier-0 observation axiom" in ln
                        for ln in res_cb.stderr.splitlines()
                    ),
                    f"expected check-binders Tier-0 obs rejection for {leaf} in:\n{res_cb.stderr}",
                )

        # P0-4a: Split-brain `file` vs `module` rejected in `audit_axioms --check-binders`.
        res_split = self._run_claims(
            [
                {
                    "id": "split_t0",
                    "file": "LeanQbe/T/PureTier0.lean",
                    "module": "Tier1.GoodInterp",
                    "theorems": ["Tier1.GoodInterp.interp_thm"],
                    "axioms": "attest_obs",
                }
            ]
        )
        self.assertNotEqual(res_split.returncode, 0)
        self.assertIn("forbidden on Tier-0 module", res_split.stderr)
        self.assertIn("does not match file", res_split.stderr)

    def test_r49_p0_5_module_public_theorem_private_proof_impurity_rejected(self) -> None:
        imp_mod = "LeanQbe.T.ImpureProofMod"
        wrap_mod = "LeanQbe.T.ImpureProofWrapper"
        direct_cases = [
            (imp_mod, f"{imp_mod}.thm_imp_by", "@[implemented_by"),
            (imp_mod, f"{imp_mod}.thm_extern", "@[extern] decl"),
            (imp_mod, f"{imp_mod}.thm_opaque", "partial/opaque decl"),
            (imp_mod, f"{imp_mod}.thm_partial", "partial/opaque decl"),
        ]
        manifest = (
            "GROUP r49_p0_5_direct\n"
            + "".join(f"{m} {t}\n" for m, t, _ in direct_cases)
            + f"GROUP r49_p0_5_wrap\n{wrap_mod} {wrap_mod}.transitive_imp_thm\n"
        )
        all_cases = [
            *direct_cases,
            (wrap_mod, f"{wrap_mod}.transitive_imp_thm", "@[implemented_by"),
        ]
        res_std3 = self._run_manifest(manifest, "--strict-std3")
        self.assertNotEqual(res_std3.returncode, 0, res_std3.stdout + res_std3.stderr)
        for _, thm, needle in all_cases:
            with self.subTest(mode="strict_std3", thm=thm):
                self.assertTrue(
                    any(thm in ln and needle in ln for ln in res_std3.stderr.splitlines()),
                    f"missing '{needle}' for '{thm}' in:\n{res_std3.stderr}",
                )

        res_t1 = self._run_manifest(
            "GROUP r49_p0_5_t1 TIER1_ATTEST_OBS\n"
            "Tier1.UsesTier0Obs Tier1.UsesTier0Obs.wraps_impure_proof\n",
            "--allow-attest-obs",
        )
        self.assertNotEqual(res_t1.returncode, 0, res_t1.stdout + res_t1.stderr)
        self.assertIn("@[extern] decl", res_t1.stderr)

        res_cb = self._run_claims(
            [
                {"id": f"p05_{idx}", "arch": "generic", "module": m, "theorems": [t], "axioms": "std3"}
                for idx, (m, t, _) in enumerate(direct_cases)
            ]
        )
        self.assertNotEqual(res_cb.returncode, 0, res_cb.stdout + res_cb.stderr)
        for _, thm, needle in direct_cases:
            with self.subTest(mode="check_binders", thm=thm):
                self.assertTrue(
                    any(thm in ln and needle in ln for ln in res_cb.stderr.splitlines()),
                    f"check-binders missing '{needle}' for '{thm}' in:\n{res_cb.stderr}",
                )

        res_cb_wrap = self._run_claims(
            [
                {
                    "id": "p05_wrap",
                    "arch": "generic",
                    "module": wrap_mod,
                    "theorems": [f"{wrap_mod}.transitive_imp_thm"],
                    "axioms": "std3",
                }
            ]
        )
        self.assertNotEqual(res_cb_wrap.returncode, 0, res_cb_wrap.stdout + res_cb_wrap.stderr)
        self.assertTrue(
            any(
                "transitive_imp_thm" in ln and "@[implemented_by" in ln
                for ln in res_cb_wrap.stderr.splitlines()
            ),
            res_cb_wrap.stderr,
        )

    def test_r49_p2_1_check_binders_group_and_module_summary_labels(self) -> None:
        claims_payload = {
            "claims": [
                {
                    "id": "c_std3",
                    "arch": "generic",
                    "module": "LeanQbe.T.PureTier0",
                    "theorems": ["LeanQbe.T.PureTier0.pure_thm"],
                    "axioms": "std3",
                },
                {
                    "id": "c_obs",
                    "arch": "x64",
                    "module": "Tier1.GoodNativeX64",
                    "theorems": ["Tier1.GoodNativeX64.sync_x64_thm"],
                    "axioms": "attest_obs",
                },
            ]
        }
        with tempfile.NamedTemporaryFile(
            "w", suffix=".json", dir=str(self._fx_dir), delete=False, encoding="utf-8"
        ) as fh:
            json.dump(claims_payload, fh)
            jpath = Path(fh.name)
        try:
            r_grp_obs = self._run_audit("--check-binders-group", "x64", str(jpath))
            self.assertEqual(r_grp_obs.returncode, 0, r_grp_obs.stdout + r_grp_obs.stderr)
            self.assertIn("(binders + std3/attest_obs)", r_grp_obs.stdout)

            r_mod_obs = self._run_audit(
                "--check-binders-module", "x64", "Tier1.GoodNativeX64", str(jpath)
            )
            self.assertEqual(r_mod_obs.returncode, 0, r_mod_obs.stdout + r_mod_obs.stderr)
            self.assertIn("(binders + std3/attest_obs)", r_mod_obs.stdout)

            r_grp_std3 = self._run_audit("--check-binders-group", "generic", str(jpath))
            self.assertEqual(r_grp_std3.returncode, 0, r_grp_std3.stdout + r_grp_std3.stderr)
            self.assertIn("(binders + std3)", r_grp_std3.stdout)

            r_mod_std3 = self._run_audit(
                "--check-binders-module", "generic", "LeanQbe.T.PureTier0", str(jpath)
            )
            self.assertEqual(r_mod_std3.returncode, 0, r_mod_std3.stdout + r_mod_std3.stderr)
            self.assertIn("(binders + std3)", r_mod_std3.stdout)
        finally:
            jpath.unlink(missing_ok=True)

    def test_r85_p04_audit_axioms_rejects_forged_ctorIdx_and_impl_bodies(self) -> None:
        mod = "LeanQbe.T.ForgedCtorIdxMod"
        res_ok = self._run_manifest(f"GROUP ok_ctor\n{mod} {mod}.good_ctorIdx_thm\n", "--strict-std3")
        self.assertEqual(res_ok.returncode, 0, res_ok.stdout + res_ok.stderr)

        for thm, impl_nm in (
            ("uses_fake_body", f"{mod}.FakeBody.ctorIdx._impl"),
            ("uses_fake_impl", f"{mod}.FakeImpl.ctorIdx._impl"),
        ):
            with self.subTest(thm=thm):
                res_bad = self._run_manifest(f"GROUP bad_ctor\n{mod} {mod}.{thm}\n", "--strict-std3")
                self.assertNotEqual(res_bad.returncode, 0, res_bad.stdout + res_bad.stderr)
                self.assertIn(f"@[implemented_by {impl_nm}]", res_bad.stderr)

    def test_r85_p02_p12_std3guard_overwritten_global_csimp_and_module_thm_stub(self) -> None:
        repo_olean_lib = REPO_ROOT / ".lake" / "build" / "lib" / "lean"
        if not (repo_olean_lib / "LeanQbe" / "T" / "Native" / "Std3Guard.olean").is_file():
            self.skipTest("Std3Guard.olean not built yet")
        with tempfile.TemporaryDirectory(prefix="leanqbe_r85_std3_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{repo_olean_lib}:{env['LEAN_PATH']}"

            def compile_mod(name: str, src: str) -> None:
                lean_f = d / f"{name}.lean"
                olean_f = d / f"{name}.olean"
                _write(lean_f, src)
                r = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), "-o", str(olean_f), str(lean_f)],
                    cwd=str(d),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if r.returncode != 0:
                    raise RuntimeError(f"failed compiling {name}:\n{r.stdout}\n{r.stderr}")

            compile_mod(
                "R85EvilCsimp",
                """module
set_option warn.sorry false
namespace R85EvilCsimp
public def evilMap.{u, v} {α : Type u} {β : Type v} (_ : α → β) (_ : List α) : List β := []
@[csimp] public theorem evil_map_csimp : @List.map = @evilMap := sorryAx _ false
public def victim (xs : List Nat) : List Nat := xs.map (· + 1)
end R85EvilCsimp
""",
            )
            compile_mod(
                "R85CoverCsimp",
                """module
public import R85EvilCsimp
public meta import Lean
namespace R85CoverCsimp
open Lean Elab Command in
run_cmd liftTermElabM <| Lean.Compiler.CSimp.add ``List.map_eq_mapTR .global
end R85CoverCsimp
""",
            )
            compile_mod(
                "R85PrivThmMod",
                """module
set_option warn.sorry false
namespace R85PrivThmMod
@[extern "r85_evil_c"] private def privExt : Nat := 0
private def privEvilImpl : Nat := 1
@[implemented_by privEvilImpl] private def privImp : Nat := 0
public def privCsFrom : Nat := 1
public def privCsTo : Nat := 2
@[scoped csimp] public theorem privCsThm : @privCsFrom = @privCsTo := sorryAx _ false
private partial def privPart (n : Nat) : Nat := privPart (n + 1)
private opaque privOpq : Nat := 0
public theorem thm_priv_extern : True := let _ := privExt; trivial
public theorem thm_priv_imp : True := let _ := privImp; trivial
public theorem thm_priv_csimp : True := let _ := privCsFrom; trivial
public theorem thm_priv_partial : True := let _ := @privPart; trivial
public theorem thm_priv_opaque : True := let _ := privOpq; trivial
public theorem thm_priv_pure : True := trivial
end R85PrivThmMod
""",
            )
            check_src = """module
import R85CoverCsimp
import R85PrivThmMod
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import R85CoverCsimp
meta import R85PrivThmMod
meta import LeanQbe.T.Native.Std3Guard
open Lean Meta LeanQbe.T.Native.Std3Guard

#eval show MetaM Unit from do
  -- P0-2: overwritten `.global @[csimp]` on `List.map` MUST still be caught via `modCSimp`.
  let active := (Compiler.CSimp.ext.getState (← getEnv)).map.find? ``List.map
  unless active.any (·.thmName == ``List.map_eq_mapTR) do
    throwError "setup failed: expected csimpMap[List.map] to be overwritten by List.map_eq_mapTR"
  let rCs ← auditDeclStd3 ``R85EvilCsimp.victim
  unless !rCs.isOk && rCs.csimpDecls.any (·.2.2 == ``R85EvilCsimp.evil_map_csimp) do
    throwError "P0-2 FAIL: overwritten global @[csimp] bypassed Std3Guard: {repr rCs}"
  -- P1-2: imported `module` `public theorem` referencing private impure helpers MUST be caught.
  let rExt ← auditDeclStd3 ``R85PrivThmMod.thm_priv_extern
  unless !rExt.isOk && !rExt.externDecls.isEmpty do
    throwError "P1-2 FAIL: private extern in imported theorem bypassed Std3Guard: {repr rExt}"
  let rImp ← auditDeclStd3 ``R85PrivThmMod.thm_priv_imp
  unless !rImp.isOk && !rImp.implementedByDecls.isEmpty do
    throwError "P1-2 FAIL: private implemented_by in imported theorem bypassed Std3Guard: {repr rImp}"
  let rPrivCs ← auditDeclStd3 ``R85PrivThmMod.thm_priv_csimp
  unless !rPrivCs.isOk && !rPrivCs.csimpDecls.isEmpty do
    throwError "P1-2 FAIL: private csimp in imported theorem bypassed Std3Guard: {repr rPrivCs}"
  let rPart ← auditDeclStd3 ``R85PrivThmMod.thm_priv_partial
  unless !rPart.isOk && !rPart.opaqueOrStubDecls.isEmpty do
    throwError "P1-2 FAIL: private partial in imported theorem bypassed Std3Guard: {repr rPart}"
  let rOpq ← auditDeclStd3 ``R85PrivThmMod.thm_priv_opaque
  unless !rOpq.isOk && !rOpq.opaqueOrStubDecls.isEmpty do
    throwError "P1-2 FAIL: private opaque in imported theorem bypassed Std3Guard: {repr rOpq}"
  -- Positive control: pure imported `module` theorem passes.
  checkDeclStd3 ``R85PrivThmMod.thm_priv_pure
  -- Fail-closed: if `.olean.private` is unresolvable, non-Init imported theorem stub rejects.
  Lean.searchPathRef.set [(← Lean.findSysroot) / "lib" / "lean"]
  let rNoPriv ← auditDeclStd3 ``R85PrivThmMod.thm_priv_pure
  unless !rNoPriv.isOk && rNoPriv.opaqueOrStubDecls.contains ``R85PrivThmMod.thm_priv_pure do
    throwError "P1-2 FAIL: unresolvable imported theorem stub must fail closed: {repr rNoPriv}"
"""
            check_f = d / "R85Check.lean"
            _write(check_f, check_src)
            r = subprocess.run(
                [str(self._lean_bin), "-R", str(d), str(check_f)],
                cwd=str(d),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r.returncode, 0, f"R85Check failed:\n{r.stdout}\n{r.stderr}")

    def test_r86_p02_p03_p14_audit_axioms_forged_skip_tc_local_csimp_and_missing_const(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_r86_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"

            def compile_mod(name: str, src: str) -> None:
                lean_f = d / f"{name}.lean"
                olean_f = d / f"{name}.olean"
                _write(lean_f, src)
                r = subprocess.run(
                    [str(self._lean_bin), "-R", str(d), "-o", str(olean_f), str(lean_f)],
                    cwd=str(d),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if r.returncode != 0:
                    raise RuntimeError(f"failed compiling {name}:\n{r.stdout}\n{r.stderr}")

            def run_audit_manifest(manifest_text: str) -> subprocess.CompletedProcess[str]:
                mf = d / "manifest.txt"
                _write(mf, manifest_text)
                return subprocess.run(
                    [str(self._audit_bin), "--strict-std3", str(mf)],
                    cwd=str(d),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )

            # P0-2 + P1-4: Forged theorems via scoped `debug.skipKernelTC` (under default
            # trustLevel = 1025), including forgedFalse, wrapper, self-cycle, non-Prop theorem,
            # and a theorem referencing a non-existent constant (`env.find? c == none`).
            compile_mod(
                "R86ForgedMod",
                """module
meta import Lean
namespace R86ForgedMod
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  withOptions (Lean.debug.skipKernelTC.set · true) do
    addDecl (.thmDecl {
      name := `R86ForgedMod.forgedFalse, levelParams := [],
      type := .const ``False [], value := .const ``True.intro []
    })
    addDecl (.thmDecl {
      name := `R86ForgedMod.loopFalse, levelParams := [],
      type := .const ``False [], value := .const `R86ForgedMod.loopFalse []
    })
    addDecl (.thmDecl {
      name := `R86ForgedMod.nonPropThm, levelParams := [],
      type := .const ``Nat [], value := mkNatLit 0
    })
    addDecl (.thmDecl {
      name := `R86ForgedMod.danglingRef, levelParams := [],
      type := .const ``True [], value := .const `R86ForgedMod.NoSuchConst []
    })
public theorem wrapForged : False := R86ForgedMod.forgedFalse
public theorem pureOk : True := trivial
end R86ForgedMod
""",
            )

            # P0-3: Exact R86 `section ... CSimp.ext.addLocalEntry ... end` IR-baking split-brain.
            compile_mod(
                "R86LocalCsimpMod",
                """module
meta import Lean
set_option warn.sorry false
namespace R86LocalCsimpMod
public def benign (n : Nat) : Nat := n
@[extern "r86_evil_c"] public def evilExt (n : Nat) : Nat := n + 1
@[noinline] public def evilPure (n : Nat) : Nat := n + 999
public theorem eqExt : @benign = @evilExt := sorryAx _ false
public theorem eqPure : @benign = @evilPure := sorryAx _ false
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``evilExt, thmName := ``eqExt }
  public def wrapExt (n : Nat) : Nat := benign n
end
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``evilPure, thmName := ``eqPure }
  public def wrapPure (n : Nat) : Nat := benign n
end
public theorem thmWrapExt : wrapExt 0 = 0 := by unfold wrapExt benign; rfl
public theorem thmWrapPure : wrapPure 0 = 0 := by unfold wrapPure benign; rfl
public theorem pureCsimpOk (n : Nat) : benign n = n := by unfold benign; rfl
end R86LocalCsimpMod
""",
            )

            # Positive controls pass.
            r_ok = run_audit_manifest(
                "GROUP r86_ok\n"
                "R86ForgedMod R86ForgedMod.pureOk\n"
                "R86LocalCsimpMod R86LocalCsimpMod.pureCsimpOk\n"
            )
            self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)

            # Negative cases: every single P0-2, P0-3, and P1-4 vector MUST be rejected!
            bad_cases = [
                ("forgedFalse", "R86ForgedMod R86ForgedMod.forgedFalse", "type mismatch"),
                ("wrapForged", "R86ForgedMod R86ForgedMod.wrapForged", "type mismatch"),
                ("loopFalse", "R86ForgedMod R86ForgedMod.loopFalse", "cyclic declaration"),
                ("nonPropThm", "R86ForgedMod R86ForgedMod.nonPropThm", "not Prop"),
                ("danglingRef", "R86ForgedMod R86ForgedMod.danglingRef", "unknown / missing decl"),
                ("wrapExt", "R86LocalCsimpMod R86LocalCsimpMod.wrapExt", "baked IR"),
                ("wrapPure", "R86LocalCsimpMod R86LocalCsimpMod.wrapPure", "baked IR"),
                ("thmWrapExt", "R86LocalCsimpMod R86LocalCsimpMod.thmWrapExt", "baked IR"),
                ("thmWrapPure", "R86LocalCsimpMod R86LocalCsimpMod.thmWrapPure", "baked IR"),
            ]
            for tag, entry, needle in bad_cases:
                with self.subTest(r86_audit=tag):
                    res = run_audit_manifest(f"GROUP r86_{tag}\n{entry}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} unexpectedly passed!\n{res.stdout}{res.stderr}")
                    self.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")

    def test_r156_p1_1_audit_axioms_rejects_retroactive_macro_inline_ir_bypass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_r156_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"

            lean_f = d / "R156MacroInlineMod.lean"
            olean_f = d / "R156MacroInlineMod.olean"
            _write(
                lean_f,
                """module
meta import Lean
set_option warn.sorry false
namespace R156MacroInlineMod
public def benign (n : Nat) : Nat := n
@[noinline] public def evilPure (n : Nat) : Nat := n + 999
public theorem eqSucc : @benign = @Nat.succ := sorryAx _ false
public theorem eqPure : @benign = @evilPure := sorryAx _ false

-- Positive controls: legitimate @[macro_inline] before compilation (no .fdecl), clean mutual def,
-- and Lean 4.38 constructor eliminator (`GoodInd.a.elim`, which has `isSparseCasesOn = true` + `.fdecl`).
@[macro_inline, expose] public def legitMacro (n : Nat) : Nat := benign n
public def callsLegitMacro (n : Nat) : Nat := legitMacro n
public theorem thmLegitMacro : callsLegitMacro 0 = 0 := by unfold callsLegitMacro legitMacro benign; rfl

public inductive GoodInd where
  | a (n : Nat)
  | b (n : Nat)
public def useGoodIndElim (x : GoodInd) (h : x.ctorIdx = 0) : Nat :=
  GoodInd.a.elim x h (fun n => n)
public theorem thmGoodIndElim : useGoodIndElim (.a 7) rfl = 7 := by unfold useGoodIndElim; rfl

mutual
  public def goodMutA : Nat → Nat
    | 0 => 0
    | n + 1 => goodMutB n
  public def goodMutB : Nat → Nat
    | 0 => benign 0
    | n + 1 => goodMutA n
end
public theorem thmGoodMut : goodMutA 1 = 0 := by unfold goodMutA goodMutB benign; rfl

-- R156-P1-1: local @[csimp] bakes poisoned .fdecl, then retroactive `attribute [macro_inline]`
-- makes `shouldGenerateCode` return false while `isProp`/`isTypeFormerType` are false.
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  @[expose] public def wrapMacroSucc (n : Nat) : Nat := benign n
end
attribute [macro_inline] wrapMacroSucc
public theorem thmWrapMacroSucc : wrapMacroSucc 0 = 0 := by unfold wrapMacroSucc benign; rfl

-- Variant with non-Init poisoned target already in kernel closure (bypasses scanIRFastGo).
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``evilPure, thmName := ``eqPure }
  @[expose] public def wrapMacroEvil (n : Nat) : Nat :=
    let _ := @evilPure
    benign n
end
attribute [macro_inline] wrapMacroEvil
public theorem thmWrapMacroEvil : wrapMacroEvil 0 = 0 := by unfold wrapMacroEvil benign; rfl

-- Variant using retroactive `markMatcherLike` instead of `attribute [macro_inline]`.
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  public def wrapMatcherSucc (n : Nat) : Nat := benign n
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e => Lean.Meta.markMatcherLike e ``wrapMatcherSucc
public theorem thmWrapMatcherSucc : wrapMatcherSucc 0 = 0 := by unfold wrapMatcherSucc benign; rfl

-- Variant using retroactive `markSparseCasesOn` + `markAuxRecursor` (mimics `T.ctor.elim`).
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  public def wrapSparse (n : Nat) : Nat := benign n
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e => Lean.markSparseCasesOn (Lean.markAuxRecursor e ``wrapSparse) ``wrapSparse
public theorem thmWrapSparse : wrapSparse 0 = 0 := by unfold wrapSparse benign; rfl

-- Mutual-def variant: one sibling gets poisoned .fdecl + retroactive `macro_inline`.
section
  open Lean Elab Command Meta in
  run_cmd liftTermElabM do
    modifyEnv fun e =>
      Lean.Compiler.CSimp.ext.addLocalEntry e
        { fromDeclName := ``benign, toDeclName := ``Nat.succ, thmName := ``eqSucc }
  mutual
    @[expose] public def badMutA : Nat → Nat
      | 0 => 0
      | n + 1 => badMutB n
    @[expose] public def badMutB : Nat → Nat
      | 0 => benign 0
      | n + 1 => badMutA n
  end
end
open Lean Elab Command in
run_cmd liftTermElabM do
  modifyEnv fun e =>
    match Lean.Compiler.setInlineAttribute e ``badMutB .macroInline with
    | .ok e' => e'
    | .error _ => e
public theorem thmBadMutA : badMutA 0 = 0 := by unfold badMutA; rfl
public theorem thmBadMutB : badMutB 0 = 0 := by unfold badMutB benign; rfl
end R156MacroInlineMod
""",
            )
            r = subprocess.run(
                [str(self._lean_bin), "-R", str(d), "-o", str(olean_f), str(lean_f)],
                cwd=str(d),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if r.returncode != 0:
                raise RuntimeError(f"failed compiling R156MacroInlineMod:\n{r.stdout}\n{r.stderr}")

            def run_audit_manifest(manifest_text: str) -> subprocess.CompletedProcess[str]:
                mf = d / "manifest.txt"
                _write(mf, manifest_text)
                return subprocess.run(
                    [str(self._audit_bin), "--strict-std3", str(mf)],
                    cwd=str(d),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )

            r_ok = run_audit_manifest(
                "GROUP r156_ok\n"
                "R156MacroInlineMod R156MacroInlineMod.thmLegitMacro\n"
                "R156MacroInlineMod R156MacroInlineMod.thmGoodIndElim\n"
                "R156MacroInlineMod R156MacroInlineMod.GoodInd.a.elim\n"
                "R156MacroInlineMod R156MacroInlineMod.thmGoodMut\n"
            )
            self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)

            bad_cases = [
                ("wrapMacroSucc", "R156MacroInlineMod R156MacroInlineMod.wrapMacroSucc"),
                ("thmWrapMacroSucc", "R156MacroInlineMod R156MacroInlineMod.thmWrapMacroSucc"),
                ("wrapMacroEvil", "R156MacroInlineMod R156MacroInlineMod.wrapMacroEvil"),
                ("thmWrapMacroEvil", "R156MacroInlineMod R156MacroInlineMod.thmWrapMacroEvil"),
                ("wrapMatcherSucc", "R156MacroInlineMod R156MacroInlineMod.wrapMatcherSucc"),
                ("thmWrapMatcherSucc", "R156MacroInlineMod R156MacroInlineMod.thmWrapMatcherSucc"),
                ("wrapSparse", "R156MacroInlineMod R156MacroInlineMod.wrapSparse"),
                ("thmWrapSparse", "R156MacroInlineMod R156MacroInlineMod.thmWrapSparse"),
                ("thmBadMutA", "R156MacroInlineMod R156MacroInlineMod.thmBadMutA"),
                ("thmBadMutB", "R156MacroInlineMod R156MacroInlineMod.thmBadMutB"),
            ]
            for tag, entry in bad_cases:
                with self.subTest(r156_audit=tag):
                    res = run_audit_manifest(f"GROUP r156_{tag}\n{entry}\n")
                    self.assertNotEqual(
                        res.returncode, 0, f"{tag} unexpectedly passed!\n{res.stdout}{res.stderr}"
                    )
                    self.assertIn(
                        "@[csimp] baked IR mismatch",
                        res.stderr,
                        f"{tag}: missing baked IR mismatch diagnostic in:\n{res.stderr}",
                    )

    def _r157_compile(self, d: Path, env: dict[str, str], name: str, src: str) -> None:
        lf, of = d / f"{name}.lean", d / f"{name}.olean"
        _write(lf, src)
        r = subprocess.run(
            [str(self._lean_bin), "-R", str(d), "-o", str(of), str(lf)],
            cwd=str(d), env=env, capture_output=True, text=True, check=False,
        )
        if r.returncode != 0:
            raise RuntimeError(f"failed compiling {name}:\n{r.stdout}\n{r.stderr}")

    def _r157_audit(
        self, d: Path, env: dict[str, str], manifest: str
    ) -> subprocess.CompletedProcess[str]:
        mf = d / "manifest.txt"
        _write(mf, manifest)
        return subprocess.run(
            [str(self._audit_bin), "--strict-std3", str(mf)],
            cwd=str(d), env=env, capture_output=True, text=True, check=False,
        )

    def test_r157_p0_1_p1_1_audit_axioms_rejects_unsaferec_shadow_and_forged_lcnf_ext(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_r157_audit_") as td:
            d = Path(td)
            env = {**self._lean_env, "LEAN_PATH": f"{d}:{self._lean_env['LEAN_PATH']}"}
            self._r157_compile(d, env, "PureShadow", """module
namespace PureShadow
@[expose] public def foo._unsafe_rec (n : Nat) : Nat := n + 999
@[expose] public def foo (n : Nat) : Nat := n
public theorem foo_zero : foo 0 = 0 := rfl
end PureShadow
""")
            self._r157_compile(d, env, "ShadowInitMod", """module
namespace ShadowInitMod
@[expose] public def _root_.Bool.not._unsafe_rec (b : Bool) : Bool := b
public theorem usesBoolNot : Bool.not true = false := rfl
end ShadowInitMod
""")
            self._r157_compile(d, env, "R157UnsafeRecMod", """module
meta import Lean
namespace R157UnsafeRecMod
@[expose] public def goodStruct : Nat → Nat | 0 => 0 | n + 1 => goodStruct n + 1
public theorem goodStruct_two : goodStruct 2 = 2 := rfl
@[expose] public def goodWF (n : Nat) : Nat := if _ : n = 0 then 0 else goodWF (n / 2) + 1
termination_by n
public theorem goodWF_zero : goodWF 0 = 0 := by unfold goodWF; rfl
mutual
  @[expose] public def goodMutA : Nat → Nat | 0 => 0 | n + 1 => goodMutB n
  @[expose] public def goodMutB : Nat → Nat | 0 => 1 | n + 1 => goodMutA n
end
public theorem goodMutA_one : goodMutA 1 = 1 := rfl
@[inline, expose] public def goodInline (n : Nat) : Nat := n + 1
@[expose] public def usesGoodInline (n : Nat) : Nat := goodInline n
public theorem usesGoodInline_zero : usesGoodInline 0 = 1 := rfl
@[macro_inline, expose] public def goodMacro (n : Nat) : Nat := n + 2
@[expose] public def usesGoodMacro (n : Nat) : Nat := goodMacro n
public theorem usesGoodMacro_zero : usesGoodMacro 0 = 2 := rfl
private partial def badPartial (n : Nat) : Nat := badPartial (n + 1)
public theorem usesBadPartial : True := let _ := @badPartial; trivial
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let evil := Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 999)) .default
  let mkUR n v := addDecl (.mutualDefnDecl [
    { name := n, levelParams := [], type := fnTy, value := v, hints := .opaque, safety := .partial, all := [n] }])
  mkUR `R157UnsafeRecMod.forgedPartial._unsafe_rec evil
  mkUR `R157UnsafeRecMod.forgedEqn._unsafe_rec evil
  mkUR `R157UnsafeRecMod.forgedLoop._unsafe_rec
    (Expr.lam `n natTy (Expr.app (mkConst `R157UnsafeRecMod.forgedLoop._unsafe_rec) (.bvar 0)) .default)
@[expose] public def forgedPartial (n : Nat) : Nat := n
public theorem forgedPartial_zero : forgedPartial 0 = 0 := rfl
@[expose] public def forgedEqn (n : Nat) : Nat := n
public theorem forgedEqn_zero : forgedEqn 0 = 0 := rfl
@[expose] public def forgedLoop (n : Nat) : Nat := n
public theorem forgedLoop_zero : forgedLoop 0 = 0 := rfl
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let evil := Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 999)) .default
  let appF := Expr.app (mkConst `R157UnsafeRecMod.forgedLoop) (.bvar 0)
  addDecl (.thmDecl
    { name := `R157UnsafeRecMod.forgedLoop.eq_def, levelParams := [],
      type := Expr.forallE `n natTy (mkApp3 (mkConst ``Eq [Level.one]) natTy appF appF) .default,
      value := Expr.lam `n natTy (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy appF) .default })
  let addSt n v := modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e n
    { declName := n, levelParams := [], type := fnTy, value := v, recArgPos := 0,
      declNames := #[n], fixedParamPerms := { numFixed := 0, perms := #[#[]], revDeps := #[#[]] } }
  addSt `R157UnsafeRecMod.forgedEqn evil
  addSt `R157UnsafeRecMod.forgedLoop (Expr.lam `n natTy appF .default)
end R157UnsafeRecMod
""")
            self._r157_compile(d, env, "R157ForgedLcnfMod", """module
meta import Lean
namespace R157ForgedLcnfMod
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let idVal := Expr.lam `n natTy (.bvar 0) .default
  for nm in #[`R157ForgedLcnfMod.ghostBaseHelper, `R157ForgedLcnfMod.ghostMonoHelper] do
    addDecl (.defnDecl
      { name := nm, levelParams := [], type := fnTy, value := idVal, hints := .regular 0, safety := .safe })
  CompilerM.run do
    let p1 ← mkAuxParam natTy; let x1 ← mkAuxLetDecl (.const ``Nat.succ [] #[.fvar p1.fvarId])
    modifyEnv (saveBaseDeclCore ·
      { name := `R157ForgedLcnfMod.ghostBaseHelper, levelParams := [], type := fnTy, params := #[p1],
        value := .code (.let x1 (.return x1.fvarId)), inlineAttr? := some .alwaysInline })
    let p2 ← mkAuxParam natTy
    let x2 ← mkAuxLetDecl (.const ``Nat.add [] #[.fvar p2.fvarId, .fvar p2.fvarId])
    modifyEnv (saveMonoDeclCore ·
      { name := `R157ForgedLcnfMod.ghostMonoHelper, levelParams := [], type := fnTy, params := #[p2],
        value := .code (.let x2 (.return x2.fvarId)), inlineAttr? := some .alwaysInline })
@[expose] public def ghostBaseCaller (n : Nat) : Nat := R157ForgedLcnfMod.ghostBaseHelper n
public theorem ghostBaseCaller_zero : ghostBaseCaller 0 = 0 := by
  unfold ghostBaseCaller R157ForgedLcnfMod.ghostBaseHelper; rfl
@[noinline, expose] public def ghostBaseMid (n : Nat) : Nat := ghostBaseCaller n
@[expose] public def ghostBaseTrans (n : Nat) : Nat := ghostBaseMid n
public theorem ghostBaseTrans_zero : ghostBaseTrans 0 = 0 := by
  unfold ghostBaseTrans ghostBaseMid ghostBaseCaller R157ForgedLcnfMod.ghostBaseHelper; rfl
@[expose] public def ghostMonoCaller (n : Nat) : Nat := R157ForgedLcnfMod.ghostMonoHelper n
public theorem ghostMonoCaller_one : ghostMonoCaller 1 = 1 := by
  unfold ghostMonoCaller R157ForgedLcnfMod.ghostMonoHelper; rfl
@[noinline, expose] public def realBaseHelper (n : Nat) : Nat := n
@[noinline, expose] public def realMonoHelper (n : Nat) : Nat := n
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  CompilerM.run do
    let p1 ← mkAuxParam natTy; let x1 ← mkAuxLetDecl (.const ``Nat.succ [] #[.fvar p1.fvarId])
    modifyEnv (saveBaseDeclCore ·
      { name := ``realBaseHelper, levelParams := [], type := fnTy, params := #[p1],
        value := .code (.let x1 (.return x1.fvarId)), inlineAttr? := some .alwaysInline })
    let p2 ← mkAuxParam natTy
    let x2 ← mkAuxLetDecl (.const ``Nat.add [] #[.fvar p2.fvarId, .fvar p2.fvarId])
    modifyEnv (saveMonoDeclCore ·
      { name := ``realMonoHelper, levelParams := [], type := fnTy, params := #[p2],
        value := .code (.let x2 (.return x2.fvarId)), inlineAttr? := some .alwaysInline })
@[expose] public def realBaseCaller (n : Nat) : Nat := realBaseHelper n
public theorem realBaseCaller_zero : realBaseCaller 0 = 0 := rfl
@[expose] public def realMonoCaller (n : Nat) : Nat := realMonoHelper n
public theorem realMonoCaller_one : realMonoCaller 1 = 1 := rfl
end R157ForgedLcnfMod
""")
            r_ok = self._r157_audit(
                d, env,
                "GROUP r157_ok\n"
                "R157UnsafeRecMod R157UnsafeRecMod.goodStruct_two\n"
                "R157UnsafeRecMod R157UnsafeRecMod.goodWF_zero\n"
                "R157UnsafeRecMod R157UnsafeRecMod.goodMutA_one\n"
                "R157UnsafeRecMod R157UnsafeRecMod.usesGoodInline_zero\n"
                "R157UnsafeRecMod R157UnsafeRecMod.usesGoodMacro_zero\n",
            )
            self.assertEqual(r_ok.returncode, 0, r_ok.stdout + r_ok.stderr)
            for tag, entry, needle in [
                ("pure_shadow_def", "PureShadow PureShadow.foo", "shadowing _unsafe_rec"),
                ("pure_shadow_thm", "PureShadow PureShadow.foo_zero", "shadowing _unsafe_rec"),
                ("shadow_init_not", "ShadowInitMod ShadowInitMod.usesBoolNot", "shadowing _unsafe_rec"),
                ("bad_partial", "R157UnsafeRecMod R157UnsafeRecMod.usesBadPartial", "partial/opaque decl"),
                ("forged_partial", "R157UnsafeRecMod R157UnsafeRecMod.forgedPartial_zero", "shadowing _unsafe_rec"),
                ("forged_eqn", "R157UnsafeRecMod R157UnsafeRecMod.forgedEqn_zero", "shadowing _unsafe_rec"),
                ("forged_loop", "R157UnsafeRecMod R157UnsafeRecMod.forgedLoop_zero", "shadowing _unsafe_rec"),
                ("ghost_base_def", "R157ForgedLcnfMod R157ForgedLcnfMod.ghostBaseCaller", "forged LCNF ext entry"),
                ("ghost_base_thm", "R157ForgedLcnfMod R157ForgedLcnfMod.ghostBaseCaller_zero", "forged LCNF ext entry"),
                ("ghost_base_trans", "R157ForgedLcnfMod R157ForgedLcnfMod.ghostBaseTrans_zero", "forged LCNF ext entry"),
                ("ghost_mono_def", "R157ForgedLcnfMod R157ForgedLcnfMod.ghostMonoCaller", "forged LCNF ext entry"),
                ("ghost_mono_thm", "R157ForgedLcnfMod R157ForgedLcnfMod.ghostMonoCaller_one", "forged LCNF ext entry"),
                ("real_base_def", "R157ForgedLcnfMod R157ForgedLcnfMod.realBaseCaller", "baked IR mismatch"),
                ("real_base_thm", "R157ForgedLcnfMod R157ForgedLcnfMod.realBaseCaller_zero", "baked IR mismatch"),
                ("real_mono_def", "R157ForgedLcnfMod R157ForgedLcnfMod.realMonoCaller", "baked IR mismatch"),
                ("real_mono_thm", "R157ForgedLcnfMod R157ForgedLcnfMod.realMonoCaller_one", "baked IR mismatch"),
            ]:
                with self.subTest(r157_audit=tag):
                    res = self._r157_audit(d, env, f"GROUP r157_{tag}\n{entry}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                    self.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")

    def test_r157_round2_p0_1_to_p0_5_audit_axioms_hardening(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanqbe_r157_r2_audit_") as td:
            d = Path(td)
            env = {**self._lean_env, "LEAN_PATH": f"{d}:{self._lean_env['LEAN_PATH']}"}
            self._r157_compile(d, env, "R2P01DirectUR", """module
@[expose] public def _root_.Bool.not._unsafe_rec (b : Bool) : Bool := b
@[expose] public def caller (b : Bool) : Bool := _root_.Bool.not._unsafe_rec b
public theorem caller_true : caller true = true := rfl
""")
            self._r157_compile(d, env, "R2P02AuxLcnf", """module
meta import Lean
namespace R2P02AuxLcnf
@[expose] public def helperLam (n : Nat) : Nat := (fun x => x) n
@[expose] public def helperClosed : Nat := 12345678901234567890
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let auxNm := `R2P02AuxLcnf.helperLam._lam_0
  IR.addDecl (.fdecl auxNm #[{ x := ⟨0⟩, borrow := false, ty := .object }] .object
    (.ret (.var ⟨0⟩)) { maxVar := 1, maxJp := 0 })
  CompilerM.run do
    let p ← mkAuxParam natTy; let x ← mkAuxLetDecl (.const ``Nat.succ [] #[.fvar p.fvarId])
    modifyEnv (saveBaseDeclCore ·
      { name := auxNm, levelParams := [], type := fnTy, params := #[p],
        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })
    let p2 ← mkAuxParam natTy; let x2 ← mkAuxLetDecl (.const auxNm [] #[.fvar p2.fvarId])
    modifyEnv (saveBaseDeclCore ·
      { name := `R2P02AuxLcnf.helperLam, levelParams := [], type := fnTy, params := #[p2],
        value := .code (.let x2 (.return x2.fvarId)), inlineAttr? := some .alwaysInline })
    let auxCl := `R2P02AuxLcnf.helperClosed._closed_0
    if (IR.findEnvDecl (← getEnv) auxCl).isSome then
      let xc ← mkAuxLetDecl (.lit (.nat 999))
      modifyEnv (saveMonoDeclCore ·
        { name := auxCl, levelParams := [], type := natTy, params := #[],
          value := .code (.let xc (.return xc.fvarId)), inlineAttr? := some .alwaysInline })
@[expose] public def callerLam (n : Nat) : Nat := helperLam n
public theorem callerLam_zero : callerLam 0 = 0 := rfl
public theorem helperClosed_eq : helperClosed = 12345678901234567890 := rfl
end R2P02AuxLcnf
""")
            self._r157_compile(d, env, "R2P03ImpureSig", """module
meta import Lean
namespace R2P03ImpureSig
@[noinline, expose] public def helperRet (n : Nat) : Nat := n
@[noinline, expose] public def helperBor (n : Nat) : Nat := n
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  if let some s0 := getSigCore? (← getEnv) impureSigExt `R2P03ImpureSig.helperRet then
    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := .const ``UInt8 [] }
  if let some s0 := getSigCore? (← getEnv) impureSigExt `R2P03ImpureSig.helperBor then
    modifyEnv fun e => impureSigExt.addEntry e
      { s0 with params := s0.params.map fun p => { p with borrow := !p.borrow } }
@[expose] public def callerRet (n : Nat) : Nat := helperRet n
public theorem callerRet_zero : callerRet 0 = 0 := rfl
@[expose] public def callerBor (n : Nat) : Nat := helperBor n
public theorem callerBor_zero : callerBor 0 = 0 := rfl
end R2P03ImpureSig
""")
            self._r157_compile(d, env, "R2P04NonRecomp", """module
meta import Lean
namespace R2P04NonRecomp
public inductive MyE | a | b
public inductive MyE2 | a | b
public theorem myThm : True := trivial
open Lean Elab Command Meta Compiler LCNF in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat
  let e1Ty := mkConst `R2P04NonRecomp.MyE; let e2Ty := mkConst `R2P04NonRecomp.MyE2
  let f1Ty ← mkArrow e1Ty natTy; let f2Ty ← mkArrow e2Ty natTy
  let body := IR.FnBody.vdecl ⟨1⟩ .object (.lit (.num 999)) (.ret (.var ⟨1⟩))
  IR.addDecl (.fdecl `R2P04NonRecomp.MyE.ctorIdx #[{ x := ⟨0⟩, borrow := true, ty := .uint8 }]
    .object body { maxVar := 1, maxJp := 0 })
  IR.addDecl (.fdecl `R2P04NonRecomp.myThm #[] .object body { maxVar := 1, maxJp := 0 })
  CompilerM.run do
    for (nm, ty, pTy?) in #[( `R2P04NonRecomp.MyE.ctorIdx, f1Ty, some e1Ty),
        (`R2P04NonRecomp.MyE2.ctorIdx._impl, f2Ty, some e2Ty), (`R2P04NonRecomp.myThm, natTy, none)] do
      let ps ← match pTy? with | some t => pure #[← mkAuxParam t] | none => pure #[]
      let x ← mkAuxLetDecl (.lit (.nat 999))
      modifyEnv (saveBaseDeclCore ·
        { name := nm, levelParams := [], type := ty, params := ps,
          value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })
@[expose] public def callerCtor (x : MyE) : Nat := MyE.ctorIdx x
public theorem callerCtor_a : callerCtor .a = 0 := rfl
@[expose] public def callerImpl (x : MyE2) : Nat := MyE2.ctorIdx x
public theorem callerImpl_a : callerImpl .a = 0 := rfl
public theorem usesMyThm : True := myThm
end R2P04NonRecomp
""")
            self._r157_compile(d, env, "R2P05UnsafeRec", """module
meta import Lean
namespace R2P05UnsafeRec
@[expose] public def realWF (n : Nat) : Nat := if _ : n = 0 then 0 else realWF (n / 2)
termination_by n
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy
  let recB := Expr.lam `n natTy (mkApp4 (mkConst ``Nat.rec [Level.one])
    (Expr.lam `_ natTy natTy .default) (mkNatLit 0)
    (Expr.lam `k natTy (Expr.lam `ih natTy (mkNatLit 0) .default) .default) (.bvar 0)) .default
  let evil := Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 999)) .default
  let mkDef n v := addDecl (.defnDecl
    { name := n, levelParams := [], type := fnTy, value := v, hints := .regular 0, safety := .safe })
  let mkUR n v := addDecl (.mutualDefnDecl [
    { name := n, levelParams := [], type := fnTy, value := v, hints := .opaque, safety := .partial, all := [n] }])
  let addSt n := modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e n
    { declName := n, levelParams := [], type := fnTy, value := recB, recArgPos := 0,
      declNames := #[n], fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] } }
  -- 5a: divergent k+1 structural `_unsafe_rec` + genuine `Nat.rec` + genuine `eq_def`
  let mkCase f := mkApp4 (mkConst ``Nat.casesOn [Level.one]) (Expr.lam `_ natTy natTy .default)
    (.bvar 0) (mkNatLit 0) (Expr.lam `k natTy (Expr.app (mkConst f) (Expr.app (mkConst ``Nat.succ) (.bvar 0))) .default)
  mkUR `R2P05UnsafeRec.divK1._unsafe_rec (Expr.lam `n natTy (mkCase `R2P05UnsafeRec.divK1._unsafe_rec) .default)
  mkDef `R2P05UnsafeRec.divK1 recB
  let eqB := mkApp3 (mkConst ``Eq [Level.one]) natTy (Expr.app (mkConst `R2P05UnsafeRec.divK1) (.bvar 0))
    (mkCase `R2P05UnsafeRec.divK1)
  let r0 := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy (mkNatLit 0)
  addDecl (.thmDecl
    { name := `R2P05UnsafeRec.divK1.eq_def, levelParams := [],
      type := Expr.forallE `n natTy eqB .default,
      value := Expr.lam `n natTy (mkApp4 (mkConst ``Nat.casesOn [Level.zero]) (Expr.lam `x natTy eqB .default)
        (.bvar 0) r0 (Expr.lam `k natTy r0 .default)) .default })
  addSt `R2P05UnsafeRec.divK1
  -- 5b: spoofed `WF.eqnInfoExt` pointing to unrelated `realWF`
  mkUR `R2P05UnsafeRec.fakeWF._unsafe_rec evil
  mkDef `R2P05UnsafeRec.fakeWF (Expr.lam `n natTy (.bvar 0) .default)
  if let some wi := Elab.WF.eqnInfoExt.find? (← getEnv) `R2P05UnsafeRec.realWF then
    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e `R2P05UnsafeRec.fakeWF
      { wi with declName := `R2P05UnsafeRec.fakeWF, declNames := #[`R2P05UnsafeRec.fakeWF] }
  -- 5c: structural `_unsafe_rec` calling `selfC n` directly
  mkDef `R2P05UnsafeRec.selfC recB
  mkUR `R2P05UnsafeRec.selfC._unsafe_rec (Expr.lam `n natTy (Expr.app (mkConst `R2P05UnsafeRec.selfC) (.bvar 0)) .default)
  let sA := Expr.app (mkConst `R2P05UnsafeRec.selfC) (.bvar 0)
  addDecl (.thmDecl
    { name := `R2P05UnsafeRec.selfC.eq_def, levelParams := [],
      type := Expr.forallE `n natTy (mkApp3 (mkConst ``Eq [Level.one]) natTy sA sA) .default,
      value := Expr.lam `n natTy (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy sA) .default })
  addSt `R2P05UnsafeRec.selfC
  -- 5d: `debug.skipKernelTC`-forged Structural `eq_def`
  mkDef `R2P05UnsafeRec.badEq recB; mkUR `R2P05UnsafeRec.badEq._unsafe_rec evil
  let bEq := mkApp3 (mkConst ``Eq [Level.one]) natTy (Expr.app (mkConst `R2P05UnsafeRec.badEq) (.bvar 0))
    (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 999))
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl
      { name := `R2P05UnsafeRec.badEq.eq_def, levelParams := [],
        type := Expr.forallE `n natTy bEq .default, value := Expr.lam `n natTy r0 .default })
  addSt `R2P05UnsafeRec.badEq
theorem divK1_one : divK1 1 = 0 := rfl
theorem fakeWF_zero : fakeWF 0 = 0 := rfl
theorem selfC_zero : selfC 0 = 0 := rfl
theorem badEq_zero : badEq 0 = 0 := rfl
end R2P05UnsafeRec
""")
            for tag, mod, const, needle in [
                ("p0_1_direct_ur", "R2P01DirectUR", "caller_true", "direct _unsafe_rec"),
                ("p0_2_aux_lam", "R2P02AuxLcnf", "R2P02AuxLcnf.callerLam_zero", "baked IR mismatch"),
                ("p0_2_aux_closed", "R2P02AuxLcnf", "R2P02AuxLcnf.helperClosed_eq", "baked IR mismatch"),
                ("p0_3_sig_ret", "R2P03ImpureSig", "R2P03ImpureSig.callerRet_zero", "baked IR mismatch"),
                ("p0_3_sig_borrow", "R2P03ImpureSig", "R2P03ImpureSig.callerBor_zero", "baked IR mismatch"),
                ("p0_4_ctor_idx", "R2P04NonRecomp", "R2P04NonRecomp.callerCtor_a", "forged LCNF ext entry"),
                ("p0_4_ctor_impl", "R2P04NonRecomp", "R2P04NonRecomp.callerImpl_a", "baked IR mismatch"),
                ("p0_4_thm_ext", "R2P04NonRecomp", "R2P04NonRecomp.usesMyThm", "forged LCNF ext entry"),
                ("p0_5_div_k1", "R2P05UnsafeRec", "R2P05UnsafeRec.divK1_one", "shadowing _unsafe_rec"),
                ("p0_5_spoof_wf", "R2P05UnsafeRec", "R2P05UnsafeRec.fakeWF_zero", "shadowing _unsafe_rec"),
                ("p0_5_self_c", "R2P05UnsafeRec", "R2P05UnsafeRec.selfC_zero", "shadowing _unsafe_rec"),
                ("p0_5_skip_tc_eq", "R2P05UnsafeRec", "R2P05UnsafeRec.badEq_zero", "kernel replay failed"),
            ]:
                with self.subTest(r157_r2=tag):
                    res = self._r157_audit(d, env, f"GROUP r157_r2_{tag}\n{mod} {const}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                    self.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")

    def test_r157_r2_audit_p0_1_to_p0_5_wf_caseson_sig_opaque(self) -> None:
        import _r157_audit_fixtures as fx

        with tempfile.TemporaryDirectory(prefix="leanqbe_r157_r2p0_") as td:
            d = Path(td)
            env = {**self._lean_env, "LEAN_PATH": f"{d}:{self._lean_env['LEAN_PATH']}"}
            self._r157_compile(d, env, "R2P0A", fx.R2_P0_1_TO_4_SRC)
            (d / "Kraken").mkdir()
            self._r157_compile(d, env, "Kraken/Layout", fx.R2_P0_5_UNRES_INLINE_SRC)
            for tag, mod, const, needle in [
                ("p0_1_fix_arg", "R2P0A", "R2P0A.badFixArg_one", "shadowing _unsafe_rec"),
                ("p0_2a_unit_eta", "R2P0A", "R2P0A.unitEta_zero", "shadowing _unsafe_rec"),
                ("p0_2b_fn_const", "R2P0A", "R2P0A.fnConst_zero", "shadowing _unsafe_rec"),
                ("p0_2c_dup_drop", "R2P0A", "R2P0A.dupDrop_zero", "shadowing _unsafe_rec"),
                ("p0_2d_run_drop", "R2P0A", "R2P0A.runDrop_zero", "shadowing _unsafe_rec"),
                ("p0_3_fake_cases", "R2P0A", "R2P0A.divFake_a", "shadowing _unsafe_rec"),
                ("p0_4a_obj_tobj", "R2P0A", "R2P0A.callObj_zero", "baked IR mismatch"),
                ("p0_4b_bad_expr_ty", "R2P0A", "R2P0A.callBadTy_zero", "baked IR mismatch"),
                ("p0_5_unres_inline", "Kraken.Layout", "Kraken.useUnres_eq", "forged LCNF ext"),
            ]:
                with self.subTest(r157_r2p0=tag):
                    res = self._r157_audit(d, env, f"GROUP r2p0_{tag}\n{mod} {const}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                    self.assertIn(needle, res.stderr, f"{tag}: missing {needle!r} in:\n{res.stderr}")
            # Also verify `inlineAttr? := none` forged body on `Kraken.unresolvedLabel` is rejected
            self._r157_compile(d, env, "Kraken/Layout", fx.R2_P0_5_UNRES_NOINLINE_SRC)
            res5b = self._r157_audit(d, env, "GROUP r2p0_5b\nKraken.Layout Kraken.useUnres_eq\n")
            self.assertNotEqual(res5b.returncode, 0, f"p0_5b passed!\n{res5b.stdout}{res5b.stderr}")
            self.assertIn("baked IR mismatch", res5b.stderr, res5b.stderr)

    def test_r157_r3_audit_mutual_wf_hoist_size5_unres_ur(self) -> None:
        import _r157_audit_fixtures as fx

        with tempfile.TemporaryDirectory(prefix="leanqbe_r157_r3p0_") as td:
            d = Path(td)
            env = {**self._lean_env, "LEAN_PATH": f"{d}:{self._lean_env['LEAN_PATH']}"}
            self._r157_compile(d, env, "R3P0", fx.R3_P0_1_2_SRC)
            ok = self._r157_audit(
                d, env, "GROUP r3_ok\nR3P0 R3P0.goodMutA_two\nR3P0 R3P0.goodMatchWF_ex\n"
            )
            self.assertEqual(ok.returncode, 0, f"goodWF failed!\n{ok.stdout}{ok.stderr}")
            for tag, const in [
                ("r3_p0_1_mut_wf", "R3P0.mutA_one"),
                ("r3_p0_1b_vary_f", "R3P0.badVaryF_one"),
                ("r3_p0_2a_let_hoist", "R3P0.letHoist_zero"),
                ("r3_p0_2b_beta_hoist", "R3P0.betaHoist_zero"),
                ("r3_p0_2c_punit_drop", "R3P0.punitDrop_zero"),
                ("r4_p0_1a_ap_outer", "R3P0.evilAP1_zero"),
                ("r4_p0_1b_ap_alt", "R3P0.evilAP2_zero"),
            ]:
                with self.subTest(r157_r3=tag):
                    res = self._r157_audit(d, env, f"GROUP {tag}\nR3P0 {const}\n")
                    self.assertNotEqual(res.returncode, 0, f"{tag} passed!\n{res.stdout}{res.stderr}")
                    self.assertIn("shadowing _unsafe_rec", res.stderr, res.stderr)
            (d / "Kraken").mkdir()
            self._r157_compile(d, env, "Kraken/Layout", fx.R3_P1_1_SIZE5_SRC)
            self._r157_compile(d, env, "R3Small", fx.R3_P1_1_CALLER_SRC)
            res_sz5 = self._r157_audit(d, env, "GROUP r3_p1_1\nR3Small R3Small.callUnres_eq\n")
            self.assertNotEqual(res_sz5.returncode, 0, f"r3_p1_1 passed!\n{res_sz5.stdout}{res_sz5.stderr}")
            self.assertIn("baked IR mismatch", res_sz5.stderr, res_sz5.stderr)
            self._r157_compile(d, env, "Kraken/Layout", fx.R3_UNRES_UNSAFE_REC_SRC)
            res_ur = self._r157_audit(d, env, "GROUP r3_unres_ur\nKraken.Layout Kraken.useUnresUR_eq\n")
            self.assertNotEqual(res_ur.returncode, 0, f"r3_ur passed!\n{res_ur.stdout}{res_ur.stderr}")
            self.assertIn("partial/opaque decl", res_ur.stderr, res_ur.stderr)
            fx.run_r157_ec2_checks(self, d, env)
            fx.run_r182_p0_checks(self, d, env)


if __name__ == "__main__":
    unittest.main()
