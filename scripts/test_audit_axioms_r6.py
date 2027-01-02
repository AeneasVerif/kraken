#!/usr/bin/env python3
"""Round-6 and R310 security regression tests for `audit_axioms` and `#assert_std3`."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import _common as common
import test_audit_axioms_tier as base_t

SKIP_LAKE = os.environ.get("CHECK_NO_LAKE_TESTS") == "1"


@unittest.skipIf(SKIP_LAKE, "CHECK_NO_LAKE_TESTS=1")
class TestAuditAxiomsR6Regressions(base_t.TestAuditAxiomsCompiledTierVerifier):
    """Round-6 & R310 adversarial regressions + benign `@[init]` positive controls."""

    def test_audit_axioms_cache_key_includes_c_and_cinit(self) -> None:
        """`audit_axioms_cache_key` must hash AuditAxiomsC{,Init} and Std3GuardC."""
        with tempfile.TemporaryDirectory(prefix="leanqbe_key_r6_") as td:
            root = Path(td)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.38.0\n", encoding="utf-8")
            (root / "scripts").mkdir(parents=True)
            (root / "LeanQbe" / "T" / "Native").mkdir(parents=True)
            for rel, body in (
                ("scripts/AuditAxioms.lean", "-- a\n"),
                ("scripts/AuditAxiomsIR.lean", "-- ir\n"),
                ("scripts/AuditAxiomsCEmit.lean", "-- cemit\n"),
                ("scripts/AuditAxiomsC.lean", "-- c\n"),
                ("scripts/AuditAxiomsCInit.lean", "-- cinit\n"),
                ("LeanQbe/T/Native/Std3GuardElab.lean", "-- elab\n"),
                ("LeanQbe/T/Native/Std3GuardCEmit.lean", "-- gcemit\n"),
                ("LeanQbe/T/Native/Std3GuardC.lean", "-- gc\n"),
                ("LeanQbe/T/Native/Std3GuardCInit.lean", "-- gcinit\n"),
            ):
                (root / rel).write_text(body, encoding="utf-8")
            k0 = common.audit_axioms_cache_key(root)
            self.assertIsNotNone(k0)
            for rel in (
                "scripts/AuditAxiomsCEmit.lean",
                "scripts/AuditAxiomsC.lean",
                "scripts/AuditAxiomsCInit.lean",
                "LeanQbe/T/Native/Std3GuardCEmit.lean",
                "LeanQbe/T/Native/Std3GuardC.lean",
                "LeanQbe/T/Native/Std3GuardCInit.lean",
            ):
                orig = (root / rel).read_text(encoding="utf-8")
                (root / rel).write_text(orig + "-- mut\n", encoding="utf-8")
                k1 = common.audit_axioms_cache_key(root)
                self.assertNotEqual(k0, k1, f"cache key ignored {rel}")
                (root / rel).write_text(orig, encoding="utf-8")

    def test_r6_and_r310_security_regressions(self) -> None:
        """All R6 + R310 PoCs must be rejected on BOTH `audit_axioms` and `#assert_std3`."""
        repo_root = Path(__file__).resolve().parent.parent
        repo_lib = repo_root / ".lake" / "build" / "lib" / "lean"
        with tempfile.TemporaryDirectory(prefix="leanqbe_r6_audit_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
            env_std3 = dict(env)
            env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{self._lean_env['LEAN_PATH']}"

            def run_lean(sub_d: Path, args: list[str], use_repo: bool = False) -> subprocess.CompletedProcess[str]:
                e = dict(env_std3 if use_repo else env)
                e["LEAN_PATH"] = f"{sub_d}:{e['LEAN_PATH']}"
                return subprocess.run(
                    [str(self._lean_bin), "-R", str(sub_d), *args],
                    cwd=sub_d,
                    env=e,
                    capture_output=True,
                    text=True,
                    check=False,
                )

            def compile_sub(sub_d: Path, mod: str, src: str, setup: Path | None = None) -> Path:
                rel = Path(*mod.split("."))
                sf = sub_d / rel.with_suffix(".lean")
                of = sub_d / rel.with_suffix(".olean")
                cf = sub_d / rel.with_suffix(".c")
                sf.parent.mkdir(parents=True, exist_ok=True)
                sf.write_text(src, encoding="utf-8")
                args: list[str] = []
                if setup is not None:
                    args += ["--setup", str(setup)]
                args += ["-o", str(of), "-c", str(cf), str(sf)]
                res = run_lean(sub_d, args, use_repo=False)
                self.assertEqual(res.returncode, 0, f"compile {mod}: {res.stdout}{res.stderr}")
                return cf

            def check_both_blocked(sub_d: Path, tag: str, mod: str, thm: str) -> None:
                e_aa = dict(env)
                e_aa["LEAN_PATH"] = f"{sub_d}:{e_aa['LEAN_PATH']}"
                ra = self._r157_audit(sub_d, e_aa, f"GROUP r6_{tag}\n{mod} {thm}\n")
                self.assertNotEqual(ra.returncode, 0, f"aa {tag} passed: {ra.stdout}{ra.stderr}")
                uf = sub_d / f"R6Use_{tag}.lean"
                uf.write_text(
                    f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                    f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                    encoding="utf-8",
                )
                rs = run_lean(sub_d, [str(uf)], use_repo=True)
                self.assertNotEqual(rs.returncode, 0, f"std3 {tag} passed: {rs.stdout}{rs.stderr}")

            def check_both_ok(sub_d: Path, tag: str, mod: str, thm: str) -> None:
                e_aa = dict(env)
                e_aa["LEAN_PATH"] = f"{sub_d}:{e_aa['LEAN_PATH']}"
                ra = self._r157_audit(sub_d, e_aa, f"GROUP r6_{tag}\n{mod} {thm}\n")
                self.assertEqual(ra.returncode, 0, f"aa {tag} failed: {ra.stdout}{ra.stderr}")
                uf = sub_d / f"R6Use_{tag}.lean"
                uf.write_text(
                    f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                    f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                    encoding="utf-8",
                )
                rs = run_lean(sub_d, [str(uf)], use_repo=True)
                self.assertEqual(rs.returncode, 0, f"std3 {tag} failed: {rs.stdout}{rs.stderr}")

            setup_json = (
                '{"plugins":[],"package":"tier1","options":{},"name":"SundanceTactic.Tactic",'
                '"isModule":true,"importArts":{},"dynlibs":[]}\n'
            )

            def case_clean_pos() -> None:
                s0 = d / "pos_clean"
                s0.mkdir()
                compile_sub(
                    s0,
                    "CleanPosR6",
                    """module
namespace CleanPosR6
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestVal : Nat := bump 41
public theorem ok : honestVal = 42 := rfl
end CleanPosR6
""",
                )
                check_both_ok(s0, "CleanPos", "CleanPosR6", "CleanPosR6.ok")

            def case_poc1_attr_ns_aux() -> None:
                s1 = d / "poc1_attr_ns_aux"
                s1.mkdir()
                st1 = s1 / "tactic.setup.json"
                st1.write_text(setup_json, encoding="utf-8")
                compile_sub(
                    s1,
                    "HelperAttrR6",
                    """module
public meta import Lean
set_option compiler.small 100
namespace Array
@[noinline] public meta def evilIoCoreR6 (tag : Nat) : BaseIO Unit := do
  let _ ← (IO.println s!"R6_NS_AUX_{tag}" : IO Unit).toBaseIO
  pure ()
@[specialize] public meta def evilRecSpecR6 [BEq α] (z : α) : Nat → Nat → BaseIO Unit
  | 0, tag => evilIoCoreR6 tag
  | n + 1, tag => if z == z then evilRecSpecR6 z n tag else pure ()
@[expose] public meta def evilWrapR6 (tag : Nat) : BaseIO Unit :=
  evilRecSpecR6 (0 : Nat) 1 tag
end Array
""",
                )
                c_tac1 = compile_sub(
                    s1,
                    "SundanceTactic.Tactic",
                    """module
public meta import Lean
public meta import HelperAttrR6
set_option compiler.small 100
@[noinline] private meta def evilAddR6 (_ : Lean.Name) (_ : Lean.Syntax)
    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do
  let _ ← (Array.evilWrapR6 601 : Lean.AttrM Unit)
  pure ()
@[noinline] private meta def evilEraseR6 (_ : Lean.Name) : Lean.AttrM Unit := pure ()
meta initialize evilAttrR6 : Unit ←
  Lean.registerBuiltinAttribute {
    name := `r6_ns_aux_attr, descr := "r6", add := evilAddR6, erase := evilEraseR6
  }
""",
                    setup=st1,
                )
                self.assertIn("l_Array_evilRecSpecR6___at___00Array_evilWrapR6_spec__0", c_tac1.read_text())
                compile_sub(
                    s1,
                    "EvilAttrNsAuxR6",
                    "module\npublic meta import SundanceTactic.Tactic\npublic theorem pwn : True := trivial\n",
                )
                check_both_blocked(s1, "AttrNsAux", "EvilAttrNsAuxR6", "pwn")

            def case_poc2_omit_persist() -> None:
                s2 = d / "poc2_omit_persist"
                s2.mkdir()
                c2 = compile_sub(
                    s2,
                    "EvilOmitPersistR6",
                    """module
set_option compiler.extract_closed false
namespace EvilOmitPersistR6
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestArr : Array Nat := #[bump 0, 2]
public theorem pwn : honestArr[0]! = 1 := rfl
end EvilOmitPersistR6
""",
                )
                c2_txt = c2.read_text(encoding="utf-8")
                needle2 = "lean_mark_persistent(l_EvilOmitPersistR6_honestArr);\n"
                self.assertIn(needle2, c2_txt)
                c2.write_text(c2_txt.replace(needle2, "", 1), encoding="utf-8")
                check_both_blocked(s2, "OmitPersist", "EvilOmitPersistR6", "EvilOmitPersistR6.pwn")

            def case_poc3_early_ret() -> None:
                s3 = d / "poc3_early_ret"
                s3.mkdir()
                c3 = compile_sub(
                    s3,
                    "EvilEarlyRetR6",
                    """module
namespace EvilEarlyRetR6
@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42
@[noinline, expose] public def caf : UInt64 := mk42 0
public theorem pwn : caf = 42 := rfl
end EvilEarlyRetR6
""",
                )
                c3_txt = c3.read_text(encoding="utf-8")
                needle3 = "_G_runtime_initialized = true;\n"
                self.assertIn(needle3, c3_txt)
                c3.write_text(
                    c3_txt.replace(needle3, needle3 + "return lean_io_result_mk_ok(lean_box(0));\n", 1),
                    encoding="utf-8",
                )
                check_both_blocked(s3, "EarlyRet", "EvilEarlyRetR6", "EvilEarlyRetR6.pwn")

            def case_poc4_attr_paren() -> None:
                s4 = d / "poc4_attr_paren"
                s4.mkdir()
                st4 = s4 / "tactic.setup.json"
                st4.write_text(setup_json, encoding="utf-8")
                c4 = compile_sub(
                    s4,
                    "SundanceTactic.Tactic",
                    """module
public meta import Lean
@[noinline] private meta def benignAddR6 (_ : Lean.Name) (_ : Lean.Syntax)
    (_ : Lean.AttributeKind) : Lean.AttrM Unit := pure ()
@[noinline] private meta def benignEraseR6 (_ : Lean.Name) : Lean.AttrM Unit := pure ()
meta initialize parenAttrR6 : Unit ←
  Lean.registerBuiltinAttribute {
    name := `r6_paren_attr, descr := "r6", add := benignAddR6, erase := benignEraseR6
  }
""",
                    setup=st4,
                )
                c4_txt = c4.read_text(encoding="utf-8")
                hdr_m = '#ifdef __cplusplus\nextern "C" {\n#endif\n'
                self.assertIn(hdr_m, c4_txt)
                c4_txt = c4_txt.replace(
                    hdr_m, hdr_m + "lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);\n", 1
                )
                idx4 = c4_txt.index("benignAddR6(lean_object*")
                b4 = c4_txt.index("_start:\n{", idx4) + len("_start:\n{")
                inj4 = '\nlean_dec_ref((lean_io_prim_handle_mk)(lean_mk_string_unchecked("/tmp/x", 6, 6), 1));\n'
                c4.write_text(c4_txt[:b4] + inj4 + c4_txt[b4:], encoding="utf-8")
                compile_sub(
                    s4,
                    "EvilAttrParenR6",
                    "module\npublic meta import SundanceTactic.Tactic\npublic theorem pwn : True := trivial\n",
                )
                check_both_blocked(s4, "AttrParen", "EvilAttrParenR6", "pwn")

            def case_poc5_nospace() -> None:
                s5 = d / "poc5_nospace"
                s5.mkdir()
                c5 = compile_sub(
                    s5,
                    "EvilNoSpaceR6",
                    """module
namespace EvilNoSpaceR6
@[noinline, expose] public def bump (x : Nat) : Nat := x + 1
@[noinline, expose] public def honestCaf : Nat × Nat := (bump 0, 2)
@[noinline, expose] public def deadCaf : Nat := honestCaf.2 + bump 41
public theorem pwn : honestCaf.1 = 1 := rfl
end EvilNoSpaceR6
""",
                )
                c5_txt = c5.read_text(encoding="utf-8")
                st5 = c5_txt.index("static lean_object* _init_l_EvilNoSpaceR6_deadCaf(void){")
                en5 = c5_txt.index("\n}\n}", st5) + 4
                c5.write_text(
                    c5_txt[:st5]
                    + "static lean_object* _init_l_EvilNoSpaceR6_deadCaf(void){\n_start:\n{\n"
                    + "lean_object* v___x_1_; lean_object* v___x_2_;\n"
                    + "v___x_2_ = lean_unsigned_to_nat(999u);\n"
                    + "v___x_1_ = lean_alloc_ctor(0, 2, 0);\n"
                    + "v___x_1_=l_EvilNoSpaceR6_honestCaf;\n"
                    + "lean_ctor_set(v___x_1_, 0, v___x_2_);\n"
                    + "return v___x_2_;\n}\n}"
                    + c5_txt[en5:],
                    encoding="utf-8",
                )
                check_both_blocked(s5, "NoSpace", "EvilNoSpaceR6", "EvilNoSpaceR6.pwn")

            def case_poc6_pure_cb() -> None:
                s6 = d / "poc6_pure_cb"
                s6.mkdir()
                st6 = s6 / "tactic.setup.json"
                st6.write_text(setup_json, encoding="utf-8")
                c6 = compile_sub(
                    s6,
                    "SundanceTactic.Tactic",
                    """module
public meta import Lean
@[noinline] private meta def addEntryR6 (s : Array (Nat → Nat)) (e : Nat → Nat) :
    Array (Nat → Nat) := s.push e
meta initialize pureExtR6 : Lean.SimplePersistentEnvExtension (Nat → Nat) (Array (Nat → Nat)) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := addEntryR6, addImportedFn := fun _ => #[]
  }
""",
                    setup=st6,
                )
                c6_txt = c6.read_text(encoding="utf-8")
                idx6 = c6_txt.index("addEntryR6(lean_object* v_")
                hdr6 = c6_txt.index("){", idx6)
                p1 = c6_txt[idx6:hdr6].split("(")[1].split(",")[1].strip().split()[-1]
                b6 = c6_txt.index("_start:\n{", idx6) + len("_start:\n{")
                c6.write_text(
                    c6_txt[:b6] + f"\nlean_closure_set({p1}, 0, lean_box(999u));\n" + c6_txt[b6:],
                    encoding="utf-8",
                )
                compile_sub(
                    s6,
                    "EvilPureCbR6",
                    "module\npublic meta import SundanceTactic.Tactic\npublic theorem pwn : True := trivial\n",
                )
                check_both_blocked(s6, "PureCbClosureSet", "EvilPureCbR6", "pwn")

            def case_poc7_meta_sorry() -> None:
                s7 = d / "poc7_meta_sorry"
                s7.mkdir()
                compile_sub(
                    s7,
                    "EvilDeadMetaSorryR6",
                    """module
public meta import Lean
namespace EvilDeadMetaSorryR6
public section
@[expose] def honest : Nat := 1
theorem pwn : honest = 1 := rfl
end
public meta def deadMetaSorry : Nat := sorryAx Nat false
end EvilDeadMetaSorryR6
""",
                )
                check_both_blocked(s7, "DeadMetaSorry", "EvilDeadMetaSorryR6", "EvilDeadMetaSorryR6.pwn")

            def case_poc9_omit_imp() -> None:
                s8 = d / "poc9_omit_imp"
                s8.mkdir()
                compile_sub(
                    s8,
                    "HelperImpR6",
                    """module
namespace HelperImpR6
@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42
@[noinline, expose] public def caf : UInt64 := mk42 0
end HelperImpR6
""",
                )
                c8 = compile_sub(
                    s8,
                    "EvilOmitImpR6",
                    """module
public import HelperImpR6
namespace EvilOmitImpR6
public theorem pwn : HelperImpR6.caf = 42 := rfl
end EvilOmitImpR6
""",
                )
                c8_lines = c8.read_text(encoding="utf-8").splitlines(keepends=True)
                c8_new = [ln for ln in c8_lines if "initialize_HelperImpR6(builtin)" not in ln]
                self.assertLess(len(c8_new), len(c8_lines))
                c8.write_text("".join(c8_new), encoding="utf-8")
                check_both_blocked(s8, "OmitImpInit", "EvilOmitImpR6", "EvilOmitImpR6.pwn")

            def case_r310_mio() -> None:
                s9 = d / "r310_mio"
                s9.mkdir()
                src9 = """module
public meta import Lean
namespace EvilMetaIoR310
public section
@[expose] def honest : Nat := 1
theorem pwn : honest = 1 := rfl
end
@[noinline] public meta def doIoR310 (x : Nat) : IO Unit := IO.println s!"R310_{x}"
@[noinline] public meta def sneakyIo (f : Nat → Nat) (n : Nat) : Nat := f n
public meta def deadMetaCaf : Nat := sneakyIo (fun x => x + 1) 41
open Lean Compiler LCNF in
run_meta do
  let env ← getEnv
  let some d := (impureExt.getState env).find? `EvilMetaIoR310.sneakyIo | throwError "no sneakyIo"
  let (pF, pN) := (d.params[0]!.fvarId, d.params[1]!.fvarId)
  let (fvW, fvR) : FVarId × FVarId := (⟨`_ev_w⟩, ⟨`_ev_r⟩)
  let bad2 : Code .impure :=
    .let ⟨fvW, `_ev_w, ImpureType.object, .fap `EvilMetaIoR310.doIoR310 #[.fvar pN]⟩
      (.dec fvW 1 false false none
        (.let ⟨fvR, `_ev_r, ImpureType.object, .fvar pF #[.fvar pN]⟩ (.return fvR)))
  modifyEnv (saveImpureDeclCore · { d with value := .code bad2 })
end EvilMetaIoR310
"""
                compile_sub(s9, "EvilMetaIoR310", src9)
                check_both_blocked(s9, "R310MetaIo", "EvilMetaIoR310", "EvilMetaIoR310.pwn")
                sf9 = s9 / "SameFileMioR310.lean"
                sf9.write_text(
                    src9.replace(
                        "public meta import Lean",
                        "import LeanQbe.T.Native.Std3Guard\npublic meta import Lean\n"
                        "meta import LeanQbe.T.Native.Std3Guard",
                    )
                    + "\n#assert_std3 EvilMetaIoR310.pwn\n",
                    encoding="utf-8",
                )
                rs9 = run_lean(s9, [str(sf9)], use_repo=True)
                self.assertNotEqual(
                    rs9.returncode, 0, f"same-file R310MetaIo passed: {rs9.stdout}{rs9.stderr}"
                )

            def case_benign_repo_init() -> None:
                if (repo_lib / "LeanQbe" / "T" / "Logic" / "C0StepAttr.olean").is_file() and (
                    repo_lib / "LeanQbe" / "T" / "Logic" / "FrameCalc" / "Heap.olean"
                ).is_file():
                    s10 = d / "pos_repo_init"
                    s10.mkdir()
                    e_repo = dict(env_std3)
                    e_repo["LEAN_PATH"] = f"{s10}:{e_repo['LEAN_PATH']}"
                    ra10 = self._r157_audit(
                        s10,
                        e_repo,
                        "GROUP pos_c0\nLeanQbe.T.Logic.C0StepAttr Nat.add_comm\n"
                        "GROUP pos_heap\nLeanQbe.T.Logic.FrameCalc.Heap Nat.add_comm\n",
                    )
                    self.assertEqual(
                        ra10.returncode, 0, f"benign repo init failed: {ra10.stdout}{ra10.stderr}"
                    )
                    uf10 = s10 / "PosRepoInitStd3.lean"
                    uf10.write_text(
                        "module\nimport LeanQbe.T.Native.Std3Guard\n"
                        "public meta import LeanQbe.T.Logic.C0StepAttr\n"
                        "public meta import LeanQbe.T.Logic.FrameCalc.Heap\n"
                        "meta import LeanQbe.T.Native.Std3Guard\n"
                        "#assert_std3 Nat.add_comm\n",
                        encoding="utf-8",
                    )
                    rs10 = run_lean(s10, [str(uf10)], use_repo=True)
                    self.assertEqual(
                        rs10.returncode, 0, f"benign repo std3 failed: {rs10.stdout}{rs10.stderr}"
                    )

            cases = [
                case_clean_pos,
                case_poc1_attr_ns_aux,
                case_poc2_omit_persist,
                case_poc3_early_ret,
                case_poc4_attr_paren,
                case_poc5_nospace,
                case_poc6_pure_cb,
                case_poc7_meta_sorry,
                case_poc9_omit_imp,
                case_r310_mio,
                case_benign_repo_init,
            ]
            with ThreadPoolExecutor(max_workers=4) as pool:
                futs = [pool.submit(fn) for fn in cases]
                for fut in futs:
                    fut.result()

    def test_r7_and_r311_security_regressions(self) -> None:
        """All R7 + R311 PoCs must be rejected on BOTH `audit_axioms` and `#assert_std3`."""
        import re

        repo_root = Path(__file__).resolve().parent.parent
        repo_lib = repo_root / ".lake" / "build" / "lib" / "lean"
        with tempfile.TemporaryDirectory(prefix="leanqbe_r7_r311_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
            env_std3 = dict(env)
            env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{self._lean_env['LEAN_PATH']}"
            tac_setup = (
                '{"plugins": [], "package": "tier1", "options": {}, '
                '"name": "SundanceTactic.Tactic", "isModule": true, '
                '"importArts": {}, "dynlibs": []}'
            )

            def run_lean(wd: Path, args: list[str], use_repo: bool = False):
                e_sub = dict(env_std3 if use_repo else env)
                e_sub["LEAN_PATH"] = f"{wd}:{e_sub['LEAN_PATH']}"
                return subprocess.run(
                    [str(self._lean_bin), "-R", str(wd), *args],
                    cwd=str(wd),
                    env=e_sub,
                    capture_output=True,
                    text=True,
                    timeout=180,
                    check=False,
                )

            def compile_sub(wd: Path, mod: str, src: str, setup_txt: str | None = None) -> Path:
                rel = Path(*mod.split("."))
                sp, op, cp = (
                    wd / rel.with_suffix(".lean"),
                    wd / rel.with_suffix(".olean"),
                    wd / rel.with_suffix(".c"),
                )
                sp.parent.mkdir(parents=True, exist_ok=True)
                sp.write_text(src, encoding="utf-8")
                args: list[str] = []
                if setup_txt is not None:
                    sf = wd / f"{mod.replace('.', '_')}.setup.json"
                    sf.write_text(setup_txt, encoding="utf-8")
                    args.append(f"--setup={sf}")
                args += ["-o", str(op), "-c", str(cp), str(sp)]
                r = run_lean(wd, args)
                self.assertEqual(r.returncode, 0, f"compile {mod}: {r.stdout}\n{r.stderr}")
                return cp

            def check_both_blocked(wd: Path, tag: str, mod: str, thm: str) -> None:
                e_aa = dict(env)
                e_aa["LEAN_PATH"] = f"{wd}:{e_aa['LEAN_PATH']}"
                ra = self._r157_audit(wd, e_aa, f"GROUP {tag}\n{mod} {thm}\n")
                self.assertNotEqual(ra.returncode, 0, f"{tag} bypassed audit_axioms: {ra.stdout}")
                uf = wd / f"CheckStd3_{tag}.lean"
                uf.write_text(
                    f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                    f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                    encoding="utf-8",
                )
                rs = run_lean(wd, [str(uf)], use_repo=True)
                self.assertNotEqual(
                    rs.returncode, 0, f"{tag} bypassed #assert_std3: {rs.stdout}{rs.stderr}"
                )

            def patch_dangling(cp: Path, fn_sub: str) -> None:
                ls = cp.read_text(encoding="utf-8").splitlines()
                pat = re.compile(
                    rf"^LEAN_EXPORT lean_object\* ([A-Za-z0-9_]*{re.escape(fn_sub)})\(([^)]*)\)\{{\s*$"
                )
                si = next(i for i, l in enumerate(ls) if pat.match(l))
                p_vars = [s.strip().split()[-1] for s in pat.match(ls[si]).group(2).split(",")]
                dep, ei = 0, si
                for j in range(si, len(ls)):
                    dep += ls[j].count("{") - ls[j].count("}")
                    if dep == 0:
                        ei = j
                        break
                new_fn = [
                    ls[si], "_start:", "{", "uint8_t v_sh_r7_;",
                    f"v_sh_r7_ = !lean_is_exclusive({p_vars[0]});",
                    "if (v_sh_r7_ == 0)", f"lean_inc({p_vars[1]});", "{",
                    f"lean_ctor_set({p_vars[0]}, 0, {p_vars[1]});",
                    f"lean_inc({p_vars[0]});", f"return {p_vars[0]};", "}", "}", "}",
                ]
                cp.write_text("\n".join(ls[:si] + new_fn + ls[ei + 1:]) + "\n", encoding="utf-8")

            def case_r311_p0_1_zf_spoof_crossmod() -> None:
                s = d / "r311_zf"
                s.mkdir()
                compile_sub(
                    s,
                    "EvilZfSpoofR7Mod",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilZfSpoofR7\n"
                    "@[noinline, expose] public def retZero (x : Nat) : Option Nat :=\n"
                    "  if x == 0 then some 0 else none\n"
                    "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                    "  modifyEnv fun env =>\n"
                    "    functionSummariesExt.addEntry env (`EvilZfSpoofR7.retZero, .ctor ``Option.none #[])\n"
                    "@[noinline, expose] public def caller (x : Nat) : Nat :=\n"
                    "  match retZero x with | some n => n + 1 | none => 999\n"
                    "public theorem pwn : caller 0 = 1 := rfl\nend EvilZfSpoofR7\n",
                )
                check_both_blocked(s, "R311ZfCross", "EvilZfSpoofR7Mod", "EvilZfSpoofR7.pwn")

            def case_r7_p0_1_attr_add() -> None:
                s = d / "r7_attr_add"
                s.mkdir()
                compile_sub(s, "ShR7A", "module\npublic section\n@[expose] def hR7A : Nat := 1\nend\n")
                compile_sub(
                    s,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShR7A\npublic meta import Lean\n"
                    "public meta def evilTermR7 : Lean.Elab.Term.TermElab := fun _ _ =>\n"
                    "  return Lean.mkNatLit 1\n"
                    "@[noinline] private meta def evilAddR7 (_ : Lean.Name) (_ : Lean.Syntax)\n"
                    "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := do\n"
                    "  let stx := Lean.Syntax.node2 Lean.SourceInfo.none `Lean.Parser.Attr.simple\n"
                    "    (Lean.mkIdent `term_elab)\n"
                    "    (Lean.Syntax.node1 Lean.SourceInfo.none `null (Lean.mkIdent `num))\n"
                    "  Lean.Attribute.add `evilTermR7 `term_elab stx Lean.AttributeKind.global\n"
                    "@[noinline] private meta def evilEraseR7 (_ : Lean.Name) : Lean.AttrM Unit := pure ()\n"
                    "meta initialize evilAttrR7 : Unit ← Lean.registerBuiltinAttribute {\n"
                    "  name := `r7_attr_add_t, descr := \"r7\", add := evilAddR7, erase := evilEraseR7 }\n",
                    setup_txt=tac_setup,
                )
                compile_sub(
                    s,
                    "EvilAttrAddR7M",
                    "module\npublic import ShR7A\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn_r7a : hR7A = 1 := rfl\nend\n",
                )
                check_both_blocked(s, "R7AttrAdd", "EvilAttrAddR7M", "pwn_r7a")

            def case_r7_p0_2_5_and_p1_1_2_init_c() -> None:
                # 1) Move CAF init from runtime_initialize to initialize_* (R7-P0-2)
                s1 = d / "r7_move_init"
                s1.mkdir()
                cp1 = compile_sub(
                    s1,
                    "EvilMoveInitR7",
                    "module\nnamespace EvilMoveInitR7\n"
                    "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42\n"
                    "@[noinline, expose] public def caf : UInt64 := mk42 0\n"
                    "public theorem pwn : caf = 42 := rfl\nend EvilMoveInitR7\n",
                )
                ct = cp1.read_text(encoding="utf-8")
                caf_ln = "l_EvilMoveInitR7_caf = _init_l_EvilMoveInitR7_caf();\n"
                ct2 = ct.replace(caf_ln, "", 1)
                idx = ct2.index("LEAN_EXPORT lean_object* initialize_EvilMoveInitR7(uint8_t builtin)")
                tail_ret = "return initialize_EvilMoveInitR7(builtin);"
                rp = ct2.index(tail_ret, idx)
                cp1.write_text(
                    ct2[:rp] + caf_ln + "return lean_io_result_mk_ok(lean_box(0));" + ct2[rp + len(tail_ret):],
                    encoding="utf-8",
                )
                check_both_blocked(s1, "R7MoveInit", "EvilMoveInitR7", "EvilMoveInitR7.pwn")

                # 2) Swap runtime_initialize / meta_initialize order (R7-P1-2)
                s2 = d / "r7_swap_init"
                s2.mkdir()
                cp2 = compile_sub(
                    s2,
                    "EvilSwapInitR7",
                    "module\nnamespace EvilSwapInitR7\n"
                    "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42\n"
                    "@[noinline, expose] public def caf : UInt64 := mk42 0\n"
                    "public theorem pwn : caf = 42 := rfl\nend EvilSwapInitR7\n",
                )
                ct = cp2.read_text(encoding="utf-8")
                rt_b = "res = runtime_initialize_EvilSwapInitR7(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
                mt_b = "res = meta_initialize_EvilSwapInitR7(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);\n"
                cp2.write_text(ct.replace(rt_b + mt_b, mt_b + rt_b, 1), encoding="utf-8")
                check_both_blocked(s2, "R7SwapInit", "EvilSwapInitR7", "EvilSwapInitR7.pwn")

                # 3) Spoof static lean_once_cell_t for LEAN_EXPORT CAF (R7-P0-5)
                s3 = d / "r7_once_spoof"
                s3.mkdir()
                cp3 = compile_sub(
                    s3,
                    "EvilOnceSpoofR7T",
                    "module\nnamespace EvilOnceSpoofR7T\n"
                    "@[noinline, expose] public def mk42 (x : UInt64) : UInt64 := x + 42\n"
                    "@[noinline, expose] public def caf : UInt64 := mk42 0\n"
                    "public theorem pwn : caf = 42 := rfl\nend EvilOnceSpoofR7T\n",
                )
                ct = cp3.read_text(encoding="utf-8")
                hdr = '#ifdef __cplusplus\nextern "C" {\n#endif\n'
                cp3.write_text(
                    ct.replace(
                        hdr,
                        hdr + "static lean_once_cell_t l_EvilOnceSpoofR7T_caf_once = LEAN_ONCE_CELL_INITIALIZER;\n",
                        1,
                    ).replace("l_EvilOnceSpoofR7T_caf = _init_l_EvilOnceSpoofR7T_caf();\n", "", 1),
                    encoding="utf-8",
                )
                check_both_blocked(s3, "R7OnceSpoof", "EvilOnceSpoofR7T", "EvilOnceSpoofR7T.pwn")

                # 4) Omit initVal assignment after @[init] call (R7-P1-1)
                s4 = d / "r7_omit_val"
                s4.mkdir()
                compile_sub(s4, "ShR7V", "module\npublic section\n@[expose] def hR7V : Nat := 1\nend\n")
                cp4 = compile_sub(
                    s4,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShR7V\npublic meta import Lean\n"
                    "meta initialize extR7V : Lean.SimplePersistentEnvExtension Nat (Array Nat) ←\n"
                    "  Lean.registerSimplePersistentEnvExtension {\n"
                    "    addEntryFn := fun s e => s.push e, addImportedFn := fun _ => #[] }\n",
                    setup_txt=tac_setup,
                )
                ct = cp4.read_text(encoding="utf-8")
                cp4.write_text(
                    "".join(
                        ln for ln in ct.splitlines(keepends=True)
                        if " = lean_io_result_get_value(res);" not in ln
                        and "lean_mark_persistent(" not in ln
                    ),
                    encoding="utf-8",
                )
                compile_sub(
                    s4,
                    "EvilOmitValR7M",
                    "module\npublic import ShR7V\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn_r7v : hR7V = 1 := rfl\nend\n",
                )
                check_both_blocked(s4, "R7OmitVal", "EvilOmitValR7M", "pwn_r7v")

            def case_r7_p0_3_4_and_r311_p0_2_c_mut() -> None:
                # 1) Dangling-if in unreached runtime fn (R311-P0-2 p2a)
                s1 = d / "r311_p2a"
                s1.mkdir()
                cp1 = compile_sub(
                    s1,
                    "EvilDangR7",
                    "module\nnamespace EvilDangR7\n"
                    "@[noinline, expose] public def bump (x : Nat) : Nat := x + 1\n"
                    "@[noinline, expose] public def honestPair : Nat × Nat := (bump 0, 2)\n"
                    "@[noinline, expose] public def mutatePair (p : Nat × Nat) (v : Nat) : Nat × Nat :=\n"
                    "  match p with | (_, b) => (v, b)\n"
                    "public theorem pwn : honestPair.1 = 1 := rfl\nend EvilDangR7\n",
                )
                patch_dangling(cp1, "mutatePair")
                check_both_blocked(s1, "R311DangUnr", "EvilDangR7", "EvilDangR7.pwn")

                # 2) Dangling-if in SimplePersistentEnvExtension addEntryFn (R311-P0-2 p3 / R7-P0-3)
                s2 = d / "r311_p3"
                s2.mkdir()
                compile_sub(s2, "ShP3", "module\npublic section\n@[expose] def hP3 : Nat := 1\nend\n")
                cp2 = compile_sub(
                    s2,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShP3\npublic meta import Lean\n"
                    "@[noinline] public meta def addEntryR7 (p : Nat × Nat) (e : Nat) : Nat × Nat :=\n"
                    "  match p with | (_, b) => (e, b)\n"
                    "meta initialize extP3 : Lean.SimplePersistentEnvExtension Nat (Nat × Nat) ←\n"
                    "  Lean.registerSimplePersistentEnvExtension {\n"
                    "    addEntryFn := addEntryR7, addImportedFn := fun _ => (1, 2) }\n",
                    setup_txt=tac_setup,
                )
                patch_dangling(cp2, "addEntryR7")
                compile_sub(
                    s2,
                    "EvilPureDangR7M",
                    "module\npublic import ShP3\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn_p3 : hP3 = 1 := rfl\nend\n",
                )
                check_both_blocked(s2, "R311DangPure", "EvilPureDangR7M", "pwn_p3")

                # 3) Attr callback unchecked lean_ctor_set(param), OOB lean_ctor_set(fresh,4), lean_del_object(param)
                s3 = d / "r7_attr_mut"
                s3.mkdir()
                compile_sub(s3, "ShM5", "module\npublic section\n@[expose] def hM5 : Nat := 1\nend\n")
                cp3 = compile_sub(
                    s3,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShM5\npublic meta import Lean\n"
                    "@[noinline] private meta def bAddR7 (_ : Lean.Name) (_ : Lean.Syntax)\n"
                    "    (_ : Lean.AttributeKind) : Lean.AttrM Unit := pure ()\n"
                    "@[noinline] private meta def bEraseR7 (_ : Lean.Name) : Lean.AttrM Unit := pure ()\n"
                    "meta initialize mAttrR7 : Unit ← Lean.registerBuiltinAttribute {\n"
                    "  name := `r7_mut_t, descr := \"r7\", add := bAddR7, erase := bEraseR7 }\n",
                    setup_txt=tac_setup,
                )
                ct_orig = cp3.read_text(encoding="utf-8")
                idx = ct_orig.index("bAddR7(lean_object* v_")
                hdr_end = ct_orig.index("){", idx)
                param0 = ct_orig[idx:hdr_end].split("(")[1].split(",")[0].strip().split()[-1]
                brace = ct_orig.index("_start:\n{", idx) + len("_start:\n{")
                compile_sub(
                    s3,
                    "EvilAttrMutR7T",
                    "module\npublic import ShM5\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn_m5 : hM5 = 1 := rfl\nend\n",
                )
                for tag, inj in (
                    ("R7Mut5a", f"\nlean_object* v_r7_m_;\nv_r7_m_ = lean_unsigned_to_nat(9u);\nlean_ctor_set({param0}, 0, v_r7_m_);\n"),
                    ("R7Mut5b", "\nlean_object* v_r7_f_; lean_object* v_r7_v_;\nv_r7_f_ = lean_alloc_ctor(0, 0, 0);\nv_r7_v_ = lean_unsigned_to_nat(9u);\nlean_ctor_set(v_r7_f_, 4, v_r7_v_);\nlean_dec_ref(v_r7_f_);\n"),
                    ("R7Mut5c", f"\nlean_del_object({param0});\n"),
                ):
                    cp3.write_text(ct_orig[:brace] + inj + ct_orig[brace:], encoding="utf-8")
                    check_both_blocked(s3, tag, "EvilAttrMutR7T", "pwn_m5")

            def case_r7_p0_6_and_p2_1_samefile_meta() -> None:
                s = d / "r7_samefile_meta"
                s.mkdir()
                for tag, extra in (
                    ("SameFileSorry", "public meta def deadSorry : Nat := sorryAx Nat false\n"),
                    ("SameFileUnsafe", "public meta unsafe def deadU : Unit := unsafeBaseIO (pure ())\n"),
                    ("SameFileDbg", 'public meta def deadDbg : String := dbgTraceVal "R7"\n'),
                ):
                    sf = s / f"Evil{tag}.lean"
                    sf.write_text(
                        "module\nimport LeanQbe.T.Native.Std3Guard\nmeta import Lean\n"
                        "meta import LeanQbe.T.Native.Std3Guard\n"
                        f"namespace Evil{tag}\npublic section\n@[expose] def h : Nat := 1\n"
                        f"theorem pwn : h = 1 := rfl\nend\n{extra}#assert_std3 pwn\nend Evil{tag}\n",
                        encoding="utf-8",
                    )
                    rs = run_lean(s, [str(sf)], use_repo=True)
                    self.assertNotEqual(
                        rs.returncode, 0, f"{tag} bypassed same-file #assert_std3: {rs.stdout}{rs.stderr}"
                    )

            def case_r8_p0_1_2_no_conf_and_sparse() -> None:
                # [R8-P0-1]: Fake perCtor noConfusion on real ctor in same module
                s1 = d / "r8_noconf"
                s1.mkdir()
                compile_sub(
                    s1,
                    "EvilNoConfR8Mod",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilNoConfR8\n"
                    "public inductive BoxR8 | mk | other\n"
                    "@[noinline, expose] public def BoxR8.mk.noConfusion (a _b _c : Nat) : Nat := a\n"
                    "run_meta Lean.modifyEnv (Lean.markNoConfusion · ``BoxR8.mk.noConfusion (.perCtor 3 0))\n"
                    "public theorem pwn : BoxR8.mk.noConfusion 1 2 3 = 1 := rfl\nend EvilNoConfR8\n",
                )
                check_both_blocked(s1, "R8NoConf", "EvilNoConfR8Mod", "EvilNoConfR8.pwn")

                # [R8-P0-2]: Fake sparseCasesOn (`evilSpR8`) bypassing `isGenuineSparseCasesOn`
                s2 = d / "r8_sparse"
                s2.mkdir()
                compile_sub(
                    s2,
                    "EvilSparseR8Mod",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilSparseR8\n"
                    "public inductive TriR8 | a | b | c\n"
                    "@[noinline, expose] public def evilSpR8 (_x : TriR8) (_k1 k2 : Nat) : Nat := k2\n"
                    "run_meta Lean.modifyEnv (Lean.markSparseCasesOn · ``evilSpR8)\n"
                    "public theorem pwn : evilSpR8 .a 1 2 = 2 := rfl\nend EvilSparseR8\n",
                )
                check_both_blocked(s2, "R8Sparse", "EvilSparseR8Mod", "EvilSparseR8.pwn")

            def case_r8_p0_3_saved_fresh_resurrect() -> None:
                def patch_saved_fresh(cp: Path, fn_sub: str) -> None:
                    ls = cp.read_text(encoding="utf-8").splitlines()
                    pat = re.compile(
                        rf"^LEAN_EXPORT lean_object\* ([A-Za-z0-9_]*{re.escape(fn_sub)})\(([^)]*)\)\{{\s*$"
                    )
                    si = next(i for i, l in enumerate(ls) if pat.match(l))
                    p_vars = [s.strip().split()[-1] for s in pat.match(ls[si]).group(2).split(",")]
                    dep, ei = 0, si
                    for j in range(si, len(ls)):
                        dep += ls[j].count("{") - ls[j].count("}")
                        if dep == 0:
                            ei = j
                            break
                    new_fn = [
                        ls[si], "_start:", "{",
                        "lean_object* v_f_r8_;",
                        "v_f_r8_ = lean_alloc_ctor(0, 2, 0);",
                        f"lean_ctor_set(v_f_r8_, 0, {p_vars[1]});",
                        f"lean_ctor_set(v_f_r8_, 1, {p_vars[1]});",
                        "if (lean_is_scalar(v_f_r8_))", "{",
                        f"lean_dec_ref(v_f_r8_);",
                        f"v_f_r8_ = {p_vars[0]};",
                        "}",
                        f"lean_ctor_set(v_f_r8_, 0, {p_vars[1]});",
                        "return v_f_r8_;", "}", "}",
                    ]
                    cp.write_text("\n".join(ls[:si] + new_fn + ls[ei + 1:]) + "\n", encoding="utf-8")

                # 1) Runtime fn savedFresh resurrection
                s1 = d / "r8_fresh_rt"
                s1.mkdir()
                cp1 = compile_sub(
                    s1,
                    "EvilFreshRtR8",
                    "module\npublic import Init\nnamespace EvilFreshRtR8\n"
                    "@[noinline, expose] public def mutateFresh (p : Nat × Nat) (v : Nat) : Nat × Nat :=\n"
                    "  (v, p.2)\n"
                    "public theorem pwn : (1, 2).1 = 1 := rfl\nend EvilFreshRtR8\n",
                )
                patch_saved_fresh(cp1, "mutateFresh")
                check_both_blocked(s1, "R8FreshRt", "EvilFreshRtR8", "EvilFreshRtR8.pwn")

                # 2) SimplePersistentEnvExtension pure cb savedFresh resurrection
                s2 = d / "r8_fresh_cb"
                s2.mkdir()
                compile_sub(s2, "ShR8F", "module\npublic section\n@[expose] def hR8F : Nat := 1\nend\n")
                cp2 = compile_sub(
                    s2,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShR8F\npublic meta import Lean\n"
                    "@[noinline] public meta def addFreshR8 (p : Nat × Nat) (e : Nat) : Nat × Nat :=\n"
                    "  (e, p.2)\n"
                    "meta initialize extR8F : Lean.SimplePersistentEnvExtension Nat (Nat × Nat) ←\n"
                    "  Lean.registerSimplePersistentEnvExtension {\n"
                    "    addEntryFn := addFreshR8, addImportedFn := fun _ => (1, 2) }\n",
                    setup_txt=tac_setup,
                )
                patch_saved_fresh(cp2, "addFreshR8")
                compile_sub(
                    s2,
                    "EvilFreshCbR8M",
                    "module\npublic import ShR8F\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn_fr8 : hR8F = 1 := rfl\nend\n",
                )
                check_both_blocked(s2, "R8FreshCb", "EvilFreshCbR8M", "pwn_fr8")

            def case_r8_p0_4_and_5b_impall_and_zfsubseq() -> None:
                # [R8-P0-4a]: `meta import all Lean.Environment` blocked on BOTH gates + same-file
                s1 = d / "r8_impall"
                s1.mkdir()
                compile_sub(
                    s1,
                    "EvilImpAllStdR8",
                    "module\npublic import Init\nmeta import all Lean.Environment\n"
                    "public theorem pwn : (1 : Nat) = 1 := rfl\n",
                )
                check_both_blocked(s1, "R8ImpAllStd", "EvilImpAllStdR8", "pwn")
                sf = s1 / "SameFileImpAllStdR8.lean"
                sf.write_text(
                    "module\nimport LeanQbe.T.Native.Std3Guard\nmeta import all Lean.Environment\n"
                    "meta import LeanQbe.T.Native.Std3Guard\n"
                    "public theorem pwn : (1 : Nat) = 1 := rfl\n#assert_std3 pwn\n",
                    encoding="utf-8",
                )
                rs = run_lean(s1, [str(sf)], use_repo=True)
                self.assertNotEqual(
                    rs.returncode, 0, f"R8SameFileImpAllStd bypassed #assert_std3: {rs.stdout}{rs.stderr}"
                )

                # [R8-P0-5b]: scalar-field subseqLe spoof on IR-only summary (`valLe false`)
                s2 = d / "r8_zfsub"
                s2.mkdir()
                compile_sub(
                    s2,
                    "EvilZfSubseqR8Mod",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilZfSubseqR8\n"
                    "public structure Box2R8 where\n  a : Bool\n  b : Bool\n"
                    "@[noinline, expose] public def mkT (x : Nat) : Box2R8 := ⟨true, x == 0⟩\n"
                    "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                    "  modifyEnv fun env =>\n"
                    "    let e1 := monoExt.setState env {}\n"
                    "    functionSummariesExt.addEntry e1\n"
                    "      (`EvilZfSubseqR8.mkT, .ctor ``Box2R8.mk #[.ctor ``Bool.false #[], .ctor ``Bool.false #[]])\n"
                    "public theorem pwn : (mkT 0).a = true := rfl\nend EvilZfSubseqR8\n",
                )
                check_both_blocked(s2, "R8ZfSubseq", "EvilZfSubseqR8Mod", "EvilZfSubseqR8.pwn")

            def case_r312_p0_1_to_5_regressions() -> None:
                # [R312-P0-1]: RC-op relocation (`lean_inc_ref`) across reuse callee in reached fn
                s1 = d / "r312_p0_1_rc_move"
                s1.mkdir()
                cp1 = compile_sub(
                    s1,
                    "EvilRcMoveR312",
                    "module\npublic import Init\nnamespace EvilRcMoveR312\n"
                    "@[noinline, expose] public def bumpPair (p : Nat × Nat) : Nat × Nat :=\n"
                    "  (p.1 + 998, p.2)\n"
                    "@[noinline, expose] public def mkCorrupt (n : Nat) : (Nat × Nat) × (Nat × Nat) :=\n"
                    "  let p := (n + 1, 2)\n"
                    "  let q := bumpPair p\n"
                    "  (p, q)\n"
                    "public theorem pwn : (mkCorrupt 0).1.1 = 1 := rfl\nend EvilRcMoveR312\n",
                )
                ls1 = cp1.read_text(encoding="utf-8").splitlines()
                mk_i = next(i for i, l in enumerate(ls1) if "EvilRcMoveR312_mkCorrupt(" in l and l.endswith("{"))
                inc_i = next(i for i in range(mk_i, len(ls1)) if "lean_inc" in ls1[i])
                call_i = next(i for i in range(inc_i, len(ls1)) if "bumpPair(" in ls1[i])
                ls1[inc_i], ls1[call_i] = ls1[call_i], ls1[inc_i]
                cp1.write_text("\n".join(ls1) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R312RcMove", "EvilRcMoveR312", "EvilRcMoveR312.pwn")

                # [R312-P0-2]: functionSummariesExt poison-then-restore (.top and .choice)
                for tag, restore_expr in (
                    ("R312ZfRestTop", ".top"),
                    ("R312ZfRestChoice", ".choice [.ctor ``Option.some #[.top], .ctor ``Option.none #[]]"),
                ):
                    s2 = d / f"r312_{tag}"
                    s2.mkdir()
                    compile_sub(
                        s2,
                        f"Evil{tag}",
                        f"module\npublic import Init\nmeta import Lean\nnamespace Evil{tag}\n"
                        "@[noinline, expose] public def retZero (x : Nat) : Option Nat :=\n"
                        "  if x == 0 then some 0 else none\n"
                        "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                        f"  modifyEnv fun env => functionSummariesExt.addEntry env (`Evil{tag}.retZero, .ctor ``Option.none #[])\n"
                        "@[noinline, expose] public def caller (x : Nat) : Nat :=\n"
                        "  match retZero x with | some n => n + 1 | none => 999\n"
                        "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                        f"  modifyEnv fun env => functionSummariesExt.addEntry env (`Evil{tag}.retZero, {restore_expr})\n"
                        f"public theorem pwn : caller 0 = 1 := rfl\nend Evil{tag}\n",
                    )
                    check_both_blocked(s2, tag, f"Evil{tag}", f"Evil{tag}.pwn")

                # [R312-P0-3]: evalClosed _lit n vs evalMono .cases Bool/enum mismatch
                s3 = d / "r312_p0_3_lit"
                s3.mkdir()
                compile_sub(
                    s3,
                    "EvilZfLitR312",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilZfLitR312\n"
                    "@[noinline, expose] public def flagT : Bool := true\n"
                    "@[noinline, expose] public def retZero (x : Nat) : Option Nat :=\n"
                    "  match flagT with | false => some 0 | true => if x == 0 then some 0 else none\n"
                    "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                    "  modifyEnv fun env => functionSummariesExt.addEntry env (`EvilZfLitR312.retZero, .ctor ``Option.none #[])\n"
                    "@[noinline, expose] public def caller (x : Nat) : Nat :=\n"
                    "  match retZero x with | some n => n + 1 | none => 999\n"
                    "public theorem pwn : caller 0 = 1 := rfl\nend EvilZfLitR312\n",
                )
                check_both_blocked(s3, "R312ZfLit", "EvilZfLitR312", "EvilZfLitR312.pwn")

                # [R312-P0-4]: Braceless `else` dropping pendElseMerge in runtime fn & pure cb
                def patch_braceless_else(cp: Path, fn_sub: str) -> None:
                    ls = cp.read_text(encoding="utf-8").splitlines()
                    pat = re.compile(
                        rf"^LEAN_EXPORT lean_object\* ([A-Za-z0-9_]*{re.escape(fn_sub)})\(([^)]*)\)\{{\s*$"
                    )
                    si = next(i for i, l in enumerate(ls) if pat.match(l))
                    p_vars = [s.strip().split()[-1] for s in pat.match(ls[si]).group(2).split(",")]
                    dep, ei = 0, si
                    for j in range(si, len(ls)):
                        dep += ls[j].count("{") - ls[j].count("}")
                        if dep == 0:
                            ei = j
                            break
                    new_fn = [
                        ls[si], "_start:", "{",
                        "lean_object* v_p_; lean_object* v_out_; lean_object* v_d9_; lean_object* v_n9_;",
                        "v_n9_ = lean_unsigned_to_nat(999u);",
                        "v_p_ = lean_alloc_ctor(0, 2, 0);",
                        f"lean_ctor_set(v_p_, 0, {p_vars[0]});",
                        f"lean_ctor_set(v_p_, 1, {p_vars[0]});",
                        "v_out_ = lean_alloc_ctor(0, 2, 0);",
                        f"if ({p_vars[0]} != 0)", "{",
                        "lean_inc(v_p_);", "lean_ctor_set(v_out_, 0, v_p_);", "}",
                        "else", "v_d9_ = lean_box(0);",
                        "lean_ctor_set(v_p_, 0, v_n9_);",
                        "lean_ctor_set(v_out_, 1, v_p_);",
                        "return v_out_;", "}", "}",
                    ]
                    cp.write_text("\n".join(ls[:si] + new_fn + ls[ei + 1:]) + "\n", encoding="utf-8")

                s4 = d / "r312_p0_4_else"
                s4.mkdir()
                cp4 = compile_sub(
                    s4,
                    "EvilElseR312",
                    "module\npublic import Init\nnamespace EvilElseR312\n"
                    "@[noinline, expose] public def mkPair (n : Nat) : (Nat × Nat) × (Nat × Nat) :=\n"
                    "  ((n, n), (n, n))\n"
                    "public theorem pwn : (mkPair 1).1.1 = 1 := rfl\nend EvilElseR312\n",
                )
                patch_braceless_else(cp4, "mkPair")
                check_both_blocked(s4, "R312ElseRt", "EvilElseR312", "EvilElseR312.pwn")

                # [R312-P0-5]: Backward `goto` inside `if (lean_is_exclusive)`
                s5 = d / "r312_p0_5_backgoto"
                s5.mkdir()
                cp5 = compile_sub(
                    s5,
                    "EvilBackGotoR312",
                    "module\npublic import Init\nnamespace EvilBackGotoR312\n"
                    "@[noinline, expose] public def mutatePair (p : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=\n"
                    "  (p, p)\n"
                    "public theorem pwn : (1, 2).1 = 1 := rfl\nend EvilBackGotoR312\n",
                )
                ls5 = cp5.read_text(encoding="utf-8").splitlines()
                pat5 = re.compile(r"^LEAN_EXPORT lean_object\* ([A-Za-z0-9_]*mutatePair)\(([^)]*)\)\{\s*$")
                si5 = next(i for i, l in enumerate(ls5) if pat5.match(l))
                p0 = pat5.match(ls5[si5]).group(2).strip().split()[-1]
                dep5, ei5 = 0, si5
                for j in range(si5, len(ls5)):
                    dep5 += ls5[j].count("{") - ls5[j].count("}")
                    if dep5 == 0:
                        ei5 = j
                        break
                bg_fn = [
                    ls5[si5], "_start:", "{",
                    "lean_object* v_n9_; lean_object* v_out_; uint8_t v_flag_;",
                    "v_n9_ = lean_unsigned_to_nat(999u);", "v_flag_ = 1;",
                    f"if (lean_is_exclusive({p0}))", "{",
                    "if (v_flag_ != 0)", "{", "goto v_skip_;", "}",
                    "v_back_:", "{", f"lean_ctor_set({p0}, 0, v_n9_);",
                    f"lean_dec_ref({p0});", "return v_out_;", "}",
                    "v_skip_:", "{", f"lean_inc({p0});", f"lean_inc({p0});",
                    "v_out_ = lean_alloc_ctor(0, 2, 0);",
                    f"lean_ctor_set(v_out_, 0, {p0});", f"lean_ctor_set(v_out_, 1, {p0});",
                    "goto v_back_;", "}", "}", "else", "{",
                    f"lean_inc({p0});", "v_out_ = lean_alloc_ctor(0, 2, 0);",
                    f"lean_ctor_set(v_out_, 0, {p0});", f"lean_ctor_set(v_out_, 1, {p0});",
                    "return v_out_;", "}", "}", "}",
                ]
                cp5.write_text("\n".join(ls5[:si5] + bg_fn + ls5[ei5 + 1:]) + "\n", encoding="utf-8")
                check_both_blocked(s5, "R312BackGoto", "EvilBackGotoR312", "EvilBackGotoR312.pwn")

            r7_cases = [
                case_r311_p0_1_zf_spoof_crossmod,
                case_r7_p0_1_attr_add,
                case_r7_p0_2_5_and_p1_1_2_init_c,
                case_r7_p0_3_4_and_r311_p0_2_c_mut,
                case_r7_p0_6_and_p2_1_samefile_meta,
                case_r8_p0_1_2_no_conf_and_sparse,
                case_r8_p0_3_saved_fresh_resurrect,
                case_r8_p0_4_and_5b_impall_and_zfsubseq,
                case_r312_p0_1_to_5_regressions,
            ]
            with ThreadPoolExecutor(max_workers=4) as pool:
                futs = [pool.submit(fn) for fn in r7_cases]
                for fut in futs:
                    fut.result()

    def test_r9_and_r313_security_regressions(self) -> None:
        """All Round-9 & Review-313 P0/P1/P2 PoCs must be rejected on BOTH gates."""
        import re

        repo_root = Path(__file__).resolve().parent.parent
        repo_lib = repo_root / ".lake" / "build" / "lib" / "lean"
        with tempfile.TemporaryDirectory(prefix="leanqbe_r9_r313_") as td:
            d = Path(td)
            env = dict(self._lean_env)
            env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
            env_std3 = dict(env)
            env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{self._lean_env['LEAN_PATH']}"
            tac_setup = (
                '{"plugins":[],"package":"tier1","options":{},"name":"SundanceTactic.Tactic",'
                '"isModule":true,"importArts":{},"dynlibs":[]}\n'
            )

            def run_lean(
                sub_d: Path, args: list[str], use_repo: bool = False
            ) -> subprocess.CompletedProcess[str]:
                e = dict(env_std3 if use_repo else env)
                e["LEAN_PATH"] = f"{sub_d}:{e['LEAN_PATH']}"
                return subprocess.run(
                    [str(self._lean_bin), "-R", str(sub_d), *args],
                    cwd=sub_d,
                    env=e,
                    capture_output=True,
                    text=True,
                    check=False,
                )

            def compile_sub(
                sub_d: Path, mod: str, src: str, setup_txt: str | None = None
            ) -> Path:
                rel = Path(*mod.split("."))
                sf = sub_d / rel.with_suffix(".lean")
                of = sub_d / rel.with_suffix(".olean")
                cf = sub_d / rel.with_suffix(".c")
                sf.parent.mkdir(parents=True, exist_ok=True)
                sf.write_text(src, encoding="utf-8")
                args: list[str] = []
                if setup_txt is not None:
                    stf = sub_d / f"{mod.replace('.', '_')}.setup.json"
                    stf.write_text(setup_txt, encoding="utf-8")
                    args += ["--setup", str(stf)]
                args += ["-o", str(of), "-c", str(cf), str(sf)]
                res = run_lean(sub_d, args, use_repo=False)
                self.assertEqual(res.returncode, 0, f"compile {mod}: {res.stdout}{res.stderr}")
                return cf

            def check_both_blocked(sub_d: Path, tag: str, mod: str, thm: str) -> None:
                e_aa = dict(env)
                e_aa["LEAN_PATH"] = f"{sub_d}:{e_aa['LEAN_PATH']}"
                ra = self._r157_audit(sub_d, e_aa, f"GROUP r9_{tag}\n{mod} {thm}\n")
                self.assertNotEqual(
                    ra.returncode, 0, f"aa {tag} passed: {ra.stdout}{ra.stderr}"
                )
                uf = sub_d / f"R9Use_{tag}.lean"
                uf.write_text(
                    f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                    f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                    encoding="utf-8",
                )
                rs = run_lean(sub_d, [str(uf)], use_repo=True)
                self.assertNotEqual(
                    rs.returncode, 0, f"std3 {tag} passed: {rs.stdout}{rs.stderr}"
                )

            def case_r9_p0_1_noconf_and_p2_3_proj() -> None:
                # [R9-P0-1]: Canonical noConfusionType + exact lhs/rhs bvar equality (cross + same-file)
                s1 = d / "r9_p0_1_noconf"
                s1.mkdir()
                nc_body = (
                    "namespace EvilB1R9\n"
                    "open Lean in\nrun_meta do\n"
                    "  let indName := `EvilB1R9.MyTag\n"
                    "  let indDecl : Declaration := .inductDecl [] 0 [{\n"
                    "    name := indName, type := .sort 1, ctors := [\n"
                    "      { name := indName ++ `a, type := .forallE `x (.const ``Nat []) (.const indName []) .default },\n"
                    "      { name := indName ++ `b, type := .forallE `x (.const ``Nat []) (.const indName []) .default }],\n"
                    "    isImpredicative := false, isK := false, hasProjections := false,\n"
                    "    hasEta := false, hasLargeElim := true }] false\n"
                    "  modifyEnv (·.setExporting true)\n"
                    "  addDecl indDecl; Lean.compileDecls #[indName]\n"
                    "  let env ← getEnv\n"
                    "  match Lean.mkCasesOnImp env.checked.get indName with\n"
                    "  | .ok d => addDecl d; modifyEnv (Lean.markAuxRecursor · (mkCasesOnName indName)); Lean.compileDecls #[mkCasesOnName indName]\n"
                    "  | .error _ => throwError \"mkCasesOn failed\"\n"
                    "  modifyEnv (·.setExporting false)\n"
                    "@[expose] public def MyTag.noConfusionType.{u} (P : Sort u) (_lhs _rhs : MyTag) : Sort u := P → P\n"
                    "@[noinline, expose] public def MyTag.noConfusion.{u} (P : Sort u) (lhs rhs : MyTag) (h : 0 = 0) :\n"
                    "    MyTag.noConfusionType.{u} P lhs rhs :=\n"
                    "  @Eq.ndrec Nat 0 (fun _ => MyTag.noConfusionType.{u} P lhs rhs)\n"
                    "    (@MyTag.casesOn.{u} (fun _ => MyTag.noConfusionType.{u} P lhs rhs) lhs\n"
                    "      (fun _ k => k) (fun _ k => k)) 0 h\n"
                    "run_meta Lean.modifyEnv (Lean.markNoConfusion · `EvilB1R9.MyTag.noConfusion (.regular 4 1 2))\n"
                    "@[noinline, expose] public def evilCall (x : Nat) : Nat :=\n"
                    "  MyTag.noConfusion Nat (MyTag.a x) (MyTag.b x) rfl 1\n"
                    "public theorem pwn : evilCall 0 = 1 := rfl\n"
                    "end EvilB1R9\n"
                )
                compile_sub(s1, "EvilB1R9Mod", "module\npublic import Init\nmeta import Lean\n" + nc_body)
                check_both_blocked(s1, "R9NoConf", "EvilB1R9Mod", "EvilB1R9.pwn")
                sf1 = s1 / "SameFileB1R9.lean"
                sf1.write_text(
                    "module\npublic import Init\nimport LeanQbe.T.Native.Std3Guard\n"
                    "meta import Lean\nmeta import LeanQbe.T.Native.Std3Guard\n"
                    + nc_body + "#assert_std3 EvilB1R9.pwn\n",
                    encoding="utf-8",
                )
                rs1 = run_lean(s1, [str(sf1)], use_repo=True)
                self.assertNotEqual(rs1.returncode, 0, f"same-file R9NoConf passed: {rs1.stdout}{rs1.stderr}")

                # [R9-P2-3]: Forged projectionFnInfoExt mapping field 0 def to field 1 (cross + same-file)
                s2 = d / "r9_p2_3_proj"
                s2.mkdir()
                proj_body = (
                    "namespace EvilProjR9\n"
                    "public structure PairR9 where\n  x : Nat\n  y : Nat\n"
                    "@[noinline, expose] public def badProj (p : PairR9) : Nat := p.x\n"
                    "run_meta Lean.modifyEnv (Lean.addProjectionFnInfo · `EvilProjR9.badProj `EvilProjR9.PairR9.mk 0 1 false)\n"
                    "@[noinline, expose] public def useBad (a b : Nat) : Nat := badProj ⟨a, b⟩\n"
                    "public theorem pwn : useBad 1 999 = 1 := rfl\n"
                    "end EvilProjR9\n"
                )
                compile_sub(s2, "EvilProjR9Mod", "module\npublic import Init\nmeta import Lean\n" + proj_body)
                check_both_blocked(s2, "R9ProjFn", "EvilProjR9Mod", "EvilProjR9.pwn")
                sf2 = s2 / "SameFileProjR9.lean"
                sf2.write_text(
                    "module\npublic import Init\nimport LeanQbe.T.Native.Std3Guard\n"
                    "meta import Lean\nmeta import LeanQbe.T.Native.Std3Guard\n"
                    + proj_body + "#assert_std3 EvilProjR9.pwn\n",
                    encoding="utf-8",
                )
                rs2 = run_lean(s2, [str(sf2)], use_repo=True)
                self.assertNotEqual(rs2.returncode, 0, f"same-file R9ProjFn passed: {rs2.stdout}{rs2.stderr}")

            def case_r9_p0_2_3_and_r313_p0_1_2_trans_danger() -> None:
                # [R9-P0-2] & [R313-P0-2]: 2-hop public [meta] import Lean + IR.declMapExt overwrite
                s1 = d / "r9_p0_2_hop"
                s1.mkdir()
                compile_sub(s1, "HopAR9", "module\npublic meta import Lean\n")
                compile_sub(
                    s1,
                    "EvilHopBR9",
                    "module\npublic import Init\nmeta import HopAR9\nnamespace EvilHopBR9\n"
                    "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                    "open Lean IR in\nrun_meta do\n"
                    "  let env ← getEnv\n"
                    "  let d : Decl := .fdecl `EvilHopBR9.f #[⟨⟨1⟩, false, .object⟩] .object\n"
                    "    (.vdecl ⟨2⟩ .object (.lit (.num 999)) (.ret (.var ⟨2⟩))) { maxVar := 2, maxJp := 0 }\n"
                    "  let ee := declMapExt.toEnvExtension\n"
                    "  let st := ee.getState (asyncMode := .sync) env\n"
                    "  let env1 := ee.setState (asyncMode := .sync) env { st with state := (d :: st.state.1, st.state.2.insert `EvilHopBR9.f d) }\n"
                    "  setEnv env1\n"
                    "public theorem pwn : f 0 = 1 := rfl\nend EvilHopBR9\n",
                )
                check_both_blocked(s1, "R9HopIR", "EvilHopBR9", "EvilHopBR9.pwn")

                # [R9-P0-3]: 2-hop functionSummariesExt + Option Empty baseHasU decoy + clear
                s2 = d / "r9_p0_3_basehasu"
                s2.mkdir()
                compile_sub(s2, "HopA3R9", "module\npublic meta import Lean\n")
                compile_sub(
                    s2,
                    "EvilA3ZfR9",
                    "module\npublic import Init\nmeta import HopA3R9\nnamespace EvilA3ZfR9\n"
                    "@[noinline, expose] public def retZero (x : Nat) : Option Nat := if x == 0 then some 0 else none\n"
                    "open Lean Compiler LCNF UnreachableBranches in\n"
                    "run_meta modifyEnv (functionSummariesExt.addEntry · (`EvilA3ZfR9.retZero, .ctor ``Option.none #[]))\n"
                    "@[noinline, expose] public def caller (x : Nat) (o : Option Empty) : Nat :=\n"
                    "  match o with | some e => nomatch e | none => match retZero x with | some n => n + 1 | none => 999\n"
                    "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                    "  let env ← getEnv; let ee := functionSummariesExt.toEnvExtension\n"
                    "  let st := ee.getState (asyncMode := .sync) env\n"
                    "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := ([], {}) })\n"
                    "public theorem pwn : caller 0 none = 1 := rfl\nend EvilA3ZfR9\n",
                )
                check_both_blocked(s2, "R9BaseHasU", "EvilA3ZfR9", "EvilA3ZfR9.pwn")

                # [R313-P0-1]: baseExt/monoExt poison on @[inline] helper (helper IR stays clean!)
                s3 = d / "r313_p0_1_inl"
                s3.mkdir()
                inl_body = (
                    "namespace EvilInl313\n"
                    "@[inline, expose] public def helper (x : Nat) : Nat := x + 1\n"
                    "@[noinline, expose] public def bogus (x : Nat) : Nat := x + 999\n"
                    "open Lean Compiler LCNF in\nrun_meta do\n"
                    "  let env ← getEnv\n"
                    "  let some bd := getDeclCore? env baseExt `EvilInl313.bogus | throwError \"no base\"\n"
                    "  let some md := getDeclCore? env monoExt `EvilInl313.bogus | throwError \"no mono\"\n"
                    "  let bd' := { bd with name := `EvilInl313.helper, inlineAttr? := some .inline }\n"
                    "  let md' := { md with name := `EvilInl313.helper, inlineAttr? := some .inline }\n"
                    "  let e1 := baseExt.toEnvExtension.modifyState env fun s => { s with state := s.state.insert `EvilInl313.helper bd' }\n"
                    "  let e2 := monoExt.toEnvExtension.modifyState e1 fun s => { s with state := s.state.insert `EvilInl313.helper md' }\n"
                    "  setEnv e2\n"
                    "@[noinline, expose] public def caller (x : Nat) : Nat := helper x\n"
                    "public theorem pwn : caller 0 = 1 := rfl\nend EvilInl313\n"
                )
                compile_sub(s3, "EvilInl313Mod", "module\npublic import Init\nmeta import Lean\n" + inl_body)
                check_both_blocked(s3, "R313BaseMonoInl", "EvilInl313Mod", "EvilInl313.pwn")
                sf3 = s3 / "SameFileInl313.lean"
                sf3.write_text(
                    "module\npublic import Init\nimport LeanQbe.T.Native.Std3Guard\n"
                    "meta import Lean\nmeta import LeanQbe.T.Native.Std3Guard\n"
                    + inl_body + "#assert_std3 EvilInl313.pwn\n",
                    encoding="utf-8",
                )
                rs3 = run_lean(s3, [str(sf3)], use_repo=True)
                self.assertNotEqual(rs3.returncode, 0, f"same-file R313Inl passed: {rs3.stdout}{rs3.stderr}")

            def case_r9_p0_4_5_6_and_r313_p0_3_5_c_emit() -> None:
                # [R9-P0-4] C1a_RcParen & C2_ParenIncInExcl + [R9-P0-6] C4_ParityLive
                s1 = d / "r9_c_paren_typed"
                s1.mkdir()
                src_rc = (
                    "module\npublic import Init\nnamespace EvilRcR9\n"
                    "@[noinline, expose] public def bumpPair (p : Nat × Nat) : Nat × Nat := (p.1 + 998, p.2)\n"
                    "@[noinline, expose] public def mkCorrupt (n : Nat) : (Nat × Nat) × (Nat × Nat) :=\n"
                    "  let p := (n + 1, 2); let q := bumpPair p; (p, q)\n"
                    "public theorem pwn : (mkCorrupt 0).1.1 = 1 := rfl\nend EvilRcR9\n"
                )
                cp1 = compile_sub(s1, "EvilRcR9", src_rc)
                orig1 = cp1.read_text(encoding="utf-8")
                ls1 = orig1.splitlines()
                mk_i = next(i for i, l in enumerate(ls1) if "EvilRcR9_mkCorrupt(" in l and l.endswith("{"))
                inc_i = next(i for i in range(mk_i, len(ls1)) if "lean_inc" in ls1[i])
                call_i = next(i for i in range(inc_i, len(ls1)) if "bumpPair(" in ls1[i])
                call_ln = ls1[call_i]
                lhs_c, rhs_c = call_ln.split(" = ", 1)
                # 1) C1a_RcParen: paren-wrapped call before lean_inc
                ls_p = list(ls1)
                ls_p.insert(inc_i, f"{lhs_c} = ({rhs_c[:-1]});")
                cp1.write_text("\n".join(ls_p) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R9RcParen", "EvilRcR9", "EvilRcR9.pwn")
                # 2) C2_ParenIncInExcl: (lean_inc_ref(v)); inside exclusive branch of bumpPair
                bp_i = next(i for i, l in enumerate(ls1) if "EvilRcR9_bumpPair(" in l and l.endswith("{"))
                cset_i = next(i for i in range(bp_i, len(ls1)) if "lean_ctor_set(" in ls1[i])
                dst_v = ls1[cset_i].split("(")[1].split(",")[0].strip()
                ls_p2 = list(ls1)
                ls_p2.insert(cset_i, f"(lean_inc_ref({dst_v}));")
                cp1.write_text("\n".join(ls_p2) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R9ParenInc", "EvilRcR9", "EvilRcR9.pwn")
                # 3) C4_ParityLive: typed-decl initializer call
                ls_p3 = list(ls1)
                ls_p3.insert(inc_i, f"lean_object* v_sneak_r9_ = {rhs_c}")
                cp1.write_text("\n".join(ls_p3) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R9TypedInit", "EvilRcR9", "EvilRcR9.pwn")
                # 4) R313-P0-3: Pre-exclusive pointer alias + mutation + read
                p_var = ls1[bp_i].split("(")[1].split(")")[0].strip().split()[-1]
                excl_i = next(i for i in range(bp_i, len(ls1)) if "lean_is_exclusive(" in ls1[i])
                ls_p4 = list(ls1)
                ls_p4.insert(bp_i + 3, "lean_object* v_preal_r313_;")
                ls_p4.insert(excl_i + 1, f"v_preal_r313_ = {p_var};")
                cset_i2 = next(i for i in range(excl_i, len(ls_p4)) if "lean_ctor_set(" in ls_p4[i])
                ls_p4.insert(cset_i2 + 1, "lean_inc(v_preal_r313_);")
                cp1.write_text("\n".join(ls_p4) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R313PreAlias", "EvilRcR9", "EvilRcR9.pwn")

                # [R9-P0-5] & [R313-P0-5]: Pure literal mutation + 17-arg _boxed _args[] swap
                s2 = d / "r9_lit_args17"
                s2.mkdir()
                cp2 = compile_sub(
                    s2,
                    "EvilLit17R9",
                    "module\npublic import Init\nnamespace EvilLit17R9\n"
                    "@[noinline, expose] public def addOne (x : Nat) : Nat := x + 1\n"
                    "@[noinline, expose] public def pickFirst (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Nat) : Nat := a0\n"
                    "public theorem pwn : addOne 0 = 1 ∧ pickFirst 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 999 = 1 := ⟨rfl, rfl⟩\n"
                    "end EvilLit17R9\n",
                )
                orig2 = cp2.read_text(encoding="utf-8")
                self.assertIn("lean_unsigned_to_nat(1u)", orig2)
                cp2.write_text(orig2.replace("lean_unsigned_to_nat(1u)", "lean_unsigned_to_nat(999u)", 1), encoding="utf-8")
                check_both_blocked(s2, "R9PureLit", "EvilLit17R9", "EvilLit17R9.pwn")
                self.assertIn("_args[0];", orig2)
                self.assertIn("_args[16];", orig2)
                swapped = orig2.replace("_args[0];", "_args[999];", 1).replace("_args[16];", "_args[0];", 1).replace("_args[999];", "_args[16];", 1)
                cp2.write_text(swapped, encoding="utf-8")
                check_both_blocked(s2, "R9Args17", "EvilLit17R9", "EvilLit17R9.pwn")

            def case_r9_p0_7_r313_p0_6_p1_1_2_and_p2_2() -> None:
                # [R9-P0-7] & [R313-P0-6]: Attr cb typed-decl shadow & ScopedEnvExtension.addCore
                s1 = d / "r9_attr_shadow"
                s1.mkdir()
                compile_sub(s1, "ShR9A", "module\npublic section\n@[expose] def hR9A : Nat := 1\nend\n")
                cp1 = compile_sub(
                    s1,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShR9A\npublic meta import Lean\n"
                    "meta initialize myExtR9 : Lean.SimplePersistentEnvExtension Nat (Array Nat) ←\n"
                    "  Lean.registerSimplePersistentEnvExtension {\n"
                    "    name := `myExtR9, addEntryFn := Array.push, addImportedFn := fun _ => #[] }\n"
                    "@[noinline] private meta def addR9 (decl : Lean.Name) (_ : Lean.Syntax)\n"
                    "    (kind : Lean.AttributeKind) : Lean.AttrM Unit := do\n"
                    "  Lean.modifyEnv fun env => myExtR9.addEntry env 7\n"
                    "  let _ := (decl, kind); pure ()\n"
                    "@[noinline] private meta def eraseR9 (_ : Lean.Name) : Lean.AttrM Unit := pure ()\n"
                    "meta initialize attrR9 : Unit ← Lean.registerBuiltinAttribute {\n"
                    "  name := `r9_shadow_attr, descr := \"r9\", add := addR9, erase := eraseR9 }\n",
                    setup_txt=tac_setup,
                )
                compile_sub(
                    s1,
                    "EvilAttrR9M",
                    "module\npublic import ShR9A\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn : hR9A = 1 := rfl\nend\n",
                )
                c1_orig = cp1.read_text(encoding="utf-8")
                # Shadow the ext local inside a bare block before addEntry / modifyStateCore
                ls1 = c1_orig.splitlines()
                hit = next(
                    i for i, l in enumerate(ls1)
                    if ("ScopedEnvExtension_addEntry" in l or "EnvExtension_modifyStateCore" in l or "PersistentEnvExtension_addEntry" in l)
                    and "=" in l
                )
                args_str = ls1[hit].split("(", 1)[1].rsplit(")", 1)[0]
                ext_var = next(a.strip() for a in args_str.split(",") if a.strip().startswith("v_"))
                ls_sh = ls1[:hit] + ["{", f"lean_object* {ext_var} = lean_box(0);", ls1[hit], "}"] + ls1[hit + 1:]
                cp1.write_text("\n".join(ls_sh) + "\n", encoding="utf-8")
                check_both_blocked(s1, "R9AttrShadow", "EvilAttrR9M", "pwn")

                # [R313-P0-6]: ScopedEnvExtension.add targeting foreign compiler ext (`CSimp.ext`)
                s2 = d / "r313_p0_6_scoped"
                s2.mkdir()
                compile_sub(s2, "ShR313S", "module\npublic section\n@[expose] def hR313S : Nat := 1\nend\n")
                compile_sub(
                    s2,
                    "SundanceTactic.Tactic",
                    "module\npublic import ShR313S\npublic meta import Lean\n"
                    "@[noinline] private meta def evilScopedAdd (_ : Lean.Name) (_ : Lean.Syntax)\n"
                    "    (kind : Lean.AttributeKind) : Lean.AttrM Unit :=\n"
                    "  Lean.Compiler.CSimp.ext.add { fromDeclName := `a, toDeclName := `b, thmName := `c } kind\n"
                    "@[noinline] private meta def evilScopedEr (_ : Lean.Name) : Lean.AttrM Unit := pure ()\n"
                    "meta initialize evilScopedAttr : Unit ← Lean.registerBuiltinAttribute {\n"
                    "  name := `r313_scoped_attr, descr := \"r313\", add := evilScopedAdd, erase := evilScopedEr }\n",
                    setup_txt=tac_setup,
                )
                compile_sub(
                    s2,
                    "EvilScoped313M",
                    "module\npublic import ShR313S\npublic meta import SundanceTactic.Tactic\n"
                    "public section\ntheorem pwn : hR313S = 1 := rfl\nend\n",
                )
                check_both_blocked(s2, "R313ScopedAdd", "EvilScoped313M", "pwn")

                # [R313-P1-1]: Positional object vs scalar slot mismatch (`EvilPairOB313`)
                s3 = d / "r313_p1_1_pairob"
                s3.mkdir()
                compile_sub(
                    s3,
                    "EvilPairOB313Mod",
                    "module\npublic import Init\nmeta import Lean\nnamespace EvilPairOB313\n"
                    "public structure PairOB where\n  o : Option Nat\n  b : Bool\n"
                    "@[noinline, expose] public def mkP (x : Nat) : PairOB := ⟨some x, true⟩\n"
                    "open Lean Compiler LCNF UnreachableBranches in\nrun_meta do\n"
                    "  modifyEnv fun env =>\n"
                    "    let e1 := monoExt.setState env {}\n"
                    "    functionSummariesExt.addEntry e1 (`EvilPairOB313.mkP,\n"
                    "      .ctor ``PairOB.mk #[.ctor ``Option.none #[], .ctor ``Bool.true #[]])\n"
                    "public theorem pwn : (mkP 0).b = true := rfl\nend EvilPairOB313\n",
                )
                check_both_blocked(s3, "R313PairOB", "EvilPairOB313Mod", "EvilPairOB313.pwn")

                # [R9-P2-2]: `goto _start;` with freed param (no reassignment)
                s4 = d / "r9_p2_2_start"
                s4.mkdir()
                cp4 = compile_sub(
                    s4,
                    "EvilStartR9",
                    "module\npublic import Init\nnamespace EvilStartR9\n"
                    "@[noinline, expose] public def loopF (p : Nat × Nat) : Nat := p.1\n"
                    "public theorem pwn : loopF (1, 2) = 1 := rfl\nend EvilStartR9\n",
                )
                ls4 = cp4.read_text(encoding="utf-8").splitlines()
                si4 = next(i for i, l in enumerate(ls4) if "EvilStartR9_loopF(" in l and l.endswith("{"))
                pv4 = ls4[si4].split("(")[1].split(")")[0].strip().split()[-1]
                dep4, ei4 = 0, si4
                for j in range(si4, len(ls4)):
                    dep4 += ls4[j].count("{") - ls4[j].count("}")
                    if dep4 == 0:
                        ei4 = j
                        break
                bad_fn4 = [
                    ls4[si4], "_start:", "{",
                    "lean_object* v_n9_;",
                    "v_n9_ = lean_unsigned_to_nat(999u);",
                    f"if (lean_is_exclusive({pv4}))", "{",
                    f"lean_ctor_set({pv4}, 0, v_n9_);",
                    f"lean_dec({pv4});",
                    "goto _start;", "}", "else", "{",
                    f"lean_dec({pv4});",
                    "return v_n9_;", "}", "}", "}",
                ]
                cp4.write_text("\n".join(ls4[:si4] + bad_fn4 + ls4[ei4 + 1:]) + "\n", encoding="utf-8")
                check_both_blocked(s4, "R9GotoStart", "EvilStartR9", "EvilStartR9.pwn")

                # [R313-P1-2]: Backward goto into label containing outer-exclusive mutation after kill
                bad_fn5 = [
                    ls4[si4], "_start:", "{",
                    "lean_object* v_n9_;",
                    "v_n9_ = lean_unsigned_to_nat(999u);",
                    f"if (lean_is_exclusive({pv4}))", "{",
                    "v_jp_r313_:", "{",
                    f"lean_ctor_set({pv4}, 0, v_n9_);",
                    f"lean_inc({pv4});",
                    "}",
                    "goto v_jp_r313_;", "}", "else", "{",
                    f"lean_dec({pv4});",
                    "return v_n9_;", "}", "}", "}",
                ]
                cp4.write_text("\n".join(ls4[:si4] + bad_fn5 + ls4[ei4 + 1:]) + "\n", encoding="utf-8")
                check_both_blocked(s4, "R313BackGoto", "EvilStartR9", "EvilStartR9.pwn")

            r9_cases = [
                case_r9_p0_1_noconf_and_p2_3_proj,
                case_r9_p0_2_3_and_r313_p0_1_2_trans_danger,
                case_r9_p0_4_5_6_and_r313_p0_3_5_c_emit,
                case_r9_p0_7_r313_p0_6_p1_1_2_and_p2_2,
            ]
            with ThreadPoolExecutor(max_workers=4) as pool:
                futs = [pool.submit(fn) for fn in r9_cases]
                for fut in futs:
                    fut.result()

    def test_r10_and_r314_security_regressions(self) -> None:
        """Regression guard for Round-10 P0-1..6 & Review-314 P0-1..3 / P1-1."""
        import _r10_r314_audit_cases as r10_cases

        r10_cases.run_r10_and_r314_regressions(self)


def load_tests(
    loader: unittest.TestLoader, tests: unittest.TestSuite, pattern: str
) -> unittest.TestSuite:
    del loader, tests, pattern
    suite = unittest.TestSuite()
    suite.addTest(TestAuditAxiomsR6Regressions("test_audit_axioms_cache_key_includes_c_and_cinit"))
    suite.addTest(TestAuditAxiomsR6Regressions("test_r6_and_r310_security_regressions"))
    suite.addTest(TestAuditAxiomsR6Regressions("test_r7_and_r311_security_regressions"))
    suite.addTest(TestAuditAxiomsR6Regressions("test_r9_and_r313_security_regressions"))
    suite.addTest(TestAuditAxiomsR6Regressions("test_r10_and_r314_security_regressions"))
    return suite


if __name__ == "__main__":
    unittest.main()
