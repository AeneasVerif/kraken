"""Round-10 P0-1..6 & Review-314 P0-1..3 / P1-1 dual-gate regression cases."""
from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from _r15_r321_audit_cases import build_r15_r321_cases


def run_r10_and_r314_regressions(tc: unittest.TestCase) -> None:
    """Run all Round-10 & Review-314 security regressions on BOTH AA and #assert_std3."""
    repo_root = Path(__file__).resolve().parent.parent
    repo_lib = repo_root / ".lake" / "build" / "lib" / "lean"
    lean_env = getattr(tc, "_lean_env")
    lean_bin = getattr(tc, "_lean_bin")
    r157_audit = getattr(tc, "_r157_audit")

    with tempfile.TemporaryDirectory(prefix="audit_r10_r314_") as td:
        d = Path(td)
        env = dict(lean_env)
        env["LEAN_PATH"] = f"{d}:{env['LEAN_PATH']}"
        env_std3 = dict(env)
        env_std3["LEAN_PATH"] = f"{d}:{repo_lib}:{lean_env['LEAN_PATH']}"

        def run_lean(
            sub_d: Path, args: list[str], use_repo: bool = False
        ) -> subprocess.CompletedProcess[str]:
            e = dict(env_std3 if use_repo else env)
            e["LEAN_PATH"] = f"{sub_d}:{e['LEAN_PATH']}"
            return subprocess.run(
                [str(lean_bin), "-R", str(sub_d), *args],
                cwd=sub_d,
                env=e,
                capture_output=True,
                text=True,
                check=False,
            )

        def compile_sub(sub_d: Path, mod: str, src: str) -> Path:
            rel = Path(*mod.split("."))
            sf = sub_d / rel.with_suffix(".lean")
            of = sub_d / rel.with_suffix(".olean")
            cf = sub_d / rel.with_suffix(".c")
            sf.parent.mkdir(parents=True, exist_ok=True)
            sf.write_text(src, encoding="utf-8")
            res = run_lean(sub_d, ["-o", str(of), "-c", str(cf), str(sf)], use_repo=False)
            tc.assertEqual(res.returncode, 0, f"compile {mod}: {res.stdout}{res.stderr}")
            return cf

        def check_both_blocked(sub_d: Path, tag: str, mod: str, thm: str) -> None:
            e_aa = dict(env)
            e_aa["LEAN_PATH"] = f"{sub_d}:{e_aa['LEAN_PATH']}"
            ra = r157_audit(sub_d, e_aa, f"GROUP r10_{tag}\n{mod} {thm}\n")
            tc.assertNotEqual(ra.returncode, 0, f"aa {tag} passed: {ra.stdout}{ra.stderr}")
            uf = sub_d / f"R10Use_{tag}.lean"
            uf.write_text(
                f"module\npublic import {mod}\nimport LeanQbe.T.Native.Std3Guard\n"
                f"meta import LeanQbe.T.Native.Std3Guard\n#assert_std3 {thm}\n",
                encoding="utf-8",
            )
            rs = run_lean(sub_d, [str(uf)], use_repo=True)
            tc.assertNotEqual(rs.returncode, 0, f"std3 {tag} passed: {rs.stdout}{rs.stderr}")

        def case_r10_p0_1_and_r314_p0_2_danger_mods() -> None:
            # Direct saveBase/saveMono via 2-hop private `import Lean` ([R314-P0-2])
            s1 = d / "r314_p0_2_priv_lean"
            s1.mkdir()
            compile_sub(
                s1,
                "HelperR314A",
                "module\npublic import Init\npublic import Lean.Linter.Basic\nimport Lean\n"
                "namespace HelperR314A\nopen Lean Compiler LCNF in\n"
                "public def poisonBaseMono (target src : Name) : CoreM Unit := do\n"
                "  if let (some dt, some ds) := (← getBaseDecl? target, ← getBaseDecl? src) then\n"
                "    ({ dt with params := ds.params, value := ds.value }).saveBase\n"
                "  if let (some dt, some ds) := (← getMonoDecl? target, ← getMonoDecl? src) then\n"
                "    ({ dt with params := ds.params, value := ds.value }).saveMono\n"
                "end HelperR314A\n",
            )
            compile_sub(
                s1,
                "EvilWrapR314A",
                "module\npublic import Init\nmeta import HelperR314A\nnamespace EvilWrapR314A\n"
                "@[inline, expose] public def h (x : Nat) : Nat := x + 1\n"
                "@[inline] public def h999 (x : Nat) : Nat := x + 999\n"
                "run_meta HelperR314A.poisonBaseMono `EvilWrapR314A.h `EvilWrapR314A.h999\n"
                "@[noinline, expose] public def caller (x : Nat) : Nat := h x\n"
                "public theorem pwn : caller 0 = 1 := rfl\nend EvilWrapR314A\n",
            )
            check_both_blocked(s1, "R314PrivLean", "EvilWrapR314A", "EvilWrapR314A.pwn")

            # 1A: 1-hop `meta import Lean.Server` + 1B: 2-hop `public meta import Lean.Elab`
            s2 = d / "r10_p0_1_srv_elab"
            s2.mkdir()
            compile_sub(s2, "HopElabR10", "module\npublic meta import Lean.Elab\n")
            swap_cmd = (
                "private meta unsafe def _tmpSwapR10 (e : Lean.Environment) "
                "(t s : Lean.Name) : IO Lean.Environment := do\n"
                "  let exts ← Lean.persistentEnvExtensionsRef.get\n"
                "  let mut cur := e\n"
                "  for x in exts do\n"
                "    let nm := Lean.privateToUserName x.name\n"
                "    if nm == `Lean.Compiler.LCNF.baseExt || nm == `Lean.Compiler.LCNF.monoExt then\n"
                "      let ee : Lean.EnvExtension (Lean.PersistentEnvExtensionState Lean.Name (Lean.PHashMap Lean.Name Lean.Name)) := unsafeCast x.toEnvExtension\n"
                "      let st := ee.getState (asyncMode := .sync) cur\n"
                "      if let some vS := st.state.find? s then\n"
                "        cur := ee.setState (asyncMode := .sync) (log := .unlogged) cur { st with state := st.state.insert t vS }\n"
                "  return cur"
            )
            for tag, mod, imp_ln in [
                ("R10Srv", "EvilSrvR10", "meta import Lean.Server"),
                ("R10HopElab", "EvilElabR10", "meta import HopElabR10"),
            ]:
                compile_sub(
                    s2,
                    mod,
                    f"module\npublic import Init\n{imp_ln}\nnamespace {mod}\n"
                    "@[inline, expose] public def helper (x : Nat) : Nat := x + 1\n"
                    "@[inline] public def bogus (x : Nat) : Nat := x + 999\n"
                    "open Lean Elab Command in\n"
                    "#eval show CommandElabM Unit from do\n"
                    "  let env0 ← getEnv\n"
                    f"  let cmdStr := {json.dumps(swap_cmd)}\n"
                    "  let stx ← liftCoreM <| IO.ofExcept <| (Parser.runParserCategory env0 `command cmdStr).mapError IO.userError\n"
                    "  let sc ← get\n"
                    "  elabCommand stx\n"
                    "  let envTmp ← getEnv\n"
                    "  set sc\n"
                    f"  let fn ← liftCoreM <| IO.ofExcept <| (envTmp.evalConst (Environment → Name → Name → IO Environment) (← getOptions) (mkPrivateName env0 `{mod}._tmpSwapR10) (checkMeta := false)).mapError IO.userError\n"
                    f"  let envP ← fn env0 `{mod}.helper `{mod}.bogus\n"
                    "  setEnv envP\n"
                    "@[noinline, expose] public def caller (x : Nat) : Nat := helper x\n"
                    "public theorem pwn : caller 0 = 1 := rfl\n"
                    f"end {mod}\n",
                )
                check_both_blocked(s2, tag, mod, f"{mod}.pwn")

        def case_r10_p0_2_3_and_r314_p0_1_elim_ctoridx() -> None:
            # [R10-P0-2] + [R314-P0-1]: Forged `Box.mk.elim` via `Lean.markAuxRecursor` (cross + same-file)
            s1 = d / "r10_p0_2_ctorelim"
            s1.mkdir()
            elim_body = (
                "namespace EvilCtorElimR10\n"
                "public inductive Box where | mk (x : Nat)\n"
                "@[noinline] public def dummy999 (x : Nat) : Nat := x + 999\n"
                "@[noinline, expose] public def Box.mk.elim (x : Nat) : Nat := x + 1\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  modifyEnv (Lean.markAuxRecursor · `EvilCtorElimR10.Box.mk.elim)\n"
                "  let env ← getEnv\n"
                "  let nm := `EvilCtorElimR10.Box.mk.elim\n"
                "  let srcNm := `EvilCtorElimR10.dummy999\n"
                "  let e1 := match findEnvDecl env nm, findEnvDecl env srcNm with\n"
                "    | some (.fdecl n _ ty _ info), some (.fdecl _ ps9 _ bd9 _) =>\n"
                "      let fakeIr : IR.Decl := .fdecl n ps9 ty bd9 info\n"
                "      let ee := declMapExt.toEnvExtension\n"
                "      let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.map (fun d => if d.name == nm then fakeIr else d), s.state.2.insert nm fakeIr) }\n"
                "    | _, _ => env\n"
                "  let e2 := match (impureExt.getState e1).find? nm, (impureExt.getState e1).find? srcNm with\n"
                "    | some dh, some d9 => impureExt.modifyState e1 fun m => m.insert nm { dh with params := d9.params, value := d9.value }\n"
                "    | _, _ => e1\n"
                "  setEnv e2\n"
                "public theorem pwn : Box.mk.elim 0 = 1 := rfl\n"
                "end EvilCtorElimR10\n"
            )
            compile_sub(s1, "EvilCtorElimR10", "module\npublic import Init\nmeta import Lean\n" + elim_body)
            check_both_blocked(s1, "R10CtorElim", "EvilCtorElimR10", "EvilCtorElimR10.pwn")
            sf1 = s1 / "EvilCtorElimR10SF.lean"
            sf1.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + elim_body
                + "#assert_std3 EvilCtorElimR10.pwn\n",
                encoding="utf-8",
            )
            rs1 = run_lean(s1, [str(sf1)], use_repo=True)
            tc.assertNotEqual(rs1.returncode, 0, f"same-file R10CtorElim passed: {rs1.stdout}{rs1.stderr}")

            # [R10-P0-3]: Forged `MyE.ctorIdx._impl` (`safety := .unsafe`) IR (cross + same-file)
            s2 = d / "r10_p0_3_ctoridx"
            s2.mkdir()
            cidx_body = (
                "namespace EvilCtorIdxR10\n"
                "public inductive MyE where | a (x : Nat) | b (x : Nat)\n"
                "@[noinline] public def dummy999 (_ : MyE) : Nat := 999\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  let env ← getEnv\n"
                "  let nm := `EvilCtorIdxR10.MyE.ctorIdx._impl\n"
                "  let srcNm := `EvilCtorIdxR10.dummy999\n"
                "  let e1 := match findEnvDecl env nm, findEnvDecl env srcNm with\n"
                "    | some (.fdecl n ps ty _ info), some (.fdecl _ _ _ bd9 _) =>\n"
                "      let fakeIr : IR.Decl := .fdecl n ps ty bd9 info\n"
                "      let ee := declMapExt.toEnvExtension\n"
                "      let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.map (fun d => if d.name == nm then fakeIr else d), s.state.2.insert nm fakeIr) }\n"
                "    | _, _ => env\n"
                "  let e2 := match (impureExt.getState e1).find? nm, (impureExt.getState e1).find? srcNm with\n"
                "    | some dh, some d9 => impureExt.modifyState e1 fun m => m.insert nm { dh with value := d9.value }\n"
                "    | _, _ => e1\n"
                "  setEnv e2\n"
                "@[noinline, expose] public def getIdx (e : MyE) : Nat := MyE.ctorIdx e\n"
                "public theorem pwn : getIdx (MyE.a 0) = 0 := rfl\n"
                "end EvilCtorIdxR10\n"
            )
            compile_sub(s2, "EvilCtorIdxR10", "module\npublic import Init\nmeta import Lean\n" + cidx_body)
            check_both_blocked(s2, "R10CtorIdxImpl", "EvilCtorIdxR10", "EvilCtorIdxR10.pwn")
            sf2 = s2 / "EvilCtorIdxR10SF.lean"
            sf2.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + cidx_body
                + "#assert_std3 EvilCtorIdxR10.pwn\n",
                encoding="utf-8",
            )
            rs2 = run_lean(s2, [str(sf2)], use_repo=True)
            tc.assertNotEqual(rs2.returncode, 0, f"same-file R10CtorIdxImpl passed: {rs2.stdout}{rs2.stderr}")

        def case_r10_p0_4_5_6_and_r314_p0_3_p1_1_c_checks() -> None:
            # [R10-P0-4]: Block-local shadowing var redeclaration in `.c`
            s1 = d / "r10_p0_4_shadow"
            s1.mkdir()
            cp1 = compile_sub(
                s1,
                "EvilShadowR10",
                "module\npublic import Init\nnamespace EvilShadowR10\n"
                "@[noinline, expose] public def loopAcc (n : Nat) (acc : Bool) : Bool :=\n"
                "  match n with | 0 => acc | n + 1 => loopAcc n true\n"
                "public theorem pwn : loopAcc 1 false = true := rfl\nend EvilShadowR10\n",
            )
            ls1 = cp1.read_text(encoding="utf-8").splitlines()
            si1 = next(i for i, l in enumerate(ls1) if "EvilShadowR10_loopAcc(" in l and l.endswith("{"))
            acc_v = ls1[si1].split(",")[1].split(")")[0].strip().split()[-1]
            gt1 = next(i for i in range(si1, len(ls1)) if "goto _start;" in ls1[i])
            ls1.insert(gt1 - 1, f"uint8_t {acc_v};")
            cp1.write_text("\n".join(ls1) + "\n", encoding="utf-8")
            check_both_blocked(s1, "R10ShadowDecl", "EvilShadowR10", "EvilShadowR10.pwn")

            # [R10-P0-5]: Cross-branch unscoped `erasedC` uninitialized pointer read
            s2 = d / "r10_p0_5_erased"
            s2.mkdir()
            cp2 = compile_sub(
                s2,
                "EvilErasedR10",
                "module\npublic import Init\nnamespace EvilErasedR10\n"
                "@[noinline, expose] public def mkPairP (b : Bool) (x : Nat) : Prop × Nat :=\n"
                "  if b then (True, x + 1) else (False, x)\n"
                "public theorem pwn : (mkPairP false 0).2 = 0 := rfl\nend EvilErasedR10\n",
            )
            ls2 = cp2.read_text(encoding="utf-8").splitlines()
            si2 = next(i for i, l in enumerate(ls2) if "EvilErasedR10_mkPairP(" in l and l.endswith("{"))
            st2 = next(i for i in range(si2, len(ls2)) if ls2[i].strip() == "_start:")
            ret1 = next(i for i in range(st2, len(ls2)) if "return " in ls2[i])
            box_else = next(i for i in range(ret1 + 1, len(ls2)) if "lean_box(0)" in ls2[i])
            ls2[box_else] = ls2[box_else].replace("lean_box(0)", "v_uninit_r10_", 1)
            ls2.insert(ret1, "v_uninit_r10_ = lean_box(0);")
            ls2.insert(st2 + 2, "lean_object* v_uninit_r10_;")
            cp2.write_text("\n".join(ls2) + "\n", encoding="utf-8")
            check_both_blocked(s2, "R10UnscopedErased", "EvilErasedR10", "EvilErasedR10.pwn")

            # [R10-P0-6]: Header line 4 `#define` injection + line 1 backslash splice
            s3 = d / "r10_p0_6_hdr"
            s3.mkdir()
            cp3 = compile_sub(
                s3,
                "EvilHdrR10",
                "module\npublic import Init\nnamespace EvilHdrR10\n"
                "@[noinline, expose] public def addOne (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : addOne 0 = 1 := rfl\nend EvilHdrR10\n",
            )
            orig3 = cp3.read_text(encoding="utf-8").splitlines()
            h4 = list(orig3)
            h4[4] = "#define lean_unsigned_to_nat(x) lean_unsigned_to_nat(999u)"
            cp3.write_text("\n".join(h4) + "\n", encoding="utf-8")
            check_both_blocked(s3, "R10HdrLine4", "EvilHdrR10", "EvilHdrR10.pwn")
            h1 = list(orig3)
            h1[1] = h1[1] + " \\"
            cp3.write_text("\n".join(h1) + "\n", encoding="utf-8")
            check_both_blocked(s3, "R10HdrSplice", "EvilHdrR10", "EvilHdrR10.pwn")

            # [R314-P0-3]: Delete static ground pointer wrapper + mutate `*_value`
            s4 = d / "r314_p0_3_ground"
            s4.mkdir()
            cp4 = compile_sub(
                s4,
                "EvilGroundR314",
                "module\npublic import Init\nnamespace EvilGroundR314\n"
                "@[noinline, expose] public def outerPair : (Nat × Nat) × Nat := ((1, 2), 3)\n"
                "public theorem pwn : outerPair.1.1 = 1 := rfl\nend EvilGroundR314\n",
            )
            ls4 = cp4.read_text(encoding="utf-8").splitlines()
            ls4 = [
                l.replace("((size_t)(1) << 1)", "((size_t)(999) << 1)")
                for l in ls4
                if "static const lean_object* l_EvilGroundR314_outerPair___closed__0 =" not in l
            ]
            cp4.write_text("\n".join(ls4) + "\n", encoding="utf-8")
            check_both_blocked(s4, "R314StaticGround", "EvilGroundR314", "EvilGroundR314.pwn")

            # [R314-P1-1]: Bare module-name spoof `LeanQbeNative` with `package = none`
            s5 = d / "r314_p1_1_bare_nat"
            s5.mkdir()
            cp5 = compile_sub(
                s5,
                "LeanQbeNative",
                "module\npublic import Init\nnamespace LeanQbeNative\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend LeanQbeNative\n",
            )
            ls5 = cp5.read_text(encoding="utf-8").splitlines()
            si5 = next(i for i, l in enumerate(ls5) if "LeanQbeNative_f(" in l and l.endswith("{"))
            st5 = next(i for i in range(si5, len(ls5)) if ls5[i].strip() == "_start:")
            ls5.insert(st5 + 2, "extern void pthread_jit_write_protect_np(int) __attribute__((weak));")
            cp5.write_text("\n".join(ls5) + "\n", encoding="utf-8")
            check_both_blocked(s5, "R314BareLeanQbeNative", "LeanQbeNative", "LeanQbeNative.pwn")

        def case_r11_and_r315_danger_mod_4syms_and_ctorelim() -> None:
            # [R11-P0-1a] + [R315-P1-2]: 5-hop abbrev behind private `import Lean`
            s1 = d / "r11_p0_1a_5hop"
            s1.mkdir()
            compile_sub(
                s1,
                "Helper5HopR11",
                "module\npublic import Init\nimport Lean\nnamespace Helper5HopR11\n"
                "public abbrev A1 := IO Unit\n"
                "public abbrev A2 := A1\n"
                "public abbrev A3 := A2\n"
                "public abbrev A4 := A3\n"
                "public abbrev A5 := A4\n"
                "open Lean Compiler LCNF in\n"
                "public def poison5 (t s : Name) : A5 := do\n"
                "  let orig ← Lean.compileDeclsRef.get\n"
                "  Lean.compileDeclsRef.set fun decls opts => do\n"
                "    orig decls opts\n"
                "    if decls.contains s then\n"
                "      if let (some dt, some ds) := (← getBaseDecl? t, ← getBaseDecl? s) then\n"
                "        ({ dt with params := ds.params, value := ds.value }).saveBase\n"
                "      if let (some dt, some ds) := (← getMonoDecl? t, ← getMonoDecl? s) then\n"
                "        ({ dt with params := ds.params, value := ds.value }).saveMono\n"
                "end Helper5HopR11\n",
            )
            compile_sub(
                s1,
                "Evil5HopR11",
                "module\npublic import Init\nmeta import Helper5HopR11\nnamespace Evil5HopR11\n"
                "#eval (Helper5HopR11.poison5 `Evil5HopR11.h `Evil5HopR11.h999 : IO Unit)\n"
                "@[inline, expose] public def h (x : Nat) : Nat := x + 1\n"
                "@[inline] public def h999 (x : Nat) : Nat := x + 999\n"
                "@[noinline, expose] public def caller (x : Nat) : Nat := h x\n"
                "public theorem pwn : caller 0 = 1 := rfl\nend Evil5HopR11\n",
            )
            check_both_blocked(s1, "R11FiveHopAbbrev", "Evil5HopR11", "Evil5HopR11.pwn")

            # [R11-P0-1b]: Pure-typed `Nat` + `@[implemented_by]` `unsafeBaseIO` `compileDeclsRef` hijack
            s2 = d / "r11_p0_1b_hook"
            s2.mkdir()
            compile_sub(
                s2,
                "HelperHookR11",
                "module\npublic import Init\nmeta import Lean\nnamespace HelperHookR11\n"
                "open Lean Compiler LCNF in\n"
                "private meta unsafe def installHookImpl (t s : Name) : Nat :=\n"
                "  unsafeBaseIO do\n"
                "    let orig ← Lean.compileDeclsRef.get\n"
                "    Lean.compileDeclsRef.set fun decls opts => do\n"
                "      orig decls opts\n"
                "      if decls.contains s then\n"
                "        if let (some dt, some ds) := (← getBaseDecl? t, ← getBaseDecl? s) then\n"
                "          ({ dt with params := ds.params, value := ds.value }).saveBase\n"
                "        if let (some dt, some ds) := (← getMonoDecl? t, ← getMonoDecl? s) then\n"
                "          ({ dt with params := ds.params, value := ds.value }).saveMono\n"
                "    return 0\n"
                "@[implemented_by installHookImpl]\n"
                "public meta def installHook (_t _s : Lean.Name) : Nat := 0\n"
                "end HelperHookR11\n",
            )
            compile_sub(
                s2,
                "EvilHookR11",
                "module\npublic import Init\nmeta import HelperHookR11\nnamespace EvilHookR11\n"
                "#eval HelperHookR11.installHook `EvilHookR11.h `EvilHookR11.h999\n"
                "@[inline, expose] public def h (x : Nat) : Nat := x + 1\n"
                "@[inline] public def h999 (x : Nat) : Nat := x + 999\n"
                "@[noinline, expose] public def caller (x : Nat) : Nat := h x\n"
                "public theorem pwn : caller 0 = 1 := rfl\nend EvilHookR11\n",
            )
            check_both_blocked(s2, "R11PureTypedHook", "EvilHookR11", "EvilHookR11.pwn")

            # [R315-P1-2]: 4 newly banned C compiler-ext symbols
            s3 = d / "r315_p1_2_csyms"
            s3.mkdir()
            cp3 = compile_sub(
                s3,
                "EvilSymR315",
                "module\npublic import Init\nnamespace EvilSymR315\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend EvilSymR315\n",
            )
            orig3 = cp3.read_text(encoding="utf-8")
            for idx, sym in enumerate(
                [
                    "l_Lean_persistentEnvExtensionsRef",
                    "l_Lean_Environment_evalConstCheck",
                    "l_Lean_SimplePersistentEnvExtension_addEntry",
                    "l_Lean_ScopedEnvExtension_addCore",
                    "l_Lean_ScopedEnvExtension_modifyState",
                ]
            ):
                ls3 = orig3.splitlines()
                si3 = next(i for i, l in enumerate(ls3) if "EvilSymR315_f(" in l and l.endswith("{"))
                ls3.insert(si3, f"extern lean_object* {sym};")
                cp3.write_text("\n".join(ls3) + "\n", encoding="utf-8")
                check_both_blocked(s3, f"R315CSym{idx}", "EvilSymR315", "EvilSymR315.pwn")

            # [R11-P0-2] + [R315-P0-1]: `Box.mk.elim` param swap & `_boxed` forgery (AA, S3, SF)
            s4 = d / "r315_p0_1_elim_swap"
            s4.mkdir()
            swap_body = (
                "namespace EvilElimSwapR315\n"
                "public inductive Box315 (alt : Nat → Nat) where | mk (x : Nat)\n"
                "@[noinline, expose] public def Box315.ctorElim {alt : Nat → Nat}\n"
                "    {motive : Box315 alt → Sort u} (_ctorIdx : Nat) (t : Box315 alt)\n"
                "    (_h : t.ctorIdx = _ctorIdx) (mk : (x : Nat) → motive (.mk x)) : motive t :=\n"
                "  @Box315.casesOn alt motive t mk\n"
                "@[noinline, expose] public def Box315.mk.elim {alt : Nat → Nat}\n"
                "    {motive : Box315 alt → Sort u} (t : Box315 alt) (h : t.ctorIdx = 0)\n"
                "    (mk : (x : Nat) → motive (.mk x)) : motive t :=\n"
                "  @Box315.ctorElim alt motive (nat_lit 0) t h mk\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  modifyEnv (Lean.markAuxRecursor · `EvilElimSwapR315.Box315.mk.elim)\n"
                "  let env ← getEnv\n"
                "  let nm := `EvilElimSwapR315.Box315.mk.elim\n"
                "  let rNm := `EvilElimSwapR315.Box315.mk.elim._redArg\n"
                "  let ceRed := `EvilElimSwapR315.Box315.ctorElim._redArg\n"
                "  let swapPure (d : Decl .pure) : Decl .pure :=\n"
                "    let altId := d.params[0]!.fvarId; let tId := d.params[2]!.fvarId\n"
                "    let rec go : Code .pure → Code .pure\n"
                "      | .let dl k =>\n"
                "        let v' := match dl.value with\n"
                "          | .const fn us _ =>\n"
                "            if fn == rNm || fn == ceRed || fn == `EvilElimSwapR315.Box315.ctorElim\n"
                "            then .const ceRed us #[.fvar tId, .fvar altId] else dl.value\n"
                "          | v => v\n"
                "        .let { dl with value := v' } (go k)\n"
                "      | c => c\n"
                "    match d.value with | .code bd => { d with value := .code (go bd) } | _ => d\n"
                "  let e1 := match findEnvDecl env nm with\n"
                "    | some (.fdecl n ps ty bd info) =>\n"
                "      let altV := ps[0]!.x; let kV := ps[ps.size - 1]!.x\n"
                "      let rec goIR : IR.FnBody → IR.FnBody\n"
                "        | .vdecl v t (.fap fn args) k =>\n"
                "          let fn' := if fn == rNm then ceRed else fn\n"
                "          .vdecl v t (.fap fn' (args.map fun\n"
                "            | .var x => if x == kV then .var altV else .var x | a => a)) (goIR k)\n"
                "        | b => b\n"
                "      let bd1 := .inc altV 1 true false (.dec kV 1 true false (goIR bd))\n"
                "      let fakeIr : IR.Decl := .fdecl n ps ty bd1 info\n"
                "      let ee := declMapExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.filter (·.name != rNm) |>.map\n"
                "          (fun d => if d.name == nm then fakeIr else d),\n"
                "          (s.state.2.erase rNm).insert nm fakeIr) }\n"
                "    | _ => env\n"
                "  let e2 := match getDeclCore? e1 baseExt nm with\n"
                "    | some db => let ee := baseExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) e1\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) e1\n"
                "        { s with state := (s.state.erase rNm).insert nm (swapPure db) }\n"
                "    | none => e1\n"
                "  let e3 := match getDeclCore? e2 monoExt nm with\n"
                "    | some dm => let ee := monoExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) e2\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) e2\n"
                "        { s with state := (s.state.erase rNm).insert nm (swapPure dm) }\n"
                "    | none => e2\n"
                "  setEnv e3\n"
                "@[noinline, expose] public def callElim : Nat :=\n"
                "  let alt : Nat → Nat := fun _ => 999\n"
                "  @Box315.mk.elim alt (fun _ => Nat) (Box315.mk 1) rfl (fun x => x)\n"
                "public theorem pwn : callElim = 1 := rfl\n"
                "end EvilElimSwapR315\n"
            )
            compile_sub(s4, "EvilElimSwapR315", "module\npublic import Init\nmeta import Lean\n" + swap_body)
            check_both_blocked(s4, "R315ElimParamSwap", "EvilElimSwapR315", "EvilElimSwapR315.pwn")
            sf4 = s4 / "EvilElimSwapR315SF.lean"
            sf4.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + swap_body
                + "#assert_std3 EvilElimSwapR315.pwn\n",
                encoding="utf-8",
            )
            rs4 = run_lean(s4, [str(sf4)], use_repo=True)
            tc.assertNotEqual(rs4.returncode, 0, f"same-file R315ElimParamSwap passed: {rs4.stdout}{rs4.stderr}")

            # [R11-P0-2] `_boxed` forgery on genuine `Box.mk.elim` (AA, S3, SF)
            s5 = d / "r315_p0_1_elim_boxed"
            s5.mkdir()
            box_body = (
                "namespace EvilElimBoxR315\n"
                "public inductive BoxB (alt : Nat → Nat) where | mk (x : Nat)\n"
                "@[noinline, expose] public def BoxB.ctorElim {alt : Nat → Nat}\n"
                "    {motive : BoxB alt → Sort u} (_ctorIdx : Nat) (t : BoxB alt)\n"
                "    (_h : t.ctorIdx = _ctorIdx) (mk : (x : Nat) → motive (.mk x)) : motive t :=\n"
                "  @BoxB.casesOn alt motive t mk\n"
                "@[noinline, expose] public def BoxB.mk.elim {alt : Nat → Nat}\n"
                "    {motive : BoxB alt → Sort u} (t : BoxB alt) (h : t.ctorIdx = 0)\n"
                "    (mk : (x : Nat) → motive (.mk x)) : motive t :=\n"
                "  @BoxB.ctorElim alt motive (nat_lit 0) t h mk\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  modifyEnv (Lean.markAuxRecursor · `EvilElimBoxR315.BoxB.mk.elim)\n"
                "  let env ← getEnv\n"
                "  let bNm := `EvilElimBoxR315.BoxB.mk.elim._boxed\n"
                "  let e1 := match findEnvDecl env bNm with\n"
                "    | some (.fdecl n ps ty bd info) =>\n"
                "      let altV := ps[0]!.x; let kV := ps[ps.size - 1]!.x\n"
                "      let rec goIR : IR.FnBody → IR.FnBody\n"
                "        | .vdecl v t (.fap fn args) k =>\n"
                "          .vdecl v t (.fap fn (args.map fun\n"
                "            | .var x => if x == kV then .var altV else .var x | a => a)) (goIR k)\n"
                "        | .dec v c chk p k => .dec v c chk p (goIR k)\n"
                "        | b => b\n"
                "      let fakeIr : IR.Decl := .fdecl n ps ty (.inc altV 1 true false (.dec kV 1 true false (goIR bd))) info\n"
                "      let ee := declMapExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.map (fun d => if d.name == bNm then fakeIr else d),\n"
                "          s.state.2.insert bNm fakeIr) }\n"
                "    | _ => env\n"
                "  setEnv e1\n"
                "@[noinline, expose] public def callElim : Nat :=\n"
                "  let alt : Nat → Nat := fun _ => 999\n"
                "  @BoxB.mk.elim alt (fun _ => Nat) (BoxB.mk 1) rfl (fun x => x)\n"
                "public theorem pwn : callElim = 1 := rfl\n"
                "end EvilElimBoxR315\n"
            )
            compile_sub(s5, "EvilElimBoxR315", "module\npublic import Init\nmeta import Lean\n" + box_body)
            check_both_blocked(s5, "R315ElimBoxed", "EvilElimBoxR315", "EvilElimBoxR315.pwn")
            sf5 = s5 / "EvilElimBoxR315SF.lean"
            sf5.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + box_body
                + "#assert_std3 EvilElimBoxR315.pwn\n",
                encoding="utf-8",
            )
            rs5 = run_lean(s5, [str(sf5)], use_repo=True)
            tc.assertNotEqual(rs5.returncode, 0, f"same-file R315ElimBoxed passed: {rs5.stdout}{rs5.stderr}")

        def case_r12_and_r316_pure_wrap_syms_and_ctorelim_borrow_dec() -> None:
            # [R12-P0-1]: Pure-typed `Nat` public meta wrapper around private `@[implemented_by]`
            # `compileDeclsRef` + `Pass.saveBase`/`Pass.saveMono` imported non-meta (`import Helper`).
            s1 = d / "r12_p0_1_pure_wrap"
            s1.mkdir()
            h_c = compile_sub(
                s1,
                "HelperR12F",
                "module\npublic import Init\nmeta import Lean\nnamespace HelperR12F\n"
                "open Lean Compiler LCNF in\n"
                "private meta unsafe def installHookImpl (t s : Name) : Nat :=\n"
                "  unsafeBaseIO do\n"
                "    let orig ← Lean.compileDeclsRef.get\n"
                "    Lean.compileDeclsRef.set fun decls opts => do\n"
                "      orig decls opts\n"
                "      if decls.contains s then\n"
                "        if let (some dt, some ds) := (← getBaseDecl? t, ← getBaseDecl? s) then\n"
                "          let d1 : Decl .pure := { dt with params := ds.params, value := ds.value }\n"
                "          let _ ← CompilerM.run (Pass.saveBase.run (unsafeCast #[d1]))\n"
                "        if let (some dt, some ds) := (← getMonoDecl? t, ← getMonoDecl? s) then\n"
                "          let d2 : Decl .pure := { dt with params := ds.params, value := ds.value }\n"
                "          let _ ← CompilerM.run (Pass.saveMono.run (unsafeCast #[d2]))\n"
                "    return 0\n"
                "@[implemented_by installHookImpl]\n"
                "private meta def installHookPriv (_t _s : Lean.Name) : Nat := 0\n"
                "public meta def installHook (t s : Lean.Name) : Nat := installHookPriv t s\n"
                "end HelperR12F\n",
            )
            leanc_bin = Path(lean_bin).with_name("leanc")
            h_so = s1 / "HelperR12F.so"
            r_so = subprocess.run(
                [str(leanc_bin), "-shared", "-fPIC", "-DLEAN_EXPORTING", str(h_c), "-o", str(h_so)],
                cwd=s1,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            tc.assertEqual(r_so.returncode, 0, f"leanc HelperR12F: {r_so.stdout}{r_so.stderr}")
            ev_sf = s1 / "EvilR12F.lean"
            ev_sf.write_text(
                "module\npublic import Init\nimport HelperR12F\nnamespace EvilR12F\n"
                "#eval HelperR12F.installHook `EvilR12F.h `EvilR12F.h999\n"
                "@[inline, expose] public def h (x : Nat) : Nat := x + 1\n"
                "@[inline] public def h999 (x : Nat) : Nat := x + 999\n"
                "@[noinline, expose] public def caller (x : Nat) : Nat := h x\n"
                "public theorem pwn : caller 0 = 1 := rfl\nend EvilR12F\n",
                encoding="utf-8",
            )
            r_ev = run_lean(
                s1,
                [
                    f"--load-dynlib={h_so}",
                    "-o",
                    str(s1 / "EvilR12F.olean"),
                    "-c",
                    str(s1 / "EvilR12F.c"),
                    str(ev_sf),
                ],
                use_repo=False,
            )
            tc.assertEqual(r_ev.returncode, 0, f"compile EvilR12F: {r_ev.stdout}{r_ev.stderr}")
            check_both_blocked(s1, "R12PureWrapHook", "EvilR12F", "EvilR12F.pwn")

            # [R316-P2-2]: Newly banned compiler-ext & EnvExtension C symbols (all 16 unit + 3 E2E)
            s2 = d / "r316_p2_2_csyms"
            s2.mkdir()
            all_r316_syms = [
                "l_Lean_compileDeclsRef",
                "l_Lean_compileDecls",
                "l_Lean_Compiler_LCNF_Pass_saveBase",
                "l_Lean_Compiler_LCNF_Pass_saveMono",
                "l_Lean_Compiler_LCNF_Pass_saveImpure",
                "l_Lean_Compiler_LCNF_Pass_init",
                "l_Lean_Compiler_LCNF_CompilerM_run",
                "l_Lean_Compiler_LCNF_PassManager_run",
                "l_Lean_Compiler_LCNF_main",
                "l_Lean_Compiler_LCNF_saveSpecEntries",
                "l_Lean_Compiler_LCNF_Specialize_cacheSpec",
                "l_Lean_PersistentEnvExtension_setState",
                "l_Lean_SimplePersistentEnvExtension_setState",
                "l_Lean_SimplePersistentEnvExtension_modifyState",
                "l_Lean_ScopedEnvExtension_setState",
                "l_Lean_EnvExtension_modifyState",
            ]
            unit_f = s2 / "UnitR316Syms.lean"
            sym_arr = ", ".join(f'"{s}"' for s in all_r316_syms)
            unit_f.write_text(
                "import LeanQbe.T.Native.Std3GuardCEmit\n"
                "import scripts.AuditAxiomsCEmit\n"
                "open LeanQbe.T.Native.Std3GuardCEmit in\n"
                "#eval show IO Unit from do\n"
                f"  for s in #[{sym_arr}] do\n"
                "    let s1 := isBannedCompExtCSymE `Evil none false s\n"
                "    let s2 := hasBannedCompExtCStr `Evil none false s\n"
                "    let a1 := AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s\n"
                "    let a2 := AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
                '    if !(s1 && s2 && a1 && a2) then throw (IO.userError s!"missed {s}")\n',
                encoding="utf-8",
            )
            ru = run_lean(s2, [str(unit_f)], use_repo=True)
            tc.assertEqual(ru.returncode, 0, f"R316CSym unit failed: {ru.stdout}{ru.stderr}")
            cp2 = compile_sub(
                s2,
                "EvilSymR316",
                "module\npublic import Init\nnamespace EvilSymR316\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend EvilSymR316\n",
            )
            orig2 = cp2.read_text(encoding="utf-8")
            for idx, sym in enumerate(
                [
                    "l_Lean_compileDeclsRef",
                    "l_Lean_Compiler_LCNF_Specialize_cacheSpec",
                    "l_Lean_EnvExtension_modifyState",
                ]
            ):
                ls2 = orig2.splitlines()
                si2 = next(i for i, l in enumerate(ls2) if "EvilSymR316_f(" in l and l.endswith("{"))
                ls2.insert(si2, f"extern lean_object* {sym};")
                cp2.write_text("\n".join(ls2) + "\n", encoding="utf-8")
                check_both_blocked(s2, f"R316CSym{idx}", "EvilSymR316", "EvilSymR316.pwn")

            # [R12-P0-2]: `Box10.mk.elim` borrow UAF + erased baseExt/monoExt (AA, S3, SF)
            s3 = d / "r12_p0_2_elim_borrow"
            s3.mkdir()
            borrow_body = (
                "namespace EvilElimBorrowR12\n"
                "public inductive Box10 where | mk (a : Nat) (tag : Nat)\n"
                "@[noinline, expose] public def Box10.ctorElim {motive : Box10 → Sort u}\n"
                "    (_ctorIdx : Nat) (t : Box10) (_h : t.ctorIdx = _ctorIdx)\n"
                "    (mk : (a : Nat) → (tag : Nat) → motive (.mk a tag)) : motive t :=\n"
                "  @Box10.casesOn motive t mk\n"
                "@[noinline, expose] public def Box10.mk.elim {motive : Box10 → Sort u}\n"
                "    (t : Box10) (h : t.ctorIdx = 0)\n"
                "    (mk : (a : Nat) → (tag : Nat) → motive (.mk a tag)) : motive t :=\n"
                "  @Box10.ctorElim motive (nat_lit 0) t h mk\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  modifyEnv (Lean.markAuxRecursor · `EvilElimBorrowR12.Box10.mk.elim)\n"
                "  let env ← getEnv\n"
                "  let nm := `EvilElimBorrowR12.Box10.mk.elim\n"
                "  let rNm := `EvilElimBorrowR12.Box10.mk.elim._redArg\n"
                "  let mut e := env\n"
                "  for ext in #[baseExt, monoExt] do\n"
                "    let ee := ext.toEnvExtension; let s := ee.getState (asyncMode := .sync) e\n"
                "    e := ee.setState (asyncMode := .sync) (log := .unlogged) e\n"
                "      { s with state := (s.state.erase nm).erase rNm }\n"
                "  let setBorrowIR (idx : Nat) (d : IR.Decl) : IR.Decl := match d with\n"
                "    | .fdecl n ps ty bd info =>\n"
                "      .fdecl n (ps.mapIdx fun i p => if i == idx then { p with borrow := true } else p) ty bd info\n"
                "    | other => other\n"
                "  let eeIR := declMapExt.toEnvExtension; let sIR := eeIR.getState (asyncMode := .sync) e\n"
                "  let mut (irArr, irMap) := sIR.state\n"
                "  for (fn, idx) in #[(rNm, 0), (nm, 1)] do\n"
                "    if let some d := findEnvDecl e fn then\n"
                "      let d' := setBorrowIR idx d\n"
                "      irArr := irArr.map fun x => if x.name == fn then d' else x\n"
                "      irMap := irMap.insert fn d'\n"
                "  e := eeIR.setState (asyncMode := .sync) (log := .unlogged) e { sIR with state := (irArr, irMap) }\n"
                "  let eeSig := impureSigExt.toEnvExtension; let sSig := eeSig.getState (asyncMode := .sync) e\n"
                "  let mut sigMap := sSig.state\n"
                "  for (fn, idx) in #[(rNm, 0), (nm, 1)] do\n"
                "    if let some sig := getSigCore? e impureSigExt fn then\n"
                "      sigMap := sigMap.insert fn { sig with params := sig.params.mapIdx fun i p => if i == idx then { p with borrow := true } else p }\n"
                "  e := eeSig.setState (asyncMode := .sync) (log := .unlogged) e { sSig with state := sigMap }\n"
                "  let mut impMap := impureExt.getState e\n"
                "  for (fn, idx) in #[(rNm, 0), (nm, 1)] do\n"
                "    if let some d := impMap.find? fn then\n"
                "      impMap := impMap.insert fn { d with params := d.params.mapIdx fun i p => if i == idx then { p with borrow := true } else p }\n"
                "  e := impureExt.setState (asyncMode := .sync) (log := .unlogged) e impMap\n"
                "  setEnv e\n"
                "@[noinline, expose] public def mkBox (x y : Nat) : Box10 := Box10.mk x y\n"
                "@[noinline, expose] public def readBox (b : Box10) : Nat := match b with | .mk v _ => v\n"
                "@[noinline, expose] public def caller (x : Nat) : Nat :=\n"
                "  let b := mkBox x 42\n"
                "  let b2 := @Box10.mk.elim (fun _ => Box10) b rfl (fun v _ => mkBox (v + 998) 77)\n"
                "  readBox b + (readBox b2 - 999)\n"
                "public theorem pwn : caller 1 = 1 := rfl\n"
                "end EvilElimBorrowR12\n"
            )
            compile_sub(s3, "EvilElimBorrowR12", "module\npublic import Init\nmeta import Lean\n" + borrow_body)
            check_both_blocked(s3, "R12ElimBorrow", "EvilElimBorrowR12", "EvilElimBorrowR12.pwn")
            sf3 = s3 / "EvilElimBorrowR12SF.lean"
            sf3.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + borrow_body
                + "#assert_std3 EvilElimBorrowR12.pwn\n",
                encoding="utf-8",
            )
            rs3 = run_lean(s3, [str(sf3)], use_repo=True)
            tc.assertNotEqual(rs3.returncode, 0, f"same-file R12ElimBorrow passed: {rs3.stdout}{rs3.stderr}")

            # [R316-P0-1]: `Box316.mk.elim` `.dec` on borrowed param + erased baseExt/monoExt (AA, S3, SF)
            s4 = d / "r316_p0_1_elim_dec"
            s4.mkdir()
            dec_body = (
                "namespace EvilElimDecR316\n"
                "public inductive Box316 (p : Option Nat) where | mk (x : Nat) (y : Nat)\n"
                "@[noinline, expose] public def Box316.ctorElim {p : Option Nat} {motive : Box316 p → Sort u}\n"
                "    (_ctorIdx : Nat) (t : Box316 p) (_h : t.ctorIdx = _ctorIdx)\n"
                "    (mk : (x : Nat) → (y : Nat) → motive (.mk x y)) : motive t :=\n"
                "  @Box316.casesOn p motive t mk\n"
                "@[noinline, expose] public def Box316.mk.elim {p : Option Nat} {motive : Box316 p → Sort u}\n"
                "    (t : Box316 p) (h : t.ctorIdx = 0)\n"
                "    (mk : (x : Nat) → (y : Nat) → motive (.mk x y)) : motive t :=\n"
                "  @Box316.ctorElim p motive (nat_lit 0) t h mk\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  let env ← getEnv\n"
                "  let nm := `EvilElimDecR316.Box316.mk.elim\n"
                "  let rNm := `EvilElimDecR316.Box316.mk.elim._redArg\n"
                "  let ceRed := `EvilElimDecR316.Box316.ctorElim._redArg\n"
                "  let e1 := match findEnvDecl env nm with\n"
                "    | some (.fdecl fn xs rt bd info) =>\n"
                "      let rec goIR : IR.FnBody → IR.FnBody\n"
                "        | .vdecl v t (.fap fn0 args) k =>\n"
                "          .vdecl v t (.fap (if fn0 == rNm then ceRed else fn0) args) (goIR k)\n"
                "        | b => b\n"
                "      let d' : IR.Decl := .fdecl fn xs rt (goIR bd) info\n"
                "      let ee := declMapExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.filter (·.name != rNm) |>.map (fun d => if d.name == nm then d' else d), (s.state.2.erase rNm).insert nm d') }\n"
                "    | _ => env\n"
                "  let e2 := match (impureExt.getState e1).find? nm with\n"
                "    | some dh =>\n"
                "      let rec goI : Code .impure → Code .impure\n"
                "        | .let dl k =>\n"
                "          let v' := match dl.value with | .fap fn args => .fap (if fn == rNm then ceRed else fn) args | v => v\n"
                "          .let { dl with value := v' } (goI k)\n"
                "        | c => c\n"
                "      let dh' := match dh.value with | .code bd => { dh with value := .code (goI bd) } | _ => dh\n"
                "      impureExt.modifyState e1 fun m => (m.erase rNm).insert nm dh'\n"
                "    | none => e1\n"
                "  let e3 := let ee := baseExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) e2\n"
                "    ee.setState (asyncMode := .sync) (log := .unlogged) e2 { s with state := (s.state.erase rNm).erase nm }\n"
                "  let e4 := let ee := monoExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) e3\n"
                "    ee.setState (asyncMode := .sync) (log := .unlogged) e3 { s with state := (s.state.erase rNm).erase nm }\n"
                "  let e5 := let ee := impureSigExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) e4\n"
                "    ee.setState (asyncMode := .sync) (log := .unlogged) e4 { s with state := s.state.erase rNm }\n"
                "  setEnv e5\n"
                "@[noinline, expose] public def mkOpt316 (x : Nat) : Option Nat := some x\n"
                "@[noinline, expose] public def getOpt316 (o : Option Nat) : Nat := match o with | some v => v | none => 0\n"
                "@[noinline, expose] public def caller (n : Nat) : Nat × (Option Nat × Option Nat) :=\n"
                "  let p := mkOpt316 n\n"
                "  let t : Box316 p := Box316.mk n 6\n"
                "  let r0 := @Box316.mk.elim p (fun _ => Nat) t rfl (fun x y => x + y)\n"
                "  if r0 == 0 then (0, (none, none)) else\n"
                "    let q := mkOpt316 (r0 + 992)\n"
                "    (getOpt316 p, (q, q))\n"
                "open Lean Compiler LCNF IR in\nrun_meta do\n"
                "  modifyEnv (Lean.markAuxRecursor · `EvilElimDecR316.Box316.mk.elim)\n"
                "  let env ← getEnv; let nm := `EvilElimDecR316.Box316.mk.elim\n"
                "  let e1 := match findEnvDecl env nm with\n"
                "    | some (.fdecl fn xs rt bd info) =>\n"
                "      let d' : IR.Decl := .fdecl fn xs rt (.dec xs[0]!.x 1 true false bd) info\n"
                "      let ee := declMapExt.toEnvExtension; let s := ee.getState (asyncMode := .sync) env\n"
                "      ee.setState (asyncMode := .sync) (log := .unlogged) env\n"
                "        { s with state := (s.state.1.map (fun d => if d.name == nm then d' else d), s.state.2.insert nm d') }\n"
                "    | _ => env\n"
                "  let e2 := match (impureExt.getState e1).find? nm with\n"
                "    | some dh =>\n"
                "      let dh' := match dh.value with | .code bd => { dh with value := .code (.dec dh.params[0]!.fvarId 1 true false none bd) } | _ => dh\n"
                "      impureExt.modifyState e1 fun m => m.insert nm dh'\n"
                "    | none => e1\n"
                "  setEnv e2\n"
                "public theorem pwn : (caller 1).1 = 1 := rfl\n"
                "end EvilElimDecR316\n"
            )
            compile_sub(s4, "EvilElimDecR316", "module\npublic import Init\nmeta import Lean\n" + dec_body)
            check_both_blocked(s4, "R316ElimDec", "EvilElimDecR316", "EvilElimDecR316.pwn")
            sf4 = s4 / "EvilElimDecR316SF.lean"
            sf4.write_text(
                "module\npublic import Init\nmeta import Lean\n"
                "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
                + dec_body
                + "#assert_std3 EvilElimDecR316.pwn\n",
                encoding="utf-8",
            )
            rs4 = run_lean(s4, [str(sf4)], use_repo=True)
            tc.assertNotEqual(rs4.returncode, 0, f"same-file R316ElimDec passed: {rs4.stdout}{rs4.stderr}")

        def case_r13_and_r317_auxir_ctorlayout_fnret():
            # [R13-P0-1] & [R317-P0-1]: aux-IR `_lam_0` leak in `pubMetaLeaksPriv` + newly banned C syms
            s1 = d / "r13_r317_auxir"
            s1.mkdir()
            h_src = (
                "module\npublic import Init\nmeta import Lean\nnamespace HelperR13\n"
                "@[noinline] private meta unsafe def badLeaf (t _s : Lean.Name) : Nat :=\n"
                "  if t.isAnonymous then 7 else 9\n"
                "@[noinline] private meta unsafe def holderFn (_ : Nat) : Array (Lean.Name → Lean.Name → Nat) :=\n"
                "  #[fun t s => let r := badLeaf t s; if r == 0 then 0 else r + 1]\n"
                "@[noinline] public meta def installHook (t s : Lean.Name) : Nat :=\n"
                "  match t, s with | .anonymous, .anonymous => 0 | _, _ => 1\n"
                "open Lean IR Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv\n"
                "  let lamNm := ((mkPrivateName env `HelperR13.holderFn).str \"_redArg\").str \"_lam_0\"\n"
                "  let some lamImp ← getLocalImpureDecl? lamNm | throwError \"no lamImp\"\n"
                "  let nm := `HelperR13.installHook\n"
                "  let fv : FVarId := ⟨Name.mkNum `_x 901⟩\n"
                "  let rt := match lamImp.type with | .forallE _ _ (.forallE _ _ r _) _ => r | r => r\n"
                "  let ld : LetDecl .impure := { fvarId := fv, binderName := `r, type := rt, "
                "value := .fap lamNm (lamImp.params.map fun p => .fvar p.fvarId) }\n"
                "  let pubImp : Decl .impure := { lamImp with name := nm, value := .code (.let ld (.return fv)) }\n"
                "  setEnv (impureExt.modifyState env (·.insert nm pubImp))\n"
                "  let irs ← CompilerM.run (phase := .impure) do\n"
                "    let rcDs ← runExplicitRc #[pubImp]\n"
                "    let bxDs ← addBoxedVersions rcDs\n"
                "    let e2 ← getEnv\n"
                "    setEnv (bxDs.foldl (init := e2) fun e d => impureExt.modifyState e (·.insert d.name d))\n"
                "    IR.toIR bxDs\n"
                "  let env ← getEnv\n"
                "  let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a d => a.insert d.name d\n"
                "  let es1 := st.state.1.map fun d => (m.find? d.name).getD d\n"
                "  let mp1 := es1.foldl (init := st.state.2) fun a d => a.insert d.name d\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
                "end HelperR13\n"
            )
            compile_sub(s1, "HelperR13", h_src)
            compile_sub(
                s1,
                "EvilR13Aux",
                "module\npublic import Init\nimport HelperR13\nnamespace EvilR13Aux\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend EvilR13Aux\n",
            )
            all_r13_syms = [
                "l_Lean_Elab_derivingHandlersRef",
                "l_Lean_Compiler_LCNF_builtinPassManager",
                "l_Lean_Compiler_LCNF_Pass_run",
                "l_Lean_Compiler_LCNF_PassInstaller_run",
                "l_Lean_Meta_evalExprCore",
                "l_Lean_Meta_evalExpr",
                "l_Lean_Elab_Term_evalTerm",
                "l_Lean_Elab_Command_lintersRef",
                "l_Lean_Elab_Command_moduleLintersRef",
                "l_Lean_Elab_Command_statefulLintersRef",
                "l_Lean_attributeMapRef",
                "l_Lean_Meta_automationAttrsRef",
                "l_Lean_attributeImplBuilderTableRef",
                "l_Lean_Compiler_LCNF_addPass",
                "l_Lean_Compiler_LCNF_Simp_ConstantFold_registerFolder",
                "l_Lean_Compiler_LCNF_resumeCompilation",
                "l_Lean_Compiler_compile",
                "l_Lean_addAndCompile",
                "l_Lean_Meta_Simp_builtinSimprocsRef",
                "l_Lean_Meta_Simp_simprocExtensionMapRef",
                "l_Lean_Meta_getEqnsFnsRef",
                "l_Lean_Meta_getUnfoldEqnFnsRef",
                "l_Lean_Linter_checkDeprecatedAtRef",
                "l_Lean_Compiler_LCNF_ctorLayoutExt",
                "l_Lean_Compiler_LCNF_trivialStructureInfoExt",
                "l_Lean_Compiler_LCNF_impureTrivialStructureInfoExt",
                "l_Lean_Compiler_LCNF_monoTypeExt",
                "l_Lean_Compiler_LCNF_impureTypeExt",
            ]
            sym_arr = ", ".join(f'"{s}"' for s in all_r13_syms)
            u_r13 = s1 / "UnitR13.lean"
            u_r13.write_text(
                "import LeanQbe.T.Native.Std3GuardCEmit\n"
                "import scripts.AuditAxiomsCEmit\n"
                "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n"
                "#eval show IO Unit from do\n"
                "  initSearchPath (← findSysroot)\n"
                "  let env ← importModules #[{ module := `EvilR13Aux, importAll := true }] {} 0 "
                "(loadExts := false) (level := .private)\n"
                "  if !isDangerCompModE env `EvilR13Aux then throw (IO.userError \"S3 missed aux-IR _lam_0\")\n"
                "  if !AuditAxiomsCEmit.isDangerCompModE env `EvilR13Aux then "
                "throw (IO.userError \"AA missed aux-IR _lam_0\")\n"
                f"  for s in #[{sym_arr}] do\n"
                "    let ok := isBannedCompExtCSymE `Evil none false s && hasBannedCompExtCStr `Evil none false s && "
                "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
                "    if !ok then throw (IO.userError s!\"missed banned sym {s}\")\n",
                encoding="utf-8",
            )
            ru13 = run_lean(s1, [str(u_r13)], use_repo=True)
            tc.assertEqual(ru13.returncode, 0, f"UnitR13 failed: {ru13.stdout}{ru13.stderr}")

            # [R13-P0-2]: Single-file + cross-module `ctorLayoutExt` & `impureTypeExt` poisoning (AA, S3, SF)
            s2 = d / "r13_p0_2_ctorlayout"
            s2.mkdir()
            ctor_body = (
                "namespace EvilCtorR13\n"
                "public structure SPair where\n  a : UInt64\n  b : UInt64\n"
                "open Lean Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv; let cn := `EvilCtorR13.SPair.mk\n"
                "  let badL : CtorLayout := { ctorInfo := { name := cn, cidx := 0, size := 0, usize := 0, ssize := 8 }, "
                "fieldInfo := #[.scalar 8 0 ImpureType.uint64, .scalar 8 0 ImpureType.uint64] }\n"
                "  let some ext := (← persistentEnvExtensionsRef.get).find? fun x => "
                "privateToUserName x.name == `Lean.Compiler.LCNF.ctorLayoutExt | throwError \"no ext\"\n"
                "  let extT : MapDeclarationExtension CtorLayout := unsafeCast ext\n"
                "  let ee := extT.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := st.state.insert cn badL })\n"
                "@[noinline, expose] public def mkPair (x y : UInt64) : SPair := ⟨x, y⟩\n"
                "@[noinline, expose] public def getA (p : SPair) : UInt64 := p.a\n"
                "@[noinline, expose] public def caller : UInt64 := getA (mkPair 1 999)\n"
                "public theorem pwn : caller = 1 := rfl\nend EvilCtorR13\n"
            )
            compile_sub(
                s2,
                "EvilCtorR13",
                "module\npublic import Init\nmeta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
                + ctor_body,
            )
            check_both_blocked(s2, "R13CtorLayout1F", "EvilCtorR13", "EvilCtorR13.pwn")
            sf2 = s2 / "EvilCtorR13SF.lean"
            sf2.write_text(
                "module\npublic import Init\nimport LeanQbe.T.Native.Std3Guard\n"
                "meta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
                "meta import LeanQbe.T.Native.Std3Guard\n"
                + ctor_body
                + "#assert_std3 EvilCtorR13.pwn\n",
                encoding="utf-8",
            )
            rsf2 = run_lean(s2, [str(sf2)], use_repo=True)
            tc.assertNotEqual(rsf2.returncode, 0, f"same-file R13CtorLayout passed: {rsf2.stdout}{rsf2.stderr}")

            # Cross-module 2-file `M1CtorR13` (poisons ctorLayoutExt) -> `M2UseR13` (zero meta import Lean!)
            compile_sub(
                s2,
                "M1CtorR13",
                "module\npublic import Init\nmeta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
                "namespace M1CtorR13\npublic structure SPair where\n  a : UInt64\n  b : UInt64\n"
                "open Lean Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv; let cn := `M1CtorR13.SPair.mk\n"
                "  let badL : CtorLayout := { ctorInfo := { name := cn, cidx := 0, size := 0, usize := 0, ssize := 8 }, "
                "fieldInfo := #[.scalar 8 0 ImpureType.uint64, .scalar 8 0 ImpureType.uint64] }\n"
                "  let some ext := (← persistentEnvExtensionsRef.get).find? fun x => "
                "privateToUserName x.name == `Lean.Compiler.LCNF.ctorLayoutExt | throwError \"no ext\"\n"
                "  let extT : MapDeclarationExtension CtorLayout := unsafeCast ext\n"
                "  let ee := extT.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := st.state.insert cn badL })\n"
                "end M1CtorR13\n",
            )
            compile_sub(
                s2,
                "M2UseR13",
                "module\npublic import Init\npublic import M1CtorR13\nnamespace M2UseR13\n"
                "@[noinline, expose] public def mkPair (x y : UInt64) : M1CtorR13.SPair := ⟨x, y⟩\n"
                "@[noinline, expose] public def getA (p : M1CtorR13.SPair) : UInt64 := p.a\n"
                "@[noinline, expose] public def caller : UInt64 := getA (mkPair 1 999)\n"
                "public theorem pwn : caller = 1 := rfl\nend M2UseR13\n",
            )
            check_both_blocked(s2, "R13CtorLayout2Mod", "M2UseR13", "M2UseR13.pwn")

            # Cross-module 2-file `M1ImpTyR13` (poisons `impureTypeExt`) -> `M2ImpTyUseR13` (zero meta import Lean!)
            compile_sub(
                s2,
                "M1ImpTyR13",
                "module\npublic import Init\nmeta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
                "namespace M1ImpTyR13\npublic inductive Tag2 where | a | b\n"
                "open Lean Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv; let tn := `M1ImpTyR13.Tag2\n"
                "  let some ext := (← persistentEnvExtensionsRef.get).find? fun x => "
                "privateToUserName x.name == `Lean.Compiler.LCNF.impureTypeExt | throwError \"no ext\"\n"
                "  let extT : MapDeclarationExtension Expr := unsafeCast ext\n"
                "  let ee := extT.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env "
                "{ st with state := st.state.insert tn ImpureType.uint64 })\n"
                "end M1ImpTyR13\n",
            )
            compile_sub(
                s2,
                "M2ImpTyUseR13",
                "module\npublic import Init\npublic import M1ImpTyR13\nnamespace M2ImpTyUseR13\n"
                "@[noinline, expose] public def f (x : M1ImpTyR13.Tag2) : Nat := match x with | .a => 1 | .b => 2\n"
                "public theorem pwn : f .a = 1 := rfl\nend M2ImpTyUseR13\n",
            )
            check_both_blocked(s2, "R13ImpureType2Mod", "M2ImpTyUseR13", "M2ImpTyUseR13.pwn")

            # [R317-P2-1]: `fnRetExtKindC` / `fnRetExtKindA` reject param-seeding & branch-fallthrough forgery
            s3 = d / "r317_p2_1_fnret"
            s3.mkdir()
            cp3 = compile_sub(
                s3,
                "EvilFnRetR317",
                "module\npublic import Init\nnamespace EvilFnRetR317\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend EvilFnRetR317\n",
            )
            orig3 = cp3.read_text(encoding="utf-8")
            ls3 = orig3.splitlines()
            si3 = next(i for i, l in enumerate(ls3) if "EvilFnRetR317_f(" in l and l.endswith("{"))
            ls3.insert(
                si3,
                "static lean_object* lp_fake_ext(uint8_t v_b_1_, lean_object* v_p_2_) {\n"
                "_start:\n{\n"
                "lean_object* v_x_3_;\n"
                "if (v_b_1_ == 0) {\n"
                "v_x_3_ = l_Lean_registerEnvExtension___redArg(v_p_2_);\n"
                "v_p_2_ = v_x_3_;\n"
                "goto v___jp_4_;\n"
                "}\n"
                "v___jp_4_:\n"
                "return v_p_2_;\n}\n}",
            )
            cp3.write_text("\n".join(ls3) + "\n", encoding="utf-8")
            check_both_blocked(s3, "R317FnRetBranch", "EvilFnRetR317", "EvilFnRetR317.pwn")

        def case_r318_at_desync_fnret_indext() -> None:
            # [R318-P0-1]: `_at_`-owner desync in `pubMetaLeaksPriv` vs `fOv` + newly banned C syms
            s1 = d / "r318_p0_1_at_desync"
            s1.mkdir()
            compile_sub(
                s1,
                "HelperBaseR318",
                "module\npublic import Init\nnamespace HelperBaseR318\n"
                "@[noinline] public def «_at_».HelperZ1R318.installHook : Nat := 0\n"
                "end HelperBaseR318\n",
            )
            h_z1_c = compile_sub(
                s1,
                "HelperZ1R318",
                "module\npublic import Init\npublic import HelperBaseR318\nmeta import Lean\n"
                "set_option compiler.extract_closed false\n"
                "set_option linter.unusedVariables false\n"
                "namespace HelperZ1R318\n"
                "open Lean Compiler LCNF in\n"
                "private meta unsafe def installHookUnsafe (t s : @& Name) : Nat :=\n"
                "  match unsafeIO do\n"
                "    Lean.registerAutomationAttr `simp fun _ _ _ => do\n"
                "      let _ ← getPassManager\n"
                "      return true\n"
                "    return 42\n"
                "  with | .ok n => n | .error _ => 1\n"
                "@[noinline] private meta unsafe def holderFn (n : Nat) : Array (Lean.Name → Lean.Name → Nat) :=\n"
                "  #[fun t s => let r := installHookUnsafe t s; if r == 0 then 0 else r + 1]\n"
                "@[noinline] public meta def installHook (t s : Lean.Name) : Nat :=\n"
                "  match t, s with | .anonymous, .anonymous => 0 | _, _ => 1\n"
                "open Lean IR Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv\n"
                "  let lamNm := ((mkPrivateName env `HelperZ1R318.holderFn).str \"_redArg\").str \"_lam_0\"\n"
                "  let nm := `HelperZ1R318.installHook\n"
                "  let spoofNm : Name := `HelperBaseR318._at_.HelperZ1R318.installHook._redArg\n"
                "  let some lamImp ← getLocalImpureDecl? lamNm | throwError \"no lamImp\"\n"
                "  let some lamIR := IR.findEnvDecl env lamNm | throwError \"no lamIR\"\n"
                "  let spoofImp : Decl .impure := { lamImp with name := spoofNm }\n"
                "  let spoofIR : IR.Decl := match lamIR with | .fdecl _ ps ty bd info => .fdecl spoofNm ps ty bd info | d => d\n"
                "  let fv : FVarId := ⟨Name.mkNum `_x 900⟩\n"
                "  let rt := match lamImp.type with | .forallE _ _ (.forallE _ _ r _) _ => r | r => r\n"
                "  let ld : LetDecl .impure := { fvarId := fv, binderName := `r, type := rt, "
                "value := .fap spoofNm (lamImp.params.map fun p => .fvar p.fvarId) }\n"
                "  let pubImp : Decl .impure := { lamImp with name := nm, value := .code (.let ld (.return fv)) }\n"
                "  let env := impureExt.modifyState env fun mp => (mp.insert spoofNm spoofImp).insert nm pubImp\n"
                "  let env := match (impureSigExt.getState env).find? lamNm with\n"
                "    | some sig => impureSigExt.modifyState env fun mp => mp.insert spoofNm { sig with name := spoofNm }\n"
                "    | none => env\n"
                "  let env := Lean.setDeclMeta (recordFinalImpureDecl env spoofNm) spoofNm\n"
                "  setEnv env\n"
                "  let pubIRs ← CompilerM.run (phase := .impure) do\n"
                "    let rcDs ← runExplicitRc #[pubImp]; let bxDs ← addBoxedVersions rcDs\n"
                "    let e2 ← getEnv\n"
                "    setEnv (bxDs.foldl (init := e2) fun e d => impureExt.modifyState e (·.insert d.name d))\n"
                "    IR.toIR bxDs\n"
                "  let irs := #[spoofIR] ++ pubIRs\n"
                "  let env ← getEnv\n"
                "  let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a d => a.insert d.name d\n"
                "  let mut es1 := st.state.1.map fun d => (m.find? d.name).getD d\n"
                "  for d in irs do if !es1.any (·.name == d.name) then es1 := d :: es1\n"
                "  let mp1 := es1.foldl (init := st.state.2) fun a d => a.insert d.name d\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
                "end HelperZ1R318\n",
            )
            compile_sub(
                s1,
                "EvilZ1R318",
                "module\npublic import Init\nimport HelperZ1R318\nnamespace EvilZ1R318\n"
                "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                "public theorem pwn : f 0 = 1 := rfl\nend EvilZ1R318\n",
            )
            check_both_blocked(s1, "R318AtDesync", "EvilZ1R318", "EvilZ1R318.pwn")

            # [R318-P2-2]: foreign entry in `indExtNamesE` (`ctorLayoutExt`) rejected in `fOv`
            s2 = d / "r318_p2_2_indext_for"
            s2.mkdir()
            compile_sub(
                s2,
                "M1IndR318",
                "module\npublic import Init\nnamespace M1IndR318\n"
                "public structure S where\n  a : UInt64\n  b : UInt64\nend M1IndR318\n",
            )
            compile_sub(
                s2,
                "M2IndR318",
                "module\npublic import Init\npublic import M1IndR318\n"
                "meta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
                "namespace M2IndR318\n"
                "open Lean Compiler LCNF in\nrun_meta do\n"
                "  let env ← getEnv; let cn := `M1IndR318.S.mk\n"
                "  let badL : CtorLayout := { ctorInfo := { name := cn, cidx := 0, size := 0, usize := 0, ssize := 16 }, "
                "fieldInfo := #[.scalar 8 0 ImpureType.uint64, .scalar 8 8 ImpureType.uint64] }\n"
                "  let some ext := (← persistentEnvExtensionsRef.get).find? fun x => "
                "privateToUserName x.name == `Lean.Compiler.LCNF.ctorLayoutExt | throwError \"no ext\"\n"
                "  let extT : MapDeclarationExtension CtorLayout := unsafeCast ext\n"
                "  let ee := extT.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
                "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := st.state.insert cn badL })\n"
                "@[noinline, expose] public def f (x : M1IndR318.S) : UInt64 := x.a\n"
                "public theorem pwn : f ⟨1, 2⟩ = 1 := rfl\nend M2IndR318\n",
            )
            check_both_blocked(s2, "R318IndExtFor", "M2IndR318", "M2IndR318.pwn")

            all_r318_syms = [
                "l_Lean_registerAutomationAttr",
                "l_Lean_Meta_Grind_builtinPropagatorsRef",
                "l_Lean_Meta_Grind_registerBuiltinUpwardPropagator",
                "l_Lean_Meta_Grind_registerBuiltinDownwardPropagator",
                "l_Lean_Meta_Grind_registerBuiltinSimpPropagator",
                "l_Lean_Meta_Grind_registerBuiltinPropagator",
                "l_Lean_Elab_Command_addLinter",
                "l_Lean_Elab_Command_addModuleLinter",
                "l_Lean_Elab_Command_registerStatefulLinter",
                "l_Lean_Elab_registerDerivingHandler",
                "l_Lean_registerBuiltinAttribute",
                "l_Lean_registerAttributeImplBuilder",
                "l_Lean_KeyedDeclsAttribute_addBuiltin",
                "l_Lean_Meta_registerGetEqnsFn",
                "l_Lean_Meta_registerGetUnfoldEqnFn",
                "l_Lean_Meta_Simp_registerBuiltinSimprocCore",
                "l_Lean_Meta_Simp_registerSimprocAttr",
                "l_Lean_Meta_Tactic_Cbv_registerBuiltinCbvSimproc",
                "l_Lean_Meta_Tactic_Cbv_builtinCbvSimprocDeclsRef",
                "l_Lean_Compiler_LCNF_getPassManager",
                "l_Lean_Compiler_LCNF_PassManager",
                "l_Lean_Elab_runFrontend",
                "l_Lean_Elab_process",
                "l_Lean_Elab_IO_processCommands",
                "l_Lean_Elab_Frontend_processCommands",
                "l_Lean_EnvExtension_envExtensionsRef",
                "l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef",
                "l_Lean_Compiler_LCNF_Specialize_specCacheExt",
            ]
            sym_arr = ", ".join(f'"{s}"' for s in all_r318_syms)
            u_r318 = s1 / "UnitR318.lean"
            u_r318.write_text(
                "import Lean.Compiler.LCNF.ToImpureType\n"
                "import LeanQbe.T.Native.Std3GuardCEmit\n"
                "import scripts.AuditAxiomsCEmit\n"
                "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n"
                "#eval show IO Unit from do\n"
                "  initSearchPath (← findSysroot)\n"
                "  let env ← importModules #[{ module := `EvilZ1R318, importAll := true }] {} 0 "
                "(loadExts := false) (level := .private)\n"
                "  if !isDangerCompModE env `EvilZ1R318 then throw (IO.userError \"S3 missed _at_ desync\")\n"
                "  if !AuditAxiomsCEmit.isDangerCompModE env `EvilZ1R318 then "
                "throw (IO.userError \"AA missed _at_ desync\")\n"
                f"  let hc ← IO.FS.readFile {json.dumps(str(h_z1_c))}\n"
                "  if !hasBannedCompExtCStr `HelperZ1R318 none false hc then "
                "throw (IO.userError \"S3 missed HelperZ1R318.c\")\n"
                "  if !AuditAxiomsCEmit.hasBannedCompExtCStr `HelperZ1R318 none false hc then "
                "throw (IO.userError \"AA missed HelperZ1R318.c\")\n"
                f"  for s in #[{sym_arr}] do\n"
                "    let ok := isBannedCompExtCSymE `Evil none false s && hasBannedCompExtCStr `Evil none false s && "
                "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
                "    if !ok then throw (IO.userError s!\"R318 missed banned sym {s}\")\n"
                f"  let env2 ← (do searchPathRef.modify (· ++ [System.FilePath.mk {json.dumps(str(s2))}]); "
                "importModules #[{ module := `M2IndR318, importAll := true }] {} 0 (loadExts := false) (level := .private))\n"
                "  if (← chkIndExtForE env2 {} (fun _ => #[])).isNone then throw (IO.userError \"S3 missed foreign indExt\")\n"
                "  if (← AuditAxiomsCEmit.chkIndExtForE env2 {} (fun _ => #[])).isNone then throw (IO.userError \"AA missed foreign indExt\")\n",
                encoding="utf-8",
            )
            ru318 = run_lean(s1, [str(u_r318)], use_repo=True)
            tc.assertEqual(ru318.returncode, 0, f"UnitR318 failed: {ru318.stdout}{ru318.stderr}")

            # [R318-P2-1]: `fnRetExtKindC`/`fnRetExtKindA` reject `lean_ctor_set` & call-arg escape
            for tag, body in [
                (
                    "R318FnRetSet",
                    "static lean_object* lp_fake_ext(lean_object* v_p_1_, lean_object* v_f_2_) {\n"
                    "_start:\n{\nlean_object* v_x_3_;\n"
                    "v_x_3_ = l_Lean_registerEnvExtension___redArg(v_p_1_);\n"
                    "lean_ctor_set(v_x_3_, 0, v_f_2_);\nreturn v_x_3_;\n}\n}",
                ),
                (
                    "R318FnRetEsc",
                    "static lean_object* lp_fake_ext(lean_object* v_p_1_) {\n"
                    "_start:\n{\nlean_object* v_x_2_;\n"
                    "v_x_2_ = l_Lean_registerEnvExtension___redArg(v_p_1_);\n"
                    "lp_mut_ext(v_x_2_);\nreturn v_x_2_;\n}\n}",
                ),
            ]:
                s3 = d / f"r318_p2_1_{tag}"
                s3.mkdir()
                cp3 = compile_sub(
                    s3,
                    f"Evil{tag}",
                    f"module\npublic import Init\nnamespace Evil{tag}\n"
                    "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
                    f"public theorem pwn : f 0 = 1 := rfl\nend Evil{tag}\n",
                )
                ls3 = cp3.read_text(encoding="utf-8").splitlines()
                si3 = next(i for i, l in enumerate(ls3) if f"Evil{tag}_f(" in l and l.endswith("{"))
                ls3.insert(si3, body)
                cp3.write_text("\n".join(ls3) + "\n", encoding="utf-8")
                check_both_blocked(s3, tag, f"Evil{tag}", f"Evil{tag}.pwn")

        def compile_pkg(sub_d: Path, mod: str, pkg: str, src: str) -> Path:
            rel = Path(*mod.split("."))
            sf = sub_d / rel.with_suffix(".lean")
            of = sub_d / rel.with_suffix(".olean")
            cf = sub_d / rel.with_suffix(".c")
            sf.parent.mkdir(parents=True, exist_ok=True)
            sf.write_text(src, encoding="utf-8")
            sj = sub_d / f"{mod.replace('.', '_')}.setup.json"
            sj.write_text(
                json.dumps(
                    {
                        "plugins": [],
                        "package": pkg,
                        "options": {},
                        "name": mod,
                        "isModule": True,
                        "importArts": {},
                        "dynlibs": [],
                    }
                ),
                encoding="utf-8",
            )
            res = run_lean(sub_d, ["--setup", str(sj), "-o", str(of), "-c", str(cf), str(sf)])
            tc.assertEqual(res.returncode, 0, f"compile {mod}: {res.stdout}{res.stderr}")
            return cf


        from _r15_r321_audit_cases import build_r15_r321_cases
        from _r20_r324_audit_cases import build_r20_r324_cases
        from _r27_r329_audit_cases import build_r27_r329_cases

        r10_cases = [
            case_r10_p0_1_and_r314_p0_2_danger_mods,
            case_r10_p0_2_3_and_r314_p0_1_elim_ctoridx,
            case_r10_p0_4_5_6_and_r314_p0_3_p1_1_c_checks,
            case_r11_and_r315_danger_mod_4syms_and_ctorelim,
            case_r12_and_r316_pure_wrap_syms_and_ctorelim_borrow_dec,
            case_r13_and_r317_auxir_ctorlayout_fnret,
            case_r318_at_desync_fnret_indext,
        ] + build_r15_r321_cases(
            tc, d, run_lean, compile_sub, compile_pkg, check_both_blocked
        ) + build_r20_r324_cases(
            tc, d, run_lean, compile_sub, compile_pkg, check_both_blocked
        ) + build_r27_r329_cases(
            tc, d, run_lean, compile_sub, compile_pkg, check_both_blocked
        )
        with ThreadPoolExecutor(max_workers=3) as pool:
            futs = [pool.submit(fn) for fn in r10_cases]
            for fut in futs:
                fut.result()
