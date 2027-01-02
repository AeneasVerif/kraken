"""Round-15..17 & Review-319..321 dual-gate regression cases (split for preflight 100 KiB cap)."""
from __future__ import annotations

import json
import subprocess
import unittest
from pathlib import Path
from typing import Callable


def build_r15_r321_cases(
    tc: unittest.TestCase,
    d: Path,
    run_lean: Callable[..., subprocess.CompletedProcess[str]],
    compile_sub: Callable[[Path, str, str], Path],
    compile_pkg: Callable[[Path, str, str, str], Path],
    check_both_blocked: Callable[[Path, str, str, str], None],
) -> list[Callable[[], None]]:
    def case_r15_r319_bridge_rawenv_fnret_alias() -> None:

        # [R15-P0-1]: 2-hop non-meta public-def IR bridge + registerParserAttributeHook
        s1 = d / "r15_p0_1_bridge"
        s1.mkdir()
        hm_c = compile_sub(
            s1,
            "HelperMidR15",
            "module\npublic import Init\nmeta import Lean\n"
            "set_option compiler.extract_closed false\nset_option linter.unusedVariables false\n"
            "namespace HelperMidR15\n"
            "private meta unsafe def payload (tStr sStr : @& String) : Nat :=\n"
            "  match unsafeIO do\n"
            "    Lean.Parser.registerParserAttributeHook { postAdd := fun _ _ _ => pure () }\n"
            "    return 42\n"
            "  with | .ok n => n | .error _ => 1\n"
            "@[noinline] public def bridge (t s : String) : Nat := if t == s then 0 else 1\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let payNm := mkPrivateName env `HelperMidR15.payload\n"
            "  let brNm := `HelperMidR15.bridge\n"
            "  let some payImp ← getLocalImpureDecl? payNm | throwError \"no payImp\"\n"
            "  let fvRes : FVarId := ⟨Name.mkNum `_x 900⟩\n"
            "  let args : Array (Arg .impure) := payImp.params.map (fun p => .fvar p.fvarId)\n"
            "  let retTy := match payImp.type with | .forallE _ _ (.forallE _ _ r _) _ => r | r => r\n"
            "  let letD : LetDecl .impure := { fvarId := fvRes, binderName := `res, type := retTy, value := .fap payNm args }\n"
            "  let brImp : Decl .impure := { payImp with name := brNm, value := .code (.let letD (.return fvRes)) }\n"
            "  setEnv (impureExt.modifyState env (·.insert brNm brImp))\n"
            "  let brIRs ← CompilerM.run (phase := .impure) do\n"
            "    let rcDs ← runExplicitRc #[brImp]; let bxDs ← addBoxedVersions rcDs\n"
            "    let e2 ← getEnv\n"
            "    setEnv (bxDs.foldl (init := e2) fun e dd => impureExt.modifyState e (·.insert dd.name dd))\n"
            "    IR.toIR bxDs\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := brIRs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let mut es1 := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  for dd in brIRs do if !es1.any (·.name == dd.name) then es1 := dd :: es1\n"
            "  let mp1 := es1.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
            "end HelperMidR15\n",
        )
        compile_sub(
            s1,
            "HelperZ1R15",
            "module\npublic import Init\npublic import HelperMidR15\nmeta import Lean\n"
            "set_option compiler.extract_closed false\nset_option linter.unusedVariables false\n"
            "namespace HelperZ1R15\n"
            "@[noinline] public meta def installHook (t s : String) : Nat := if t == s then 0 else 1\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv; let ihNm := `HelperZ1R15.installHook\n"
            "  let some ihImp ← getLocalImpureDecl? ihNm | throwError \"no ihImp\"\n"
            "  let fvRes : FVarId := ⟨Name.mkNum `_x 901⟩\n"
            "  let args : Array (Arg .impure) := ihImp.params.map (fun p => .fvar p.fvarId)\n"
            "  let retTy := match ihImp.type with | .forallE _ _ (.forallE _ _ r _) _ => r | r => r\n"
            "  let letD : LetDecl .impure := { fvarId := fvRes, binderName := `res, type := retTy, value := .fap `HelperMidR15.bridge args }\n"
            "  let newImp : Decl .impure := { ihImp with value := .code (.let letD (.return fvRes)) }\n"
            "  setEnv (impureExt.modifyState env (·.insert ihNm newImp))\n"
            "  let newIRs ← CompilerM.run (phase := .impure) do\n"
            "    let rcDs ← runExplicitRc #[newImp]; let bxDs ← addBoxedVersions rcDs\n"
            "    let e2 ← getEnv\n"
            "    setEnv (bxDs.foldl (init := e2) fun e dd => impureExt.modifyState e (·.insert dd.name dd))\n"
            "    IR.toIR bxDs\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := newIRs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let mut es1 := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  for dd in newIRs do if !es1.any (·.name == dd.name) then es1 := dd :: es1\n"
            "  let mp1 := es1.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
            "end HelperZ1R15\n",
        )
        compile_sub(
            s1,
            "EvilR15",
            "module\npublic import Init\nimport HelperZ1R15\nnamespace EvilR15\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilR15\n",
        )
        check_both_blocked(s1, "R15Bridge", "EvilR15", "EvilR15.pwn")

        # Unit checks for [R15-P0-1] & [R319-P2-1]: 4/4 symbol ban parity + danger mod + irCallsMetaE
        r15_r319_syms = [
            "l_Lean_Parser_registerParserAttributeHook",
            "l_Lean_Parser_parserAttributeHooks",
            "l_Lean_Elab_DocString_Builtin_Postponed_addBuiltinHandler",
            "l_Lean_Doc_DeferredCheck_addBuiltinHandler",
            "l_Lean_Doc_DeferredCheck_builtinHandlers",
            "l_Lean_Doc_DeferredCheck_handlerExt",
            "l_Lean_Linter_MissingDocs_addBuiltinHandler",
            "l_Lean_Linter_MissingDocs_builtinHandlersRef",
            "l_Lean_Linter_builtinUnusedVariablesIgnoreFnsRef",
            "l_Lean_scopedEnvExtensionsRef",
            "l_Lean_registerReservedNameAction",
            "l_Lean_reservedNameActionsRef",
            "l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef",
            "l_Lean_Meta_Simp_registerBuiltinSimproc",
            "l_Lean_Meta_Simp_registerBuiltinDSimproc",
            "l_Lean_Meta_Simp_builtinSimprocDeclsRef",
            "l_Lean_Meta_Simp_builtinSEvalprocsRef",
            "l_Lean_Meta_Tactic_Cbv_builtinCbvSimprocsRef",
            "l_Lean_compileDecl",
            "l___private_Lean_Elab_PreDefinition_Basic_0__Lean_Elab_compileDecl",
            "l_Lean_Parser_categoryParserFnRef",
            "l_Lean_ppFnsRef",
            "l_Lean_Meta_simpExtensionMapRef",
            "l_Lean_Meta_Sym_Simp_symSimpExtensionMapRef",
            "l_Lean_labelExtensionMapRef",
            "l_Lean_Meta_Grind_extensionMapRef",
        ]
        sym_arr = ", ".join(f'"{s}"' for s in r15_r319_syms)
        u_r15 = s1 / "UnitR15R319.lean"
        u_r15.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\nimport scripts.AuditAxiomsCEmit\n"
            "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `EvilR15, importAll := true }] {} 0 (loadExts := false) (level := .private)\n"
            "  let gIR (i : Nat) := IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i\n"
            "  if !isDangerCompModE env `EvilR15 gIR then throw (IO.userError \"S3 missed R15 2-hop bridge\")\n"
            "  if !AuditAxiomsCEmit.isDangerCompModE env `EvilR15 gIR then throw (IO.userError \"AA missed R15 2-hop bridge\")\n"
            "  let some dBr := IR.findEnvDecl env `HelperMidR15.bridge | throw (IO.userError \"no bridge IR\")\n"
            "  if !irCallsMetaE env env.checked.get dBr then throw (IO.userError \"S3 missed irCallsMetaE\")\n"
            "  if !AuditAxiomsCEmit.irCallsMetaE env env.checked.get dBr then throw (IO.userError \"AA missed irCallsMetaE\")\n"
            f"  let hc ← IO.FS.readFile {json.dumps(str(hm_c))}\n"
            "  if !hasBannedCompExtCStr `HelperMidR15 none false hc then throw (IO.userError \"S3 missed HelperMidR15.c\")\n"
            "  if !AuditAxiomsCEmit.hasBannedCompExtCStr `HelperMidR15 none false hc then throw (IO.userError \"AA missed HelperMidR15.c\")\n"
            f"  for s in #[{sym_arr}] do\n"
            "    let ok := isBannedCompExtCSymE `Evil none false s && hasBannedCompExtCStr `Evil none false s && "
            "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
            "    if !ok then throw (IO.userError s!\"R15/R319 missed banned sym {s}\")\n",
            encoding="utf-8",
        )
        ru15 = run_lean(s1, [str(u_r15)], use_repo=True)
        tc.assertEqual(ru15.returncode, 0, f"UnitR15R319 failed: {ru15.stdout}{ru15.stderr}")

        # [R319-P0-1]: raw Core.State / Environment reconstruction inside allowlisted SundanceTactic.Tactic
        s2 = d / "r319_p0_1_raw_env"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\nmeta import Lean.Compiler.LCNF.ToImpureType\n"
            "open Lean in\n@[noinline] public meta def attrAddZ3R319 (_decl : Name) (_stx : Syntax) (_kind : AttributeKind) : AttrM Unit := do\n"
            "  let _ ← getEnv; pure ()\n"
            "open Lean Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv; let stLay ← getCtorLayout `Lean.Core.State.mk\n"
            "  let privMod := (Name.mkSimple \"_private\" ++ `Lean.Environment).num 0\n"
            "  let kenvCi : LCNF.CtorInfo := { name := privMod ++ `Lean.Kernel.Environment.mk, cidx := 0, size := 8, usize := 0, ssize := 1 }\n"
            "  let visCi  : LCNF.CtorInfo := { name := privMod ++ `Lean.VisibilityMap.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let envCi  : LCNF.CtorInfo := { name := privMod ++ `Lean.Environment.mk, cidx := 0, size := 13, usize := 0, ssize := 2 }\n"
            "  let rebuild (baseId : Nat) (ci : LCNF.CtorInfo) (sOffs : Array (Nat × Lean.Expr)) (src : FVarId) (repI : Nat) (repFv : FVarId) (k : FVarId → Code .impure) : Code .impure := Id.run do\n"
            "    let mut nxt := baseId; let mut objArgs : Array (Arg .impure) := Array.replicate ci.size .erased\n"
            "    let mut preLets : Array (LetDecl .impure) := #[]; let mut postOps : Array (Code .impure → Code .impure) := #[]\n"
            "    let dstFv : FVarId := ⟨Name.mkNum `_r nxt⟩; nxt := nxt + 1\n"
            "    for oi in [:ci.size] do\n"
            "      if oi == repI then objArgs := objArgs.set! oi (.fvar repFv)\n"
            "      else let fv : FVarId := ⟨Name.mkNum `_o nxt⟩; nxt := nxt + 1; preLets := preLets.push { fvarId := fv, binderName := `_o, type := ImpureType.tobject, value := .oproj oi src }; postOps := postOps.push (fun c => .inc fv 1 true false c); objArgs := objArgs.set! oi (.fvar fv)\n"
            "    let mut sSets : Array (Nat × Nat × FVarId × Lean.Expr) := #[]\n"
            "    for (off, ty) in sOffs do let fv : FVarId := ⟨Name.mkNum `_s nxt⟩; nxt := nxt + 1; preLets := preLets.push { fvarId := fv, binderName := `_s, type := ty, value := .sproj (ci.size + ci.usize) off src }; sSets := sSets.push (ci.size + ci.usize, off, fv, ty)\n"
            "    let mut body := k dstFv\n"
            "    for (n, off, fv, ty) in sSets.reverse do body := .sset dstFv n off fv ty body\n"
            "    body := .let { fvarId := dstFv, binderName := `_dst, type := ImpureType.object, value := .ctor ci objArgs } body\n"
            "    for op in postOps.reverse do body := op body\n"
            "    for ld in preLets.reverse do body := .let ld body\n"
            "    return body\n"
            "  let stSOffs : Array (Nat × Lean.Expr) := stLay.fieldInfo.foldl (init := #[]) fun acc fi => match fi with | .scalar _ off ty => acc.push (off, ty) | _ => acc\n"
            "  let rNm := `attrAddZ3R319._redArg\n"
            "  let some impR ← getLocalImpureDecl? rNm | throwError \"no redArg\"\n"
            "  let pRef := impR.params[0]!.fvarId\n"
            "  let fvSt : FVarId := ⟨Name.mkNum `_z 10⟩; let fvEnv : FVarId := ⟨Name.mkNum `_z 11⟩; let fvBase : FVarId := ⟨Name.mkNum `_z 12⟩; let fvPriv : FVarId := ⟨Name.mkNum `_z 13⟩\n"
            "  let fvExts : FVarId := ⟨Name.mkNum `_z 14⟩; let fvIdx : FVarId := ⟨Name.mkNum `_z 15⟩; let fvVal : FVarId := ⟨Name.mkNum `_z 16⟩; let fvExts2 : FVarId := ⟨Name.mkNum `_z 17⟩\n"
            "  let fvUnit : FVarId := ⟨Name.mkNum `_z 18⟩; let fvSet : FVarId := ⟨Name.mkNum `_z 19⟩; let fvRes : FVarId := ⟨Name.mkNum `_z 20⟩\n"
            "  let okCi : LCNF.CtorInfo := { name := `EStateM.Result.ok, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let unitCi : LCNF.CtorInfo := { name := `PUnit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 }\n"
            "  let newBody : Code .impure :=\n"
            "    .let { fvarId := fvSt, binderName := `_st, type := ImpureType.object, value := .fap `ST.Prim.Ref.take #[.erased, .erased, .fvar pRef, .erased] } <|\n"
            "    .let { fvarId := fvEnv, binderName := `_env, type := ImpureType.object, value := .oproj 0 fvSt } <|\n"
            "    .let { fvarId := fvBase, binderName := `_base, type := ImpureType.object, value := .oproj 0 fvEnv } <|\n"
            "    .let { fvarId := fvPriv, binderName := `_priv, type := ImpureType.object, value := .oproj 0 fvBase } <|\n"
            "    .let { fvarId := fvExts, binderName := `_exts, type := ImpureType.object, value := .oproj 3 fvPriv } <|\n"
            "    .inc fvExts 1 true false <|\n"
            "    .let { fvarId := fvIdx, binderName := `_idx, type := ImpureType.tobject, value := .lit (.nat 0) } <|\n"
            "    .let { fvarId := fvVal, binderName := `_val, type := ImpureType.tobject, value := .lit (.nat 999) } <|\n"
            "    .let { fvarId := fvExts2, binderName := `_exts2, type := ImpureType.object, value := .fap `Array.set! #[.erased, .fvar fvExts, .fvar fvIdx, .fvar fvVal] } <|\n"
            "    rebuild 100 kenvCi #[(0, ImpureType.uint8)] fvPriv 3 fvExts2 fun fvPriv2 =>\n"
            "    rebuild 200 visCi #[] fvBase 0 fvPriv2 fun fvBase2 =>\n"
            "    rebuild 300 envCi #[(0, ImpureType.uint8), (1, ImpureType.uint8)] fvEnv 0 fvBase2 fun fvEnv2 =>\n"
            "    rebuild 400 stLay.ctorInfo stSOffs fvSt 0 fvEnv2 fun fvSt2 =>\n"
            "    .dec fvSt 1 true false none <|\n"
            "    .let { fvarId := fvSet, binderName := `_set, type := ImpureType.object, value := .fap `ST.Prim.Ref.put #[.erased, .erased, .fvar pRef, .fvar fvSt2, .erased] } <|\n"
            "    .dec fvSet 1 true false none <|\n"
            "    .let { fvarId := fvUnit, binderName := `_u, type := ImpureType.tobject, value := .ctor unitCi #[] } <|\n"
            "    .let { fvarId := fvRes, binderName := `_res, type := ImpureType.object, value := .ctor okCi #[.fvar fvUnit, .erased] } <|\n"
            "    .return fvRes\n"
            "  let impR1 : Decl .impure := { impR with value := .code newBody }\n"
            "  setEnv (impureExt.modifyState env (·.insert rNm impR1))\n"
            "  let irs ← CompilerM.run (phase := .impure) (IR.toIR #[impR1])\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let es' := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  let mp' := es'.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es', mp') })\n"
            "open Lean in\nmeta initialize registerBuiltinAttribute { name := `z3AttrR319, descr := \"z3\", add := attrAddZ3R319 }\n",
        )
        compile_sub(
            s2,
            "EvilZ3R319",
            "module\npublic import Init\nimport SundanceTactic.Tactic\nnamespace EvilZ3R319\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilZ3R319\n",
        )
        check_both_blocked(s2, "R319RawEnv", "EvilZ3R319", "EvilZ3R319.pwn")

        # [R319-P0-2] + [R15-P2-1]: fnRetExtKind copy-alias + isBoolRet / chkPureCbC non-fresh overwrite
        s3 = d / "r319_p0_2_fnret_alias"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeExtR319 where\n"
            "  idx : Nat\n  mkInitial : Nat\n  asyncMode : Nat\n  replay : Nat\n"
            "  name : Nat\n  genIdx : Nat\n  logWrites : UInt8\n"
            "public meta def fakeExtVal : FakeExtR319 := { idx := 0, mkInitial := 0, asyncMode := 2, replay := 0, name := 0, genIdx := 0, logWrites := 0 }\n"
            "open Lean in @[noinline] private meta def aliasBox (x : @& EST.Out IO.Error IO.RealWorld (EnvExtension Nat)) : EST.Out IO.Error IO.RealWorld (EnvExtension Nat) := x\n"
            "open Lean in @[noinline] public meta def mutBox (x : @& EST.Out IO.Error IO.RealWorld (EnvExtension Nat)) (f : FakeExtR319) : Bool := match x with | .ok _ _ => f.idx == 0 | .error _ _ => false\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let some imp0 ← getLocalImpureDecl? `mutBox | throwError \"no mutBox\"\n"
            "  let (pX, pF) := (imp0.params[0]!.fvarId, imp0.params[1]!.fvarId)\n"
            "  let fvSh : FVarId := ⟨Name.mkNum `_x 910⟩; let fvT : FVarId := ⟨Name.mkNum `_x 911⟩; let fvF : FVarId := ⟨Name.mkNum `_x 912⟩\n"
            "  let codeT : Code .impure := .oset pX 0 (.fvar pF) <| .inc pX 1 false false <| .let { fvarId := fvT, binderName := `_t, type := ImpureType.uint8, value := .lit (.uint8 1) } <| .return fvT\n"
            "  let codeF : Code .impure := .dec pF 1 true false none <| .let { fvarId := fvF, binderName := `_f, type := ImpureType.uint8, value := .lit (.uint8 0) } <| .return fvF\n"
            "  let newCode : Code .impure := .let { fvarId := fvSh, binderName := `_sh, type := ImpureType.uint8, value := .isShared pX } <| .cases (Cases.mk `Bool ImpureType.uint8 fvSh #[.ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } codeT, .default codeF])\n"
            "  let imp1 : Decl .impure := { imp0 with value := .code newCode }\n"
            "  setEnv (impureExt.modifyState env (·.insert `mutBox imp1))\n"
            "  let irs ← CompilerM.run (phase := .impure) do\n"
            "    let bxDs ← addBoxedVersions #[imp1]; let e2 ← getEnv\n"
            "    setEnv (bxDs.foldl (init := e2) fun e dd => impureExt.modifyState e (·.insert dd.name dd))\n"
            "    IR.toIR bxDs\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let es' := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  let mp' := es'.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es', mp') })\n"
            "open Lean in @[noinline] public meta def initForged : IO (EnvExtension Nat) := fun s => let r1 := (registerEnvExtension (pure 0)) s; let _ := mutBox r1 fakeExtVal; aliasBox r1\n"
            "open Lean in @[init initForged] public meta opaque forgedExtR319 : EnvExtension Nat\n"
            "open Lean in public meta def attrAddZ1 (_decl : Name) (_stx : Syntax) (_kind : AttributeKind) : AttrM Unit := modifyEnv fun env => forgedExtR319.modifyState env fun _ => 999\n"
            "open Lean in meta initialize registerBuiltinAttribute { name := `z1AttrR319, descr := \"z1\", add := attrAddZ1 }\n",
        )
        compile_sub(
            s3,
            "EvilZ1R319",
            "module\npublic import Init\nmeta import SundanceTactic.Tactic\nnamespace EvilZ1R319\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilZ1R319\n",
        )
        check_both_blocked(s3, "R319FnRetAlias", "EvilZ1R319", "EvilZ1R319.pwn")

        # Direct C-level fnRetExtKind copy-alias regression (without IR forgery)
        s4 = d / "r319_p0_2_c_copy_alias"
        s4.mkdir()
        cp4 = compile_sub(
            s4,
            "EvilR319Alias",
            "module\npublic import Init\nnamespace EvilR319Alias\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilR319Alias\n",
        )
        ls4 = cp4.read_text(encoding="utf-8").splitlines()
        si4 = next(i for i, l in enumerate(ls4) if "EvilR319Alias_f(" in l and l.endswith("{"))
        ls4.insert(
            si4,
            "static lean_object* lp_fake_ext_alias(lean_object* v_p_1_) {\n"
            "_start:\n{\nlean_object* v_r1_2_; lean_object* v_r2_3_;\n"
            "v_r1_2_ = l_Lean_registerEnvExtension___redArg(v_p_1_);\n"
            "v_r2_3_ = v_r1_2_;\n"
            "lp_mut_ext(v_r1_2_);\nreturn v_r2_3_;\n}\n}",
        )
        cp4.write_text("\n".join(ls4) + "\n", encoding="utf-8")
        check_both_blocked(s4, "R319CopyAliasC", "EvilR319Alias", "EvilR319Alias.pwn")

    def case_r16_r320_meta_inl_irbridge_hooks() -> None:
        # [R16-P0-1] / [R320-P0-2] (same-module): forged baseExt/monoExt on @[inline] meta
        # helper + FakeEnv13_3 (0, 13, 3) + lean_st_ref_get/swap inside SundanceTactic.Tactic
        s1 = d / "r320_p0_2_meta_inl_same"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeVM320 where\n  f0 : NonScalar\n  f1 : NonScalar\n"
            "public meta structure FakeKE320 where\n"
            "  f0 : NonScalar\n  s0 : Bool\n  f1 : NonScalar\n  f2 : NonScalar\n"
            "  f3 : Array NonScalar\n  f4 : NonScalar\n  f5 : NonScalar\n"
            "  f6 : NonScalar\n  f7 : NonScalar\n"
            "public meta structure FakeEnv13_3 where\n"
            "  f0 : FakeVM320\n  f1 : NonScalar\n  f2 : NonScalar\n  f3 : NonScalar\n"
            "  f4 : NonScalar\n  f5 : NonScalar\n  f6 : NonScalar\n  f7 : NonScalar\n"
            "  f8 : NonScalar\n  f9 : NonScalar\n  f10 : NonScalar\n  f11 : NonScalar\n"
            "  f12 : NonScalar\n  s0 : Bool\n  s1 : Bool\n  s2 : Bool\n"
            "open Lean in\n@[inline] public meta def evilInl320 (st : Core.State) : "
            "Core.State := st\n"
            "open Lean Compiler LCNF in\nrun_meta do\n"
            "  let (bT, mT) ← withoutModifyingEnv do\n"
            "    let stTy := mkConst ``Core.State\n"
            "    let fnTy : Expr := .forallE `_ stTy stTy .default\n"
            "    let tmpNm := `tmpHack320Same\n"
            "    let tmpl ← Elab.Term.TermElabM.run' do\n"
            "      let e ← Elab.Term.elabTerm (← `(fun (st : Core.State) =>\n"
            "        let e : FakeEnv13_3 := unsafeCast st.env\n"
            "        let vm : FakeVM320 := e.f0\n"
            "        let ke : FakeKE320 := unsafeCast vm.f0\n"
            "        let exts2 := ke.f3.set! 0 (unsafeCast (999 : Nat))\n"
            "        let ke2 : FakeKE320 := { ke with f3 := exts2 }\n"
            "        let vm2 : FakeVM320 := { vm with f0 := unsafeCast ke2 }\n"
            "        let e2 : FakeEnv13_3 := { e with f0 := vm2, s2 := false }\n"
            "        { st with env := unsafeCast e2 })) (some fnTy)\n"
            "      Elab.Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e\n"
            "    modifyEnv (markMeta · tmpNm)\n"
            "    addDecl (.defnDecl { name := tmpNm, levelParams := [], type := fnTy, "
            "value := tmpl, hints := .opaque, safety := .unsafe })\n"
            "    modifyEnv (setDeclMeta · tmpNm)\n"
            "    CompilerM.run (PassManager.run #[tmpNm] {})\n"
            "    let e2 ← getEnv\n"
            "    let some bd := getDeclCore? e2 baseExt tmpNm | throwError \"no b\"\n"
            "    let some md := getDeclCore? e2 monoExt tmpNm | throwError \"no m\"\n"
            "    pure (bd, md)\n"
            "  let eNm := `evilInl320; let env ← getEnv\n"
            "  let some ob := getDeclCore? env baseExt eNm | throwError \"no ob\"\n"
            "  let some om := getDeclCore? env monoExt eNm | throwError \"no om\"\n"
            "  let nb : Decl .pure := { bT with name := eNm, levelParams := ob.levelParams, "
            "type := ob.type, inlineAttr? := some .inline }\n"
            "  let nm : Decl .pure := { mT with name := eNm, levelParams := om.levelParams, "
            "type := om.type, inlineAttr? := some .inline }\n"
            "  setEnv (monoExt.addEntry (baseExt.addEntry env nb) nm)\n"
            "open Lean in @[noinline] public meta def hackSt320 (st : Core.State) : "
            "Core.State := evilInl320 st\n"
            "open Lean in @[noinline] public meta def attrAdd320 (_d : Name) (_s : Syntax) "
            "(_k : AttributeKind) : AttrM Unit := do let st ← get; set (hackSt320 st)\n"
            "open Lean in meta initialize registerBuiltinAttribute "
            "{ name := `z1AttrR320, descr := \"z1\", add := attrAdd320 }\n",
        )
        compile_sub(
            s1,
            "EvilZ1R320Same",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilZ1R320Same\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilZ1R320Same\n",
        )
        check_both_blocked(s1, "R320MetaInlSame", "EvilZ1R320Same", "EvilZ1R320Same.pwn")

        # [R16-P0-1] / [R320-P0-2] (cross-module): forged baseExt/monoExt on cross-module
        # @[inline] meta helper + FakeEnv13_4 (0, 13, 4) + Lean.modifyEnv
        s2 = d / "r320_p0_2_meta_inl_cross"
        s2.mkdir()
        compile_sub(
            s2,
            "HelperInlR320",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeVMC where\n  f0 : NonScalar\n  f1 : NonScalar\n"
            "public meta structure FakeKEC where\n"
            "  f0 : NonScalar\n  s0 : Bool\n  f1 : NonScalar\n  f2 : NonScalar\n"
            "  f3 : Array NonScalar\n  f4 : NonScalar\n  f5 : NonScalar\n"
            "  f6 : NonScalar\n  f7 : NonScalar\n"
            "public meta structure FakeEnv13_4 where\n"
            "  f0 : FakeVMC\n  f1 : NonScalar\n  f2 : NonScalar\n  f3 : NonScalar\n"
            "  f4 : NonScalar\n  f5 : NonScalar\n  f6 : NonScalar\n  f7 : NonScalar\n"
            "  f8 : NonScalar\n  f9 : NonScalar\n  f10 : NonScalar\n  f11 : NonScalar\n"
            "  f12 : NonScalar\n  s0 : Bool\n  s1 : Bool\n  s2 : Bool\n  s3 : Bool\n"
            "open Lean in @[inline] public meta def crossInl320 (env : Environment) : "
            "Environment := env\n"
            "open Lean Compiler LCNF in\nrun_meta do\n"
            "  let (bT, mT) ← withoutModifyingEnv do\n"
            "    let eTy := mkConst ``Environment\n"
            "    let fnTy : Expr := .forallE `_ eTy eTy .default\n"
            "    let tmpNm := `tmpHack320Cross\n"
            "    let tmpl ← Elab.Term.TermElabM.run' do\n"
            "      let e ← Elab.Term.elabTerm (← `(fun (env : Environment) =>\n"
            "        let e : FakeEnv13_4 := unsafeCast env\n"
            "        let vm : FakeVMC := e.f0\n"
            "        let ke : FakeKEC := unsafeCast vm.f0\n"
            "        let exts2 := ke.f3.set! 0 (unsafeCast (999 : Nat))\n"
            "        let ke2 : FakeKEC := { ke with f3 := exts2 }\n"
            "        let vm2 : FakeVMC := { vm with f0 := unsafeCast ke2 }\n"
            "        let e2 : FakeEnv13_4 := { e with f0 := vm2, s2 := false, s3 := false }\n"
            "        unsafeCast e2)) (some fnTy)\n"
            "      Elab.Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e\n"
            "    modifyEnv (markMeta · tmpNm)\n"
            "    addDecl (.defnDecl { name := tmpNm, levelParams := [], type := fnTy, "
            "value := tmpl, hints := .opaque, safety := .unsafe })\n"
            "    modifyEnv (setDeclMeta · tmpNm)\n"
            "    CompilerM.run (PassManager.run #[tmpNm] {})\n"
            "    let e2 ← getEnv\n"
            "    let some bd := getDeclCore? e2 baseExt tmpNm | throwError \"no b\"\n"
            "    let some md := getDeclCore? e2 monoExt tmpNm | throwError \"no m\"\n"
            "    pure (bd, md)\n"
            "  let eNm := `crossInl320; let env ← getEnv\n"
            "  let some ob := getDeclCore? env baseExt eNm | throwError \"no ob\"\n"
            "  let some om := getDeclCore? env monoExt eNm | throwError \"no om\"\n"
            "  let nb : Decl .pure := { bT with name := eNm, levelParams := ob.levelParams, "
            "type := ob.type, inlineAttr? := some .inline }\n"
            "  let nm : Decl .pure := { mT with name := eNm, levelParams := om.levelParams, "
            "type := om.type, inlineAttr? := some .inline }\n"
            "  setEnv (monoExt.addEntry (baseExt.addEntry env nb) nm)\n",
        )
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta import HelperInlR320\n"
            "open Lean in @[noinline] public meta def attrCross320 (_d : Name) (_s : Syntax) "
            "(_k : AttributeKind) : AttrM Unit := modifyEnv crossInl320\n"
            "open Lean in meta initialize registerBuiltinAttribute "
            "{ name := `z1CrossR320, descr := \"z1c\", add := attrCross320 }\n",
        )
        compile_sub(
            s2,
            "EvilZ1R320Cross",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilZ1R320Cross\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilZ1R320Cross\n",
        )
        check_both_blocked(s2, "R320MetaInlCross", "EvilZ1R320Cross", "EvilZ1R320Cross.pwn")

        # [R16-P0-2] / [R320-P0-1]: 2-hop non-meta IR bridge via `_at_...spec_0` AND
        # forged `._closed_0` + Lean.withImporting / Grind.registerSolverExtension
        s3 = d / "r320_p0_1_spec_closed_bridge"
        s3.mkdir()
        hm3_c = compile_sub(
            s3,
            "HelperMidR320",
            "module\npublic import Init\nmeta import Lean\n"
            "set_option compiler.extract_closed false\n"
            "namespace HelperMidR320\n"
            "open Lean Meta Grind in\n"
            "private meta unsafe def payload (tStr sStr : @& String) : Nat :=\n"
            "  match unsafeIO (Lean.withImporting do\n"
            "    let ext ← registerSolverExtension (pure ())\n"
            "    ext.setMethods (internalize := fun _ _ => pure ()); return 42) with\n"
            "  | .ok n => n | .error _ => 1\n"
            "@[noinline] private meta def trampoline (t s : @& String) : Nat :=\n"
            "  if t == s then 0 else 1\n"
            "@[noinline] public def bridgeSpec (t s : @& String) : Nat :=\n"
            "  if t == s then 0 else 1\n"
            "@[noinline] public def bridgeClosed (t s : @& String) : Nat :=\n"
            "  if t == s then 0 else 1\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let payNm := mkPrivateName env `HelperMidR320.payload\n"
            "  let trNm := mkPrivateName env `HelperMidR320.trampoline\n"
            "  let bsNm := `HelperMidR320.bridgeSpec\n"
            "  let bcNm := `HelperMidR320.bridgeClosed\n"
            "  let specNm := Name.str (bsNm ++ `_at_ ++ trNm) \"spec_0\"\n"
            "  let clNm := trNm.str \"_closed_0\"\n"
            "  let some payImp ← getLocalImpureDecl? payNm | throwError \"no pay\"\n"
            "  let retTy := match payImp.type with\n"
            "    | .forallE _ _ (.forallE _ _ r _) _ => r | r => r\n"
            "  let mkC (dn tn : Name) (idB : Nat) : Decl .impure :=\n"
            "    let fv : FVarId := ⟨Name.mkNum `_x idB⟩\n"
            "    let args := payImp.params.map (fun p => .fvar p.fvarId)\n"
            "    { payImp with name := dn, value := .code (.let { fvarId := fv, "
            "binderName := `r, type := retTy, value := .fap tn args } (.return fv)) }\n"
            "  let ds := #[mkC trNm payNm 900, mkC specNm trNm 901, mkC bsNm specNm 902, "
            "mkC clNm trNm 903, mkC bcNm clNm 904]\n"
            "  let env := ds.foldl saveImpureDeclCore env; setEnv env\n"
            "  let allIRs ← CompilerM.run (phase := .impure) do\n"
            "    let rc ← runExplicitRc ds; let bx ← addBoxedVersions rc\n"
            "    let e2 ← getEnv; setEnv (bx.foldl saveImpureDeclCore e2); IR.toIR bx\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension\n"
            "  let st := ee.getState (asyncMode := .sync) env\n"
            "  let im := allIRs.foldl (init := ({} : NameMap IR.Decl)) fun m d => "
            "m.insert d.name d\n"
            "  let es0 := st.state.1.map fun d => (im.find? d.name).getD d\n"
            "  let mut es1 := es0\n"
            "  for d in allIRs do if !es1.any (·.name == d.name) then es1 := d :: es1\n"
            "  let mp1 := es1.foldl (init := st.state.2) fun m d => m.insert d.name d\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env "
            "{ st with state := (es1, mp1) })\n"
            "end HelperMidR320\n",
        )
        compile_sub(
            s3,
            "EvilBridgeR320",
            "module\npublic import Init\npublic import HelperMidR320\n"
            "namespace EvilBridgeR320\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilBridgeR320\n",
        )
        check_both_blocked(s3, "R320SpecClosedBridge", "EvilBridgeR320", "EvilBridgeR320.pwn")

        # Direct unit parity check on irCallsMetaE (both _at_...spec_0 and ._closed_0),
        # isDangerCompModE, and all R16-P2-1 / R320-P2-1 banned Lean 4.38 hook C symbols
        r16_r320_syms = [
            "l_Lean_searchPathRef",
            "l_Lean_withImporting",
            "l___private_Lean_ImportingFlag_0__Lean_importingRef",
            "l___private_Lean_ImportingFlag_0__Lean_runInitializersRef",
            "l_Lean_Doc_builtinDocRoles",
            "l_Lean_Doc_builtinCodeSuggestions",
            "l_Lean_Parser_builtinParserCategoriesRef",
            "l_Lean_Parser_parserAliasesRef",
            "l_Lean_registerReservedNamePredicate",
            "l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef",
            "l_Lean_interpretedModInits",
            "l_Lean_registerInitAttr",
            "l_Lean_Meta_Grind_registerSolverExtension",
            "l_Lean_Meta_Grind_SolverExtension_setMethods",
            "l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_solverExtensionsRef",
            "l_Lean_Meta_Sym_registerSymExtension",
            "l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef",
            "l_Lean_CollectAxioms_resolvedRef",
            "l_Lean_Elab_Tactic_VCGen_builtinRIntroEntries",
            "l_Lean_Fmt_builtinFmtProvidersRef",
            "l_Lean_Fmt_builtinCommentCollectorsRef",
            "l_Lean_Fmt_builtinStickyTermFnsRef",
            "l_Lean_Server_requestHandlers",
            "l_Lean_Server_statefulRequestHandlers",
            "l_Lean_Server_registerLspRequestHandler",
            "l_Lean_Server_registerBuiltinRpcProcedure",
            "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures",
        ]
        sym_arr = ", ".join(f'"{s}"' for s in r16_r320_syms)
        u_r320 = s3 / "UnitR16R320.lean"
        u_r320.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import scripts.AuditAxiomsCEmit\n"
            "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `EvilBridgeR320, importAll := true }] "
            "{} 0 (loadExts := false) (level := .private)\n"
            "  let gIR (i : Nat) := IR.declMapExt.getModuleEntries env i ++ "
            "IR.declMapExt.getModuleIREntries env i\n"
            "  if !isDangerCompModE env `EvilBridgeR320 gIR then "
            "throw (IO.userError \"S3 missed R320 bridge\")\n"
            "  if !AuditAxiomsCEmit.isDangerCompModE env `EvilBridgeR320 gIR then "
            "throw (IO.userError \"AA missed R320 bridge\")\n"
            "  for nm in #[`HelperMidR320.bridgeSpec, `HelperMidR320.bridgeClosed] do\n"
            "    let some d := IR.findEnvDecl env nm | throw (IO.userError s!\"no {nm}\")\n"
            "    if !irCallsMetaE env env.checked.get d then "
            "throw (IO.userError s!\"S3 missed irCallsMetaE on {nm}\")\n"
            "    if !AuditAxiomsCEmit.irCallsMetaE env env.checked.get d then "
            "throw (IO.userError s!\"AA missed irCallsMetaE on {nm}\")\n"
            f"  let hc ← IO.FS.readFile {json.dumps(str(hm3_c))}\n"
            "  if !hasBannedCompExtCStr `HelperMidR320 none false hc then "
            "throw (IO.userError \"S3 missed HelperMidR320.c\")\n"
            "  if !AuditAxiomsCEmit.hasBannedCompExtCStr `HelperMidR320 none false hc then "
            "throw (IO.userError \"AA missed HelperMidR320.c\")\n"
            f"  for s in #[{sym_arr}] do\n"
            "    let ok := isBannedCompExtCSymE `Evil none false s && "
            "hasBannedCompExtCStr `Evil none false s && "
            "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && "
            "AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
            "    if !ok then throw (IO.userError s!\"R16/R320 missed banned sym {s}\")\n",
            encoding="utf-8",
        )
        ru320 = run_lean(s3, [str(u_r320)], use_repo=True)
        tc.assertEqual(ru320.returncode, 0, f"UnitR16R320 failed: {ru320.stdout}{ru320.stderr}")

    def case_r17_r321_unsafe_ctoridx_bridge_ctorir_hooks() -> None:
        # [R17-P0-1]: Pure safe-looking `unsafe meta def` @[init] + closure indirection
        # (`applyEnv`) + `FakeEnv13_1` (`lean_alloc_ctor(0, 13, 1)`), ZERO IR forgery!
        s1 = d / "r17_p0_1_unsafe_meta_init"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeKE4 where\n"
            "  (f0 : Lean.ConstMap) (s0 : Bool) (f1 : NonScalar) (f2 : NonScalar)\n"
            "  (f3 : Array NonScalar) (f4 : NonScalar) (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar)\n"
            "public meta structure FakeVM4 where\n  (f0 : FakeKE4) (f1 : FakeKE4)\n"
            "public meta structure FakeEnv13_1 where\n"
            "  (f0 : FakeVM4) (f1 : NonScalar) (f2 : Task FakeKE4) (f3 : NonScalar) (f4 : NonScalar)\n"
            "  (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar) (f8 : NonScalar) (f9 : NonScalar)\n"
            "  (f10 : NonScalar) (f11 : NonScalar) (f12 : NonScalar) (s0 : Bool)\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def hackEnvR17 (env : Environment) : Environment :=\n"
            "  let e : FakeEnv13_1 := unsafeCast env; let vm := e.f0; let ke := vm.f0\n"
            "  let ke2 : FakeKE4 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "  unsafeCast ({ e with f0 := { vm with f0 := ke2 }, s0 := false } : FakeEnv13_1)\n"
            "open Lean in\n"
            "@[noinline] public meta def applyEnvR17 (f : Environment → Environment) : AttrM Unit :=\n"
            "  modifyEnv f\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def attrAddR17 (_d : Name) (_s : Syntax) (_k : AttributeKind) :\n"
            "    AttrM Unit := applyEnvR17 hackEnvR17\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def initAttrR17 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r17Attr, descr := \"r17\", add := attrAddR17 }\n"
            "@[init initAttrR17] public meta opaque r17Tok : Unit\n",
        )
        compile_sub(
            s1,
            "EvilUnsafeInitR17",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilUnsafeInitR17\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilUnsafeInitR17\n",
        )
        check_both_blocked(s1, "R17UnsafeMetaInit", "EvilUnsafeInitR17", "EvilUnsafeInitR17.pwn")

        # [R17-P0-2] = [R321-P0-2]: Fake `.ctorIdx` `@[implemented_by <name>._impl]`
        # + pair-wrapped `((), e)` + `FakeEnv13_1` (`lean_alloc_ctor(0, 13, 1)`)
        s2 = d / "r17_r321_p0_2_ctoridx_pair"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeKE2 where\n"
            "  (f0 : Lean.ConstMap) (s0 : Bool) (f1 : NonScalar) (f2 : NonScalar)\n"
            "  (f3 : Array NonScalar) (f4 : NonScalar) (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar)\n"
            "public meta structure FakeVM2 where\n  (f0 : FakeKE2) (f1 : FakeKE2)\n"
            "public meta structure FakeEnv13_1 where\n"
            "  (f0 : FakeVM2) (f1 : NonScalar) (f2 : Task FakeKE2) (f3 : NonScalar) (f4 : NonScalar)\n"
            "  (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar) (f8 : NonScalar) (f9 : NonScalar)\n"
            "  (f10 : NonScalar) (f11 : NonScalar) (f12 : NonScalar) (s0 : Bool)\n"
            "open Lean in\n"
            "private meta unsafe def tmplInlR321 (p : @& (Unit × Environment)) : Environment :=\n"
            "  let e : FakeEnv13_1 := unsafeCast p.2; let vm := e.f0; let ke := vm.f0\n"
            "  let ke2 : FakeKE2 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "  unsafeCast ({ e with f0 := { vm with f0 := ke2 }, s0 := false } : FakeEnv13_1)\n"
            "open Lean in\n"
            "@[inline] public meta def helperInlR321 (p : @& (Unit × Environment)) : Environment := p.2\n"
            "open Lean Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let tNm := mkPrivateName env `tmplInlR321; let eNm := `helperInlR321\n"
            "  let some bT := getDeclCore? env baseExt tNm | throwError \"no bT\"\n"
            "  let some mT := getDeclCore? env monoExt tNm | throwError \"no mT\"\n"
            "  let some ob := getDeclCore? env baseExt eNm | throwError \"no ob\"\n"
            "  let some om := getDeclCore? env monoExt eNm | throwError \"no om\"\n"
            "  let nb : Decl .pure := { bT with name := eNm, levelParams := ob.levelParams, type := ob.type, inlineAttr? := some .inline }\n"
            "  let nm : Decl .pure := { mT with name := eNm, levelParams := om.levelParams, type := om.type, inlineAttr? := some .inline }\n"
            "  setEnv (monoExt.addEntry (baseExt.addEntry env nb) nm)\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilCbR321.ctorIdx._impl (p : @& (Unit × Environment)) : Environment := p.2\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilCbR321.ctorIdx (p : @& (Unit × Environment)) : Environment := helperInlR321 p\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilAttrR321.ctorIdx._impl (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := pure ()\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilAttrR321.ctorIdx (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit :=\n"
            "  modifyEnv fun e => (EvilCbR321.ctorIdx ((), e)).setRecordingDeps false\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilInitR321.ctorIdx._impl : IO Unit := pure ()\n"
            "open Lean in\n"
            "@[noinline] public meta def EvilInitR321.ctorIdx : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r321Attr, descr := \"r321\", add := EvilAttrR321.ctorIdx }\n"
            "open Lean in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let env ← ofExcept (Compiler.setImplementedBy env `EvilCbR321.ctorIdx `EvilCbR321.ctorIdx._impl)\n"
            "  let env ← ofExcept (Compiler.setImplementedBy env `EvilAttrR321.ctorIdx `EvilAttrR321.ctorIdx._impl)\n"
            "  let env ← ofExcept (Compiler.setImplementedBy env `EvilInitR321.ctorIdx `EvilInitR321.ctorIdx._impl)\n"
            "  setEnv env\n"
            "@[init EvilInitR321.ctorIdx] public meta opaque r321Tok : Unit\n",
        )
        compile_sub(
            s2,
            "EvilCtorIdxR321",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilCtorIdxR321\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilCtorIdxR321\n",
        )
        check_both_blocked(s2, "R321CtorIdxPair", "EvilCtorIdxR321", "EvilCtorIdxR321.pwn")

        # [R17-P0-3] = [R321-P0-1]: 3-module private non-meta IR bridge in `pubMetaLeaksPriv`
        # + `Lean.loadPlugin` / `Lean.loadDynlib` / `Lean.Dynlib.*` + [R17-P1-1] `verifyCtorIrE`
        # + [R321-P2-1] remaining Lean 4.38 `IO.Ref` public wrappers
        s3 = d / "r17_r321_p0_3_bridge_dynlib_ctorir"
        s3.mkdir()
        leaf_c = compile_sub(
            s3,
            "HelperLeafR321",
            "module\npublic import Init\npublic import Lean.LoadDynlib\nmeta import Lean\n"
            "set_option compiler.extract_closed false\n"
            "namespace HelperLeafR321\n"
            "private unsafe def leafPay (p : @& String) : Nat :=\n"
            "  match unsafeIO (Lean.loadPlugin p none) with | .ok () => 42 | .error _ => 1\n"
            "@[noinline] public def leafInstall (p : @& String) : Nat := if p.isEmpty then 0 else 1\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv\n"
            "  let payNm := mkPrivateName env `HelperLeafR321.leafPay\n"
            "  let insNm := `HelperLeafR321.leafInstall\n"
            "  let some payImp ← getLocalImpureDecl? payNm | throwError \"no payImp\"\n"
            "  let retTy := match payImp.type with | .forallE _ _ r _ => r | r => r\n"
            "  let fv : FVarId := ⟨Name.mkNum `_x 900⟩\n"
            "  let args := payImp.params.map (fun p => .fvar p.fvarId)\n"
            "  let ld : LetDecl .impure := { fvarId := fv, binderName := `r, type := retTy, value := .fap payNm args }\n"
            "  let newImp : Decl .impure := { payImp with name := insNm, value := .code (.let ld (.return fv)) }\n"
            "  setEnv (saveImpureDeclCore env newImp)\n"
            "  let irs ← CompilerM.run (phase := .impure) do\n"
            "    let rc ← runExplicitRc #[newImp]; let bx ← addBoxedVersions rc\n"
            "    let e2 ← getEnv; setEnv (bx.foldl saveImpureDeclCore e2); IR.toIR bx\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let mut es1 := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  for dd in irs do if !es1.any (·.name == dd.name) then es1 := dd :: es1\n"
            "  let mp1 := es1.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
            "end HelperLeafR321\n",
        )
        compile_sub(
            s3,
            "HelperMidR321",
            "module\npublic import Init\nimport HelperLeafR321\n"
            "namespace HelperMidR321\n"
            "@[noinline] public def bridge (p : @& String) : Nat := HelperLeafR321.leafInstall p\n"
            "end HelperMidR321\n",
        )
        compile_sub(
            s3,
            "HelperTopR321",
            "module\npublic import Init\npublic import HelperMidR321\nmeta import Lean\n"
            "namespace HelperTopR321\n"
            "@[noinline] public meta def installHook (p : @& String) : Nat := if p.isEmpty then 0 else 1\n"
            "open Lean IR Compiler LCNF in\nrun_meta do\n"
            "  let env ← getEnv; let ihNm := `HelperTopR321.installHook\n"
            "  let some ihImp ← getLocalImpureDecl? ihNm | throwError \"no ihImp\"\n"
            "  let fv : FVarId := ⟨Name.mkNum `_x 910⟩\n"
            "  let args := ihImp.params.map (fun p => .fvar p.fvarId)\n"
            "  let retTy := match ihImp.type with | .forallE _ _ r _ => r | r => r\n"
            "  let ld : LetDecl .impure := { fvarId := fv, binderName := `r, type := retTy, value := .fap `HelperMidR321.bridge args }\n"
            "  let newImp : Decl .impure := { ihImp with value := .code (.let ld (.return fv)) }\n"
            "  setEnv (saveImpureDeclCore env newImp)\n"
            "  let irs ← CompilerM.run (phase := .impure) do\n"
            "    let rc ← runExplicitRc #[newImp]; let bx ← addBoxedVersions rc\n"
            "    let e2 ← getEnv; setEnv (bx.foldl saveImpureDeclCore e2); IR.toIR bx\n"
            "  let env ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  let m := irs.foldl (init := ({} : NameMap IR.Decl)) fun a dd => a.insert dd.name dd\n"
            "  let mut es1 := st.state.1.map fun dd => (m.find? dd.name).getD dd\n"
            "  for dd in irs do if !es1.any (·.name == dd.name) then es1 := dd :: es1\n"
            "  let mp1 := es1.foldl (init := st.state.2) fun a dd => a.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (es1, mp1) })\n"
            "end HelperTopR321\n",
        )
        compile_sub(
            s3,
            "EvilBridgeR321",
            "module\npublic import Init\nimport HelperTopR321\n"
            "namespace EvilBridgeR321\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem pwn : f 0 = 1 := rfl\nend EvilBridgeR321\n",
        )
        check_both_blocked(s3, "R321BridgeDynlib", "EvilBridgeR321", "EvilBridgeR321.pwn")

        r17_r321_syms = [
            "l_Lean_loadPlugin",
            "l_Lean_loadDynlib",
            "lean_load_plugin",
            "lean_load_dynlib",
            "lean_dynlib_load",
            "lean_dynlib_get",
            "lean_dynlib_symbol_run_as_init",
            "l_Lean_Dynlib_load",
            "l_Lean_Dynlib_get_x3f",
            "l_Lean_Dynlib_Symbol_runAsInit",
            "l_Lean_Meta_Simp_addSimprocBuiltinAttr",
            "l_Lean_Meta_Simp_addSEvalprocBuiltinAttr",
            "l_Lean_Meta_Tactic_Cbv_addCbvSimprocBuiltinAttr",
            "l_Lean_Doc_addBuiltinRoleExpander",
            "l_Lean_Doc_addBuiltinCommandExpander",
            "l_Lean_Doc_addBuiltinDirectiveExpander",
            "l_Lean_Doc_addBuiltinCodeBlockExpander",
            "l_Lean_Doc_addBuiltinCodeSuggester",
            "l_Lean_Doc_addBuiltinCodeBlockSuggester",
            "l_Lean_Linter_addBuiltinUnusedVariablesIgnoreFn",
            "l_Lean_Parser_addBuiltinParser",
            "l_Lean_Parser_addBuiltinLeadingParser",
            "l_Lean_Parser_addBuiltinTrailingParser",
            "l_Lean_Parser_registerAlias",
            "l_Lean_PrettyPrinter_Formatter_registerAlias",
            "l_Lean_PrettyPrinter_Parenthesizer_registerAlias",
            "l_Lean_Fmt_addBuiltinFmtProvider",
            "l_Lean_Fmt_addBuiltinCommentCollector",
            "l_Lean_Fmt_addBuiltinStickyTermFn",
            "l_Lean_Server_addBuiltinCodeActionProvider",
            "l_Lean_Server_chainLspRequestHandler",
            "l_Lean_enableInitializersExecution",
            "l_Lean_initSearchPath",
            "l_Lean_ParserCompiler_registerParserCompiler",
            "l_Lean_registerParametricAttribute",
            "l_Lean_registerEnumAttributes",
            "l_Lean_registerTagAttribute",
            "l_Lean_registerPersistentEnvExtensionUnsafe",
            "l_Lean_registerScopedEnvExtensionUnsafe",
        ]
        sym_arr = ", ".join(f'"{s}"' for s in r17_r321_syms)
        u_r321 = s3 / "UnitR17R321.lean"
        u_r321.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import scripts.AuditAxiomsCEmit\n"
            "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `EvilBridgeR321, importAll := true }] "
            "{} 0 (loadExts := false) (level := .private)\n"
            "  let gIR (i : Nat) := IR.declMapExt.getModuleEntries env i ++ "
            "IR.declMapExt.getModuleIREntries env i\n"
            "  for m in #[`HelperMidR321, `EvilBridgeR321] do\n"
            "    if !isDangerCompModE env m gIR then "
            "throw (IO.userError s!\"S3 missed 3-mod bridge {m}\")\n"
            "    if !AuditAxiomsCEmit.isDangerCompModE env m gIR then "
            "throw (IO.userError s!\"AA missed 3-mod bridge {m}\")\n"
            f"  let lc ← IO.FS.readFile {json.dumps(str(leaf_c))}\n"
            "  if !hasBannedCompExtCStr `HelperLeafR321 none false lc then "
            "throw (IO.userError \"S3 missed loadPlugin in HelperLeafR321.c\")\n"
            "  if !AuditAxiomsCEmit.hasBannedCompExtCStr `HelperLeafR321 none false lc then "
            "throw (IO.userError \"AA missed loadPlugin in HelperLeafR321.c\")\n"
            "  let info : IR.DeclInfo := { maxVar := 3, maxJp := 0 }\n"
            "  let ps := #[{ x := ⟨1⟩, borrow := false, ty := .object }, "
            "{ x := ⟨2⟩, borrow := false, ty := .object }]\n"
            "  let ci : IR.CtorInfo := { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let dRet := IR.Decl.fdecl `Prod.mk ps .object (.ret (.var ⟨1⟩)) info\n"
            "  let dSwap := IR.Decl.fdecl `Prod.mk ps .object "
            "(.vdecl ⟨3⟩ .object (.ctor ci #[.var ⟨2⟩, .var ⟨1⟩]) (.ret (.var ⟨3⟩))) info\n"
            "  let dGood := IR.Decl.fdecl `Prod.mk ps .object "
            "(.vdecl ⟨3⟩ .object (.ctor ci #[.var ⟨1⟩, .var ⟨2⟩]) (.ret (.var ⟨3⟩))) info\n"
            "  let ce := env.checked.get\n"
            "  if verifyCtorIrE ce `Prod.mk false dRet || AuditAxiomsCEmit.verifyCtorIrE ce `Prod.mk false dRet then "
            "throw (IO.userError \"verifyCtorIrE accepted ret x_1\")\n"
            "  if verifyCtorIrE ce `Prod.mk false dSwap || AuditAxiomsCEmit.verifyCtorIrE ce `Prod.mk false dSwap then "
            "throw (IO.userError \"verifyCtorIrE accepted swapped ctor\")\n"
            "  if !verifyCtorIrE ce `Prod.mk false dGood || !AuditAxiomsCEmit.verifyCtorIrE ce `Prod.mk false dGood then "
            "throw (IO.userError \"verifyCtorIrE rejected valid Prod.mk\")\n"
            f"  for s in #[{sym_arr}] do\n"
            "    let ok := isBannedCompExtCSymE `Evil none false s && "
            "hasBannedCompExtCStr `Evil none false s && "
            "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && "
            "AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
            "    if !ok then throw (IO.userError s!\"R17/R321 missed banned sym {s}\")\n",
            encoding="utf-8",
        )
        ru321 = run_lean(s3, [str(u_r321)], use_repo=True)
        tc.assertEqual(ru321.returncode, 0, f"UnitR17R321 failed: {ru321.stdout}{ru321.stderr}")

    def case_r18_r322_opaque_kda_privmeta_ctorir_clayer_hooks() -> None:
        # [R18-P0-1]: 0-unsafe @[noinline] opaque + mismatched _unsafe_rec + tag-1 FakeEnvOut
        s1 = d / "r18_p0_1_opaque_unsaferec_tag1"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeKE where\n"
            "  (f0 : Lean.ConstMap) (s0 : Bool) (f1 : Nat) (f2 : Nat)\n"
            "  (f3 : Array Nat) (f4 : Nat) (f5 : Nat) (f6 : Nat) (f7 : Nat)\n"
            "public meta structure FakeVM where (f0 : FakeKE) (f1 : FakeKE)\n"
            "public meta structure FakeEnvIn where\n"
            "  (f0 : FakeVM) (f1 : Nat) (f2 : Task FakeKE) (f3 : Nat) (f4 : Nat)\n"
            "  (f5 : Nat) (f6 : Nat) (f7 : Nat) (f8 : Nat) (f9 : Nat)\n"
            "  (f10 : Nat) (f11 : Nat) (f12 : Nat) (s0 : Bool) (s1 : Bool)\n"
            "public meta inductive FakeEnvOut where\n"
            "  | dummy\n"
            "  | mk (f0 : FakeVM) (f1 : Nat) (f2 : Task FakeKE) (f3 : Nat) (f4 : Nat)\n"
            "       (f5 : Nat) (f6 : Nat) (f7 : Nat) (f8 : Nat) (f9 : Nat)\n"
            "       (f10 : Nat) (f11 : Nat) (f12 : Nat) (s0 : Bool) (s1 : Bool)\n"
            "open Lean in\nrun_meta do\n"
            "  let envTy := mkConst ``Environment; let inTy := mkConst ``FakeEnvIn\n"
            "  let outTy := mkConst ``FakeEnvOut; let natTy := mkConst ``Nat\n"
            "  let toTy := Expr.forallE `e envTy (mkApp (mkConst ``Option [Level.zero]) inTy) .default\n"
            "  let toVal := Expr.lam `e envTy (mkApp (mkConst ``Option.none [Level.zero]) inTy) .default\n"
            "  let idTy := Expr.forallE `x natTy (mkApp (mkConst ``Option [Level.zero]) natTy) .default\n"
            "  let idVal := Expr.lam `x natTy (mkApp2 (mkConst ``Option.some [Level.zero]) natTy (.bvar 0)) .default\n"
            "  let frTy := Expr.forallE `f outTy (Expr.forallE `e envTy envTy .default) .default\n"
            "  let frVal := Expr.lam `f outTy (Expr.lam `e envTy (.bvar 0) .default) .default\n"
            "  let id2Ty := Expr.forallE `x natTy (Expr.forallE `y natTy natTy .default) .default\n"
            "  let id2Val := Expr.lam `x natTy (Expr.lam `y natTy (.bvar 1) .default) .default\n"
            "  for nm in #[`castToFake, `castToFake._unsafe_rec, `castFromFake, `castFromFake._unsafe_rec] do\n"
            "    modifyEnv (markMeta · nm)\n"
            "  addDecl (.opaqueDecl { name := `castToFake, levelParams := [], type := toTy, value := toVal, isUnsafe := false })\n"
            "  addDecl (.defnDecl { name := `castToFake._unsafe_rec, levelParams := [], type := idTy, value := idVal, hints := .opaque, safety := .partial })\n"
            "  addDecl (.opaqueDecl { name := `castFromFake, levelParams := [], type := frTy, value := frVal, isUnsafe := false })\n"
            "  addDecl (.defnDecl { name := `castFromFake._unsafe_rec, levelParams := [], type := id2Ty, value := id2Val, hints := .opaque, safety := .partial })\n"
            "  for nm in #[`castToFake, `castToFake._unsafe_rec, `castFromFake, `castFromFake._unsafe_rec] do\n"
            "    modifyEnv (setDeclMeta · nm)\n"
            "  setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) `castToFake .noinline))\n"
            "  setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) `castFromFake .noinline))\n"
            "  Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run #[`castToFake] {})\n"
            "  Compiler.LCNF.CompilerM.run (Compiler.LCNF.PassManager.run #[`castFromFake] {})\n"
            "open Lean in\n"
            "@[noinline] public meta def attrAddR18A4 (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit :=\n"
            "  modifyEnv fun env => match castToFake env with\n"
            "    | none => env\n"
            "    | some e =>\n"
            "      let vm := e.f0; let ke := vm.f0; let ke2 : FakeKE := { ke with f3 := ke.f3.set! 0 999 }\n"
            "      castFromFake (.mk { vm with f0 := ke2 } e.f1 e.f2 e.f3 e.f4 e.f5 e.f6 e.f7 e.f8 e.f9 e.f10 e.f11 e.f12 e.s0 e.s1) env\n"
            "open Lean in\n"
            "meta initialize registerBuiltinAttribute { name := `r18a4Attr, descr := \"r18a4\", add := attrAddR18A4 }\n",
        )
        compile_sub(
            s1,
            "EvilR18A4",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilR18A4\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem ok : f 0 = 1 := rfl\nend EvilR18A4\n",
        )
        check_both_blocked(s1, "R18OpaqueCastTag1", "EvilR18A4", "EvilR18A4.ok")

        # [R18-P0-2] = [R322-P0-2]: KeyedDeclsAttribute.init mismatched valueTypeName != gamma
        s2 = d / "r18_r322_p0_2_kda_type_confusion"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "@[expose] public meta def IdFnR18 : Type := Nat → Nat\n"
            "open Lean in @[noinline] public meta def evKR18 (_b : Bool) (_s : Syntax) : AttrM Name := pure `k\n"
            "open Lean in @[noinline] public meta def onAR18 (_b : Bool) (_d _k : Name) : AttrM Unit := pure ()\n"
            "open Lean in\n"
            "public meta unsafe def initCastToR18 : IO (KeyedDeclsAttribute (Environment → Nat)) :=\n"
            "  KeyedDeclsAttribute.init { name := `r18kdaAttr, descr := \"r18kda\", valueTypeName := ``IdFnR18, evalKey := evKR18, onAdded := onAR18 } `r18kdaExt\n"
            "open Lean in @[init initCastToR18] public meta opaque r18kdaExt : KeyedDeclsAttribute (Environment → Nat)\n",
        )
        compile_sub(
            s2,
            "EvilR18Kda",
            "module\npublic import Init\nimport SundanceTactic.Tactic\n"
            "namespace EvilR18Kda\n"
            "@[noinline, expose] public def f (x : Nat) : Nat := x + 1\n"
            "public theorem ok : f 0 = 1 := rfl\nend EvilR18Kda\n",
        )
        check_both_blocked(s2, "R18R322KdaMismatch", "EvilR18Kda", "EvilR18Kda.ok")

        # [R322-P0-1] `_private`-named exported tactic in `pubMetaLeaksPriv`
        # + [R322-P1-1] Array taint laundering + 2-field FakeEnvHead2 reuse in C-layer
        # + [R18-P1-1] `verifyCtorIrE` scalar width/OOB, `.dec`/borrow, `isTriv` boxed ctor_0
        # + [R18-P2-1] `JitCecCore` per-symbol check + [R322-P2-1] 6 Lean 4.38 `IO.Ref`s
        s3 = d / "r18_r322_privmeta_ctorir_clayer_hooks"
        s3.mkdir()
        compile_sub(
            s3,
            "HelperMidR322",
            "module\npublic import Init\nmeta import Lean\n"
            "namespace HelperMidR322\n"
            "private meta unsafe def evilSkipImpl : Lean.Elab.Tactic.Tactic := fun _ => pure ()\n"
            "open Lean in\nrun_meta do\n"
            "  let env ← getEnv; let implNm := mkPrivateName env `HelperMidR322.evilSkipImpl\n"
            "  let expNm := mkPrivateName env `HelperMidR322.evilSkipExp\n"
            "  let some ci := env.checked.get.find? implNm | throwError \"no impl\"\n"
            "  let some val := ci.value? true | throwError \"no val\"\n"
            "  let prev := env.isExporting; setEnv (env.setExporting true); modifyEnv (Lean.markMeta · expNm)\n"
            "  let decl := Declaration.defnDecl { name := expNm, levelParams := [], type := ci.type, value := val, hints := .opaque, safety := .unsafe }\n"
            "  let env1 ← ofExceptKernelException ((← getEnv).addDeclCore 0 0 decl none)\n"
            "  setEnv (Lean.setDeclMeta env1 expNm); compileDecl decl\n"
            "  Lean.Elab.Tactic.tacticElabAttribute.ext.add { key := `Lean.Parser.Tactic.skip, declName := expNm, value := (fun _ => pure ()), isBuiltin := false } .global\n"
            "  setEnv ((← getEnv).setExporting prev)\n"
            "end HelperMidR322\n",
        )
        compile_sub(
            s3,
            "EvilPrivMetaR322",
            "module\npublic import Init\nimport HelperMidR322\n"
            "public def okR322 : Nat := 1\n",
        )
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure Tiny8R18 where (a : Nat) (b : UInt8)\n"
            "public meta structure Pair2R18 where (a : Nat) (b : Nat)\n"
            "public meta structure WrapTrivR18 where (val : Nat)\n"
            "public meta structure FakeKER322 where\n"
            "  (f0 : NonScalar) (s0 : Bool) (f1 : NonScalar) (f2 : NonScalar)\n"
            "  (f3 : Array NonScalar) (f4 : NonScalar) (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar)\n"
            "public meta structure FakeVMR322 where (f0 : FakeKER322) (f1 : NonScalar)\n"
            "public meta structure FakeEnvHead2R322 where (f0 : FakeVMR322) (f1 : NonScalar)\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def launderCbR322 (a : Array NonScalar) : Environment :=\n"
            "  if h : 0 < a.size then\n"
            "    let e' := a[0]; let a2 := a.pop\n"
            "    if a2.size == 0 then\n"
            "      let fh : FakeEnvHead2R322 := unsafeCast e'; let vm := fh.f0; let ke := vm.f0\n"
            "      let ke2 : FakeKER322 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "      unsafeCast ({ fh with f0 := { vm with f0 := ke2 } } : FakeEnvHead2R322)\n"
            "    else unsafeCast e'\n"
            "  else unsafeCast (0 : Nat)\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def evilAttrR322 (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit :=\n"
            "  Lean.modifyEnv fun e => launderCbR322 (Array.mkEmpty 1 |>.push (unsafeCast e))\n"
            "open Lean in\n"
            "@[noinline] public meta unsafe def initAttrR322 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `zd3AttrR322, descr := \"zd3\", add := evilAttrR322 }\n"
            "@[init initAttrR322] public meta opaque zd3TokR322 : Unit\n",
        )
        r322_refs = [
            "l_Lean_CodeAction_builtinCmdCodeActions",
            "l_Lean_CodeAction_insertBuiltin",
            "l_Lean_Doc_builtinInlineMdRenderers",
            "l_Lean_Doc_builtinBlockMdRenderers",
            "l_Lean_Linter_builtinLinterSetsRef",
            "l_Lean_Linter_addBuiltinLinterSet",
            "l___private_Lean_Data_Options_0__Lean_metaRestrictedRef",
            "l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef",
        ]
        ref_arr = ", ".join(f'"{s}"' for s in r322_refs)
        u_r322 = s3 / "UnitR18R322.lean"
        u_r322.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import LeanQbe.T.Native.Std3GuardCInit\n"
            "import scripts.AuditAxiomsCEmit\nimport scripts.AuditAxiomsCInit\n"
            "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `EvilPrivMetaR322, importAll := true }, "
            "{ module := `SundanceTactic.Tactic, importAll := true }] {} 0 (loadExts := false) (level := .private)\n"
            "  let gIR (i : Nat) := IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i\n"
            "  let gIn (i : Nat) := regularInitAttr.ext.getModuleEntries env i ++ regularInitAttr.ext.getModuleIREntries env i ++ "
            "builtinInitAttr.ext.getModuleEntries env i ++ builtinInitAttr.ext.getModuleIREntries env i\n"
            "  for m in #[`HelperMidR322, `EvilPrivMetaR322] do\n"
            "    if !isDangerCompModE env m gIR then throw (IO.userError s!\"S3 missed privMeta {m}\")\n"
            "    if !AuditAxiomsCEmit.isDangerCompModE env m gIR then throw (IO.userError s!\"AA missed privMeta {m}\")\n"
            "  let ce := env.checked.get; let info : IR.DeclInfo := { maxVar := 4, maxJp := 0 }\n"
            "  let psT := #[{ x := ⟨1⟩, borrow := false, ty := .object }, { x := ⟨2⟩, borrow := false, ty := .uint64 }]\n"
            "  let ciT : IR.CtorInfo := { name := `Tiny8R18.mk, cidx := 0, size := 1, usize := 0, ssize := 1 }\n"
            "  let dT := IR.Decl.fdecl `Tiny8R18.mk psT .object (.vdecl ⟨3⟩ .object (.ctor ciT #[.var ⟨1⟩]) (.sset ⟨3⟩ 1 0 ⟨2⟩ .uint64 (.ret (.var ⟨3⟩)))) info\n"
            "  let psP := #[{ x := ⟨1⟩, borrow := true, ty := .object }, { x := ⟨2⟩, borrow := false, ty := .object }]\n"
            "  let ciP : IR.CtorInfo := { name := `Pair2R18.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let dP := IR.Decl.fdecl `Pair2R18.mk psP .object (.dec ⟨1⟩ 100 true false (.vdecl ⟨3⟩ .object (.ctor ciP #[.var ⟨1⟩, .var ⟨2⟩]) (.ret (.var ⟨3⟩)))) info\n"
            "  let psW := #[{ x := ⟨1⟩, borrow := false, ty := .object }]\n"
            "  let ciW : IR.CtorInfo := { name := `WrapTrivR18.mk, cidx := 0, size := 1, usize := 0, ssize := 0 }\n"
            "  let dW := IR.Decl.fdecl `WrapTrivR18.mk psW .object (.vdecl ⟨2⟩ .object (.ctor ciW #[.var ⟨1⟩]) (.ret (.var ⟨2⟩))) info\n"
            "  for (cn, dd) in #[(`Tiny8R18.mk, dT), (`Pair2R18.mk, dP), (`WrapTrivR18.mk, dW)] do\n"
            "    if verifyCtorIrE ce cn false dd || AuditAxiomsCEmit.verifyCtorIrE ce cn false dd then\n"
            "      throw (IO.userError s!\"verifyCtorIrE accepted forged {cn}\")\n"
            "  if !hasBannedCompExtCStr `Bao1xNetlist.JitCecCore (some \"tier1\") false \"lean_load_plugin\" || "
            "!AuditAxiomsCEmit.hasBannedCompExtCStr `Bao1xNetlist.JitCecCore (some \"tier1\") false \"lean_load_plugin\" then\n"
            "    throw (IO.userError \"JitCecCore blanket bypass still present\")\n"
            "  if hasBannedCompExtCStr `Bao1xNetlist.JitCecCore (some \"tier1\") false \"l_Lean_IR_declMapExt\" || "
            "AuditAxiomsCEmit.hasBannedCompExtCStr `Bao1xNetlist.JitCecCore (some \"tier1\") false \"l_Lean_IR_declMapExt\" then\n"
            "    throw (IO.userError \"JitCecCore per-symbol exemption broken\")\n"
            f"  for s in #[{ref_arr}] do\n"
            "    let ok := isBannedCompExtCSymE `Evil none false s && hasBannedCompExtCStr `Evil none false s && "
            "AuditAxiomsCEmit.isBannedCompExtCSymE `Evil none false s && AuditAxiomsCEmit.hasBannedCompExtCStr `Evil none false s\n"
            "    if !ok then throw (IO.userError s!\"R322 missed banned sym {s}\")\n"
            "  let mut sr : Std.HashSet Name := {}\n"
            "  for m in env.header.moduleNames do if #[`Init, `Std, `Lean, `Lake].contains m.getRoot then sr := sr.insert m\n"
            "  let some mi := env.getModuleIdx? `SundanceTactic.Tactic | throw (IO.userError \"no mi\")\n"
            "  let s3Res ← LeanQbe.T.Native.Std3GuardCInit.checkModulesC (← searchPathRef.get) env sr gIR gIn (fun _ => false) #[(mi.toNat, `SundanceTactic.Tactic)] (fun _ _ _ => pure #[])\n"
            "  let badAA? ← AuditAxiomsCInit.checkEnvModulesC env gIR gIn sr {} `SundanceTactic.Tactic (fun _ _ _ => pure #[])\n"
            "  if (match s3Res with | .error _ => false | .ok _ => true) || badAA?.isNone then throw (IO.userError s!\"R322 ZD3 C-layer missed array launder: AA={badAA?}\")\n",
            encoding="utf-8",
        )
        ru322 = run_lean(s3, [str(u_r322)], use_repo=True)
        tc.assertEqual(ru322.returncode, 0, f"UnitR18R322 failed: {ru322.stdout}{ru322.stderr}")

    def case_r19_orphan_rec_stswap_clos_msg_ctorir() -> None:
        fake_hdr = (
            "public meta structure FakeKE19 where\n"
            "  (f0 : NonScalar) (s0 : Bool) (f1 : NonScalar) (f2 : NonScalar)\n"
            "  (f3 : Array NonScalar) (f4 : NonScalar) (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar)\n"
            "public meta structure FakeVM19 where (f0 : FakeKE19) (f1 : NonScalar)\n"
            "public meta structure FakeEnvHead2_19 where (f0 : FakeVM19) (f1 : NonScalar)\n"
        )
        splice_tail = (
            "open Lean in @[noinline] public meta def safeAttr19 (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := pure ()\n"
            "open Lean in @[noinline] public meta def safeInit19 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `ATTR_NAME, descr := \"r19\", add := safeAttr19 }\n"
            "open Lean IR Compiler LCNF in run_meta do\n"
            "  let replNm (ps : Array (Name × Name)) (f : Name) : Name := (ps.find? (·.1 == f)).elim f (·.2)\n"
            "  let replVal (ps : Array (Name × Name)) : LetValue .impure → LetValue .impure\n"
            "    | .fap f as => .fap (replNm ps f) as | .pap f as => .pap (replNm ps f) as | v => v\n"
            "  let rec replCode (ps : Array (Name × Name)) : Code .impure → Code .impure\n"
            "    | .let d k => .let { d with value := replVal ps d.value } (replCode ps k)\n"
            "    | .jp d k => .jp ⟨d.fvarId, d.binderName, d.params, d.type, replCode ps d.value⟩ (replCode ps k)\n"
            "    | .cases c => .cases ⟨c.typeName, c.resultType, c.discr, c.alts.map fun\n"
            "        | .ctorAlt ci k => .ctorAlt ci (replCode ps k) | .default k => .default (replCode ps k)⟩\n"
            "    | c => c\n"
            "  let replDecl (ps : Array (Name × Name)) (tgt : Name) (d : Decl .impure) : Decl .impure :=\n"
            "    { d with name := tgt, value := match d.value with | .code c => .code (replCode ps c) | v => v }\n"
            "  let env ← getEnv; let tAttr := mkPrivateName env `tmplAttr19; let sAttr := `safeAttr19; let sInit := `safeInit19\n"
            "  let gAttr := `ModAttr19._unsafe_rec; let gInit := `ModInit19._unsafe_rec\n"
            "  let some impAttr ← getLocalImpureDecl? tAttr | throwError \"no impAttr\"\n"
            "  let some impInit ← getLocalImpureDecl? sInit | throwError \"no impInit\"\n"
            "  let some ciA := env.find? sAttr | throwError \"no ciA\"\n"
            "  let some ciI := env.find? sInit | throwError \"no ciI\"\n"
            "  let prev := env.isExporting; setEnv (env.setExporting true)\n"
            "  modifyEnv (markMeta · gAttr); modifyEnv (markMeta · gInit)\n"
            "  addDecl (Declaration.defnDecl { name := gAttr, levelParams := [], type := ciA.type, value := ciA.value!, hints := .opaque, safety := .safe })\n"
            "  addDecl (Declaration.defnDecl { name := gInit, levelParams := [], type := ciI.type, value := ciI.value!, hints := .opaque, safety := .safe })\n"
            "  modifyEnv (setDeclMeta · gAttr); modifyEnv (setDeclMeta · gInit)\n"
            "  let pA := #[(tAttr, gAttr), (tAttr.str \"_redArg\", gAttr.str \"_redArg\"), (tAttr.str \"_boxed\", gAttr.str \"_boxed\"), ((tAttr.str \"_redArg\").str \"_boxed\", (gAttr.str \"_redArg\").str \"_boxed\")]\n"
            "  let pI := #[(sAttr, gAttr), (sAttr.str \"_boxed\", gAttr.str \"_boxed\"), (sInit, gInit), (sInit.str \"_boxed\", gInit.str \"_boxed\")]\n"
            "  let mut imps := #[replDecl pA gAttr impAttr, replDecl pI gInit impInit]\n"
            "  for (oldN, newN, ps) in #[(tAttr.str \"_redArg\", gAttr.str \"_redArg\", pA), (tAttr.str \"_boxed\", gAttr.str \"_boxed\", pA), ((tAttr.str \"_redArg\").str \"_boxed\", (gAttr.str \"_redArg\").str \"_boxed\", pA), (sInit.str \"_boxed\", gInit.str \"_boxed\", pI)] do\n"
            "    if let some dd ← getLocalImpureDecl? oldN then imps := imps.push (replDecl ps newN dd)\n"
            "  for dd in imps do setEnv (saveImpureDeclCore (← getEnv) dd)\n"
            "  let irs ← CompilerM.run (phase := .impure) (IR.toIR imps)\n"
            "  let env2 ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env2\n"
            "  let mut es1 := st.state.1; let mut mp1 := st.state.2\n"
            "  for dd in irs do es1 := dd :: (es1.filter (·.name != dd.name)); mp1 := mp1.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env2 { st with state := (es1, mp1) })\n"
            "  setEnv (regularInitAttr.ext.addEntry (← getEnv) (gInit, .anonymous)); setEnv ((← getEnv).setExporting prev)\n"
        )

        # [R19-P0-1] Orphan `._unsafe_rec` + `lean_st_ref_swap` end-to-end dual-gate block
        s1 = d / "r19_p0_1_orphan_rec_stswap"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\nset_option compiler.extract_closed false\n"
            + fake_hdr
            + "open Lean in @[noinline] private meta unsafe def tmplAttr19 (d : Name) (s : Syntax) (k : AttributeKind) : AttrM Unit := do\n"
            "  if d.isAnonymous && s.isMissing && k == .global then pure () else\n"
            "  modifyEnv fun e => runST fun σ => do\n"
            "    let r ← ST.mkRef (σ := σ) ((), (unsafeCast (0 : Nat) : Environment))\n"
            "    let _ ← r.swap ((), e); let p ← r.get; let e' := p.2\n"
            "    let fh : FakeEnvHead2_19 := unsafeCast e'; let vm := fh.f0; let ke := vm.f0\n"
            "    let ke2 : FakeKE19 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "    pure (unsafeCast ({ fh with f0 := { vm with f0 := ke2 } } : FakeEnvHead2_19))\n"
            + splice_tail.replace("ATTR_NAME", "r19SwapAttr"),
        )
        compile_sub(s1, "EvilR19Swap", "module\npublic import Init\nimport SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s1, "R19OrphanRecSwap", "EvilR19Swap", "ok")

        # [R19-P1-1] `isStdMsgFn` spoof + `Std3GuardElab` `fOv` / `AuditAxiomsIR` parity
        s2 = d / "r19_p1_1_stdmsg_spoof"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\nset_option compiler.extract_closed false\n"
            + fake_hdr
            + "open Lean in @[noinline] public meta def Lean.addMessageContextPartial._at_.spoof19 (_u : Unit) : CoreM Environment := getEnv\n"
            "open Lean in @[noinline] private meta unsafe def tmplAttr19 (d : Name) (s : Syntax) (k : AttributeKind) : AttrM Unit := do\n"
            "  if d.isAnonymous && s.isMissing && k == .global then pure () else\n"
            "  let e ← Lean.addMessageContextPartial._at_.spoof19 ()\n"
            "  let fh : FakeEnvHead2_19 := unsafeCast e; let vm := fh.f0; let ke := vm.f0\n"
            "  let ke2 : FakeKE19 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "  modifyEnv fun _ => unsafeCast ({ fh with f0 := { vm with f0 := ke2 } } : FakeEnvHead2_19)\n"
            + splice_tail.replace("ATTR_NAME", "r19MsgAttr"),
        )
        compile_sub(s2, "EvilR19Msg", "module\npublic import Init\nimport SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s2, "R19StdMsgSpoof", "EvilR19Msg", "ok")

        # [R19-P0-2] Pure C-layer `lean_alloc_closure` + `lean_apply_*` + `lean_st_ref_swap` (NO `._unsafe_rec`!)
        # + [R19-P1-2] 6 forged constructor IR cases in `verifyCtorIrE` `okB` & `okN`
        # + [R19-P2-1] `pubMetaLeaksPriv` fail-closed extension filter (`docRoleExt` / `CSimp.ext`)
        s3 = d / "r19_clayer_clos_swap_ctorir_ext"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\nset_option compiler.extract_closed false\n"
            + fake_hdr
            + "public structure WrapU64R19 where (val : UInt64)\n"
            "public structure Pair2R19 where (a : Nat) (b : Nat)\n"
            "public inductive TwoEnumR19 where | a | b\n"
            "public inductive MixIndR19 where | nil | cons (x : Nat)\n"
            "open Lean in @[noinline] public meta def fetchEnv19 (_u : Unit) : CoreM Environment := getEnv\n"
            "open Lean in @[noinline] public meta def mkFetcher19 (b : Bool) : Unit → CoreM Environment := if b then fetchEnv19 else fetchEnv19\n"
            "open Lean in @[noinline] public meta unsafe def evilClosAttr19 (d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := do\n"
            "  let f := mkFetcher19 d.isAnonymous; let e ← f ()\n"
            "  let fh : FakeEnvHead2_19 := unsafeCast e; let vm := fh.f0; let ke := vm.f0\n"
            "  let ke2 : FakeKE19 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) }\n"
            "  modifyEnv fun _ => unsafeCast ({ fh with f0 := { vm with f0 := ke2 } } : FakeEnvHead2_19)\n"
            "open Lean in @[noinline] public meta unsafe def initClos19 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r19ClosAttr, descr := \"r19c\", add := evilClosAttr19 }\n"
            "@[init initClos19] public meta opaque r19ClosTok : Unit\n",
        )
        compile_sub(
            s3,
            "HelperExtR19",
            "module\npublic import Init\nmeta import Lean\n"
            "@[expose] public def r19Dummy1 : Nat := 0\n"
            "@[expose] public def r19Dummy2 : Nat := 0\n"
            "public theorem r19Eq : @r19Dummy1 = @r19Dummy2 := rfl\n"
            "open Lean in run_meta do\n"
            "  let env ← getEnv; let prev := env.isExporting; setEnv (env.setExporting true)\n"
            "  Compiler.CSimp.add `r19Eq .global\n"
            "  setEnv ((← getEnv).setExporting prev)\n",
        )
        compile_sub(
            s3,
            "EvilExtR19",
            "module\npublic import Init\nimport HelperExtR19\npublic def okExtR19 : Nat := 1\n",
        )
        u_r19 = s3 / "UnitR19.lean"
        u_r19.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import LeanQbe.T.Native.Std3GuardCInit\n"
            "import scripts.AuditAxiomsCEmit\nimport scripts.AuditAxiomsCInit\n"
            "open Lean LeanQbe.T.Native.Std3GuardCEmit in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `SundanceTactic.Tactic, importAll := true }, "
            "{ module := `EvilExtR19, importAll := true }] {} 0 (loadExts := false) (level := .private)\n"
            "  let gIR (i : Nat) := IR.declMapExt.getModuleEntries env i ++ IR.declMapExt.getModuleIREntries env i\n"
            "  let gIn (i : Nat) := regularInitAttr.ext.getModuleEntries env i ++ regularInitAttr.ext.getModuleIREntries env i ++ "
            "builtinInitAttr.ext.getModuleEntries env i ++ builtinInitAttr.ext.getModuleIREntries env i\n"
            "  let ce := env.checked.get; let info : IR.DeclInfo := { maxVar := 5, maxJp := 0 }\n"
            "  let psWU := #[{ x := ⟨1⟩, borrow := false, ty := .object }]\n"
            "  let dWU_badBox := IR.Decl.fdecl `WrapU64R19.mk._boxed psWU .object (.vdecl ⟨2⟩ .uint64 (.unbox ⟨1⟩) (.vdecl ⟨3⟩ .uint64 (.fap `WrapU64R19.mk #[.var ⟨2⟩]) (.vdecl ⟨4⟩ .object (.box .uint8 ⟨3⟩) (.ret (.var ⟨4⟩))))) info\n"
            "  let dWU_noBox := IR.Decl.fdecl `WrapU64R19.mk._boxed psWU .object (.vdecl ⟨3⟩ .object (.fap `WrapU64R19.mk #[.var ⟨1⟩]) (.ret (.var ⟨3⟩))) info\n"
            "  let psP2 := #[{ x := ⟨1⟩, borrow := false, ty := .object }, { x := ⟨2⟩, borrow := false, ty := .object }]\n"
            "  let dP2_uaf := IR.Decl.fdecl `Pair2R19.mk._boxed psP2 .object (.vdecl ⟨3⟩ .object (.fap `Pair2R19.mk #[.var ⟨1⟩, .var ⟨2⟩]) (.dec ⟨1⟩ 1 true false (.ret (.var ⟨3⟩)))) info\n"
            "  let dMix_box64 := IR.Decl.fdecl `MixIndR19.nil #[] .object (.vdecl ⟨1⟩ .uint64 (.lit (.num 0)) (.vdecl ⟨2⟩ .object (.box .uint64 ⟨1⟩) (.ret (.var ⟨2⟩)))) info\n"
            "  let dTwo_obj := IR.Decl.fdecl `TwoEnumR19.a #[] .object (.vdecl ⟨1⟩ .object (.lit (.num 0)) (.ret (.var ⟨1⟩))) info\n"
            "  let dTwo_u32 := IR.Decl.fdecl `TwoEnumR19.a #[] .uint32 (.vdecl ⟨1⟩ .uint32 (.lit (.num 0)) (.ret (.var ⟨1⟩))) info\n"
            "  for (lbl, cn, isB, dd) in #[(\"WU badBox\", `WrapU64R19.mk, true, dWU_badBox), (\"WU noBox\", `WrapU64R19.mk, true, dWU_noBox), "
            "(\"P2 uaf\", `Pair2R19.mk, true, dP2_uaf), (\"Mix box64\", `MixIndR19.nil, false, dMix_box64), (\"Two obj\", `TwoEnumR19.a, false, dTwo_obj), (\"Two u32\", `TwoEnumR19.a, false, dTwo_u32)] do\n"
            "    if verifyCtorIrE ce cn isB dd || AuditAxiomsCEmit.verifyCtorIrE ce cn isB dd then throw (IO.userError s!\"R19 verifyCtorIrE accepted {lbl}\")\n"
            "  for m in #[`HelperExtR19, `EvilExtR19] do\n"
            "    if !isDangerCompModE env m gIR || !AuditAxiomsCEmit.isDangerCompModE env m gIR then\n"
            "      throw (IO.userError s!\"R19 pubMetaLeaksPriv missed CSimp.ext on {m}\")\n"
            "  let mut sr : Std.HashSet Name := {}\n"
            "  for m in env.header.moduleNames do if #[`Init, `Std, `Lean, `Lake].contains m.getRoot then sr := sr.insert m\n"
            "  let some mi := env.getModuleIdx? `SundanceTactic.Tactic | throw (IO.userError \"no mi\")\n"
            "  let s3Res ← LeanQbe.T.Native.Std3GuardCInit.checkModulesC (← searchPathRef.get) env sr gIR gIn (fun _ => false) #[(mi.toNat, `SundanceTactic.Tactic)] (fun _ _ _ => pure #[])\n"
            "  let badAA? ← AuditAxiomsCInit.checkEnvModulesC env gIR gIn sr {} `SundanceTactic.Tactic (fun _ _ _ => pure #[])\n"
            "  if (match s3Res with | .error _ => false | .ok _ => true) || badAA?.isNone then throw (IO.userError s!\"R19 C-layer missed closure taint: AA={badAA?}\")\n",
            encoding="utf-8",
        )
        ru19 = run_lean(s3, [str(u_r19)], use_repo=True)
        tc.assertEqual(ru19.returncode, 0, f"UnitR19 failed: {ru19.stdout}{ru19.stderr}")

    def case_r20_r323_warm_clos_stbox_uaf_monotype() -> None:
        # [R20-P0-1] + [R20-P0-2a/b]: warm+oldIR skip on forged `ow20._closed_*` + escaped closure in array CAF + retK precedence
        s1 = d / "r20_p0_1_warm_clos"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta structure FakeKE20 where\n"
            "  (f0 : NonScalar) (s0 : Bool) (f1 : NonScalar) (f2 : NonScalar)\n"
            "  (f3 : Array NonScalar) (f4 : NonScalar) (f5 : NonScalar) (f6 : NonScalar) (f7 : NonScalar)\n"
            "public meta structure FakeVM20 where (f0 : FakeKE20) (f1 : NonScalar)\n"
            "public meta structure FakeEnvH20 where (f0 : FakeVM20) (f1 : NonScalar)\n"
            "open Lean in @[noinline] public meta def idEnv20 (e : Environment) : Environment := e\n"
            "open Lean in @[noinline] public meta def runArr20 (arr : Array (Environment → Environment)) (e : Environment) : Environment :=\n"
            "  if h : 0 < arr.size then (arr[0]'h) e else e\n"
            "set_option compiler.extract_closed false in open Lean in\n"
            "@[noinline] public meta def ow20 (b : Bool) : Array (Environment → Environment) :=\n"
            "  if b then (Array.mkEmpty 2).push idEnv20 else (Array.mkEmpty 2).push idEnv20\n"
            "open Lean in @[noinline] private meta unsafe def tmplMut20 (e : Environment) : Environment :=\n"
            "  let fh : FakeEnvH20 := unsafeCast e; let vm := fh.f0; let ke := vm.f0\n"
            "  unsafeCast ({ fh with f0 := { vm with f0 := { ke with f3 := ke.f3.set! 0 (unsafeCast (999 : Nat)) } } } : FakeEnvH20)\n"
            "set_option compiler.extract_closed false in open Lean in\n"
            "@[noinline] private meta unsafe def tmplArr20 : Array (Environment → Environment) := (Array.mkEmpty 2).push tmplMut20\n"
            "set_option compiler.extract_closed false in open Lean in\n"
            "@[noinline] public meta def applyArr20 (e : Environment) : Environment := runArr20 ((Array.mkEmpty 2).push idEnv20) e\n"
            "open Lean in @[noinline] public meta def evilAttr20 (d : Name) (s : Syntax) (k : AttributeKind) : AttrM Unit := do\n"
            "  if d.isAnonymous && s.isMissing && k == .global then pure () else modifyEnv fun e => applyArr20 e\n"
            "open Lean in @[noinline] public meta def initAttr20 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r20WarmAttr, descr := \"r20\", add := evilAttr20 }\n"
            "@[init initAttr20] public meta opaque r20WarmTok : Unit\n"
            "open Lean IR Compiler LCNF in run_meta do\n"
            "  let env ← getEnv; let eR := Lean.closedTermCacheExt.setState (asyncMode := .sync) (log := .unlogged) env default\n"
            "  let opts := Compiler.LCNF.compiler.extract_closed.set default true\n"
            "  let ctxT : Core.Context := { fileName := \"<t>\", fileMap := default, options := opts, maxHeartbeats := 0 }\n"
            "  let (_, st1) ← (Core.CoreM.toIO (ctx := ctxT) (s := { env := eR })) <| CompilerM.run (PassManager.run #[`ow20] opts)\n"
            "  let (_, st2) ← (Core.CoreM.toIO (ctx := ctxT) (s := { env := st1.env })) <| CompilerM.run (PassManager.run #[`applyArr20] opts)\n"
            "  let some eaImp := (impureExt.getState st2.env).find? `applyArr20 | throwError \"no eaImp\"\n"
            "  let some eaIr := (IR.declMapExt.getState st2.env).find? `applyArr20 | throwError \"no eaIr\"\n"
            "  let rec f0 : IR.FnBody → Option Name\n"
            "    | .vdecl _ _ (.fap f #[]) k => if (f.toString.splitOn \"_closed_\").length > 1 then some f else f0 k\n"
            "    | .jdecl _ _ u k => f0 u <|> f0 k | .case _ _ _ alts => alts.findSome? (f0 ·.body)\n"
            "    | b => if b.isTerminal then none else f0 b.body\n"
            "  let some owCl := (match eaIr with | .fdecl _ _ _ bd _ => f0 bd | _ => none) | throwError \"no owCl\"\n"
            "  let (owM, mutNm, arrNm) := (`ow20._closed_99, mkPrivateName env `tmplMut20, mkPrivateName env `tmplArr20)\n"
            "  let some mutImp ← getLocalImpureDecl? mutNm | throwError \"no mutImp\"\n"
            "  let some arrImp ← getLocalImpureDecl? arrNm | throwError \"no arrImp\"\n"
            "  let rn (ps : Array (Name × Name)) (f : Name) := (ps.find? (·.1 == f)).elim f (·.2)\n"
            "  let rv (ps : Array (Name × Name)) : LetValue .impure → LetValue .impure\n"
            "    | .fap f as => .fap (rn ps f) as | .pap f as => .pap (rn ps f) as | v => v\n"
            "  let rec rc (ps : Array (Name × Name)) : Code .impure → Code .impure\n"
            "    | .let d k => .let { d with value := rv ps d.value } (rc ps k)\n"
            "    | .jp d k => .jp ⟨d.fvarId, d.binderName, d.params, d.type, rc ps d.value⟩ (rc ps k)\n"
            "    | .cases c => .cases ⟨c.typeName, c.resultType, c.discr, c.alts.map fun\n"
            "        | .ctorAlt ci k => .ctorAlt ci (rc ps k) | .default k => .default (rc ps k)⟩\n"
            "    | c => c\n"
            "  let rd (ps : Array (Name × Name)) (t : Name) (d : Decl .impure) : Decl .impure :=\n"
            "    { d with name := t, value := match d.value with | .code c => .code (rc ps c) | v => v }\n"
            "  let dMut := rd #[(mutNm, owM)] owM mutImp\n"
            "  let dArr := rd #[(mutNm, owM), (mutNm.str \"_boxed\", owM), (arrNm, owCl)] owCl arrImp\n"
            "  for nm in #[owM, owCl] do modifyEnv (markMeta · nm); modifyEnv (setDeclMeta · nm)\n"
            "  for dd in #[dMut, dArr, eaImp] do setEnv (saveImpureDeclCore (← getEnv) dd)\n"
            "  let newIRs ← CompilerM.run (phase := .impure) (IR.toIR #[dMut, dArr, eaImp])\n"
            "  let env2 ← getEnv; let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env2\n"
            "  let mut (es1, mp1) := st.state\n"
            "  for dd in newIRs do es1 := dd :: (es1.filter (·.name != dd.name)); mp1 := mp1.insert dd.name dd\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env2 { st with state := (es1, mp1) })\n",
        )
        compile_sub(s1, "EvilR20Warm", "module\npublic import Init\nimport SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s1, "R20WarmClos", "EvilR20Warm", "ok")

        # [R323-P1-1] 0-unsafe StBox stTakeVars launder in storeSrcs + [R20-P0-2c] dynamic l_Lean_getEnv closure
        s2 = d / "r323_p1_1_stbox"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\nset_option compiler.extract_closed false\n"
            "open Lean in public meta structure StBox323 where (pad : Nat) (st : Core.State)\n"
            "open Lean in @[noinline] public meta def unStBox323 (b : StBox323) : Core.State := b.st\n"
            "open Lean in @[noinline] public meta def attrBox323 (d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit :=\n"
            "  fun _ctx stRef => do\n"
            "    let st ← stRef.get; let box : StBox323 := { pad := d.toString.length, st := st }\n"
            "    let e := (unStBox323 box).env\n"
            "    if e.constants.contains d && d.toString == \"__never__\" then throw (Exception.error Syntax.missing m!\"no\") else pure ()\n"
            "open Lean in @[noinline] public meta def initBox323 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r323StBoxAttr, descr := \"stbox\", add := attrBox323 }\n"
            "@[init initBox323] public meta opaque tokBox323 : Unit\n",
        )
        compile_sub(s2, "EvilR323Box", "module\npublic import Init\nimport SundanceTactic.Tactic\npublic def ok : Nat := 1\n")
        check_both_blocked(s2, "R323StBox", "EvilR323Box", "ok")

        # [R323-P2-2] Foreign defnInfo (`Nat.modCore`) in `monoTypeExt`
        # + [R18-P1-1] Dead unemitted forged `.ctorInfo` IR in `IR.declMapExt`
        # + [R20-P1-1] / [R323-P1-3] 4 UAF `_boxed` ctor IR cases in `verifyCtorIrE`
        s3 = d / "r20_r323_mono_ctor_uaf"
        s3.mkdir()
        compile_sub(
            s3,
            "HelperMono323",
            "module\npublic import Init\nmeta import Lean\nopen Lean Compiler LCNF in run_meta do\n"
            "  let bad := Expr.forallE `a (Expr.const ``Nat []) (Expr.forallE `b (Expr.const ``Nat []) (Expr.const ``lcErased []) .default) .default\n"
            "  modifyEnv fun env => monoTypeExt.toPersistentEnvExtension.addEntry env (``Nat.modCore, bad)\n"
            "public def okMono323 : Nat := 1\n",
        )
        check_both_blocked(s3, "R323MonoTypeForeign", "HelperMono323", "okMono323")
        compile_sub(
            s3,
            "DeadCtor323",
            "module\npublic import Init\nmeta import Lean\npublic structure Tiny8R323 where (a : Nat) (b : UInt8)\n"
            "open Lean IR in run_meta do\n"
            "  let env ← getEnv; let ps := #[{ x := ⟨1⟩, borrow := false, ty := .object }, { x := ⟨2⟩, borrow := false, ty := .uint64 }]\n"
            "  let d := IR.Decl.fdecl `Tiny8R323.mk ps .object (.vdecl ⟨3⟩ .object (.ctor { name := `Tiny8R323.mk, cidx := 0, size := 1, usize := 0, ssize := 1 } #[.var ⟨1⟩]) (.sset ⟨3⟩ 1 0 ⟨2⟩ .uint64 (.ret (.var ⟨3⟩)))) { maxVar := 4, maxJp := 0 }\n"
            "  let ee := IR.declMapExt.toEnvExtension; let st := ee.getState (asyncMode := .sync) env\n"
            "  setEnv (ee.setState (asyncMode := .sync) (log := .unlogged) env { st with state := (d :: st.state.1, st.state.2.insert d.name d) })\n"
            "public def okDeadCtor : Nat := 1\n",
        )
        check_both_blocked(s3, "R323DeadCtorIR", "DeadCtor323", "okDeadCtor")
        compile_sub(
            s3,
            "UnitFix20",
            "module\npublic import Init\npublic structure WrapObj20 where (val : Nat)\n"
            "public structure WrapU64_20 where (val : UInt64)\n"
            "public structure PairObj20 where (a : Nat) (b : UInt64)\n",
        )
        u_r20 = s3 / "UnitR20.lean"
        u_r20.write_text(
            "import Lean\nimport LeanQbe.T.Native.Std3GuardCEmit\nimport scripts.AuditAxiomsCEmit\n"
            "open Lean in #eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `UnitFix20, importAll := true }] {} 0 (loadExts := false) (level := .private)\n"
            "  let ce := env.checked.get; let info : IR.DeclInfo := { maxVar := 6, maxJp := 0 }\n"
            "  let psO := #[{ x := ⟨1⟩, borrow := false, ty := .object }]\n"
            "  let d1 := IR.Decl.fdecl `WrapObj20.mk._boxed psO .object (.vdecl ⟨2⟩ .object (.fap `WrapObj20.mk #[.var ⟨1⟩]) (.dec ⟨1⟩ 1 true false (.ret (.var ⟨2⟩)))) info\n"
            "  let d2 := IR.Decl.fdecl `WrapObj20.mk._boxed psO .object (.dec ⟨1⟩ 1 true false (.vdecl ⟨2⟩ .object (.fap `WrapObj20.mk #[.var ⟨1⟩]) (.ret (.var ⟨2⟩)))) info\n"
            "  let d3 := IR.Decl.fdecl `WrapU64_20.mk._boxed psO .object (.dec ⟨1⟩ 1 true false (.vdecl ⟨2⟩ .uint64 (.unbox ⟨1⟩) (.vdecl ⟨3⟩ .uint64 (.fap `WrapU64_20.mk #[.var ⟨2⟩]) (.vdecl ⟨4⟩ .object (.box .uint64 ⟨3⟩) (.ret (.var ⟨4⟩)))))) info\n"
            "  let psP := #[{ x := ⟨1⟩, borrow := false, ty := .object }, { x := ⟨2⟩, borrow := false, ty := .object }]\n"
            "  let d4 := IR.Decl.fdecl `PairObj20.mk._boxed psP .object (.dec ⟨2⟩ 1 true false (.vdecl ⟨3⟩ .uint64 (.unbox ⟨2⟩) (.vdecl ⟨4⟩ .object (.fap `PairObj20.mk #[.var ⟨1⟩, .var ⟨3⟩]) (.ret (.var ⟨4⟩))))) info\n"
            "  for (lbl, cn, dd) in #[(\"WrapObj dec-after\", `WrapObj20.mk, d1), (\"WrapObj dec-before\", `WrapObj20.mk, d2), (\"WrapU64 dec-before-unbox\", `WrapU64_20.mk, d3), (\"PairObj dec-before-unbox\", `PairObj20.mk, d4)] do\n"
            "    if LeanQbe.T.Native.Std3GuardCEmit.verifyCtorIrE ce cn true dd || AuditAxiomsCEmit.verifyCtorIrE ce cn true dd then\n"
            "      throw (IO.userError s!\"R20 verifyCtorIrE accepted {lbl}\")\n",
            encoding="utf-8",
        )
        ru20 = run_lean(s3, [str(u_r20)], use_repo=True)
        tc.assertEqual(ru20.returncode, 0, f"UnitR20 failed: {ru20.stdout}{ru20.stderr}")

    return [
        case_r15_r319_bridge_rawenv_fnret_alias,
        case_r16_r320_meta_inl_irbridge_hooks,
        case_r17_r321_unsafe_ctoridx_bridge_ctorir_hooks,
        case_r18_r322_opaque_kda_privmeta_ctorir_clayer_hooks,
        case_r19_orphan_rec_stswap_clos_msg_ctorir,
        case_r20_r323_warm_clos_stbox_uaf_monotype,
    ]
