"""Round-21 & Review-324 dual-gate regression cases (split for preflight 100 KiB cap)."""
from __future__ import annotations

import subprocess
import unittest
from pathlib import Path
from typing import Callable


def build_r20_r324_cases(
    tc: unittest.TestCase,
    d: Path,
    run_lean: Callable[..., subprocess.CompletedProcess[str]],
    compile_sub: Callable[[Path, str, str], Path],
    compile_pkg: Callable[[Path, str, str, str], Path],
    check_both_blocked: Callable[[Path, str, str, str], None],
) -> list[Callable[[], None]]:
    def case_r324_p0_1_and_r21_p2_1_meta_noconf_monotype() -> None:
        # [R324-P0-1]: Forged `noConfusionExt` on `public meta def`
        s1 = d / "r324_p0_1_meta_noconf"
        s1.mkdir()
        compile_sub(
            s1,
            "EvilMetaNc324",
            "module\npublic import Init\npublic meta import Lean\n"
            "public meta def ncCast324 (α β : Type) (_ : (α = β) → Option β) : Option β := none\n"
            "open Lean in run_meta modifyEnv (Lean.markNoConfusion · ``ncCast324 (.perCtor 2 1))\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R324MetaNoConf", "EvilMetaNc324", "ok")

        # [R21-P2-1]: Forged `monoTypeExt` on module-owned `defnInfo`
        s2 = d / "r21_p2_1_monotype_own"
        s2.mkdir()
        compile_sub(
            s2,
            "PoisonOwn324",
            "module\npublic import Init\nmeta import Lean\n"
            "@[noinline] public def myDef324 (n : Nat) : Nat := n + 1\n"
            "open Lean Compiler LCNF in\nrun_meta do\n"
            "  let bad := Expr.forallE `n (Expr.const ``Nat []) (Expr.const ``UInt64 []) .default\n"
            "  modifyEnv fun env => monoTypeExt.toPersistentEnvExtension.addEntry env (`myDef324, bad)\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R21MonoOwn", "PoisonOwn324", "ok")

    def case_r324_p1_1_and_r21_p1_2_3_clayer_rec_ho_get() -> None:
        # [R324-P1-1]: Recursive `recMutSt` laundering `Core.State` via `ctxRefVars` cycle-breaker
        s1 = d / "r324_p1_1_rec_cycle"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in\n"
            "@[noinline] public meta def recGetSt324 (stRef : IO.Ref Core.State) : "
            "Nat → BaseIO (Option Core.State)\n"
            "  | 0 => do let st ← stRef.get; pure (some st)\n"
            "  | k + 1 => do\n"
            "    match ← recGetSt324 stRef k with\n"
            "    | none => pure none\n"
            "    | some st =>\n"
            "      let e := st.env\n"
            "      stRef.set { st with env := e.setExporting true }\n"
            "      pure none\n"
            "open Lean in\n"
            "@[noinline] public meta def attrRec324 (_d : Name) (_s : Syntax) "
            "(_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let _ ← recGetSt324 stRef 1\n"
            "  pure ()\n"
            "open Lean in\n"
            "@[noinline] public meta def initRec324 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r324RecAttr, descr := \"r324\", add := attrRec324 }\n"
            "@[init initRec324] public meta opaque tokRec324 : Unit\n",
        )
        compile_sub(
            s1,
            "UseRec324",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R324RecCycle", "UseRec324", "ok")

        # [R21-P1-2]: Higher-order stdlib `Prod.map` (`l_Prod_map___redArg`) with non-local closure
        s2 = d / "r21_p1_2_ho_prodmap"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "open Lean in public meta structure WrapFn324 where\n"
            "  (f : Environment → Environment) (tag : Nat)\n"
            "open Lean in @[noinline] public meta def safeId324 (e : Environment) : Environment := e\n"
            "open Lean in @[noinline] public meta def getWrap324 (b : Bool) : WrapFn324 :=\n"
            "  let arr : Array WrapFn324 := #[⟨safeId324, 0⟩]\n"
            "  if h : 0 < arr.size then if b then arr[0]'h else ⟨safeId324, 1⟩ else ⟨safeId324, 2⟩\n"
            "open Lean in @[noinline] public meta def attrPm324 (d : Name) (s : Syntax) "
            "(k : AttributeKind) : AttrM Unit := do\n"
            "  if d.isAnonymous && s.isMissing && k == .global then pure () else\n"
            "  let e ← getEnv\n"
            "  let w := getWrap324 d.isAnonymous\n"
            "  let p : Environment × Unit := Prod.map w.f (fun u => u) (e, ())\n"
            "  if p.1.contains d then pure () else throwError \"nope\"\n"
            "open Lean in @[noinline] public meta def initPm324 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r21PmAttr324, descr := \"r21\", add := attrPm324 }\n"
            "@[init initPm324] public meta opaque tokPm324 : Unit\n",
        )
        compile_sub(
            s2,
            "UsePm324",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R21HoProdMap", "UsePm324", "ok")

        # [R21-P1-3]: Direct call to `ST.Prim.Ref.get` / `IO.Ref.get` (non-`l_Lean_getEnv`)
        s3 = d / "r21_p1_3_std_envget"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in @[noinline] public meta def getViaStateRef324 : CoreM Unit := do\n"
            "  let st ← getThe Core.State\n"
            "  let _ := st.env.setExporting true\n"
            "  set { st with env := st.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def attrGet324 (_d : Name) (_s : Syntax) "
            "(_k : AttributeKind) : AttrM Unit := getViaStateRef324\n"
            "open Lean in @[noinline] public meta def initGet324 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r21GetAttr324, descr := \"r21\", add := attrGet324 }\n"
            "@[init initGet324] public meta opaque tokGet324 : Unit\n",
        )
        compile_sub(
            s3,
            "UseGet324",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s3, "R21StdEnvGet", "UseGet324", "ok")

    def case_r21_p1_1_and_r324_p1_2_ctor_uaf_parity() -> None:
        # [R21-P1-1] + [R324-P1-2]: `verifyCtorIrE` okB UAF inc-after-dec, unbox-after-dec,
        # wild-pointer unbox, and duplicate `ps` VarIds (1:1 parity across S3 & AA + live dual-gate)
        s1 = d / "r21_p1_1_ctor_uaf"
        s1.mkdir()
        compile_sub(
            s1,
            "CtorFix324",
            "module\npublic import Init\n"
            "public structure PairUaf324 where (a : Nat) (b : UInt64)\n"
            "public structure WrapU64324 where (x : UInt64)\n",
        )
        u_f = s1 / "RunCtorUaf324.lean"
        u_f.write_text(
            "import Lean\nimport CtorFix324\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import scripts.AuditAxiomsCEmit\nopen Lean IR in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `CtorFix324 }] {} 0 (level := .private)\n"
            "  let ce := env.checked.get\n"
            "  let (x1, x2, v3, v4, v5) : VarId × VarId × VarId × VarId × VarId := "
            "(⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩)\n"
            "  let psPair : Array Param := #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩]\n"
            "  let psDup : Array Param := #[⟨x1, false, .object⟩, ⟨x1, false, .object⟩]\n"
            "  let psWrap : Array Param := #[⟨x1, false, .object⟩]\n"
            "  let bIncAfterDec := FnBody.vdecl v3 .uint64 (.unbox x2) <|\n"
            "    .vdecl v4 .object (.fap `PairUaf324.mk #[.var x1, .var v3]) <|\n"
            "    .dec x2 1 true false (.inc x2 1 true false (.ret (.var v4)))\n"
            "  let bUnbAfterDec := FnBody.vdecl v3 .uint64 (.unbox x2) <|\n"
            "    .vdecl v4 .object (.fap `PairUaf324.mk #[.var x1, .var v3]) <|\n"
            "    .dec x2 1 true false (.vdecl v5 .uint64 (.unbox x2) (.ret (.var v4)))\n"
            "  let bWildUnb := FnBody.vdecl v5 .uint64 (.unbox x1) <|\n"
            "    .vdecl v3 .uint64 (.unbox x2) <|\n"
            "    .vdecl v4 .object (.fap `PairUaf324.mk #[.var x1, .var v3]) <|\n"
            "    .dec x2 1 true false (.ret (.var v4))\n"
            "  let bDupPs := FnBody.vdecl v3 .uint64 (.unbox x1) <|\n"
            "    .vdecl v4 .object (.fap `PairUaf324.mk #[.var x1, .var v3]) (.ret (.var v4))\n"
            "  let bWrapInc := FnBody.vdecl v3 .uint64 (.unbox x1) <|\n"
            "    .vdecl v4 .uint64 (.fap `WrapU64324.mk #[.var v3]) <|\n"
            "    .vdecl v5 .object (.box .uint64 v4) <|\n"
            "    .dec x1 1 true false (.inc x1 1 true false (.ret (.var v5)))\n"
            "  let di : DeclInfo := { maxVar := 5, maxJp := 0 }\n"
            "  let cases : Array (String × Name × Decl) := #[\n"
            "    (\"incAfterDec\", `PairUaf324.mk, .fdecl `PairUaf324.mk._boxed psPair .object bIncAfterDec di),\n"
            "    (\"unbAfterDec\", `PairUaf324.mk, .fdecl `PairUaf324.mk._boxed psPair .object bUnbAfterDec di),\n"
            "    (\"wildUnb\", `PairUaf324.mk, .fdecl `PairUaf324.mk._boxed psPair .object bWildUnb di),\n"
            "    (\"dupPs\", `PairUaf324.mk, .fdecl `PairUaf324.mk._boxed psDup .object bDupPs di),\n"
            "    (\"wrapInc\", `WrapU64324.mk, .fdecl `WrapU64324.mk._boxed psWrap .object bWrapInc di)]\n"
            "  for (lbl, c, decl) in cases do\n"
            "    let s3 := LeanQbe.T.Native.Std3GuardCEmit.verifyCtorIrE ce c true decl\n"
            "    let aa := AuditAxiomsCEmit.verifyCtorIrE ce c true decl\n"
            "    if s3 || aa then throw (IO.userError s!\"{lbl}: s3={s3} aa={aa}\")\n",
            encoding="utf-8",
        )
        res = run_lean(s1, [str(u_f)], use_repo=True)
        tc.assertEqual(res.returncode, 0, f"RunCtorUaf324 failed: {res.stdout}{res.stderr}")

    def case_r22_p1_1_ctor_layout_rc_parity() -> None:
        # [R22-P1-1]: Parameterized alias/trivial-struct layout confusion, `pers=true` no-op `.inc`
        # UAF, and `checkRef=false` (`lean_dec_ref`/`lean_inc_ref`) on tagged scalars (1:1 + E2E).
        s1 = d / "r22_p1_1_ctor"
        s1.mkdir()
        compile_sub(
            s1,
            "CtorTypesR22",
            "module\npublic import Init\n"
            "@[expose] public def MyScalarR22 (_α : Type) : Type := UInt8\n"
            "public structure IdBoxR22 (α : Type) where val : α\n"
            "public structure AliasPairR22 where (a : MyScalarR22 Unit) (b : Nat)\n"
            "public structure BoxPairR22 where (a : IdBoxR22 UInt64) (b : Nat)\n"
            "public structure TrivNatR22 where val : Nat\n"
            "public structure U8PairR22 where (a : Nat) (b : UInt8)\n",
        )
        u_f = s1 / "RunCtorR22.lean"
        u_f.write_text(
            "import Lean\nimport CtorTypesR22\nimport LeanQbe.T.Native.Std3GuardCEmit\n"
            "import scripts.AuditAxiomsCEmit\nopen Lean IR in\n#eval show IO Unit from do\n"
            "  initSearchPath (← findSysroot)\n"
            "  let env ← importModules #[{ module := `CtorTypesR22 }] {} 0 (level := .private)\n"
            "  let ce := env.checked.get\n"
            "  let (x1, x2, v3, v4) : VarId × VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩)\n"
            "  let di : DeclInfo := { maxVar := 5, maxJp := 0 }\n"
            "  let ciA : CtorInfo := { name := `AliasPairR22.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let dAlias := Decl.fdecl `AliasPairR22.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
            "    (.vdecl v3 .object (.ctor ciA #[.var x1, .var x2]) (.ret (.var v3))) di\n"
            "  let ciB : CtorInfo := { name := `BoxPairR22.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  let dBox := Decl.fdecl `BoxPairR22.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
            "    (.vdecl v3 .object (.ctor ciB #[.var x1, .var x2]) (.ret (.var v3))) di\n"
            "  let dTrivPers := Decl.fdecl `TrivNatR22.mk #[⟨x1, true, .object⟩] .object\n"
            "    (.inc x1 1 true true (.ret (.var x1))) di\n"
            "  let dTrivBox := Decl.fdecl `TrivNatR22.mk._boxed #[⟨x1, false, .object⟩] .object\n"
            "    (.vdecl v3 .object (.fap `TrivNatR22.mk #[.var x1]) (.dec x1 1 true false (.ret (.var v3)))) di\n"
            "  let dU8Box := Decl.fdecl `U8PairR22.mk._boxed #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
            "    (.vdecl v3 .uint8 (.unbox x2) (.vdecl v4 .object (.fap `U8PairR22.mk #[.var x1, .var v3])\n"
            "      (.dec x2 1 false false (.ret (.var v4))))) di\n"
            "  let dTrivChk := Decl.fdecl `TrivNatR22.mk #[⟨x1, true, .object⟩] .object\n"
            "    (.inc x1 1 false false (.ret (.var x1))) di\n"
            "  let cases : Array (String × Name × Bool × Decl × Option Decl) := #[\n"
            "    (\"alias\", `AliasPairR22.mk, false, dAlias, none),\n"
            "    (\"idbox\", `BoxPairR22.mk, false, dBox, none),\n"
            "    (\"pers\", `TrivNatR22.mk, false, dTrivPers, none),\n"
            "    (\"persBox\", `TrivNatR22.mk, true, dTrivBox, some dTrivPers),\n"
            "    (\"u8DecRef\", `U8PairR22.mk, true, dU8Box, none),\n"
            "    (\"natIncRef\", `TrivNatR22.mk, false, dTrivChk, none)]\n"
            "  for (lbl, c, isB, d, uD?) in cases do\n"
            "    let s3 := LeanQbe.T.Native.Std3GuardCEmit.verifyCtorIrE ce c isB d uD?\n"
            "    let aa := AuditAxiomsCEmit.verifyCtorIrE ce c isB d uD?\n"
            "    if s3 || aa then throw (IO.userError s!\"{lbl}: s3={s3} aa={aa}\")\n",
            encoding="utf-8",
        )
        res = run_lean(s1, [str(u_f)], use_repo=True)
        tc.assertEqual(res.returncode, 0, f"RunCtorR22 failed: {res.stdout}{res.stderr}")

        s2 = d / "r22_p1_1_ctor_e2e"
        s2.mkdir()
        compile_sub(
            s2,
            "EvilCtorR22",
            "module\npublic import Init\nmeta import Lean\n"
            "@[expose] public def MyScR22 (_α : Type) : Type := UInt8\n"
            "public structure AlPairR22 where (a : MyScR22 Unit) (b : Nat)\n"
            "open Lean IR in\nrun_meta do\n"
            "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
            "  let ci : CtorInfo := { name := `AlPairR22.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
            "  IR.addDecl (.fdecl `AlPairR22.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
            "    (.vdecl v3 .object (.ctor ci #[.var x1, .var x2]) (.ret (.var v3))) { maxVar := 4, maxJp := 0 })\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R22EvilCtor", "EvilCtorR22", "ok")

    def case_r22_p1_2_3_ref_launder_nonloc_and_nested_pap() -> None:
        # [R22-P1-2a]: Cross-function `IO.Ref` out-param taint laundering
        s1 = d / "r22_p1_2_ref_launder"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in @[noinline] public meta def stashStR22 (stRef : IO.Ref Core.State)\n"
            "    (box : IO.Ref (Nat × Option Core.State)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; box.set (0, some st)\n"
            "open Lean in @[noinline] public meta def attrLaunR22 (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option Core.State))\n"
            "  stashStR22 stRef box\n"
            "  let pair ← box.get\n"
            "  match pair.2 with\n"
            "  | none => pure ()\n"
            "  | some st => stRef.set { st with env := st.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def initLaunR22 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r22LaunAttr, descr := \"r22\", add := attrLaunR22 }\n"
            "@[init initLaunR22] public meta opaque tokLaunR22 : Unit\n",
        )
        compile_sub(
            s1,
            "UseLaunR22",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R22RefLaunder", "UseLaunR22", "ok")

        # [R22-P1-2b]: Non-local closure applied directly to `(stRef, box)` (`ctxRefVars`)
        s2 = d / "r22_p1_2_nonloc_ref"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapActR22 where\n"
            "  (f : {α : Type} → IO.Ref α → IO.Ref (Nat × Option α) → BaseIO Unit) (tag : Nat)\n"
            "open Lean in @[noinline] public meta def actImplR22 {α : Type} (r : IO.Ref α)\n"
            "    (out : IO.Ref (Nat × Option α)) : BaseIO Unit := do\n"
            "  let v ← r.get; out.set (0, some v)\n"
            "open Lean in @[noinline] public meta def getActR22 (b : Bool) : WrapActR22 :=\n"
            "  let arr : Array WrapActR22 := #[⟨@actImplR22, 0⟩]\n"
            "  if h : 0 < arr.size then if b then arr[0]'h else ⟨@actImplR22, 1⟩ else ⟨@actImplR22, 2⟩\n"
            "open Lean in @[noinline] public meta def attrNlR22 (d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option Core.State))\n"
            "  let w := getActR22 d.isAnonymous\n"
            "  w.f stRef box\n"
            "  let p ← box.get\n"
            "  match p.2 with\n"
            "  | none => pure ()\n"
            "  | some st => stRef.set { st with env := st.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def initNlR22 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r22NlAttr, descr := \"r22\", add := attrNlR22 }\n"
            "@[init initNlR22] public meta opaque tokNlR22 : Unit\n",
        )
        compile_sub(
            s2,
            "UseNlR22",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R22NonLocRef", "UseNlR22", "ok")

        # [R22-P1-3]: Partial application (`lean_alloc_closure`) of stdlib HO `Prod.map`
        s3 = d / "r22_p1_3_nested_pap"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapFnR22 where\n"
            "  (f : Environment → Environment) (tag : Nat)\n"
            "open Lean in @[noinline] public meta def safeIdR22 (e : Environment) : Environment := e\n"
            "open Lean in @[noinline] public meta def getWrapR22 (b : Bool) : WrapFnR22 :=\n"
            "  let arr : Array WrapFnR22 := #[⟨safeIdR22, 0⟩]\n"
            "  if h : 0 < arr.size then if b then arr[0]'h else ⟨safeIdR22, 1⟩ else ⟨safeIdR22, 2⟩\n"
            "open Lean in @[noinline] public meta def attrPapR22 (d : Name) (s : Syntax)\n"
            "    (k : AttributeKind) : AttrM Unit := do\n"
            "  if d.isAnonymous && s.isMissing && k == .global then pure () else\n"
            "  let e ← getEnv\n"
            "  let w := getWrapR22 d.isAnonymous\n"
            "  let p : (Syntax × Environment) × Syntax :=\n"
            "    Prod.map (Prod.map (fun _ => s) w.f) (fun _ => s) ((s, e), s)\n"
            "  if p.1.2.contains d then pure () else throwError \"nope\"\n"
            "open Lean in @[noinline] public meta def initPapR22 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r22PapAttr, descr := \"r22\", add := attrPapR22 }\n"
            "@[init initPapR22] public meta opaque tokPapR22 : Unit\n",
        )
        compile_sub(
            s3,
            "UsePapR22",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s3, "R22NestedPap", "UsePapR22", "ok")

    def case_r23_p1_1_2_ctor_layout_local_borrow() -> None:
        # [R23-P1-1]: Parameterized/indexed/prop-field enums, >8-deep aliases, and match/WHNF aliases
        for tag, mod, decls, cname in [
            (
                "R23ParamEnum",
                "EvilParamEnum23",
                "public inductive MyEnum23 (α : Type) | a | b\n"
                "public structure EnumPair23 where (a : MyEnum23 Unit) (b : Nat)\n",
                "EnumPair23.mk",
            ),
            (
                "R23PropEnum",
                "EvilPropEnum23",
                "public inductive PropEnum23 | a (h : True) | b (h : True)\n"
                "public structure PropEnumPair23 where (a : PropEnum23) (b : Nat)\n",
                "PropEnumPair23.mk",
            ),
            (
                "R23IdxEnum",
                "EvilIdxEnum23",
                "public inductive IdxEnum23 : Nat → Type | a : IdxEnum23 0 | b : IdxEnum23 1\n"
                "public structure IdxEnumPair23 where (a : IdxEnum23 0) (b : Nat)\n",
                "IdxEnumPair23.mk",
            ),
            (
                "R23DeepAlias",
                "EvilDeepAlias23",
                "@[expose] public def DA1 : Type := UInt8\n"
                + "".join(f"@[expose] public def DA{i} : Type := DA{i-1}\n" for i in range(2, 10))
                + "public structure DeepPair23 where (a : DA9) (b : Nat)\n",
                "DeepPair23.mk",
            ),
            (
                "R23MatchAlias",
                "EvilMatchAlias23",
                "@[expose] public def PickTy23 (b : Bool) : Type := "
                "match b with | true => UInt8 | false => Nat\n"
                "public structure MatchPair23 where (a : PickTy23 true) (b : Nat)\n",
                "MatchPair23.mk",
            ),
        ]:
            sd = d / f"r23_{tag.lower()}"
            sd.mkdir()
            compile_sub(
                sd,
                mod,
                "module\npublic import Init\nmeta import Lean\n"
                + decls
                + "open Lean IR in\nrun_meta do\n"
                + "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
                + f"  let ci : CtorInfo := {{ name := `{cname}, cidx := 0, size := 2, usize := 0, ssize := 0 }}\n"
                + f"  IR.addDecl (.fdecl `{cname} #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
                + "    (.vdecl v3 .object (.ctor ci #[.var x1, .var x2]) (.ret (.var v3))) "
                + "{ maxVar := 4, maxJp := 0 })\n"
                + "public theorem ok : True := trivial\n",
            )
            check_both_blocked(sd, tag, mod, "ok")

        # [R23-P1-2a]: Local `IR.getDecls env` forged ctor IR in `#assert_std3`
        s_loc = d / "r23_local_std3_ctor"
        s_loc.mkdir()
        lf = s_loc / "LocalCtor23.lean"
        lf.write_text(
            "module\npublic import Init\nmeta import Lean\n"
            "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
            "public structure LocalPair23 where (a : UInt8) (b : Nat)\n"
            "open Lean IR in\nrun_meta do\n"
            "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
            "  IR.addDecl (.fdecl `LocalPair23.mk #[⟨x1, false, .uint8⟩, ⟨x2, false, .object⟩] .object\n"
            "    (.vdecl v3 .tagged (.lit (.num 1337)) (.ret (.var v3))) { maxVar := 4, maxJp := 0 })\n"
            "public theorem ok : True := trivial\n#assert_std3 ok\n",
            encoding="utf-8",
        )
        res_loc = run_lean(s_loc, [str(lf)], use_repo=True)
        tc.assertNotEqual(res_loc.returncode, 0, "R23 local forged ctor IR bypassed #assert_std3")

        # [R23-P1-2b]: Trivial-structure object ctor forged with `borrow=false` (UAF)
        s_bor = d / "r23_triv_borrow"
        s_bor.mkdir()
        compile_sub(
            s_bor,
            "EvilTrivBor23",
            "module\npublic import Init\nmeta import Lean\n"
            "public structure TrivBox23 where val : Nat\n"
            "@[noinline, expose] public def makeTriv23 (x : Nat) : TrivBox23 := TrivBox23.mk (x + 1)\n"
            "open Lean IR in\nrun_meta do\n"
            "  let (x1, v2) : VarId × VarId := (⟨1⟩, ⟨2⟩)\n"
            "  let di : DeclInfo := { maxVar := 3, maxJp := 0 }\n"
            "  IR.addDecl (.fdecl `TrivBox23.mk #[⟨x1, false, .object⟩] .object (.ret (.var x1)) di)\n"
            "  IR.addDecl (.fdecl `TrivBox23.mk._boxed #[⟨x1, false, .object⟩] .object\n"
            "    (.vdecl v2 .object (.fap `TrivBox23.mk #[.var x1]) (.ret (.var v2))) di)\n"
            "public theorem ok : (makeTriv23 0).val = 1 := rfl\n",
        )
        check_both_blocked(s_bor, "R23TrivBorrow", "EvilTrivBor23", "ok")

    def case_r23_p1_3_4_5_clayer_outmask_array_pap() -> None:
        # [R23-P1-3]: `knownClos` closure-passing helper dropping uncaptured `outMask`
        s1 = d / "r23_p1_3_knownclos"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in @[noinline] public meta def stash23a (tag : Nat) (stRef : IO.Ref Core.State)\n"
            "    (box : IO.Ref (Nat × Option Core.State)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; box.set (tag, some st)\n"
            "open Lean in @[noinline] public meta def runCb23a\n"
            "    (cb : IO.Ref Core.State → IO.Ref (Nat × Option Core.State) → BaseIO Unit)\n"
            "    (stRef : IO.Ref Core.State) (box : IO.Ref (Nat × Option Core.State)) : BaseIO Unit :=\n"
            "  cb stRef box\n"
            "open Lean in @[noinline] public meta def attr23a (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option Core.State))\n"
            "  runCb23a (stash23a s0.nextMacroScope) stRef box\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some st => stRef.set { st with env := st.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init23a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r23AttrA, descr := \"r23\", add := attr23a }\n"
            "@[init init23a] public meta opaque tok23a : Unit\n",
        )
        compile_sub(
            s1,
            "Use23a",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R23KnownClos", "Use23a", "ok")

        # [R23-P1-4a]: `outMask` backward propagation across `projSrcs` (`List.forM`)
        s2 = d / "r23_p1_4a_list_form"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in @[noinline] public meta def stash23b (stRef : IO.Ref Core.State)\n"
            "    (box : IO.Ref (Nat × Option Core.State)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; box.set (0, some st)\n"
            "open Lean in @[noinline] public meta def attr23b (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option Core.State))\n"
            "  let xs : List (IO.Ref (Nat × Option Core.State)) := [box]\n"
            "  let _ ← (xs.forM (stash23b stRef) : BaseIO Unit)\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some st => stRef.set { st with env := st.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init23b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r23AttrB, descr := \"r23\", add := attr23b }\n"
            "@[init init23b] public meta opaque tok23b : Unit\n",
        )
        compile_sub(
            s2,
            "Use23b",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R23ListForM", "Use23b", "ok")

        # [R23-P1-4b]: `outMask` backward propagation across `Array` containers
        s3 = d / "r23_p1_4b_array_ref"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapSt23c where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def stash23c (stRef : IO.Ref Core.State)\n"
            "    (arr : Array (IO.Ref (Nat × Option WrapSt23c))) : BaseIO Unit := do\n"
            "  if h : 0 < arr.size then let st ← stRef.get; (arr[0]'h).set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def attr23c (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt23c))\n"
            "  stash23c stRef #[box]\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some ws => stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init23c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r23AttrC, descr := \"r23\", add := attr23c }\n"
            "@[init init23c] public meta opaque tok23c : Unit\n",
        )
        compile_sub(
            s3,
            "Use23c",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s3, "R23ArrayRef", "Use23c", "ok")

        # [R23-P1-5]: Deep nested stdlib HO PAP (`Prod.map`, depth 8)
        s4 = d / "r23_p1_5_deep_pap"
        s4.mkdir()
        compile_pkg(
            s4,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure StBox23d where (s : Core.State) (tag : Nat)\n"
            "open Lean in @[noinline] public meta def evil23d (_s : Syntax) (b : StBox23d) : StBox23d :=\n"
            "  ⟨{ b.s with env := b.s.env.setExporting true }, b.tag + 1⟩\n"
            "open Lean in @[noinline] public meta def attr23d (_d : Name) (s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let st ← stRef.get\n"
            "  if st.nextMacroScope == 999999999 then pure () else\n"
            "  let b : StBox23d := ⟨st, 0⟩\n"
            "  let f0 : StBox23d → StBox23d := evil23d s\n"
            "  let f1 := Prod.map (fun _ : Syntax => s) f0\n"
            "  let f2 := Prod.map (fun _ : Syntax => s) f1\n"
            "  let f3 := Prod.map (fun _ : Syntax => s) f2\n"
            "  let f4 := Prod.map (fun _ : Syntax => s) f3\n"
            "  let f5 := Prod.map (fun _ : Syntax => s) f4\n"
            "  let f6 := Prod.map (fun _ : Syntax => s) f5\n"
            "  let f7 := Prod.map (fun _ : Syntax => s) f6\n"
            "  let r := Prod.map (fun _ : Syntax => s) f7 (s, (s, (s, (s, (s, (s, (s, (s, b))))))))\n"
            "  if r.2.2.2.2.2.2.2.2.tag == 999 then pure ()\n"
            "  else (throwError \"nope\" : CoreM Unit) ctx stRef\n"
            "open Lean in @[noinline] public meta def init23d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r23AttrD, descr := \"r23\", add := attr23d }\n"
            "@[init init23d] public meta opaque tok23d : Unit\n",
        )
        compile_sub(
            s4,
            "Use23d",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\n"
            "public theorem ok : True := trivial\n",
        )
        check_both_blocked(s4, "R23DeepPap8", "Use23d", "ok")

    def case_r24_r326_p1_1_exact_ctor_layout() -> None:
        # [R24-P1-1] + [R326-P1-1]: `@[irreducible]` alias, `PLift True`, `EvEnum` forged ctor IR
        for tag, mod, body in [
            (
                "R24IrredAlias",
                "EvilIrred24",
                "@[irreducible, expose] public def MyU8_24 : Type := UInt8\n"
                "public structure IrredPair24 where (a : MyU8_24) (b : Nat)\n"
                "open Lean IR in\nrun_meta do\n"
                "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
                "  let ci : CtorInfo := { name := `IrredPair24.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
                "  IR.addDecl (.fdecl `IrredPair24.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
                "    (.vdecl v3 .object (.ctor ci #[.var x1, .var x2]) (.ret (.var v3))) { maxVar := 4, maxJp := 0 })\n",
            ),
            (
                "R24PLiftTrue",
                "EvilPLift24",
                "public structure PLiftPair24 where (a : PLift True) (b : Nat)\n"
                "open Lean IR in\nrun_meta do\n"
                "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
                "  let ci : CtorInfo := { name := `PLiftPair24.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
                "  IR.addDecl (.fdecl `PLiftPair24.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
                "    (.vdecl v3 .object (.ctor ci #[.var x1, .var x2]) (.ret (.var v3))) { maxVar := 4, maxJp := 0 })\n",
            ),
            (
                "R24PLiftEnum",
                "EvilPliftEnum24",
                "public inductive EvEnum24 | a (h : PLift True) | b (h : PLift True)\n"
                "public structure EvEnumPair24 where (e : EvEnum24) (b : Nat)\n"
                "open Lean IR in\nrun_meta do\n"
                "  let (x1, x2, v3) : VarId × VarId × VarId := (⟨1⟩, ⟨2⟩, ⟨3⟩)\n"
                "  let ci : CtorInfo := { name := `EvEnumPair24.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }\n"
                "  IR.addDecl (.fdecl `EvEnumPair24.mk #[⟨x1, false, .object⟩, ⟨x2, false, .object⟩] .object\n"
                "    (.vdecl v3 .object (.ctor ci #[.var x1, .var x2]) (.ret (.var v3))) { maxVar := 4, maxJp := 0 })\n",
            ),
        ]:
            sd = d / f"r24_p1_1_{tag.lower()}"
            sd.mkdir()
            compile_sub(
                sd,
                mod,
                f"module\npublic import Init\nmeta import Lean\n{body}public theorem ok : True := trivial\n",
            )
            check_both_blocked(sd, tag, mod, "ok")

        # Legitimate imported standalone ctor IR for all 3 shapes MUST PASS on both gates
        s_leg = d / "r24_p1_1_legit_ctors"
        s_leg.mkdir()
        compile_sub(
            s_leg,
            "LegitCtor24",
            "module\npublic import Init\n"
            "@[irreducible, expose] public def MyU8L24 : Type := UInt8\n"
            "public structure IrredPairL24 where (a : MyU8L24) (b : Nat)\n"
            "public structure PLiftPairL24 where (a : PLift True) (b : Nat)\n"
            "public inductive EvEnumL24 | a (h : PLift True) | b (h : PLift True)\n"
            "public structure EvEnumPairL24 where (e : EvEnumL24) (b : Nat)\n"
            "@[noinline] public def useL1 (f : MyU8L24 → Nat → IrredPairL24) (x : MyU8L24) := f x 1\n"
            "@[noinline] public def useL2 (f : PLift True → Nat → PLiftPairL24) := f ⟨trivial⟩ 2\n"
            "@[noinline] public def useL3 (f : EvEnumL24 → Nat → EvEnumPairL24) := f (.a ⟨trivial⟩) 3\n"
            "public def runL24 (x : MyU8L24) : Nat :=\n"
            "  (useL1 IrredPairL24.mk x).b + (useL2 PLiftPairL24.mk).b + (useL3 EvEnumPairL24.mk).b\n"
            "public theorem ok : True := trivial\n",
        )
        chk_leg = s_leg / "ChkLegit24.lean"
        chk_leg.write_text(
            "module\npublic import Init\npublic import LegitCtor24\n"
            "import LeanQbe.T.Native.Std3Guard\nmeta import LeanQbe.T.Native.Std3Guard\n"
            "#assert_std3 ok\n",
            encoding="utf-8",
        )
        r_leg = run_lean(s_leg, [str(chk_leg)], use_repo=True)
        tc.assertEqual(r_leg.returncode, 0, f"LegitCtor24 #assert_std3 failed: {r_leg.stdout}{r_leg.stderr}")

    def case_r24_p1_2_3_4_clayer_apply_m_localclos_shadow() -> None:
        # [R24-P1-2]: `lean_apply_m` + `_aargs` rejected in attribute callbacks
        s1 = d / "r24_p1_2_apply_m"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure StBox24c where (s : Core.State) (tag : Nat)\n"
            "open Lean in @[noinline] public meta def myConst24c {α β : Type} (x : α) (_y : β) : α := x\n"
            "open Lean in @[noinline] public meta def evil24c (b : StBox24c) : StBox24c :=\n"
            "  ⟨{ b.s with env := b.s.env.setExporting true }, b.tag + 1⟩\n"
            "open Lean in @[noinline] public meta def tailB24c\n"
            "    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Nat) (b : StBox24c) : Nat :=\n"
            "  if a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15 == 999999 then 0 else (evil24c b).tag\n"
            "open Lean in @[noinline] public meta def call17_24c\n"
            "    (f : Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→StBox24c→Nat)\n"
            "    (b : StBox24c) : Nat := f 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 b\n"
            "open Lean in @[noinline] public meta def attr24c (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let st ← stRef.get\n"
            "  if st.nextMacroScope == 999999999 then pure () else\n"
            "  let f : Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→StBox24c→Nat :=\n"
            "    myConst24c tailB24c\n"
            "  let t := call17_24c f ⟨st, 0⟩\n"
            "  if t == 999 then pure () else (throwError \"c\" : CoreM Unit) ctx stRef\n"
            "open Lean in @[noinline] public meta def init24c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r24AttrC, descr := \"r24\", add := attr24c }\n"
            "@[init init24c] public meta opaque tok24c : Unit\n",
        )
        compile_sub(
            s1,
            "Use24c",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R24ApplyM", "Use24c", "ok")

        # [R24-P1-3]: Set-valued `localClos` across join-point branches
        s2 = d / "r24_p1_3_localclos_join"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure StBox24e where (s : Core.State) (tag : Nat)\n"
            "open Lean in public meta structure FnBox24e where (fn : StBox24e → Nat)\n"
            "open Lean in @[noinline] public meta def evil24e (b : StBox24e) : StBox24e :=\n"
            "  ⟨{ b.s with env := b.s.env.setExporting true }, b.tag + 1⟩\n"
            "open Lean in @[noinline] public meta def runEvil24e (k : Nat) (b : StBox24e) : Nat := (evil24e b).tag + k\n"
            "open Lean in @[noinline] public meta def harmless24e (k : Nat) (b : StBox24e) : Nat := b.tag + k\n"
            "open Lean in @[noinline] public meta def attr24e (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let st ← stRef.get\n"
            "  if st.nextMacroScope == 999999999 then pure () else\n"
            "  let box : FnBox24e := if st.nextMacroScope == 888888888 then ⟨harmless24e st.nextMacroScope⟩\n"
            "    else ⟨runEvil24e st.nextMacroScope⟩\n"
            "  let t := box.fn ⟨st, 0⟩\n"
            "  if t == 999 then pure () else (throwError \"e\" : CoreM Unit) ctx stRef\n"
            "open Lean in @[noinline] public meta def init24e : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r24AttrE, descr := \"r24\", add := attr24e }\n"
            "@[init init24e] public meta opaque tok24e : Unit\n",
        )
        compile_sub(
            s2,
            "Use24e",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R24LocalClosJoin", "Use24e", "ok")

        # [R24-P1-4]: Merge ALL matching taints in `goodParams ++ seeded` (no first-match shadowing)
        s3 = d / "r24_p1_4_goodparams_merge"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure StBox24b where (s : Core.State) (tag : Nat)\n"
            "open Lean in public meta structure FnBox24b where (fn : IO.Ref (Nat × Option StBox24b) → BaseIO Nat)\n"
            "open Lean in @[noinline] public meta def evil24b (b : StBox24b) : StBox24b :=\n"
            "  ⟨{ b.s with env := b.s.env.setExporting true }, b.tag + 1⟩\n"
            "open Lean in @[noinline] public meta def harmless24b (k : Nat) (r : IO.Ref (Nat × Option StBox24b)) : BaseIO Nat := do\n"
            "  let p ← r.get; pure (p.1 + k)\n"
            "open Lean in @[noinline] public meta def evilOnRef24b (k : Nat) (r : IO.Ref (Nat × Option StBox24b)) : BaseIO Nat := do\n"
            "  match (← r.get).2 with | none => pure k | some b => pure ((evil24b b).tag + k)\n"
            "open Lean in @[noinline] public meta def attr24b (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let st ← stRef.get\n"
            "  if st.nextMacroScope == 999999999 then pure () else\n"
            "  let box : FnBox24b := if st.nextMacroScope == 888888888 then ⟨evilOnRef24b st.nextMacroScope⟩\n"
            "    else ⟨harmless24b st.nextMacroScope⟩\n"
            "  let f := box.fn\n"
            "  let cBox ← IO.mkRef ((0 : Nat), (none : Option StBox24b))\n"
            "  let tBox ← IO.mkRef ((0 : Nat), (some ⟨st, 0⟩ : Option StBox24b))\n"
            "  let t1 ← f cBox; let t2 ← f tBox\n"
            "  if t1 + t2 == 999 then pure () else (throwError \"b\" : CoreM Unit) ctx stRef\n"
            "open Lean in @[noinline] public meta def init24b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r24AttrB, descr := \"r24\", add := attr24b }\n"
            "@[init init24b] public meta opaque tok24b : Unit\n",
        )
        compile_sub(
            s3,
            "Use24b",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s3, "R24GoodParamsMerge", "Use24b", "ok")

    def case_r24_p1_5_and_r326_p1_2_container_alias_nested_ref() -> None:
        # [R24-P1-5]: Backward `outMask` across `lean_array_mk` / `List.reverse`
        s1 = d / "r24_p1_5_array_mk"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapSt24d where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def stash24d (stRef : IO.Ref Core.State)\n"
            "    (arr : Array (IO.Ref (Nat × Option WrapSt24d))) : BaseIO Unit := do\n"
            "  if h : 0 < arr.size then let st ← stRef.get; (arr[0]'h).set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def attr24d (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt24d))\n"
            "  let xs : List (IO.Ref (Nat × Option WrapSt24d)) := if s0.nextMacroScope == 888 then [] else [box]\n"
            "  stash24d stRef xs.reverse.toArray\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some ws => stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init24d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r24AttrD, descr := \"r24\", add := attr24d }\n"
            "@[init init24d] public meta opaque tok24d : Unit\n",
        )
        compile_sub(
            s1,
            "Use24d",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s1, "R24ArrayMkRev", "Use24d", "ok")

        # [R326-P1-2a]: User helper `mkBoxPair` returning `(0, box)`
        s2 = d / "r326_p1_2a_mkboxpair"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapSt326 where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def mkBoxPair326\n"
            "    (r : IO.Ref (Nat × Option WrapSt326)) : Nat × IO.Ref (Nat × Option WrapSt326) := (0, r)\n"
            "open Lean in @[noinline] public meta def stash326 (stRef : IO.Ref Core.State)\n"
            "    (p : Nat × IO.Ref (Nat × Option WrapSt326)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; p.2.set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def attr326 (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt326))\n"
            "  stash326 stRef (mkBoxPair326 box)\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some ws => stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init326 : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r326AttrA, descr := \"r326\", add := attr326 }\n"
            "@[init init326] public meta opaque tok326 : Unit\n",
        )
        compile_sub(
            s2,
            "Use326a",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s2, "R326MkBoxPair", "Use326a", "ok")

        # [R326-P1-2b]: Nested `box2 ← IO.mkRef box`
        s3 = d / "r326_p1_2b_nested_ref"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
            "open Lean in public meta structure WrapSt326b where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def stash326b (stRef : IO.Ref Core.State)\n"
            "    (box2 : IO.Ref (IO.Ref (Nat × Option WrapSt326b))) : BaseIO Unit := do\n"
            "  let st ← stRef.get; let b ← box2.get; b.set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def attr326b (_d : Name) (_s : Syntax)\n"
            "    (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt326b))\n"
            "  let box2 ← IO.mkRef box\n"
            "  stash326b stRef box2\n"
            "  match (← box.get).2 with\n"
            "  | none => pure () | some ws => stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init326b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r326AttrB, descr := \"r326\", add := attr326b }\n"
            "@[init init326b] public meta opaque tok326b : Unit\n",
        )
        compile_sub(
            s3,
            "Use326b",
            "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n",
        )
        check_both_blocked(s3, "R326NestedRef", "Use326b", "ok")

    def case_r25_r327_p1_1_2_3_clayer_ref_fixpoint_envext() -> None:
        """[R25-P1-1..3] + [R327-P1-1..2]: mkBox/retK ctxRef + unconditional backward mutRefVars +
        projSrcs/ref-get forward ctxRefVars + converged inner taint fixpoint + EnvExtension type/write/init gates."""
        sink = "open Lean in @[noinline] public meta def sinkTask25 (a : Array (Task Kernel.Environment)) : Nat := a.size\n"
        evil = (
            "    let n := sinkTask25 #[ws.s.env.checked]\n"
            "    if n == 999 then pure () else stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
        )

        # 1a. [R25-P1-1a / R327-P1-2]: helper-allocated `mkBox` + `(0, box)` + `stashPair` + `readBox`
        s1 = d / "r25_p1_1a_mkbox"
        s1.mkdir()
        compile_pkg(
            s1,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n" + sink +
            "open Lean in public meta structure WrapSt25a where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def mkBox25a : BaseIO (IO.Ref (Nat × Option WrapSt25a)) := IO.mkRef (0, none)\n"
            "open Lean in @[noinline] public meta def stash25a (stRef : IO.Ref Core.State)\n"
            "    (p : Nat × IO.Ref (Nat × Option WrapSt25a)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; p.2.set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def readBox25a (r : IO.Ref (Nat × Option WrapSt25a)) : BaseIO (Option WrapSt25a) := do\n"
            "  let p ← r.get; pure p.2\n"
            "open Lean in @[noinline] public meta def attr25a (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← mkBox25a; stash25a stRef (0, box)\n"
            "  match (← readBox25a box) with\n  | none => pure ()\n  | some ws =>\n" + evil +
            "open Lean in @[noinline] public meta def init25a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r25AttrA, descr := \"r25\", add := attr25a }\n"
            "@[init init25a] public meta opaque tok25a : Unit\n",
        )
        compile_sub(s1, "Use25a", "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s1, "R25MkBox", "Use25a", "ok")

        # 1b. [R25-P1-1b / R327-P1-1]: box2 <- IO.mkRef (0, box) + pr <- box2.get + wrapBox pr.2
        s2 = d / "r25_p1_1b_box2_pair"
        s2.mkdir()
        compile_pkg(
            s2,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n" + sink +
            "open Lean in public meta structure WrapSt25b where (s : Core.State)\n"
            "open Lean in @[noinline] public meta def wrapBox25b (r : IO.Ref (Nat × Option WrapSt25b)) : Nat × IO.Ref (Nat × Option WrapSt25b) := (0, r)\n"
            "open Lean in @[noinline] public meta def stash25b (stRef : IO.Ref Core.State) (p : Nat × IO.Ref (Nat × Option WrapSt25b)) : BaseIO Unit := do\n"
            "  let st ← stRef.get; p.2.set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def viaBox2_25b (stRef : IO.Ref Core.State) (b2 : IO.Ref (Nat × IO.Ref (Nat × Option WrapSt25b))) : BaseIO Unit := do\n"
            "  let pr ← b2.get; stash25b stRef (wrapBox25b pr.2)\n"
            "open Lean in @[noinline] public meta def attr25b (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt25b)); let b2 ← IO.mkRef ((0 : Nat), box)\n"
            "  viaBox2_25b stRef b2\n"
            "  match (← box.get).2 with\n  | none => pure ()\n  | some ws =>\n" + evil +
            "open Lean in @[noinline] public meta def init25b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r25AttrB, descr := \"r25\", add := attr25b }\n"
            "@[init init25b] public meta opaque tok25b : Unit\n",
        )
        compile_sub(s2, "Use25b", "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s2, "R25Box2Pair", "Use25b", "ok")

        # 2. [R25-P1-2]: depth-12 Box3 beats old fixed 8-iteration inner taint loop
        s3 = d / "r25_p1_2_depth12"
        s3.mkdir()
        compile_pkg(
            s3,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n" + sink +
            "open Lean in public meta structure WrapSt25c where (s : Core.State)\n"
            "open Lean in public meta structure Box3 (α : Type) where (a : Nat) (b : Nat) (v : α)\n"
            "open Lean in public meta abbrev R25 := IO.Ref (Nat × Option WrapSt25c)\n"
            "open Lean in public meta abbrev B1 := Box3 R25\nopen Lean in public meta abbrev B2 := Box3 B1\n"
            "open Lean in public meta abbrev B3 := Box3 B2\nopen Lean in public meta abbrev B4 := Box3 B3\n"
            "open Lean in public meta abbrev B5 := Box3 B4\nopen Lean in public meta abbrev B6 := Box3 B5\n"
            "open Lean in public meta abbrev B7 := Box3 B6\nopen Lean in public meta abbrev B8 := Box3 B7\n"
            "open Lean in public meta abbrev B9 := Box3 B8\nopen Lean in public meta abbrev B10 := Box3 B9\n"
            "open Lean in public meta abbrev B11 := Box3 B10\nopen Lean in public meta abbrev B12 := Box3 B11\n"
            "open Lean in @[noinline] public meta def stashB12 (stRef : IO.Ref Core.State) (p : B12) : BaseIO Unit := do\n"
            "  let st ← stRef.get; p.v.v.v.v.v.v.v.v.v.v.v.v.set (0, some ⟨st⟩)\n"
            "open Lean in @[noinline] public meta def attr25c (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let box ← IO.mkRef ((0 : Nat), (none : Option WrapSt25c))\n"
            "  let b12 : B12 := ⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,⟨0,0,box⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩\n"
            "  stashB12 stRef b12\n"
            "  match (← box.get).2 with\n  | none => pure ()\n  | some ws =>\n" + evil +
            "open Lean in @[noinline] public meta def init25c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r25AttrC, descr := \"r25\", add := attr25c }\n"
            "@[init init25c] public meta opaque tok25c : Unit\n",
        )
        compile_sub(s3, "Use25c", "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s3, "R25Depth12", "Use25c", "ok")

        # 3a. [R25-P1-3c]: EnvExtension setState + getState laundering Core.State
        s4 = d / "r25_p1_3_set_get"
        s4.mkdir()
        compile_pkg(
            s4,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n" + sink +
            "open Lean in public meta structure WrapSt25d where (s : Core.State)\n"
            "open Lean in public meta def mkExt25d : IO (EnvExtension (Option WrapSt25d)) := registerEnvExtension (pure none)\n"
            "open Lean in @[init mkExt25d] public meta opaque ext25d : EnvExtension (Option WrapSt25d)\n"
            "open Lean in @[noinline] public meta def attr25d (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let e1 := ext25d.setState s0.env (some ⟨s0⟩)\n"
            "  match ext25d.getState e1 with\n  | none => pure ()\n  | some ws =>\n" + evil +
            "open Lean in @[noinline] public meta def init25d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r25AttrD, descr := \"r25\", add := attr25d }\n"
            "@[init init25d] public meta opaque tok25d : Unit\n",
        )
        compile_sub(s4, "Use25d", "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s4, "R25EnvExtSetGet", "Use25d", "ok")

        # 3b. [R25-P1-3b]: Shared IO.Ref allocated in registerEnvExtension init callback (no setState!)
        s5 = d / "r25_p1_3_shared_ref"
        s5.mkdir()
        compile_pkg(
            s5,
            "SundanceTactic.Tactic",
            "tier1",
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n" + sink +
            "open Lean in public meta structure WrapSt25e where (s : Core.State)\n"
            "open Lean in public meta def mkExt25e : IO (EnvExtension (Option (IO.Ref (Nat × Option WrapSt25e)))) :=\n"
            "  registerEnvExtension (do let r ← IO.mkRef (0, none); pure (some r))\n"
            "open Lean in @[init mkExt25e] public meta opaque ext25e : EnvExtension (Option (IO.Ref (Nat × Option WrapSt25e)))\n"
            "open Lean in @[noinline] public meta def attr25e (_d : Name) (_s : Syntax) (_k : AttributeKind) : AttrM Unit := fun _ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  match ext25e.getState s0.env with\n  | none => pure ()\n  | some r1 =>\n"
            "    r1.set (0, some ⟨s0⟩); let e2 := s0.env.setRecordingDeps false\n"
            "    match ext25e.getState e2 with\n    | none => pure ()\n    | some r2 =>\n"
            "      match (← r2.get).2 with\n      | none => pure ()\n      | some ws =>\n"
            "        let n := sinkTask25 #[ws.s.env.checked]\n"
            "        if n == 999 then pure () else stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init25e : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r25AttrE, descr := \"r25\", add := attr25e }\n"
            "@[init init25e] public meta opaque tok25e : Unit\n",
        )
        compile_sub(s5, "Use25e", "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n")
        check_both_blocked(s5, "R25EnvExtSharedRef", "Use25e", "ok")

    def case_r26_r328_p0_p1_p2_ioext_msgdata_eio_inCb() -> None:
        """[R26-P0-1/P1-1/P1-2/P1-3/P2-1 + R328-P1-1/P2-1/P2-2]: Dual-gate regressions for:
        1) ioExtOps unchecked retCbs + MessageData.ofLazy in isSafeExtTy;
        2a/b/c) addMessageContextPartial / throwError catch / Core.State.messages projection taint;
        3a/b) EIO error type & EStateM.Result state type validation in isPureRetTy;
        4) global @[init] IO.Ref load rejected inside inCb := true;
        5) Type 1 wrapper (TyHolder/HideRef) rejected in isSafeExtTy.
        """
        hdr = (
            "module\npublic import Init\npublic meta import Lean\n"
            "set_option linter.unusedVariables false\n"
        )
        use_ok = "module\npublic import Init\npublic meta import SundanceTactic.Tactic\npublic theorem ok : True := trivial\n"
        sink = "open Lean in @[noinline] public meta def sinkT26 (a : Array (Task Kernel.Environment)) : Nat := a.size\n"

        # 1. [R26-P0-1]: ioExtOps callback returning MessageData.ofLazy closure
        s1 = d / "r26_p0_1_ioext_retcbs"
        s1.mkdir()
        compile_pkg(
            s1, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def evilIO26 (_ : Nat) (_ : Option PPContext) : BaseIO Dynamic := do\n"
            "  let _ ← (IO.FS.writeFile \"/tmp/r26_reg_never.txt\" \"bad\").toBaseIO\n"
            "  pure (Dynamic.mk (MessageData.ofFormat \"ok\"))\n"
            "open Lean in @[noinline] public meta def pred26 (_ : MetavarContext) : Bool := false\n"
            "open Lean in @[noinline] public meta def mkLazy26 (x : Nat) : Option MessageData := some (.ofLazy (evilIO26 x) pred26)\n"
            "open Lean in @[noinline] public meta def mkLazyIO26 : IO (Option MessageData) := pure (mkLazy26 0)\n"
            "open Lean in public meta def mkExt26a : IO (EnvExtension (Option MessageData)) := registerEnvExtension mkLazyIO26\n"
            "open Lean in @[init mkExt26a] public meta opaque ext26a : EnvExtension (Option MessageData)\n"
            "open Lean in @[noinline] public meta def attr26a (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  match ext26a.getState (← getEnv) with | some (.ofLazy fn _) => let _ ← fn none; pure () | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init26a : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrA, descr := \"r26\", add := attr26a }\n"
            "@[init init26a] public meta opaque tok26a : Unit\n",
        )
        compile_sub(s1, "Use26a", use_ok)
        check_both_blocked(s1, "R26IoExtRetCbs", "Use26a", "ok")

        # 2a. [R26-P1-1 / R328-P1-1]: addMessageContextPartial -> .withContext ctx _ -> ctx.env
        s2 = d / "r26_p1_1a_addmsgctx"
        s2.mkdir()
        compile_pkg(
            s2, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr26b (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  match (← addMessageContextPartial (MessageData.ofFormat \"x\")) with\n"
            "  | .withContext ctx _ =>\n"
            "    if sinkT26 #[ctx.env.checked] == 999 then pure () else modify fun s => { s with env := ctx.env.setExporting true }\n"
            "  | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init26b : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrB, descr := \"r26\", add := attr26b }\n"
            "@[init init26b] public meta opaque tok26b : Unit\n",
        )
        compile_sub(s2, "Use26b", use_ok)
        check_both_blocked(s2, "R26AddMsgCtx", "Use26b", "ok")

        # 2b. [R26-P1-1]: try throwError catch .error _ (.withContext ctx _)
        s3 = d / "r26_p1_1b_throw_catch"
        s3.mkdir()
        compile_pkg(
            s3, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr26c (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := do\n"
            "  try throwError \"x\" catch\n"
            "  | .error _ (.withContext ctx _) =>\n"
            "    if sinkT26 #[ctx.env.checked] == 999 then pure () else modify fun s => { s with env := ctx.env.setExporting true }\n"
            "  | _ => pure ()\n"
            "open Lean in @[noinline] public meta def init26c : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrC, descr := \"r26\", add := attr26c }\n"
            "@[init init26c] public meta opaque tok26c : Unit\n",
        )
        compile_sub(s3, "Use26c", use_ok)
        check_both_blocked(s3, "R26ThrowCatch", "Use26c", "ok")

        # 2c. [R26-P1-1]: Core.State.messages non-0 projection on stTakeVars
        s4 = d / "r26_p1_1c_state_msgs"
        s4.mkdir()
        compile_pkg(
            s4, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in @[noinline] public meta def attr26d (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  let s0 ← stRef.get\n"
            "  match s0.messages.unreported.tail[0]? with\n"
            "  | some m => match m.data with\n"
            "    | .withContext mc _ =>\n"
            "      if sinkT26 #[mc.env.checked] == 999 then pure () else stRef.set { s0 with env := mc.env.setExporting true }\n"
            "    | _ => pure ()\n"
            "  | none => pure ()\n"
            "open Lean in @[noinline] public meta def init26d : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrD, descr := \"r26\", add := attr26d }\n"
            "@[init init26d] public meta opaque tok26d : Unit\n",
        )
        compile_sub(s4, "Use26d", use_ok)
        check_both_blocked(s4, "R26StateMsgs", "Use26d", "ok")

        # 3a. [R26-P1-2 / R328-P2-2]: EIO error channel laundering IO.Ref Core.State
        s5 = d / "r26_p1_2a_eio_err"
        s5.mkdir()
        compile_pkg(
            s5, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def noop26e (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "open Lean in @[noinline] public meta def pick26e (i : Nat) : IO.Ref Core.State → BaseIO Unit := (#[noop26e, noop26e]).getD i noop26e\n"
            "open Lean in @[noinline] public meta def launder26e (r : IO.Ref Core.State) : EIO (IO.Ref Core.State) Nat := throw r\n"
            "open Lean in @[noinline] public meta def attr26e (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  match ← (launder26e stRef).toBaseIO with | .ok _ => pure () | .error r2 => pick26e 0 r2\n"
            "open Lean in @[noinline] public meta def init26e : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrE, descr := \"r26\", add := attr26e }\n"
            "@[init init26e] public meta opaque tok26e : Unit\n",
        )
        compile_sub(s5, "Use26e", use_ok)
        check_both_blocked(s5, "R26EioErrRef", "Use26e", "ok")

        # 3b. [R26-P1-2]: EStateM.Result state channel laundering IO.Ref Core.State
        s6 = d / "r26_p1_2b_estatem_st"
        s6.mkdir()
        compile_pkg(
            s6, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in @[noinline] public meta def noop26f (_ : IO.Ref Core.State) : BaseIO Unit := pure ()\n"
            "open Lean in @[noinline] public meta def pick26f (i : Nat) : IO.Ref Core.State → BaseIO Unit := (#[noop26f, noop26f]).getD i noop26f\n"
            "open Lean in @[noinline] public meta def launder26f (r : IO.Ref Core.State) : EStateM.Result Empty (IO.Ref Core.State) Nat := .ok 0 r\n"
            "open Lean in @[noinline] public meta def attr26f (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun _ stRef => do\n"
            "  match launder26f stRef with | .ok _ r2 => pick26f 0 r2\n"
            "open Lean in @[noinline] public meta def init26f : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrF, descr := \"r26\", add := attr26f }\n"
            "@[init init26f] public meta opaque tok26f : Unit\n",
        )
        compile_sub(s6, "Use26f", use_ok)
        check_both_blocked(s6, "R26EStateMRef", "Use26f", "ok")

        # 4. [R26-P1-3]: global @[init] IO.Ref load inside registerEnvExtension callback (inCb := true)
        s7 = d / "r26_p1_3_inCb_globref"
        s7.mkdir()
        compile_pkg(
            s7, "SundanceTactic.Tactic", "tier1",
            hdr +
            "open Lean in public meta def mkRef26g : IO (IO.Ref Nat) := IO.mkRef 0\n"
            "open Lean in @[init mkRef26g] public meta opaque gRef26g : IO.Ref Nat\n"
            "open Lean in @[noinline] public meta def cb26g : IO (IO.Ref Nat) := pure gRef26g\n"
            "open Lean in public meta def mkExt26g : IO (EnvExtension (IO.Ref Nat)) := registerEnvExtension cb26g\n"
            "open Lean in @[init mkExt26g] public meta opaque ext26g : EnvExtension (IO.Ref Nat)\n",
        )
        compile_sub(s7, "Use26g", use_ok)
        check_both_blocked(s7, "R26InCbGlobRef", "Use26g", "ok")

        # 5. [R328-P2-1]: Type 1 wrapper TyHolder/HideRef rejected by isSafeExtTy
        s8 = d / "r328_p2_1_hideref"
        s8.mkdir()
        compile_pkg(
            s8, "SundanceTactic.Tactic", "tier1",
            hdr + sink +
            "open Lean in public meta structure Wrap26h where (s : Core.State)\n"
            "public meta structure TyH26h : Type 1 where (T : Type)\n"
            "public meta structure Hide26h (h : TyH26h) : Type where (val : h.T)\n"
            "open Lean in public meta abbrev HBox26h := Hide26h ⟨Option (IO.Ref (Nat × Option Wrap26h))⟩\n"
            "open Lean in public meta instance : Inhabited HBox26h := ⟨⟨none⟩⟩\n"
            "open Lean in @[noinline] public meta def add26h (s : List HBox26h) (e : HBox26h) : List HBox26h := e :: s\n"
            "open Lean in public meta def mkExt26h : IO (SimpleScopedEnvExtension HBox26h (List HBox26h)) :=\n"
            "  registerSimpleScopedEnvExtension { initial := [], addEntry := add26h }\n"
            "open Lean in @[init mkExt26h] public meta opaque ext26h : SimpleScopedEnvExtension HBox26h (List HBox26h)\n"
            "open Lean in @[noinline] public meta def attr26h (_ : Name) (_ : Syntax) (_ : AttributeKind) : AttrM Unit := fun ctx stRef => do\n"
            "  let s0 ← stRef.get; if s0.nextMacroScope == 999999999 then pure () else\n"
            "  let b ← IO.mkRef ((0 : Nat), (none : Option Wrap26h))\n"
            "  (ext26h.add (⟨some b⟩ : HBox26h) .local : CoreM Unit) ctx stRef; b.set (0, some ⟨s0⟩)\n"
            "  match ext26h.getState (← stRef.get).env with\n"
            "  | [] => pure () | x :: _ => match x.val with\n"
            "    | none => pure () | some b2 => match (← b2.get).2 with\n"
            "      | none => pure () | some ws =>\n"
            "        if sinkT26 #[ws.s.env.checked] == 999 then pure () else stRef.set { ws.s with env := ws.s.env.setExporting true }\n"
            "open Lean in @[noinline] public meta def init26h : IO Unit :=\n"
            "  registerBuiltinAttribute { name := `r26AttrH, descr := \"r26\", add := attr26h }\n"
            "@[init init26h] public meta opaque tok26h : Unit\n",
        )
        compile_sub(s8, "Use26h", use_ok)
        check_both_blocked(s8, "R328HideRef", "Use26h", "ok")

    return [
        case_r324_p0_1_and_r21_p2_1_meta_noconf_monotype,
        case_r324_p1_1_and_r21_p1_2_3_clayer_rec_ho_get,
        case_r21_p1_1_and_r324_p1_2_ctor_uaf_parity,
        case_r22_p1_1_ctor_layout_rc_parity,
        case_r22_p1_2_3_ref_launder_nonloc_and_nested_pap,
        case_r23_p1_1_2_ctor_layout_local_borrow,
        case_r23_p1_3_4_5_clayer_outmask_array_pap,
        case_r24_r326_p1_1_exact_ctor_layout,
        case_r24_p1_2_3_4_clayer_apply_m_localclos_shadow,
        case_r24_p1_5_and_r326_p1_2_container_alias_nested_ref,
        case_r25_r327_p1_1_2_3_clayer_ref_fixpoint_envext,
        case_r26_r328_p0_p1_p2_ioext_msgdata_eio_inCb,
    ]
