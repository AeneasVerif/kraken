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

    return [
        case_r324_p0_1_and_r21_p2_1_meta_noconf_monotype,
        case_r324_p1_1_and_r21_p1_2_3_clayer_rec_ho_get,
        case_r21_p1_1_and_r324_p1_2_ctor_uaf_parity,
        case_r22_p1_1_ctor_layout_rc_parity,
        case_r22_p1_2_3_ref_launder_nonloc_and_nested_pap,
    ]
