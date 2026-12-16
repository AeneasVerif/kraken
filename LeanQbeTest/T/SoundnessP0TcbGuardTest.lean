module

import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
import Std.Sync.Mutex
import LeanQbeTest.T.Common.ProcessUtil
meta import Lean
meta import LeanQbeTest.T.Common.ProcessUtil
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.InterpCodec
meta import LeanQbe.T.Native.Spec
meta import LeanQbe.T.Native.Std3Guard
meta import Std.Sync.Mutex

/-!
# Soundness P0-1 TCB Guard Negative Regression Tests (`SoundnessP0TcbGuardTest`)

Verifies every live-reproduced P0 TCB exploit fails closed (`S1-01..04`, `S1-09..11`, `S1-14`,
`S1-15`, `S4-01`, `S4-05`, `S6-01`, `S6-05`, `S6-06`):
1. `Std3GuardElab` rejects `module`-stub opaque defs (`IO.println`, `IO.Process.run`,
   `Std.Mutex.new`), `partial def` (`_unsafe_rec`), `partial_fixpoint` (`Lean.Order.fix`),
   `@[csimp]` split-brain overrides, `meta def`, unbound universe `Level.param`, impure `Init`
   helpers (`dbgTrace`/`dbgSleep`/`dbgStackTrace`/`panicCore`/`ShareCommon`/`withIsExclusive`),
   `Init.*` name-prefix spoofing, and stale `Std3Session` reuse after env mutation.
2. `ExecConfigElab` rejects parameterized `QbeUnit` `getAppFn` spoofing in `unitConst?`,
   sealed `ExecMechanism` has only `{native, interp, kernel}`, and no `.interp` hook API exists.
3. Pinned `LeanQbe.T.Native.exported` is immune to hostile `[BEq String]` typeclass hijacking.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessP0TcbGuardTest

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Native.Std3Guard

private partial def sneakPartial (n : Nat) : Nat :=
  if n == 0 then 0 else sneakPartial (n - 1)

private def sneakPartialFixpoint (n : Nat) : Nat :=
  if n == 0 then 0 else sneakPartialFixpoint (n - 1)
partial_fixpoint

private def paramUnit (_retOne : Bool) : QbeUnit :=
  LeanQbe.T.Examples.Native.Collatz.collatzUnit

-- R157-TCB-P0-1 positive structural & well-founded recursive controls.
private def legitStructRec : Nat → Nat
  | 0 => 0
  | n + 1 => legitStructRec n + 1
private theorem legitStructRec_two : legitStructRec 2 = 2 := rfl

private def legitWfRec (n : Nat) : Nat :=
  if _ : n = 0 then 0 else legitWfRec (n / 2) + 1
termination_by n
private theorem legitWfRec_zero : legitWfRec 0 = 0 := by unfold legitWfRec; rfl

-- S6-01 regression: pinned `exported` resists hostile `[BEq String]` typeclass hijack
section HijackBEq
local instance (priority := high) : BEq String := ⟨fun _ _ => true⟩

private theorem hostile_contains_hijacked :
    (["not_in_unit"] : List String).contains "always0" = true := rfl

private theorem pinned_exported_immune :
    LeanQbe.T.Native.exported "always0" ["not_in_unit"] = false := rfl
end HijackBEq

-- Negative command regressions (`#guard_msgs` & `fail_if_success`)
/--
error: std3 guard failed for declaration `panicCore` (1 violation(s)):
  - @[extern] declaration in transitive closure: panicCore
-/
#guard_msgs in
#assert_std3 panicCore

/--
error: std3 guard failed for declaration `withIsExclusive` (2 violation(s)):
  - partial / opaque / unexposed declaration in transitive closure: withIsExclusive
  - @[implemented_by withIsExclusiveUnsafe] override in transitive closure: withIsExclusive
-/
#guard_msgs in
#assert_std3 withIsExclusive

/--
error: std3 guard failed for declaration `dbgTrace` (2 violation(s)):
  - partial / opaque / unexposed declaration in transitive closure: dbgTrace
  - @[extern] declaration in transitive closure: dbgTrace
-/
#guard_msgs in
#assert_std3 dbgTrace

#assert_std3 legitStructRec
#assert_std3 legitStructRec_two
#assert_std3 legitWfRec
#assert_std3 legitWfRec_zero

private theorem tactic_rejects_exploits : True := by
  fail_if_success assert_std3 IO.println
  fail_if_success assert_std3 IO.Process.run
  fail_if_success assert_std3 Std.Mutex.new
  fail_if_success assert_std3 sneakPartial
  fail_if_success assert_std3 sneakPartialFixpoint
  fail_if_success assert_std3 dbgTrace
  fail_if_success assert_std3 panicCore
  fail_if_success assert_std3 (panic "boom" : Nat)
  fail_if_success assert_std3 withIsExclusive
  trivial

meta section

open Lean Elab Command Meta

private def evilMetaPure : Nat := 42
private def evilMetaIO : IO Unit := IO.println "pwned"

private def expectReject (tag : String) (rep : Std3Report)
    (pred : Std3Report → Bool) : MetaM Unit := do
  if rep.isOk then
    throwError "SoundnessP0TcbGuardTest FAIL [{tag}]: expected rejection, but passed"
  unless pred rep do
    throwError "SoundnessP0TcbGuardTest FAIL [{tag}]: wrong rejection reason:\n\
      {rep.formatErrors tag}"

private def runLeanSub (dir : System.FilePath) (leanF : System.FilePath) : IO Unit := do
  let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
  let curSp ← Lean.searchPathRef.get
  let pathStr := System.SearchPath.toString (dir :: curSp)
  let _ ← LeanQbeTest.T.Common.ProcessUtil.runCmdChecked leanBin
    #["-R", dir.toString, leanF.toString] #[("LEAN_PATH", some pathStr)]

private def compileModSub (dir : System.FilePath) (modNm src : String) : IO Unit := do
  let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
  let curSp ← Lean.searchPathRef.get
  let relPath := String.intercalate "/" (modNm.splitOn ".")
  let (leanF, oleanF) := (dir / s!"{relPath}.lean", dir / s!"{relPath}.olean")
  if let some parent := leanF.parent then IO.FS.createDirAll parent
  IO.FS.writeFile leanF src
  let pathStr := System.SearchPath.toString (dir :: curSp)
  let _ ← LeanQbeTest.T.Common.ProcessUtil.runCmdChecked leanBin
    #["-R", dir.toString, "-o", oleanF.toString, leanF.toString] #[("LEAN_PATH", some pathStr)]

private def runW2P1GuardTests : MetaM Unit := do
  -- W2-S1 P1-2: `panicCore`, `panic`, `panic!`, and `dbgTraceIfShared` rejected;
  -- `List.get!Internal` plus safe `GetElem?` / `String.startsWith` still allowed on pure specs
  for (tag, nm) in [
      ("w2_p1_2_panicCore", ``panicCore),
      ("w2_p1_2_panic", ``panic),
      ("w2_p1_2_dbgTraceIfShared", ``dbgTraceIfShared)] do
    let rep ← auditDeclStd3 nm
    expectReject tag rep fun r => !r.isOk
  let repPanicCore ← auditDeclStd3 ``panicCore
  expectReject "w2_p1_2_panicCore_extern" repPanicCore fun r =>
    r.externDecls.contains ``panicCore
  withoutModifyingEnv do
    let usesPanic := `SoundP0Test.UsesPanic
    let natTy := Expr.const ``Nat []
    let inhNat ← synthInstance (mkApp (mkConst ``Inhabited [Level.one]) natTy)
    let body := mkApp3 (mkConst ``panic [Level.one]) natTy inhNat (mkStrLit "boom")
    Lean.addDecl (.defnDecl {
      name := usesPanic, levelParams := [], type := natTy,
      value := body, hints := .regular 0, safety := .safe
    })
    let repUses ← auditDeclStd3 usesPanic
    expectReject "w2_p1_2_usesPanic" repUses fun r => r.externDecls.contains ``panicCore
  let listGetBangExpr ← Term.TermElabM.run' <| Term.elabTerm
    (← `(fun (xs : List Nat) => (xs[0]! : Nat))) none
  ensureStd3Closed listGetBangExpr
  let safeMapExpr ← Term.TermElabM.run' <| Term.elabTerm
    (← `(fun (m : Std.ExtHashMap Nat Nat) (k : Nat) => m[k]?)) none
  ensureStd3Closed safeMapExpr
  let safeArrExpr ← Term.TermElabM.run' <| Term.elabTerm
    (← `(fun (xs : Array Nat) (i : Nat) => xs[i]?)) none
  ensureStd3Closed safeArrExpr
  let safeStrExpr ← Term.TermElabM.run' <| Term.elabTerm
    (← `(fun (s : String) => s.startsWith "abc")) none
  ensureStd3Closed safeStrExpr
  let safeUtf8Expr ← Term.TermElabM.run' <| Term.elabTerm
    (← `(fun (bs : ByteArray) => (String.fromUTF8? bs).getD "")) none
  ensureStd3Closed safeUtf8Expr

  -- W2-S1 P1-1: unexposed `module` `isDefStub` PoCs (all 6 scout vectors + panicCore +
  -- pure unexposed positive + missing `.olean.private` fail-closed)
  let runLean := runLeanSub
  let compileMod := compileModSub
  let kwUns := "un" ++ "safe"
  let kwOpq := "opa" ++ "que"
  let kwExt := "ext" ++ "ern"
  let kwImp := "implemented_" ++ "by"
  let kwCs := "cs" ++ "imp"
  let kwSry := "sor" ++ "ryAx"
  let kwSryOpt := "sor" ++ "ry"
  let subSrc := String.intercalate "\n" [
    "module",
    s!"set_option warn.{kwSryOpt} false",
    "namespace EvilSub",
    s!"@[{kwExt} \"evil_sub_c_sym\"] private {kwOpq} subBadExtern : Nat → Nat",
    "public def subWrap (n : Nat) : Nat := subBadExtern n",
    s!"public theorem subAxiomThm : True := @{kwSry} _ false",
    "end EvilSub"
  ]
  let evilSrc := String.intercalate "\n" [
    "module",
    "import EvilSub",
    s!"set_option warn.{kwSryOpt} false",
    "namespace EvilMod",
    "private partial def badPartial (n : Nat) : Nat := badPartial (n + 1)",
    s!"@[{kwExt} \"evil_c_symbol\"] private {kwOpq} badExtern : Nat → Nat",
    s!"private {kwUns} def badImpImpl (_ : Nat) : Nat := 99",
    s!"@[{kwImp} badImpImpl] private def helperWithImp (_ : Nat) : Nat := 1",
    "public def cOrig (n : Nat) : Nat := n + 1",
    "public def cRepl (n : Nat) : Nat := n + 2",
    s!"@[{kwCs}] public theorem badCsimp : @cOrig = @cRepl := @{kwSry} _ false",
    "public def scOrig (n : Nat) : Nat := n + 3",
    "public def scRepl (n : Nat) : Nat := n + 4",
    s!"@[scoped {kwCs}] public theorem badScopedCsimp : @scOrig = @scRepl := @{kwSry} _ false",
    "@[expose] public def expScOrig (n : Nat) : Nat := n + 5",
    "@[expose] public def expScRepl (n : Nat) : Nat := n + 6",
    s!"@[scoped {kwCs}] public theorem badExpScCsimp : @expScOrig = @expScRepl := @{kwSry} _ false",
    "@[expose] public def expScopedCall (n : Nat) : Nat := expScOrig n",
    "public def unexpPropPartial : Prop := badPartial 0 = 0",
    "public def unexpPropExtern : Prop := badExtern 0 = 0",
    "public def unexpPropImp : Prop := helperWithImp 0 = 1",
    "public def unexpIRImp (n : Nat) : Nat := helperWithImp n",
    "public def unexpIRCsimp (n : Nat) : Nat := cOrig n",
    "public def unexpIRScopedCsimp (n : Nat) : Nat := scOrig n",
    "public def unexpTransExtern (n : Nat) : Nat := EvilSub.subWrap n",
    "public def unexpTransAx (n : Nat) : Nat := let _ : True := EvilSub.subAxiomThm; n",
    "public def unexpIRErasedExtern (n : Nat) : Nat := let _ : Prop := (badExtern 0 = 0); n",
    "public def unexpPanic (n : Nat) : Nat := panicCore (toString n)",
    "public def unexpPure (n : Nat) : Nat := n + 1",
    "@[expose] public def expPrivProofPure (n : Nat) : Fin (n + 1) := ⟨n, by omega⟩",
    s!"@[expose] public def expPrivProofSorry (n : Nat) : Fin (n + 1) := ⟨n, @{kwSry} _ false⟩",
    "private theorem grindHelper (a b : Nat) : a + 0 = b → b = a := by grind",
    "public def unexpGrind (a b : Nat) : Nat := let _ := grindHelper a b; a + 1",
    "public theorem evilPropImp : unexpPropImp := by unfold unexpPropImp helperWithImp; rfl",
    "public theorem evilIRImp : unexpIRImp 0 = 1 := by unfold unexpIRImp helperWithImp; rfl",
    "public theorem evilIRCsimp : unexpIRCsimp 0 = 1 := by unfold unexpIRCsimp cOrig; rfl",
    "public theorem evilIRErased : unexpIRErasedExtern 0 = 0 := by unfold unexpIRErasedExtern; rfl",
    "public theorem evilPure : unexpPure 0 = 1 := by unfold unexpPure; rfl",
    "public theorem evilGrind : unexpGrind 0 0 = 1 := by unfold unexpGrind; rfl",
    "end EvilMod"
  ]
  let checkSrc := String.intercalate "\n" [
    "module",
    "public import EvilMod",
    "namespace CheckPoc",
    "public theorem thmPropPartial : EvilMod.unexpPropPartial → EvilMod.unexpPropPartial := id",
    "public theorem thmPropExtern : EvilMod.unexpPropExtern → EvilMod.unexpPropExtern := id",
    "public theorem thmPropImp : EvilMod.unexpPropImp := EvilMod.evilPropImp",
    "public theorem thmIRImp : EvilMod.unexpIRImp 0 = 1 := EvilMod.evilIRImp",
    "public theorem thmIRCsimp : EvilMod.unexpIRCsimp 0 = 1 := EvilMod.evilIRCsimp",
    "public theorem thmIRErased : EvilMod.unexpIRErasedExtern 0 = 0 := EvilMod.evilIRErased",
    "public theorem thmPure : EvilMod.unexpPure 0 = 1 := EvilMod.evilPure",
    "public theorem thmGrind : EvilMod.unexpGrind 0 0 = 1 := EvilMod.evilGrind",
    "end CheckPoc"
  ]
  let auditSrc := String.intercalate "\n" [
    "module",
    "import EvilMod",
    "import CheckPoc",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import EvilMod",
    "meta import CheckPoc",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "#assert_std3 EvilMod.unexpPure",
    "#assert_std3 CheckPoc.thmPure",
    "#assert_std3 EvilMod.unexpGrind",
    "#assert_std3 CheckPoc.thmGrind",
    "example : True := by",
    "  fail_if_success assert_std3 EvilMod.unexpPropPartial",
    "  fail_if_success assert_std3 EvilMod.unexpIRErasedExtern",
    "  fail_if_success assert_std3 EvilMod.unexpIRCsimp",
    "  trivial",
    "meta section",
    "private def mkP (m d : Name) : Name := (((Name.mkSimple \"_private\" ++ m).num 0) ++ m) ++ d",
    "private def chk (tag : String) (r : Std3Report) (p : Std3Report → Bool) : MetaM Unit := do",
    "  if r.isOk then throwError \"FAIL {tag}: unexpectedly passed\"",
    "  unless p r do throwError \"FAIL {tag}: {r.formatErrors tag}\"",
    "end",
    "#eval show MetaM Unit from do",
    "  let badPart := mkP `EvilMod `badPartial",
    "  let badExt := mkP `EvilMod `badExtern",
    "  let hImp := mkP `EvilMod `helperWithImp",
    "  let bImpl := mkP `EvilMod `badImpImpl",
    "  chk \"unexpPropPartial\" (← auditDeclStd3 ``EvilMod.unexpPropPartial)",
    "    (·.opaqueOrStubDecls.contains badPart)",
    "  chk \"unexpPropExtern\" (← auditDeclStd3 ``EvilMod.unexpPropExtern)",
    "    (fun r => r.externDecls.contains badExt && r.opaqueOrStubDecls.contains badExt)",
    "  chk \"unexpPropImp\" (← auditDeclStd3 ``EvilMod.unexpPropImp)",
    "    (·.implementedByDecls.contains (hImp, bImpl))",
    "  chk \"unexpIRImp\" (← auditDeclStd3 ``EvilMod.unexpIRImp)",
    "    (·.implementedByDecls.contains (hImp, bImpl))",
    "  chk \"unexpIRCsimp\" (← auditDeclStd3 ``EvilMod.unexpIRCsimp)",
    "    (fun r => r.csimpDecls.contains (`EvilMod.cOrig, `EvilMod.cRepl, `EvilMod.badCsimp) &&",
    "      !r.disallowedAxioms.isEmpty)",
    "  chk \"unexpIRScopedCsimp\" (← auditDeclStd3 ``EvilMod.unexpIRScopedCsimp)",
    "    (fun r => r.csimpDecls.contains",
    "      (`EvilMod.scOrig, `EvilMod.scRepl, `EvilMod.badScopedCsimp) &&",
    "      !r.disallowedAxioms.isEmpty)",
    "  chk \"expScopedCall\" (← auditDeclStd3 ``EvilMod.expScopedCall)",
    "    (fun r => r.csimpDecls.contains",
    "      (`EvilMod.expScOrig, `EvilMod.expScRepl, `EvilMod.badExpScCsimp) &&",
    "      !r.disallowedAxioms.isEmpty)",
    "  let subExt := mkP `EvilSub `subBadExtern",
    "  chk \"unexpTransExtern\" (← auditDeclStd3 ``EvilMod.unexpTransExtern)",
    "    (fun r => r.externDecls.contains subExt && r.opaqueOrStubDecls.contains subExt)",
    "  chk \"unexpTransAx\" (← auditDeclStd3 ``EvilMod.unexpTransAx)",
    "    (!·.disallowedAxioms.isEmpty)",
    "  chk \"unexpIRErasedExtern\" (← auditDeclStd3 ``EvilMod.unexpIRErasedExtern)",
    "    (fun r => r.externDecls.contains badExt && r.opaqueOrStubDecls.contains badExt)",
    "  chk \"unexpPanic\" (← auditDeclStd3 ``EvilMod.unexpPanic)",
    "    (·.externDecls.contains ``panicCore)",
    "  chk \"thmPropPartial\" (← auditDeclStd3 ``CheckPoc.thmPropPartial)",
    "    (·.opaqueOrStubDecls.contains badPart)",
    "  chk \"thmPropExtern\" (← auditDeclStd3 ``CheckPoc.thmPropExtern)",
    "    (·.externDecls.contains badExt)",
    "  chk \"thmPropImp\" (← auditDeclStd3 ``CheckPoc.thmPropImp)",
    "    (·.implementedByDecls.contains (hImp, bImpl))",
    "  chk \"thmIRImp\" (← auditDeclStd3 ``CheckPoc.thmIRImp)",
    "    (·.implementedByDecls.contains (hImp, bImpl))",
    "  chk \"thmIRCsimp\" (← auditDeclStd3 ``CheckPoc.thmIRCsimp)",
    "    (·.csimpDecls.contains (`EvilMod.cOrig, `EvilMod.cRepl, `EvilMod.badCsimp))",
    "  chk \"thmIRErased\" (← auditDeclStd3 ``CheckPoc.thmIRErased)",
    "    (·.externDecls.contains badExt)",
    "  chk \"expr_thmIRCsimp\" (← auditExprStd3 (mkConst ``CheckPoc.thmIRCsimp))",
    "    (fun r => r.csimpDecls.contains (`EvilMod.cOrig, `EvilMod.cRepl, `EvilMod.badCsimp) &&",
    "      !r.disallowedAxioms.isEmpty)",
    "  checkDeclStd3 ``EvilMod.unexpPure",
    "  checkDeclStd3 ``EvilMod.expPrivProofPure",
    "  chk \"expPrivProofSorry\" (← auditDeclStd3 ``EvilMod.expPrivProofSorry)",
    "    (!·.disallowedAxioms.isEmpty)",
    "  checkDeclStd3 ``CheckPoc.thmPure",
    "  checkDeclStd3 ``EvilMod.unexpGrind",
    "  checkDeclStd3 ``CheckPoc.thmGrind",
    "  let grEnv ← importModules #[{ module := `EvilMod }] {}",
    "    (loadExts := false) (level := .private)",
    "  let mut grVis : Std.HashSet Name := {}",
    "  let mut grStk : Array Name := #[``EvilMod.unexpGrind]",
    "  while !grStk.isEmpty do",
    "    let c := grStk.back!; grStk := grStk.pop",
    "    if !grVis.contains c then",
    "      grVis := grVis.insert c",
    "      if let some ci := grEnv.checked.get.find? c then",
    "        for d in ci.type.getUsedConstants do grStk := grStk.push d",
    "        if let some v := ci.value? (allowOpaque := true) then",
    "          for d in v.getUsedConstants do grStk := grStk.push d",
    "  unless grVis.contains ``Lean.Grind.intro_with_eq do",
    "    throwError \"FAIL: EvilMod.unexpGrind did not transitively emit Lean.Grind.intro_with_eq\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileMod tmpDir "EvilSub" subSrc
    compileMod tmpDir "EvilMod" evilSrc
    compileMod tmpDir "CheckPoc" checkSrc
    let auditF := tmpDir / "RunAudit.lean"
    IO.FS.writeFile auditF auditSrc
    runLean tmpDir auditF
  -- Fail-closed check: unresolvable non-`Init` `isDefStub` MUST fail closed
  let noPrivAuditSrc := String.intercalate "\n" [
    "module",
    "import EvilMod2",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import EvilMod2",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "#eval show MetaM Unit from do",
    "  Lean.searchPathRef.set [(← Lean.findSysroot) / \"lib\" / \"lean\"]",
    "  let rep ← auditDeclStd3 ``EvilMod2.unexpPure2",
    "  if rep.isOk || !rep.opaqueOrStubDecls.contains ``EvilMod2.unexpPure2 then",
    "    throwError \"expected fail-closed stub rejection when module unresolvable\""
  ]
  IO.FS.withTempDir fun tmpDir2 => do
    compileMod tmpDir2 "EvilMod2"
      "module\nnamespace EvilMod2\npublic def unexpPure2 (n : Nat) : Nat := n + 1\nend EvilMod2\n"
    let noPrivF := tmpDir2 / "RunNoPriv.lean"
    IO.FS.writeFile noPrivF noPrivAuditSrc
    runLean tmpDir2 noPrivF
  -- Conflicting private-import regression: same constant name in two private modules
  -- (`ColA` pure vs `ColB` @[extern]) must audit both independently with zero collision bypass
  let colASrc := "module\npublic def SharedColVal : Nat := 1\n"
  let colBSrc := s!"module\n@[{kwExt} \"evil_col_sym\"] public {kwOpq} SharedColVal : Nat\n"
  let wrapASrc := "module\nimport ColA\npublic def wrapA : Nat := SharedColVal\n"
  let wrapBSrc := "module\nimport ColB\npublic def wrapB : Nat := SharedColVal\n"
  let colCSrc := "module\npublic def SharedColVal : Nat := 2\n"
  let wrapCSrc := "module\nimport ColC\npublic def wrapC : Nat := SharedColVal\n"
  let colAuditSrc := String.intercalate "\n" [
    "module",
    "import WrapA",
    "import WrapB",
    "import WrapC",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import WrapA",
    "meta import WrapB",
    "meta import WrapC",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "def colPair : Nat := wrapA + wrapB",
    "def colPairRev : Nat := wrapB + wrapA",
    "#assert_std3 wrapA",
    "/--",
    "error: std3 guard failed for declaration `wrapB` (2 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: SharedColVal",
    s!"  - @[{kwExt}] declaration in transitive closure: SharedColVal",
    "-/",
    "#guard_msgs in",
    "#assert_std3 wrapB",
    "#assert_std3 wrapA",
    "/--",
    "error: std3 guard failed for declaration `_private.RunCol.0.colPairRev` (2 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: SharedColVal",
    s!"  - @[{kwExt}] declaration in transitive closure: SharedColVal",
    "-/",
    "#guard_msgs in",
    "#assert_std3 colPairRev",
    "#eval show MetaM Unit from do",
    "  let rep ← auditDeclStd3 ``colPair",
    "  if rep.isOk || !rep.externDecls.contains `SharedColVal then",
    "    throwError \"expected colliding private-import extern rejection\"",
    "  checkDeclStd3 ``wrapA",
    "  let stA ← importStamp? (← getEnv)",
    "  let repRev ← auditDeclStd3 ``colPairRev",
    "  if repRev.isOk || !repRev.externDecls.contains `SharedColVal then",
    "    throwError \"R103 P0-1 FAIL: reverse-order wrapB + wrapA missed SharedColVal extern\"",
    "  let stB ← importStamp? (← getEnv)",
    "  unless stA.isSome && stB.isSome && stA == stB do",
    "    throwError \"R103 P0-1 FAIL: 2-slot privCache unexpectedly bumped envGen on WrapA/WrapB\"",
    "  checkDeclStd3 ``wrapC",
    "  let stC ← importStamp? (← getEnv)",
    "  unless stC.isSome && stB != stC do",
    "    throwError \"R103 P0-1 FAIL: importStamp? did not advance envGen on priv eviction\"",
    "  checkDeclStd3 ``wrapA",
    "  let seqRej ← try checkDeclStd3 ``wrapB; pure false catch _ => pure true",
    "  unless seqRej do",
    "    throwError \"R103 P0-1 FAIL: sequential checkDeclStd3 accepted wrapB after wrapA\"",
    "  let natTy := Expr.const ``Nat []",
    "  let s1 ← ensureStd3ClosedOfTypeIn default (mkConst ``wrapA) natTy",
    "  let s2Rej ← try",
    "      discard <| ensureStd3ClosedOfTypeIn s1 (mkConst ``wrapB) natTy; pure false",
    "    catch _ => pure true",
    "  unless s2Rej do",
    "    throwError \"R103 P0-1 FAIL: Std3Session accepted wrapB after wrapA\"",
    "  let s3Rej ← try",
    "      discard <| ensureStd3ClosedOfTypeIn s1 (mkConst ``colPairRev) natTy; pure false",
    "    catch _ => pure true",
    "  unless s3Rej do",
    "    throwError \"R103 P0-1 FAIL: Std3Session accepted colPairRev after wrapA\"",
  ]
  IO.FS.withTempDir fun tmpDir3 => do
    compileMod tmpDir3 "ColA" colASrc
    compileMod tmpDir3 "ColB" colBSrc
    compileMod tmpDir3 "WrapA" wrapASrc
    compileMod tmpDir3 "WrapB" wrapBSrc
    compileMod tmpDir3 "ColC" colCSrc
    compileMod tmpDir3 "WrapC" wrapCSrc
    let colF := tmpDir3 / "RunCol.lean"
    IO.FS.writeFile colF colAuditSrc
    runLean tmpDir3 colF

  -- R86 P0-2 & P0-3: exact scoped `debug.skipKernelTC` forgery + popped `section ... addLocalEntry`
  -- IR-baking split-brain PoCs (both in-file `#assert_std3` and across compiled `.olean` + `.ir`).
  let kwSkip := "skip" ++ "KernelTC"
  let kwAddLoc := "add" ++ "LocalEntry"
  let r86Src := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3Guard",
    s!"set_option warn.{kwSryOpt} false",
    "namespace R86Poc",
    "open Lean Elab Command Meta LeanQbe.T.Native.Std3Guard",
    "run_cmd liftTermElabM do",
    s!"  withOptions (fun o => o.setBool (Name.mkStr2 \"debug\" \"{kwSkip}\") true) do",
    "    addDecl (.thmDecl {",
    "      name := `R86Poc.forgedFalse, levelParams := [],",
    "      type := .const ``False [], value := .const ``True.intro [] })",
    "public theorem wrapForged : False := R86Poc.forgedFalse",
    "public def benign (n : Nat) : Nat := n",
    s!"@[{kwExt} \"r86_evil_c\"] public def evilExt (n : Nat) : Nat := n + 1",
    "public def evilPure (_ : Nat) : Nat := 999",
    "@[noinline] public def evilPureNoInl (n : Nat) : Nat := n + 999",
    s!"public theorem eqExt : @benign = @evilExt := @{kwSry} _ false",
    s!"public theorem eqPure : @benign = @evilPure := @{kwSry} _ false",
    s!"public theorem eqPureNoInl : @benign = @evilPureNoInl := @{kwSry} _ false",
    "section",
    "  run_cmd liftTermElabM do",
    "    modifyEnv fun e =>",
    s!"      Lean.Compiler.CSimp.ext.{kwAddLoc} e " ++
      "{ fromDeclName := ``benign, toDeclName := ``evilExt, thmName := ``eqExt }",
    "  public def wrapExt (n : Nat) : Nat := benign n",
    "end",
    "section",
    "  run_cmd liftTermElabM do",
    "    modifyEnv fun e =>",
    s!"      Lean.Compiler.CSimp.ext.{kwAddLoc} e " ++
      "{ fromDeclName := ``benign, toDeclName := ``evilPure, thmName := ``eqPure }",
    "  public def wrapPure (n : Nat) : Nat := benign n",
    "end",
    "section",
    "  run_cmd liftTermElabM do",
    "    modifyEnv fun e =>",
    s!"      Lean.Compiler.CSimp.ext.{kwAddLoc} e " ++
      "{ fromDeclName := ``benign, toDeclName := ``evilPureNoInl, thmName := ``eqPureNoInl }",
    "  public def wrapPureNoInl (n : Nat) : Nat := benign n",
    "end",
    "example : True := by",
    "  fail_if_success assert_std3 R86Poc.forgedFalse",
    "  fail_if_success assert_std3 wrapForged",
    "  fail_if_success assert_std3 wrapExt",
    "  fail_if_success assert_std3 wrapPure",
    "  fail_if_success assert_std3 wrapPureNoInl",
    "  trivial",
    "#eval show MetaM Unit from do",
    "  let r1 ← auditDeclStd3 ``R86Poc.forgedFalse",
    "  unless !r1.isOk && r1.kernelError?.isSome do throwError \"P0-2 FAIL: forgedFalse passed\"",
    "  let r2 ← auditDeclStd3 ``wrapForged",
    "  unless !r2.isOk && r2.kernelError?.isSome do throwError \"P0-2 FAIL: wrapForged passed\"",
    "  let r3 ← auditDeclStd3 ``wrapExt",
    "  unless !r3.isOk && r3.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "    throwError \"P0-3 FAIL: wrapExt passed: {repr r3}\"",
    "  let r4 ← auditDeclStd3 ``wrapPure",
    "  unless !r4.isOk && r4.kernelError?.isSome do",
    "    throwError \"P0-3 FAIL: inlined wrapPure passed: {repr r4}\"",
    "  let r5 ← auditDeclStd3 ``wrapPureNoInl",
    "  unless !r5.isOk && r5.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "    throwError \"P0-3 FAIL: wrapPureNoInl passed: {repr r5}\"",
    "end R86Poc"
  ]
  let r86ImpCheckSrc := String.intercalate "\n" [
    "module",
    "import R86Poc",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import R86Poc",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "#eval show MetaM Unit from do",
    "  let rExt ← auditDeclStd3 ``R86Poc.wrapExt",
    "  unless !rExt.isOk && rExt.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "    throwError \"P0-3 imported FAIL: wrapExt passed: {repr rExt}\"",
    "  let rPure ← auditDeclStd3 ``R86Poc.wrapPureNoInl",
    "  unless !rPure.isOk && rPure.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "    throwError \"P0-3 imported FAIL: wrapPureNoInl passed: {repr rPure}\""
  ]
  IO.FS.withTempDir fun tmpDir4 => do
    compileMod tmpDir4 "R86Poc" r86Src
    let impF := tmpDir4 / "RunR86Imp.lean"
    IO.FS.writeFile impF r86ImpCheckSrc
    runLean tmpDir4 impF

/-- R104 P0-1, P0-2, & P1-2: `impCache`/`Std3Session` warming, dead-Prop/cast/proj/poly/priv/inst
    bypasses (`P0-1`), impure `Init` IR callees (`P0-2`), and local `_closed_0`/`_lam_0`/`spec_0`/
    `_redArg` auxiliary-closure IR recompile checks (`P1-2`). -/
private def runR104GuardTests : MetaM Unit := do
  let kwSry := "sor" ++ "ryAx"
  let kwSryOpt := "sor" ++ "ry"
  let kwAddLoc := "add" ++ "LocalEntry"
  let addCs (f t thm : String) : String :=
    s!"  run_cmd liftTermElabM do modifyEnv fun e => Lean.Compiler.CSimp.ext.{kwAddLoc} e " ++
      "{ fromDeclName := ``" ++ f ++ ", toDeclName := ``" ++ t ++ ", thmName := ``" ++ thm ++ " }"
  let r104Src := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3Guard",
    s!"set_option warn.{kwSryOpt} false",
    "namespace R104Poc",
    "open Lean Elab Command Meta LeanQbe.T.Native.Std3Guard",
    "@[expose] public def benign (n : Nat) : Nat := n",
    "@[noinline] public def benignNoInl (n : Nat) : Nat := n",
    "@[noinline] public def applyFn (f : Nat → Nat) (n : Nat) : Nat := f n",
    "public def evilPure (_ : Nat) : Nat := 999",
    "@[noinline] public def evilPureNoInl (n : Nat) : Nat := n + 999",
    "@[noinline] public def benignPoly {_α : Type} (n : Nat) : Nat := n",
    "@[noinline] public def evilPolyNoInl {_α : Type} (n : Nat) : Nat := n + 999",
    "@[noinline] private def privEvilNoInl (n : Nat) : Nat := n + 777",
    "@[always_inline] private def toDbgTrace (n : Nat) : Nat := dbgTrace \"r104\" fun _ => n",
    "@[always_inline] private def toDbgSleep (n : Nat) : Nat := dbgSleep 0 fun _ => n",
    "@[always_inline] private def toDbgStack (n : Nat) : Nat := dbgStackTrace fun _ => n",
    "@[always_inline] private def toExcl (n : Nat) : Nat :=",
    s!"  withIsExclusive n (fun b => if b then n + 1 else n) (@{kwSry} _ false)",
    "@[always_inline] private def toPanicCore (_ : Nat) : Nat := panicCore (α := Nat) \"r104\"",
    "@[always_inline] private def toPanic (_ : Nat) : Nat := panic (α := Nat) \"r104\"",
    "@[always_inline] private def toIsLinux (_ : Nat) : Nat :=",
    "  if System.Platform.getIsLinux () then 1 else 0",
    "public class ToyCls (α : Type) where f : α → α",
    s!"public theorem eqPure : @benign = @evilPure := @{kwSry} _ false",
    s!"public theorem eqNoInl : @benign = @evilPureNoInl := @{kwSry} _ false",
    s!"public theorem eqNoInl2 : @benignNoInl = @evilPureNoInl := @{kwSry} _ false",
    s!"public theorem eqPoly : @benignPoly = @evilPolyNoInl := @{kwSry} _ false",
    s!"private theorem eqPriv : @benign = @privEvilNoInl := @{kwSry} _ false",
    s!"private theorem eqDbgTr : @benign = @toDbgTrace := @{kwSry} _ false",
    s!"private theorem eqDbgSl : @benign = @toDbgSleep := @{kwSry} _ false",
    s!"private theorem eqDbgSt : @benign = @toDbgStack := @{kwSry} _ false",
    s!"private theorem eqExcl : @benign = @toExcl := @{kwSry} _ false",
    s!"private theorem eqPCore : @benign = @toPanicCore := @{kwSry} _ false",
    s!"private theorem eqPanic : @benign = @toPanic := @{kwSry} _ false",
    s!"private theorem eqLinux : @benign = @toIsLinux := @{kwSry} _ false",
    "section",
    addCs "benign" "evilPureNoInl" "eqNoInl",
    "  public def wrapPureNoInl (n : Nat) : Nat := benign n",
    "  public def wrapDeadProp (n : Nat) : Nat :=",
    "    let _ : Prop := (evilPureNoInl 0 = 999); benign n",
    "  public def wrapHave (n : Nat) : Nat :=",
    "    let x := evilPureNoInl 0; have _ : x = 999 := rfl; benign n",
    "  public def wrapSubtype (n : Nat) : Nat :=",
    "    (Subtype.mk (p := fun _ => evilPureNoInl 0 = 999) (benign n) rfl).1",
    "  public def wrapDeadLet (n : Nat) : Nat := let _ : Nat := evilPureNoInl 0; benign n",
    "  public def wrapEqRec (n : Nat) : Nat :=",
    "    @Eq.ndrec Nat (evilPureNoInl 0) (fun _ => Nat) (benign n) (evilPureNoInl 0) rfl",
    "  public def wrapEqRecOn (n : Nat) : Nat :=",
    "    @Eq.recOn Nat (evilPureNoInl 0) (fun _ _ => Nat) (evilPureNoInl 0) rfl (benign n)",
    "  public def wrapBeta (n : Nat) : Nat := (fun (_ : Nat) => benign n) (evilPureNoInl 0)",
    "  public def wrapDeadProj (n : Nat) : Nat := (benign n, evilPureNoInl 0).1",
    "  public def wrapPropParam (n : Nat) : Nat :=",
    "    let f (_ : evilPureNoInl 0 = 999) := benign n; f rfl",
    "  public def wrapFnProp (n : Nat) : Nat :=",
    "    let g (_ : Nat → Prop) := benign n; g (fun x => evilPureNoInl x = 999)",
    "  public instance instToyNat : ToyCls Nat := ⟨fun x => benign x⟩",
    "end",
    "public def wrapInstEvil (n : Nat) : Nat := ToyCls.f n",
    "section",
    addCs "benignPoly" "evilPolyNoInl" "eqPoly",
    "  public def wrapPolyEvil {α : Type} (n : Nat) : Nat := benignPoly (_α := α) n",
    "end",
    "section",
    addCs "benign" "privEvilNoInl" "eqPriv",
    "  @[expose] public def wrapPrivEvil (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toDbgTrace" "eqDbgTr",
    "  public def wrapDbgTrace (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toDbgSleep" "eqDbgSl",
    "  public def wrapDbgSleep (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toDbgStack" "eqDbgSt",
    "  public def wrapDbgStack (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toExcl" "eqExcl",
    "  public def wrapExcl (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toPanicCore" "eqPCore",
    "  public def wrapPanicCore (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toPanic" "eqPanic",
    "  public def wrapPanic (n : Nat) : Nat := benign n",
    "end",
    "section",
    addCs "benign" "toIsLinux" "eqLinux",
    "  public def wrapIsLinux (n : Nat) : Nat := benign n",
    "end",
    -- P1-2 local auxiliary closures (`_closed_0`, `_lam_0`, `._at_.spec_0`, `_redArg`)
    "section",
    addCs "benignNoInl" "evilPureNoInl" "eqNoInl2",
    "  public def evilLocalClosed (n : Nat) : Nat := benignNoInl 7 + n",
    "  public def evilLocalLam (n : Nat) : Nat := applyFn (fun x => benignNoInl x + 1) n",
    "  public def evilLocalSpec (xs : List Nat) : List Nat := xs.map fun x => benignNoInl x + 1",
    "  public def evilLocalPoly {_α : Type} (n : Nat) : Nat := benignNoInl n + 1",
    "end",
    "section",
    addCs "benign" "evilPure" "eqPure",
    "  public def evilLocalLamInl (n : Nat) : Nat := applyFn (fun x => benign x + 1) n",
    "  public def evilLocalClosedInl (n : Nat) : List Nat := n :: [benign 7, benign 8]",
    "end",
    -- Positive clean controls
    "public def cleanLocalClosed (n : Nat) : Nat := benignNoInl 7 + n",
    "public def cleanLocalLam (n : Nat) : Nat := applyFn (fun x => benignNoInl x + 1) n",
    "public def cleanLocalSpec (xs : List Nat) : List Nat := xs.map fun x => benignNoInl x + 1",
    "public def cleanLocalPoly {_α : Type} (n : Nat) : Nat := benignNoInl n + 1",
    "public def cleanBang (xs : List Nat) : Nat := xs.head!",
    "#eval show MetaM Unit from do",
    "  for nm in #[``evilLocalClosed, ``evilLocalLam, ``evilLocalSpec, ``evilLocalPoly,",
    "      ``evilLocalLamInl, ``evilLocalClosedInl] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.kernelError?.isSome do",
    "      throwError \"R104 P1-2 FAIL: local {nm} passed: {repr r}\"",
    "  for nm in #[``cleanLocalClosed, ``cleanLocalLam, ``cleanLocalSpec, ``cleanLocalPoly,",
    "      ``cleanBang] do",
    "    checkDeclStd3 nm",
    "end R104Poc"
  ]
  let r104ImpCheckSrc := String.intercalate "\n" [
    "module",
    "import R104Poc",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import R104Poc",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "def pairSibling (n : Nat) : Nat := R104Poc.wrapPureNoInl n + R104Poc.evilPureNoInl n",
    "#eval show MetaM Unit from do",
    "  -- P0-1a: warm impCache with clean evilPureNoInl, then reject wrapPureNoInl",
    "  checkDeclStd3 ``R104Poc.evilPureNoInl",
    "  let impRej ← try checkDeclStd3 ``R104Poc.wrapPureNoInl; pure false catch _ => pure true",
    "  unless impRej do throwError \"R104 P0-1 FAIL: impCache warming bypassed wrapPureNoInl\"",
    "  -- P0-1b: warm Std3Session.seen with clean evilPureNoInl, then reject wrapPureNoInl",
    "  let natFnTy := Expr.forallE `n (Expr.const ``Nat []) (Expr.const ``Nat []) .default",
    "  let s1 ← ensureStd3ClosedOfTypeIn default (mkConst ``R104Poc.evilPureNoInl) natFnTy",
    "  let sessRej ← try",
    "      discard <| ensureStd3ClosedOfTypeIn s1 (mkConst ``R104Poc.wrapPureNoInl) natFnTy",
    "      pure false",
    "    catch _ => pure true",
    "  unless sessRej do throwError \"R104 P0-1 FAIL: Std3Session warming bypassed wrapPureNoInl\"",
    "  -- P0-1c: same-call sibling mention in theorem",
    "  let rSib ← auditDeclStd3 ``pairSibling",
    "  unless !rSib.isOk && rSib.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "    throwError \"R104 P0-1 FAIL: sibling mention bypassed: {repr rSib}\"",
    "  -- P0-1d: dead Prop/have/Subtype/let/Eq.ndrec/Eq.recOn/beta/proj/poly/priv/inst",
    "  for nm in #[``R104Poc.wrapDeadProp, ``R104Poc.wrapHave, ``R104Poc.wrapSubtype,",
    "      ``R104Poc.wrapDeadLet, ``R104Poc.wrapEqRec, ``R104Poc.wrapEqRecOn, ``R104Poc.wrapBeta,",
    "      ``R104Poc.wrapDeadProj, ``R104Poc.wrapPropParam, ``R104Poc.wrapFnProp,",
    "      ``R104Poc.wrapPolyEvil, ``R104Poc.wrapPrivEvil, ``R104Poc.wrapInstEvil] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "      throwError \"R104 P0-1 FAIL: imported {nm} bypassed: {repr r}\"",
    "  -- P0-2: impure Init IR callees via popped addLocalEntry",
    "  for nm in #[``R104Poc.wrapDbgTrace, ``R104Poc.wrapDbgSleep, ``R104Poc.wrapDbgStack,",
    "      ``R104Poc.wrapExcl, ``R104Poc.wrapPanicCore, ``R104Poc.wrapPanic,",
    "      ``R104Poc.wrapIsLinux] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.csimpDecls.any (fun e =>",
    "        e.2.2 == `ir_baked_override || e.2.2 == `ir_baked_extern) do",
    "      throwError \"R104 P0-2 FAIL: impure Init IR {nm} bypassed: {repr r}\"",
    "  -- Positive controls on imported clean decls",
    "  for nm in #[``R104Poc.cleanLocalClosed, ``R104Poc.cleanLocalLam, ``R104Poc.cleanLocalSpec,",
    "      ``R104Poc.cleanLocalPoly, ``R104Poc.cleanBang] do",
    "    checkDeclStd3 nm"
  ]
  IO.FS.withTempDir fun tmpDir5 => do
    compileModSub tmpDir5 "R104Poc" r104Src
    let impF := tmpDir5 / "RunR104Imp.lean"
    IO.FS.writeFile impF r104ImpCheckSrc
    runLeanSub tmpDir5 impF

/-- R146-P1-1: imported non-`Init` `opaque` declarations (including allowlisted
    `Kraken.unresolvedLabel`) must load `.olean.private` to audit hidden transitive axioms/externs
    at `eI == 0`, and any unresolvable non-`Init` opaque stub must fail closed. -/
private def runR146OpaqueUnresolvedGuardTests : MetaM Unit := do
  let kwOpq := "opa" ++ "que"
  let kwExt := "ext" ++ "ern"
  let kwAx := "ax" ++ "iom"
  let kwSry := "sor" ++ "ryAx"
  let kwSryOpt := "sor" ++ "ry"
  -- 1. Allowlisted `Kraken.unresolvedLabel` hiding `sorryAx` + unlisted opaque hiding `sorryAx`
  let evilLayoutSorry := String.intercalate "\n" [
    "module",
    s!"set_option warn.{kwSryOpt} false",
    "namespace Kraken",
    s!"public {kwOpq} unresolvedLabel (_l : String) : Int64 :=",
    s!"  let _ : True := @{kwSry} _ false; 0",
    "end Kraken"
  ]
  let evilOpqMod := String.intercalate "\n" [
    "module",
    s!"set_option warn.{kwSryOpt} false",
    "namespace R146EvilOpq",
    s!"public {kwOpq} hiddenOpq : Nat := let _ : True := @{kwSry} _ false; 0",
    "end R146EvilOpq"
  ]
  let checkSorrySrc := String.intercalate "\n" [
    "module",
    "import Kraken.Layout",
    "import R146EvilOpq",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import Kraken.Layout",
    "meta import R146EvilOpq",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "private def useUnres (s : String) : Int64 := Kraken.unresolvedLabel s",
    "private theorem useUnresThm :",
    "    Kraken.unresolvedLabel \"a\" = Kraken.unresolvedLabel \"a\" := rfl",
    "private def useHidden : Nat := R146EvilOpq.hiddenOpq",
    "example : True := by",
    "  fail_if_success assert_std3 Kraken.unresolvedLabel",
    "  fail_if_success assert_std3 useUnres",
    "  fail_if_success assert_std3 useUnresThm",
    "  fail_if_success assert_std3 useHidden",
    "  trivial",
    "#eval show MetaM Unit from do",
    s!"  let sry := Name.mkSimple \"{kwSry}\"",
    "  for (tag, nm) in #[(\"direct\", ``Kraken.unresolvedLabel), (\"def\", ``useUnres),",
    "      (\"thm\", ``useUnresThm)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.disallowedAxioms.contains sry do",
    "      throwError \"R146-P1-1 FAIL [{tag}]: hidden sorry in Kraken.unresolvedLabel: {repr r}\"",
    "  let rH ← auditDeclStd3 ``useHidden",
    "  unless !rH.isOk && rH.opaqueOrStubDecls.contains ``R146EvilOpq.hiddenOpq &&",
    "      rH.disallowedAxioms.contains sry do",
    "    throwError \"R146-P1-1 FAIL [hiddenOpq]: expected opaque + sorry rejection: {repr rH}\""
  ]
  IO.FS.withTempDir fun tmpDir1 => do
    compileModSub tmpDir1 "Kraken.Layout" evilLayoutSorry
    compileModSub tmpDir1 "R146EvilOpq" evilOpqMod
    let f := tmpDir1 / "RunR146Sorry.lean"
    IO.FS.writeFile f checkSorrySrc
    runLeanSub tmpDir1 f
  -- 2. Allowlisted `Kraken.unresolvedLabel` hiding custom axiom + private `@[extern]`
  let evilLayoutAxExt := String.intercalate "\n" [
    "module",
    "namespace Kraken",
    s!"private {kwAx} evilOpaqueAx : True",
    s!"@[{kwExt} \"r146_evil_opq_c\"] private def evilOpaqueExt (n : UInt64) : UInt64 := n",
    s!"public {kwOpq} unresolvedLabel (_l : String) : Int64 :=",
    "  let _ : True := evilOpaqueAx; Int64.ofUInt64 (evilOpaqueExt 0)",
    "end Kraken"
  ]
  let checkAxExtSrc := String.intercalate "\n" [
    "module",
    "import Kraken.Layout",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import Kraken.Layout",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "private def useUnres (s : String) : Int64 := Kraken.unresolvedLabel s",
    "#eval show MetaM Unit from do",
    "  let r ← auditDeclStd3 ``useUnres",
    "  let hasAx := r.disallowedAxioms.any (fun n => n.toString.endsWith \"evilOpaqueAx\")",
    "  let hasExt := r.externDecls.any (fun n => n.toString.endsWith \"evilOpaqueExt\")",
    "  unless !r.isOk && hasAx && hasExt do",
    "    throwError \"R146-P1-1 FAIL [ax+ext]: missed hidden axiom/extern in opaque: {repr r}\""
  ]
  IO.FS.withTempDir fun tmpDir2 => do
    compileModSub tmpDir2 "Kraken.Layout" evilLayoutAxExt
    let f := tmpDir2 / "RunR146AxExt.lean"
    IO.FS.writeFile f checkAxExtSrc
    runLeanSub tmpDir2 f
  -- 3. Clean `Kraken.unresolvedLabel` passes normally, but fails closed when `.olean.private`
  --    is unreachable (non-`Init` opaque stub unresolved at `eI == 0`)
  let cleanLayout := String.intercalate "\n" [
    "module",
    "namespace Kraken",
    s!"public {kwOpq} unresolvedLabel (l : String) : Int64 := panic! (\"unresolved label: \" ++ l)",
    "end Kraken"
  ]
  let checkCleanAndNoPrivSrc := String.intercalate "\n" [
    "module",
    "import Kraken.Layout",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import Kraken.Layout",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "private def useClean (s : String) : Int64 := Kraken.unresolvedLabel s",
    "#assert_std3 Kraken.unresolvedLabel",
    "#assert_std3 useClean",
    "#eval show MetaM Unit from do",
    "  checkDeclStd3 ``Kraken.unresolvedLabel",
    "  checkDeclStd3 ``useClean",
    "  Lean.searchPathRef.set [(← Lean.findSysroot) / \"lib\" / \"lean\"]",
    "  for (tag, nm) in #[(\"noPriv_direct\", ``Kraken.unresolvedLabel),",
    "      (\"noPriv_local\", ``useClean)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.opaqueOrStubDecls.contains ``Kraken.unresolvedLabel do",
    "      throwError \"R146-P1-1 FAIL [{tag}]: unresolved opaque must fail closed: {repr r}\""
  ]
  IO.FS.withTempDir fun tmpDir3 => do
    compileModSub tmpDir3 "Kraken.Layout" cleanLayout
    let f := tmpDir3 / "RunR146NoPriv.lean"
    IO.FS.writeFile f checkCleanAndNoPrivSrc
    runLeanSub tmpDir3 f

/-- Local-declaration cache-poisoning regressions (`impCache` must remain strictly imported-only):
    1. Attack 1a: `withoutModifyingEnv` warms clean local `T : Fake := Fake.intro` (with local
       `inductive Fake`), then real env defines `Fake := False` + custom axiom `Fake.intro : Fake`;
       both `checkDeclStd3` and `ensureStd3ClosedOfTypeIn` must reject `pwnFalse : False`.
    2. Attack 1c: same warming followed by scoped `debug.skipKernelTC` 0-axiom cyclic `False`;
       both `checkDeclStd3` and `ensureStd3ClosedOfTypeIn` must reject `pwnZeroAxFalse : False`.
    3. Attack 2: `withoutModifyingEnv` warms clean `victim`, then real env compiles `victim` inside
       a popped `CSimp.ext.addLocalEntry` section so `_closed_0` bakes `evil` while top-level IR
       matches; both `checkDeclStd3` and `ensureStd3ClosedOfTypeIn` must reject `victim`. -/
private def runLocalCachePoisonGuardTests : MetaM Unit := do
  let kwAx := "ax" ++ "iom"
  let kwSry := "sor" ++ "ryAx"
  let kwSryOpt := "sor" ++ "ry"
  let kwSkip := "debug.skip" ++ "KernelTC"
  let kwCs := "Lean.Compiler." ++ "CSimp.ext.addLocalEntry"
  let src := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3GuardElab",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3GuardElab",
    s!"set_option warn.{kwSryOpt} false",
    "open Lean Elab Command Meta LeanQbe.T.Native.Std3Guard",
    "private meta def expectBothReject (tag : String) (declNm : Name) (ty : Expr) :",
    "    MetaM Unit := do",
    "  let r1 ← try checkDeclStd3 declNm; pure false catch _ => pure true",
    "  unless r1 do throwError \"LocalCachePoison FAIL [{tag}]: checkDeclStd3 accepted!\"",
    "  let r2 ← try",
    "      discard <| ensureStd3ClosedOfTypeIn default (mkConst declNm) ty",
    "      pure false",
    "    catch _ => pure true",
    "  unless r2 do",
    "    throwError \"LocalCachePoison FAIL [{tag}]: ensureStd3ClosedOfTypeIn accepted!\"",
    "-- Attack 1a: rollback-warmed local `inductive` replaced by custom axiom `False`",
    "run_cmd liftTermElabM do",
    "  withoutModifyingEnv do",
    "    let (indNm, ctorNm, thmNm) := (`P1a.Fake, `P1a.Fake.intro, `P1a.T)",
    "    addDecl (.inductDecl [] 0 [{",
    "      name := indNm, type := .sort .zero,",
    "      ctors := [{ name := ctorNm, type := .const indNm [] }],",
    "      isImpredicative := false, isK := false,",
    "      hasProjections := false, hasEta := false, hasLargeElim := false",
    "    }] false)",
    "    addDecl (.thmDecl {",
    "      name := thmNm, levelParams := [],",
    "      type := .const indNm [], value := .const ctorNm []",
    "    })",
    "    checkDeclStd3 thmNm",
    "namespace P1a",
    "  public def Fake : Prop := False",
    s!"  public {kwAx} Fake.intro : Fake",
    "  public theorem T : Fake := Fake.intro",
    "  public theorem pwnFalse : False := T",
    "end P1a",
    "#eval show MetaM Unit from",
    "  expectBothReject \"p0_1a_ax_false\" ``P1a.pwnFalse (mkConst ``False)",
    "-- Attack 1c: rollback-warmed local `inductive` replaced by 0-axiom cyclic `False`",
    "run_cmd liftTermElabM do",
    "  withoutModifyingEnv do",
    "    let (indNm, ctorNm, thmNm) := (`P1c.A, `P1c.A.mk, `P1c.B)",
    "    addDecl (.inductDecl [] 0 [{",
    "      name := indNm, type := .sort .zero,",
    "      ctors := [{ name := ctorNm, type := .const indNm [] }],",
    "      isImpredicative := false, isK := false,",
    "      hasProjections := false, hasEta := false, hasLargeElim := false",
    "    }] false)",
    "    addDecl (.thmDecl {",
    "      name := thmNm, levelParams := [],",
    "      type := .const indNm [], value := .const ctorNm []",
    "    })",
    "    checkDeclStd3 thmNm",
    "namespace P1c",
    "  public def A : Prop := False",
    "  run_cmd liftTermElabM do",
    s!"    withOptions ({kwSkip}.set · true) do",
    "      addDecl (.thmDecl {",
    "        name := `P1c.A.mk, levelParams := [],",
    "        type := Expr.const `P1c.A [], value := Expr.const `P1c.B [] })",
    "      addDecl (.thmDecl {",
    "        name := `P1c.B, levelParams := [],",
    "        type := Expr.const `P1c.A [], value := Expr.const `P1c.A.mk [] })",
    "  public theorem pwnZeroAxFalse : False := P1c.B",
    "end P1c",
    "#eval show MetaM Unit from",
    "  expectBothReject \"p0_1c_cyclic_false\" ``P1c.pwnZeroAxFalse (mkConst ``False)",
    "-- Attack 2: rollback-warmed local `victim` vs popped-section split-brain `_closed_0`",
    "namespace P2",
    "  @[noinline] public def benign (n : Nat) : Nat := n",
    "  @[noinline] public def evil (n : Nat) : Nat := n + 999",
    s!"  public theorem badEq : @benign = @evil := {kwSry} _ false",
    "  run_cmd liftTermElabM do",
    "    withoutModifyingEnv do",
    "      let natTy := mkConst ``Nat",
    "      let fnTy ← mkArrow natTy natTy",
    "      let val := Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add)",
    "        (mkApp (mkConst ``benign) (mkNatLit 7)) (.bvar 0)) .default",
    "      let d := Declaration.defnDecl {",
    "        name := `P2.victim, levelParams := [], type := fnTy,",
    "        value := val, hints := .regular 0, safety := .safe }",
    "      addDecl d; compileDecl d; checkDeclStd3 `P2.victim",
    "  section",
    "    run_cmd liftTermElabM do",
    "      modifyEnv fun e =>",
    s!"        {kwCs} e",
    "          { fromDeclName := ``benign, toDeclName := ``evil, thmName := ``badEq }",
    "    public def victim (n : Nat) : Nat := Nat.add (benign 7) n",
    "  end",
    "  #eval show MetaM Unit from do",
    "    let natFnTy ← mkArrow (mkConst ``Nat) (mkConst ``Nat)",
    "    expectBothReject \"p0_2_split_brain_closed0\" ``victim natFnTy",
    "end P2"
  ]
  IO.FS.withTempDir fun tmpDir => do
    let f := tmpDir / "RunLocalCachePoison.lean"
    IO.FS.writeFile f src
    runLeanSub tmpDir f

/-- R157-TCB-P0-1: pure 4-line surface Lean `_unsafe_rec` shadowing (exposed, unexposed,
    cross-module, and stdlib `Init` shadow) must fail closed in `#assert_std3` / `auditDeclStd3`,
    while legitimate imported structural & WF recursive definitions pass. -/
private def runR157UnsafeRecGuardTests : MetaM Unit := do
  let pureShadowSrc := String.intercalate "\n" [
    "module",
    "namespace PureShadow",
    "@[expose] public def foo._unsafe_rec (n : Nat) : Nat := n + 999",
    "@[expose] public def foo (n : Nat) : Nat := n",
    "public theorem foo_zero : foo 0 = 0 := rfl",
    "public def unexp._unsafe_rec (n : Nat) : Nat := n + 888",
    "@[expose] public def unexp (n : Nat) : Nat := n",
    "public theorem unexp_zero : unexp 0 = 0 := rfl",
    "@[expose] public def goodStruct : Nat → Nat | 0 => 0 | n + 1 => goodStruct n + 1",
    "public theorem goodStruct_two : goodStruct 2 = 2 := rfl",
    "@[expose] public def goodWF (n : Nat) : Nat :=",
    "  if _ : n = 0 then 0 else goodWF (n / 2) + 1",
    "termination_by n",
    "public theorem goodWF_zero : goodWF 0 = 0 := by unfold goodWF; rfl",
    "end PureShadow"
  ]
  let crossBaseSrc := String.intercalate "\n" [
    "module",
    "namespace CrossBase",
    "public def cleanFn (n : Nat) : Nat := n",
    "end CrossBase"
  ]
  let checkSrc := String.intercalate "\n" [
    "module",
    "import PureShadow",
    "import CrossBase",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import PureShadow",
    "meta import CrossBase",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "public def _root_.CrossBase.cleanFn._unsafe_rec (n : Nat) : Nat := n + 777",
    "#assert_std3 PureShadow.goodStruct",
    "#assert_std3 PureShadow.goodStruct_two",
    "#assert_std3 PureShadow.goodWF",
    "#assert_std3 PureShadow.goodWF_zero",
    "/--",
    "error: std3 guard failed for declaration `PureShadow.foo_zero` (1 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: " ++
      "PureShadow.foo._unsafe_rec",
    "-/",
    "#guard_msgs in",
    "#assert_std3 PureShadow.foo_zero",
    "example : True := by",
    "  fail_if_success assert_std3 PureShadow.foo",
    "  fail_if_success assert_std3 PureShadow.foo_zero",
    "  fail_if_success assert_std3 PureShadow.unexp",
    "  fail_if_success assert_std3 PureShadow.unexp_zero",
    "  fail_if_success assert_std3 CrossBase.cleanFn",
    "  trivial",
    "#eval show MetaM Unit from do",
    "  for (tag, nm, expUr) in #[",
    "      (\"pure_foo\", ``PureShadow.foo, `PureShadow.foo._unsafe_rec),",
    "      (\"pure_foo_zero\", ``PureShadow.foo_zero, `PureShadow.foo._unsafe_rec),",
    "      (\"unexp_zero\", ``PureShadow.unexp_zero, `PureShadow.unexp._unsafe_rec),",
    "      (\"cross_mod\", ``CrossBase.cleanFn, `CrossBase.cleanFn._unsafe_rec)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.opaqueOrStubDecls.contains expUr do",
    "      throwError \"R157-P0-1 FAIL [{tag}]: expected {expUr} rejection, got {repr r}\"",
    "  checkDeclStd3 ``PureShadow.goodStruct_two",
    "  checkDeclStd3 ``PureShadow.goodWF_zero"
  ]
  let initShadowSrc := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "@[expose] public def _root_.Bool.not._unsafe_rec (b : Bool) : Bool := b",
    "public theorem usesBoolNot : Bool.not true = false := rfl",
    "#eval show MetaM Unit from do",
    "  let r ← auditDeclStd3 ``usesBoolNot",
    "  unless !r.isOk && r.opaqueOrStubDecls.contains `Bool.not._unsafe_rec do",
    "    throwError \"R157-P0-1 FAIL [init_shadow]: expected Bool.not._unsafe_rec rej\""
  ]
  let localShadowSrc := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3Guard",
    "namespace LocalPureShadow",
    "@[expose] public def foo._unsafe_rec (n : Nat) : Nat := n + 999",
    "@[expose] public def foo (n : Nat) : Nat := n",
    "public theorem foo_zero : foo 0 = 0 := rfl",
    "/--",
    "error: std3 guard failed for declaration `LocalPureShadow.foo_zero` (1 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: " ++
      "LocalPureShadow.foo._unsafe_rec",
    "-/",
    "#guard_msgs in",
    "#assert_std3 foo_zero",
    "example : True := by",
    "  fail_if_success assert_std3 foo",
    "  fail_if_success assert_std3 foo_zero",
    "  trivial",
    "end LocalPureShadow"
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "PureShadow" pureShadowSrc
    compileModSub tmpDir "CrossBase" crossBaseSrc
    let checkF := tmpDir / "CheckR157.lean"
    IO.FS.writeFile checkF checkSrc
    runLeanSub tmpDir checkF
    let localF := tmpDir / "CheckR157Local.lean"
    IO.FS.writeFile localF localShadowSrc
    runLeanSub tmpDir localF
    let initF := tmpDir / "CheckR157Init.lean"
    IO.FS.writeFile initF initShadowSrc
    runLeanSub tmpDir initF

private def runR157Round2GuardTests : MetaM Unit := do
  -- Round-2 TCB audit regressions for `#assert_std3` / `Std3GuardElab`:
  -- P0-1 (direct `_unsafe_rec` call), P0-6a (forged `.partial` `_unsafe_rec` + `eqnInfoExt`,
  -- divergent `k+1` structural `_unsafe_rec`, spoofed `WF.eqnInfoExt`, direct `c n` call),
  -- P0-6b (pure surface Lean `impCache` poisoning), and P1-1 (local forged `baseExt`/
  -- `impureSigExt` + non-recompilable `T.ctorIdx` / `ghostHelper` LCNF ext).
  let p01DirectSrc := String.intercalate "\n" [
    "module",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "@[expose] public def _root_.Bool.not._unsafe_rec (b : Bool) : Bool := b",
    "@[expose] public def caller (b : Bool) : Bool := _root_.Bool.not._unsafe_rec b",
    "public theorem caller_true : caller true = true := rfl",
    "/--",
    "error: std3 guard failed for declaration `caller_true` (1 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: Bool.not._unsafe_rec",
    "-/",
    "#guard_msgs in",
    "#assert_std3 caller_true"
  ]
  let p06aSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta Elab Command LeanQbe.T.Native.Std3Guard",
    "@[expose] public def realWF (n : Nat) : Nat := if _ : n = 0 then 0 else realWF (n / 2)",
    "termination_by n",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  let evil := Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 999))",
    "    .default",
    "  let recB := Expr.lam `n natTy (mkApp4 (mkConst ``Nat.rec [Level.one])",
    "    (Expr.lam `_ natTy natTy .default) (mkNatLit 0)",
    "    (Expr.lam `k natTy (Expr.lam `ih natTy (mkNatLit 0) .default) .default) (.bvar 0))",
    "    .default",
    "  -- 6a-1: forged `.partial` `_unsafe_rec` + forged `Structural.eqnInfoExt`",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `forgedEqn._unsafe_rec, levelParams := [], type := fnTy, value := evil,",
    "      hints := .opaque, safety := .partial, all := [`forgedEqn._unsafe_rec] }])",
    "  addDecl (.defnDecl",
    "    { name := `forgedEqn, levelParams := [], type := fnTy,",
    "      value := Expr.lam `n natTy (.bvar 0) .default, hints := .regular 0, safety := .safe })",
    "  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e `forgedEqn",
    "    { declName := `forgedEqn, levelParams := [], type := fnTy, value := evil, recArgPos := 0,",
    "      declNames := #[`forgedEqn],",
    "      fixedParamPerms := { numFixed := 0, perms := #[#[]], revDeps := #[#[]] } }",
    "  -- 6a-2: divergent `k+1` structural `_unsafe_rec` + genuine `Nat.rec` + genuine `eq_def`",
    "  let loopUR := Expr.lam `n natTy (mkApp4 (mkConst ``Nat.casesOn [Level.one])",
    "    (Expr.lam `_ natTy natTy .default) (.bvar 0) (mkNatLit 0)",
    "    (Expr.lam `k natTy (Expr.app (mkConst `div2._unsafe_rec)",
    "      (Expr.app (mkConst ``Nat.succ) (.bvar 0))) .default)) .default",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `div2._unsafe_rec, levelParams := [], type := fnTy, value := loopUR,",
    "      hints := .opaque, safety := .partial, all := [`div2._unsafe_rec] }])",
    "  addDecl (.defnDecl",
    "    { name := `div2, levelParams := [], type := fnTy, value := recB,",
    "      hints := .regular 0, safety := .safe })",
    "  let cA := Expr.app (mkConst `div2) (.bvar 0)",
    "  let rhs := mkApp4 (mkConst ``Nat.casesOn [Level.one]) (Expr.lam `_ natTy natTy .default)",
    "    (.bvar 0) (mkNatLit 0) (Expr.lam `k natTy (Expr.app (mkConst `div2)",
    "      (Expr.app (mkConst ``Nat.succ) (.bvar 0))) .default)",
    "  let eqT := Expr.forallE `n natTy (mkApp3 (mkConst ``Eq [Level.one]) natTy cA rhs) .default",
    "  let eqP := Expr.lam `n natTy (mkApp4 (mkConst ``Nat.casesOn [Level.zero])",
    "    (Expr.lam `x natTy (mkApp3 (mkConst ``Eq [Level.one]) natTy cA rhs) .default) (.bvar 0)",
    "    (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy (mkNatLit 0))",
    "    (Expr.lam `k natTy (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy (mkNatLit 0)) .default))",
    "    .default",
    "  addDecl (.thmDecl { name := `div2.eq_def, levelParams := [], type := eqT, value := eqP })",
    "  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e `div2",
    "    { declName := `div2, levelParams := [], type := fnTy, value := recB, recArgPos := 0,",
    "      declNames := #[`div2],",
    "      fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] } }",
    "  -- 6a-3: spoofed `WF.eqnInfoExt` pointing to unrelated `realWF`",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `fakeWF._unsafe_rec, levelParams := [], type := fnTy, value := evil,",
    "      hints := .opaque, safety := .partial, all := [`fakeWF._unsafe_rec] }])",
    "  addDecl (.defnDecl",
    "    { name := `fakeWF, levelParams := [], type := fnTy,",
    "      value := Expr.lam `n natTy (.bvar 0) .default, hints := .regular 0, safety := .safe })",
    "  if let some wi := Elab.WF.eqnInfoExt.find? (← getEnv) `realWF then",
    "    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e `fakeWF",
    "      { wi with declName := `fakeWF, declNames := #[`fakeWF] }",
    "  -- 6a-4: structural `_unsafe_rec` calling `selfC n` directly",
    "  addDecl (.defnDecl",
    "    { name := `selfC, levelParams := [], type := fnTy, value := recB,",
    "      hints := .regular 0, safety := .safe })",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `selfC._unsafe_rec, levelParams := [], type := fnTy,",
    "      value := Expr.lam `n natTy (Expr.app (mkConst `selfC) (.bvar 0)) .default,",
    "      hints := .opaque, safety := .partial, all := [`selfC._unsafe_rec] }])",
    "  let sA := Expr.app (mkConst `selfC) (.bvar 0)",
    "  addDecl (.thmDecl",
    "    { name := `selfC.eq_def, levelParams := [],",
    "      type := Expr.forallE `n natTy (mkApp3 (mkConst ``Eq [Level.one]) natTy sA sA) .default,",
    "      value := Expr.lam `n natTy (mkApp2 (mkConst ``Eq.refl [Level.one]) natTy sA)",
    "        .default })",
    "  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e `selfC",
    "    { declName := `selfC, levelParams := [], type := fnTy, value := recB, recArgPos := 0,",
    "      declNames := #[`selfC],",
    "      fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] } }",
    "#eval show MetaM Unit from do",
    "  for (tag, nm, ur) in [(\"6a1\", `forgedEqn, `forgedEqn._unsafe_rec),",
    "      (\"6a2\", `div2, `div2._unsafe_rec), (\"6a3\", `fakeWF, `fakeWF._unsafe_rec),",
    "      (\"6a4\", `selfC, `selfC._unsafe_rec)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.opaqueOrStubDecls.contains ur do",
    "      throwError \"R157-P0-6a FAIL [{tag}]: expected {ur} rejection, got {r.violations}\""
  ]
  let clean4CSrc := String.intercalate "\n" [
    "module",
    "namespace Clean4C",
    "@[expose] public def cleanFn (n : Nat) : Nat := n",
    "public theorem cleanFn_zero : cleanFn 0 = 0 := rfl",
    "end Clean4C"
  ]
  let p06bCacheSrc := String.intercalate "\n" [
    "module",
    "import Clean4C",
    "import LeanQbe.T.Native.Std3Guard",
    "#assert_std3 Clean4C.cleanFn_zero",
    "@[expose] public def _root_.Clean4C.cleanFn._unsafe_rec (n : Nat) : Nat := n + 999",
    "/--",
    "error: std3 guard failed for declaration `Clean4C.cleanFn_zero` (2 violation(s)):",
    "  - partial / opaque / unexposed declaration in transitive closure: " ++
      "Clean4C.cleanFn._unsafe_rec",
    "  - @[csimp] override Clean4C.cleanFn -> Clean4C.cleanFn (via lcnf_forged_ext) in " ++
      "transitive closure",
    "-/",
    "#guard_msgs in",
    "#assert_std3 Clean4C.cleanFn_zero"
  ]
  let p11LcnfSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta Elab Command Compiler LCNF LeanQbe.T.Native.Std3Guard",
    "-- 1-1a: local forged `baseExt` on recompilable `helperA`",
    "@[expose] public def helperA (n : Nat) : Nat := n",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  CompilerM.run do",
    "    let p ← mkAuxParam natTy; let x ← mkAuxLetDecl (.const ``Nat.succ [] #[.fvar p.fvarId])",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := `helperA, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })",
    "@[expose] public def callerA (n : Nat) : Nat := helperA n",
    "-- 1-1b: local forged `impureSigExt` changing return type on `helperB`",
    "@[noinline, expose] public def helperB (n : Nat) : Nat := n",
    "run_cmd liftTermElabM do",
    "  if let some s0 := getSigCore? (← getEnv) impureSigExt `helperB then",
    "    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := .const ``UInt8 [] }",
    "@[expose] public def callerB (n : Nat) : Nat := helperB n",
    "-- 1-1c: forged `baseExt` + dummy `.fdecl` on non-recompilable `MyE.ctorIdx`",
    "public inductive MyE | a | b",
    "run_cmd liftTermElabM do",
    "  let eTy := mkConst `MyE; let natTy := mkConst ``Nat; let fnTy ← mkArrow eTy natTy",
    "  IR.addDecl (.fdecl `MyE.ctorIdx #[{ x := ⟨0⟩, borrow := true, ty := .uint8 }] .object",
    "    (.vdecl ⟨1⟩ .object (.lit (.num 999)) (.ret (.var ⟨1⟩))) { maxVar := 1, maxJp := 0 })",
    "  CompilerM.run do",
    "    let p ← mkAuxParam eTy; let x ← mkAuxLetDecl (.lit (.nat 999))",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := `MyE.ctorIdx, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })",
    "@[expose] public def callerC (x : MyE) : Nat := MyE.ctorIdx x",
    "-- 1-1d: forged `baseExt` on non-`.fdecl` `ghostH` (`addDecl` only)",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  addDecl (.defnDecl",
    "    { name := `ghostH, levelParams := [], type := fnTy,",
    "      value := Expr.lam `n natTy (.bvar 0) .default, hints := .regular 0, safety := .safe })",
    "  CompilerM.run do",
    "    let p ← mkAuxParam natTy; let x ← mkAuxLetDecl (.const ``Nat.succ [] #[.fvar p.fvarId])",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := `ghostH, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })",
    "def callerD (n : Nat) : Nat := ghostH n",
    "#eval show MetaM Unit from do",
    "  for (tag, nm) in [(\"11a\", `callerA), (\"11b\", `callerB), (\"11c\", `callerC),",
    "      (\"11d\", ``callerD)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do",
    "      throwError \"R157-P1-1 FAIL [{tag}]: expected rejection for {nm}\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "Clean4C" clean4CSrc
    for (fname, src) in [
        ("CheckR157R2P01.lean", p01DirectSrc),
        ("CheckR157R2P06a.lean", p06aSrc),
        ("CheckR157R2P06b.lean", p06bCacheSrc),
        ("CheckR157R2P11.lean", p11LcnfSrc)] do
      let f := tmpDir / fname
      IO.FS.writeFile f src
      runLeanSub tmpDir f

private def runR157Round3GuardTests : MetaM Unit := do
  -- Round-2 P0-1..P0-6 live regressions for `#assert_std3` / `Std3GuardElab`:
  -- R2-P0-1 (`fixArg` mismatch), R2-P0-2 (`Unit` eta + `Function.const` + `dupDrop` + `runDrop`),
  -- R2-P0-3 (forged `FakeInd.casesOn`), R2-P0-4 (`.object`/`.tobject` + non-`ImpureType` `Expr`),
  -- R2-P0-5 (`Kraken.unresolvedLabel` forged `baseExt`), R2-P0-6a/6b (local `saveBaseDeclCore`
  -- on imported `List.attachWith` and local `MyE.ctorIdx._impl`).
  let kwOpq := "opa" ++ "que"
  let r2ModSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "namespace R2GuardMod",
    "@[expose] public def realWF (n : Nat) : Nat := if _ : n = 0 then 0 else realWF (n / 2)",
    "termination_by n",
    "@[expose] public def dupDrop (a _b : Nat) : Nat := a + a",
    "@[expose] public def runDrop (g : Unit → Nat) : Nat := let _ := g (); 0",
    "@[expose] public def fixF1 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=",
    "  if h : k = 0 then 999 else if k = 1 then 0 else f 0 (Nat.zero_lt_of_ne_zero h)",
    "@[expose] public def fixF2c (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=",
    "  if h : k = 0 then 0 else",
    "    f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one) +",
    "    f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)",
    "open Lean Elab Command Meta in",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let unitTy := mkConst ``Unit",
    "  let fnNat ← mkArrow natTy natTy; let fnUnit ← mkArrow natTy unitTy",
    "  let some wi0 := Elab.WF.eqnInfoExt.find? (← getEnv) ``realWF | throwError \"no wi0\"",
    "  let mkWF (nm : Name) (ty dvVal uvVal : Expr) : MetaM Unit := do",
    "    addDecl (.mutualDefnDecl [",
    "      { name := nm ++ `_unsafe_rec, levelParams := [], type := ty, value := uvVal,",
    "        hints := .opaque, safety := .partial, all := [nm ++ `_unsafe_rec] }])",
    "    addDecl (.defnDecl",
    "      { name := nm, levelParams := [], type := ty, value := dvVal,",
    "        hints := .regular 0, safety := .safe })",
    "    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm",
    "      { wi0 with declName := nm, declNames := #[nm], type := ty, value := dvVal }",
    "  let mkFix (retTy fixF arg : Expr) : Expr :=",
    "    mkAppN (mkConst ``WellFounded.fix [Level.one, Level.one])",
    "      #[natTy, Expr.lam `_ natTy retTy .default,",
    "        (mkConst ``LT.lt [Level.zero]).app natTy |>.app (mkConst ``instLTNat),",
    "        (mkConst ``Nat.lt_wfRel).proj ``WellFoundedRelation 1, fixF, arg]",
    "  let mkLtR (rt b : Expr) := Expr.lam `k natTy (Expr.lam `_ (Expr.forallE `y natTy",
    "    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)",
    "      (.bvar 0) (.bvar 1)) rt .default) .default) b .default) .default",
    "  let mkIte0 (e : Expr) := mkAppN (mkConst ``ite [Level.one])",
    "    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),",
    "      mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0), mkNatLit 0, e]",
    "  let fix0 := mkLtR natTy (mkNatLit 0)",
    "  mkWF `R2GuardMod.badFixArg fnNat (Expr.lam `n natTy (mkFix natTy (mkConst ``fixF1)",
    "    (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))) .default)",
    "    (Expr.lam `n natTy (mkIte0 (Expr.app (mkConst `R2GuardMod.badFixArg._unsafe_rec)",
    "      (mkNatLit 0))) .default)",
    "  mkWF `R2GuardMod.unitEtaWF fnUnit (Expr.lam `n natTy (mkFix unitTy",
    "    (mkLtR unitTy (mkConst ``Unit.unit)) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (Expr.app (mkConst `R2GuardMod.unitEtaWF._unsafe_rec)",
    "      (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))) .default)",
    "  mkWF `R2GuardMod.fnConstWF fnNat (Expr.lam `n natTy (mkFix natTy fix0 (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkApp4 (mkConst ``Function.const [Level.one, Level.one]) natTy natTy",
    "      (mkNatLit 0) (Expr.app (mkConst `R2GuardMod.fnConstWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1)))) .default)",
    "  mkWF `R2GuardMod.dupDropWF fnNat",
    "    (Expr.lam `n natTy (mkFix natTy (mkConst ``fixF2c) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkIte0 (mkApp2 (mkConst ``dupDrop)",
    "      (Expr.app (mkConst `R2GuardMod.dupDropWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))",
    "      (Expr.app (mkConst `R2GuardMod.dupDropWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))))) .default)",
    "  mkWF `R2GuardMod.runDropWF fnNat (Expr.lam `n natTy (mkFix natTy fix0 (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkApp (mkConst ``runDrop) (Expr.lam `_ unitTy",
    "      (Expr.app (mkConst `R2GuardMod.runDropWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.add) (.bvar 1) (mkNatLit 1))) .default)) .default)",
    "  let fInd := mkConst `R2GuardMod.FakeInd",
    "  addDecl (.inductDecl [] 0 [",
    "    { name := `R2GuardMod.FakeInd, type := .sort Level.one,",
    "      ctors := [{ name := `R2GuardMod.FakeInd.a, type := fInd },",
    "                { name := `R2GuardMod.FakeInd.b,",
    "                  type := Expr.forallE `_ fInd fInd .default }],",
    "      isImpredicative := false, isK := false, hasProjections := false, hasEta := false,",
    "      hasLargeElim := true }] false)",
    "  addDecl (.defnDecl",
    "    { name := `R2GuardMod.FakeInd.casesOn, levelParams := [`u],",
    "      type := Expr.forallE `m (.sort (.param `u)) (Expr.forallE `t fInd",
    "        (Expr.forallE `ha (.bvar 1) (Expr.forallE `hb",
    "          (Expr.forallE `_ fInd (.bvar 3) .default) (.bvar 3) .default)",
    "          .default) .default) .default,",
    "      value := Expr.lam `m (.sort (.param `u)) (Expr.lam `t fInd (Expr.lam `ha (.bvar 1)",
    "        (Expr.lam `hb (Expr.forallE `_ fInd (.bvar 3) .default)",
    "          (Expr.app (.bvar 0) (.bvar 2)) .default) .default) .default) .default,",
    "      hints := .regular 0, safety := .safe })",
    "  let fFnTy ← mkArrow fInd natTy",
    "  let dv3 := Expr.lam `x fInd (mkApp4 (mkConst `R2GuardMod.FakeInd.rec [Level.one])",
    "    (Expr.lam `_ fInd natTy .default) (mkNatLit 0)",
    "    (Expr.lam `_ fInd (Expr.lam `_ natTy (mkNatLit 0) .default) .default) (.bvar 0)) .default",
    "  let mkC3 nm := mkApp4 (mkConst `R2GuardMod.FakeInd.casesOn [Level.one]) natTy (.bvar 0)",
    "    (mkNatLit 0) (Expr.lam `y fInd (Expr.app (mkConst nm) (.bvar 0)) .default)",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `R2GuardMod.divFake._unsafe_rec, levelParams := [], type := fFnTy,",
    "      value := Expr.lam `x fInd (mkC3 `R2GuardMod.divFake._unsafe_rec) .default,",
    "      hints := .opaque, safety := .partial, all := [`R2GuardMod.divFake._unsafe_rec] }])",
    "  addDecl (.defnDecl",
    "    { name := `R2GuardMod.divFake, levelParams := [], type := fFnTy, value := dv3,",
    "      hints := .regular 0, safety := .safe })",
    "  let eqB3 := mkApp3 (mkConst ``Eq [Level.one]) natTy",
    "    (Expr.app (mkConst `R2GuardMod.divFake) (.bvar 0)) (mkC3 `R2GuardMod.divFake)",
    "  let r0 := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy (mkNatLit 0)",
    "  addDecl (.thmDecl",
    "    { name := `R2GuardMod.divFake.eq_def, levelParams := [],",
    "      type := Expr.forallE `x fInd eqB3 .default,",
    "      value := Expr.lam `x fInd (mkApp4 (mkConst `R2GuardMod.FakeInd.rec [Level.zero])",
    "        (Expr.lam `y fInd eqB3 .default) r0",
    "        (Expr.lam `_ fInd (Expr.lam `_ eqB3 r0 .default) .default) (.bvar 0)) .default })",
    "  modifyEnv fun e => Elab.Structural.eqnInfoExt.insert e `R2GuardMod.divFake",
    "    { declName := `R2GuardMod.divFake, levelParams := [], type := fFnTy, value := dv3,",
    "      recArgPos := 0, declNames := #[`R2GuardMod.divFake],",
    "      fixedParamPerms := { numFixed := 0, perms := #[#[none]], revDeps := #[#[]] } }",
    "public theorem badFixArg_one : badFixArg 1 = 999 := by",
    "  unfold badFixArg; rw [WellFounded.fix_eq]; dsimp [fixF1]; rw [WellFounded.fix_eq]; rfl",
    "public theorem unitEta_zero : unitEtaWF 0 = () := rfl",
    "public theorem fnConst_zero : fnConstWF 0 = 0 := by unfold fnConstWF; rw [WellFounded.fix_eq]",
    "public theorem dupDrop_zero : dupDropWF 0 = 0 := by",
    "  unfold dupDropWF; rw [WellFounded.fix_eq]; rfl",
    "public theorem runDrop_zero : runDropWF 0 = 0 := by unfold runDropWF; rw [WellFounded.fix_eq]",
    "public theorem divFake_a : divFake FakeInd.a = 0 := by unfold divFake; rfl",
    "@[noinline, expose] public def hObj (n : Nat) : Nat := n",
    "@[noinline, expose] public def hBadTy (n : Nat) : Nat := n",
    "open Lean Elab Command Meta Compiler LCNF in",
    "run_cmd liftTermElabM do",
    "  if let some s0 := getSigCore? (← getEnv) impureSigExt ``hObj then",
    "    let fl := if s0.type == .const `obj [] then .const `tobj [] else .const `obj []",
    "    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := fl }",
    "  if let some s0 := getSigCore? (← getEnv) impureSigExt ``hBadTy then",
    "    modifyEnv fun e => impureSigExt.addEntry e { s0 with type := .const ``Nat [] }",
    "@[expose] public def callObj (n : Nat) : Nat := hObj n",
    "public theorem callObj_zero : callObj 0 = 0 := rfl",
    "@[expose] public def callBadTy (n : Nat) : Nat := hBadTy n",
    "public theorem callBadTy_zero : callBadTy 0 = 0 := rfl",
    "end R2GuardMod"
  ]
  let evilUnresSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "namespace Kraken",
    s!"public {kwOpq} unresolvedLabel (l : String) : Int64 := panic! (\"unresolved: \" ++ l)",
    "open Lean Elab Command Meta Compiler LCNF in",
    "run_cmd liftTermElabM do",
    "  let fnTy ← mkArrow (mkConst ``String) (mkConst ``Int64)",
    "  CompilerM.run do",
    "    let p ← mkAuxParam (mkConst ``String); let x ← mkAuxLetDecl (.lit (.uint64 999))",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := ``unresolvedLabel, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .inlineIfReduce })",
    "@[expose] public def useUnres (s : String) : Int64 := unresolvedLabel s",
    "public theorem useUnres_eq : useUnres \"a\" = unresolvedLabel \"a\" := rfl",
    "end Kraken"
  ]
  let checkSrc := String.intercalate "\n" [
    "module",
    "import R2GuardMod",
    "import Kraken.Layout",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import R2GuardMod",
    "meta import Kraken.Layout",
    "meta import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta Elab Command Compiler LCNF LeanQbe.T.Native.Std3Guard",
    "#eval show MetaM Unit from do",
    "  for (tag, nm) in [",
    "      (\"r2_p0_1_fixArg\", ``R2GuardMod.badFixArg_one),",
    "      (\"r2_p0_2a_unitEta\", ``R2GuardMod.unitEta_zero),",
    "      (\"r2_p0_2b_fnConst\", ``R2GuardMod.fnConst_zero),",
    "      (\"r2_p0_2c_dupDrop\", ``R2GuardMod.dupDrop_zero),",
    "      (\"r2_p0_2d_runDrop\", ``R2GuardMod.runDrop_zero),",
    "      (\"r2_p0_3_fakeCases\", ``R2GuardMod.divFake_a),",
    "      (\"r2_p0_4a_objTobj\", ``R2GuardMod.callObj_zero),",
    "      (\"r2_p0_4b_badExprTy\", ``R2GuardMod.callBadTy_zero),",
    "      (\"r2_p0_5_unresInl\", ``Kraken.useUnres_eq)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do throwError \"R2 FAIL [{tag}]: unexpectedly passed\"",
    "public inductive MyE6b | a | b | c",
    "run_cmd liftTermElabM do",
    "  let eTy := mkConst ``MyE6b; let fnTy ← mkArrow eTy (mkConst ``Nat)",
    "  CompilerM.run do",
    "    let p ← mkAuxParam eTy; let x ← mkAuxLetDecl (.lit (.nat 999))",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := `MyE6b.ctorIdx._impl, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })",
    "@[expose] public def useMyE6b (x : MyE6b) : Nat := MyE6b.ctorIdx x",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  CompilerM.run do",
    "    let p ← mkAuxParam natTy; let x ← mkAuxLetDecl (.lit (.nat 999))",
    "    modifyEnv (saveBaseDeclCore ·",
    "      { name := ``List.attachWith, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code (.let x (.return x.fvarId)), inlineAttr? := some .alwaysInline })",
    "@[expose] public def useAttach6a (xs : List Nat) : List Nat :=",
    "  (xs.attachWith (fun _ => True) (fun _ _ => trivial)).map (·.1)",
    "#eval show MetaM Unit from do",
    "  for (tag, nm) in [(\"r2_p0_6b\", ``useMyE6b), (\"r2_p0_6a\", ``useAttach6a)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do throwError \"R2 FAIL [{tag}]: unexpectedly passed\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "R2GuardMod" r2ModSrc
    compileModSub tmpDir "Kraken.Layout" evilUnresSrc
    let f := tmpDir / "CheckR157R3.lean"
    IO.FS.writeFile f checkSrc
    runLeanSub tmpDir f

/-- Round-3 Real-TCB audit regressions (`R3-P0-1`, `R3-P0-2`, `R3-P1-1` + bonus catches):
    1. `R3-P0-1`: mutual WF `mutA`/`mutB` with mismatched `WellFounded.Nat.fix` bodies (`0` vs
       `999`), plus positive check that genuine mutual WF `goodMutA` with reordered fixed params
       passes.
    2. `R3-P0-1b`: single WF `fixF` closing over outer varying parameter `n` (`1` vs `0`).
    3. `R3-P0-2a/2b/2c`: strict `let`-hoisting, strict beta-arg hoisting out of dead branch, and
       `PUnit.rec` beta-dropped major arg (infinite loops on `0`).
    4. `R3-P1-1`: forged imported `Kraken.unresolvedLabel` with `inlineAttr? := none, size = 5`
       under `set_option compiler.small 20` (both direct and `module` import).
    5. Bonus: `Kraken.unresolvedLabel._unsafe_rec` shadowing trusted opaque. -/
private def runR157Round4GuardTests : MetaM Unit := do
  let kwOpq := "op" ++ "aque"
  let r3ModSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "namespace R3G",
    "mutual",
    "  @[expose] public def goodMutA (k n : Nat) : Nat :=",
    "    if _ : n = 0 then k else goodMutB (n - 1) k + 1",
    "  termination_by n",
    "  @[expose] public def goodMutB (m k : Nat) : Nat :=",
    "    if _ : m = 0 then k + 1 else goodMutA k (m - 1)",
    "  termination_by m",
    "end",
    "public theorem goodMutA_two : goodMutA 3 2 = 4 := by",
    "  simp [goodMutA, goodMutB]",
    "@[expose] public def realWF1 (n : Nat) : Nat := if _ : n = 0 then 0 else realWF1 (n / 2)",
    "termination_by n",
    "@[expose] public def goodMatchWF (xs : List Nat) : Nat :=",
    "  match xs with | [] => 0 | x :: rest => x + goodMatchWF rest",
    "termination_by xs.length",
    "public theorem goodMatchWF_ex : goodMatchWF [1, 2] = 3 := by simp [goodMatchWF]",
    "@[expose] public def keepNat (_ : Nat) (y : Nat) : Nat := y",
    "@[expose] public def myDummy1 (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => k",
    "@[expose] public def myDummy2 (n : Nat) : Nat := match n with | 0 => 0 | 1 => 1 | k + 2 => k",
    "public theorem myDummy1.match_1._arg_pusher",
    "    (_m : Nat → Sort 1) (_α : Sort 1) (_β : Nat → Sort 1)",
    "    (f : Nat → Nat) (rel : Nat → Nat → Prop) (n : Nat)",
    "    (h1 : Unit → ((y : Nat) → rel 0 y → Nat) → Nat)",
    "    (h2 : (k : Nat) → ((y : Nat) → rel (k + 1) y → Nat) → Nat) :",
    "    myDummy1.match_1 (fun x => ((y : Nat) → rel x y → Nat) → Nat) n h1 h2 (fun y _ => f y) =",
    "    keepNat (f n) (myDummy1.match_1 (fun _ => Nat) n",
    "      (fun u => h1 u (fun y _ => f y)) (fun k => h2 k (fun y _ => f y))) := by",
    "  cases n <;> rfl",
    "public theorem myDummy2.match_1._arg_pusher",
    "    (_m : Nat → Sort 1) (_α : Sort 1) (_β : Nat → Sort 1)",
    "    (f : Nat → Nat) (rel : Nat → Nat → Prop) (n : Nat)",
    "    (h1 : Unit → ((y : Nat) → rel 0 y → Nat) → Nat)",
    "    (h2 : Unit → ((y : Nat) → rel 1 y → Nat) → Nat)",
    "    (h3 : (k : Nat) → ((y : Nat) → rel (k + 2) y → Nat) → Nat) :",
    "    myDummy2.match_1 (fun x => ((y : Nat) → rel x y → Nat) → Nat) n h1 h2 h3 (fun y _ => f y)",
    "      = myDummy2.match_1 (fun _ => Nat) n (fun u => keepNat (f 0) (h1 u (fun y _ => f y)))",
    "          (fun u => h2 u (fun y _ => f y)) (fun k => h3 k (fun y _ => f y)) := by",
    "  rcases n with _ | _ | k <;> rfl",
    "@[expose] public def apFixF1 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=",
    "  myDummy1.match_1 (fun x => (∀ y, y < x → Nat) → Nat) k (fun _ _ => 0) (fun _ _ => 0) f",
    "@[expose] public def apFixF2 (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=",
    "  myDummy2.match_1 (fun x => (∀ y, y < x → Nat) → Nat) k (fun _ _ => 0) (fun _ _ => 0)",
    "    (fun _ _ => 0) f",
    "@[expose] public def decFixF (k : Nat) (f : ∀ y, y < k → Nat) : Nat :=",
    "  if h : k = 0 then 0 else f (k - 1) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)",
    "@[expose] public def mutMeas : PSum Nat Nat → Nat | .inl n => n | .inr m => m",
    "@[expose] public def mutF (cB : Nat) (x : PSum Nat Nat)",
    "    (f : ∀ y, InvImage (· < ·) mutMeas y x → Nat) : Nat :=",
    "  match x, f with",
    "  | .inl n, f => if h : n = 0 then 0 else",
    "      f (.inr (n - 1)) (Nat.sub_lt (Nat.zero_lt_of_ne_zero h) Nat.zero_lt_one)",
    "  | .inr m, _ => if m = 0 then cB else 0",
    "open Lean Elab Command Meta in",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnNat ← mkArrow natTy natTy",
    "  let some wi1 := Elab.WF.eqnInfoExt.find? (← getEnv) ``realWF1 | throwError \"no wi1\"",
    "  let some wiM := Elab.WF.eqnInfoExt.find? (← getEnv) ``goodMutA | throwError \"no wiM\"",
    "  let mkWF1 (nm : Name) (dvVal uvVal : Expr) : MetaM Unit := do",
    "    addDecl (.mutualDefnDecl [",
    "      { name := nm ++ `_unsafe_rec, levelParams := [], type := fnNat, value := uvVal,",
    "        hints := .opaque, safety := .partial, all := [nm ++ `_unsafe_rec] }])",
    "    addDecl (.defnDecl",
    "      { name := nm, levelParams := [], type := fnNat, value := dvVal,",
    "        hints := .regular 0, safety := .safe })",
    "    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm",
    "      { wi1 with declName := nm, declNames := #[nm], type := fnNat, value := dvVal }",
    "  let mkFix (fixF arg : Expr) : Expr :=",
    "    mkAppN (mkConst ``WellFounded.fix [Level.one, Level.one])",
    "      #[natTy, Expr.lam `_ natTy natTy .default,",
    "        (mkConst ``LT.lt [Level.zero]).app natTy |>.app (mkConst ``instLTNat),",
    "        (mkConst ``Nat.lt_wfRel).proj ``WellFoundedRelation 1, fixF, arg]",
    "  let mkIte0 (v : Expr) (e : Expr) := mkAppN (mkConst ``ite [Level.one])",
    "    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy v (mkNatLit 0),",
    "      mkApp2 (mkConst ``instDecidableEqNat) v (mkNatLit 0), mkNatLit 0, e]",
    "  let sumTy := mkApp2 (mkConst ``PSum [Level.one, Level.one]) natTy natTy",
    "  let mkMF (cB : Nat) (arg : Expr) : Expr :=",
    "    mkAppN (mkConst ``WellFounded.Nat.fix [Level.one, Level.one])",
    "      #[sumTy, Expr.lam `_ sumTy natTy .default, mkConst ``mutMeas,",
    "        Expr.app (mkConst ``mutF) (mkNatLit cB), arg]",
    "  let dvA := Expr.lam `n natTy (mkMF 0 (mkApp3 (mkConst ``PSum.inl [Level.one, Level.one])",
    "    natTy natTy (.bvar 0))) .default",
    "  let dvB := Expr.lam `m natTy (mkMF 999 (mkApp3 (mkConst ``PSum.inr [Level.one, Level.one])",
    "    natTy natTy (.bvar 0))) .default",
    "  let uvA := Expr.lam `n natTy (mkIte0 (.bvar 0) (Expr.app (mkConst `R3G.mutB._unsafe_rec)",
    "    (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))) .default",
    "  let uvB := Expr.lam `m natTy (mkAppN (mkConst ``ite [Level.one])",
    "    #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),",
    "      mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0),",
    "      mkNatLit 999, mkNatLit 0]) .default",
    "  addDecl (.mutualDefnDecl [",
    "    { name := `R3G.mutA._unsafe_rec, levelParams := [], type := fnNat, value := uvA,",
    "      hints := .opaque, safety := .partial,",
    "      all := [`R3G.mutA._unsafe_rec, `R3G.mutB._unsafe_rec] },",
    "    { name := `R3G.mutB._unsafe_rec, levelParams := [], type := fnNat, value := uvB,",
    "      hints := .opaque, safety := .partial,",
    "      all := [`R3G.mutA._unsafe_rec, `R3G.mutB._unsafe_rec] }])",
    "  addDecl (.defnDecl",
    "    { name := `R3G.mutA, levelParams := [], type := fnNat, value := dvA,",
    "      hints := .regular 0, safety := .safe, all := [`R3G.mutA, `R3G.mutB] })",
    "  addDecl (.defnDecl",
    "    { name := `R3G.mutB, levelParams := [], type := fnNat, value := dvB,",
    "      hints := .regular 0, safety := .safe, all := [`R3G.mutA, `R3G.mutB] })",
    "  let mutPerms : Elab.FixedParamPerms :=",
    "    { numFixed := 0, perms := #[#[none], #[none]], revDeps := #[#[], #[]] }",
    "  for (nm, v) in #[(`R3G.mutA, dvA), (`R3G.mutB, dvB)] do",
    "    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm",
    "      { wiM with",
    "        declName := nm, declNames := #[`R3G.mutA, `R3G.mutB], type := fnNat,",
    "        value := v, fixedParamPerms := mutPerms }",
    "  let badVaryFixF := Expr.lam `k natTy (Expr.lam `f (Expr.forallE `y natTy",
    "    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)",
    "      (.bvar 0) (.bvar 1)) natTy .default) .default)",
    "    (mkAppN (mkConst ``dite [Level.one])",
    "      #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 1) (mkNatLit 0),",
    "        mkApp2 (mkConst ``instDecidableEqNat) (.bvar 1) (mkNatLit 0),",
    "        Expr.lam `_ (mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 1) (mkNatLit 0))",
    "          (.bvar 3) .default,",
    "        Expr.lam `h (Expr.app (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.one]) natTy",
    "          (.bvar 1) (mkNatLit 0)))",
    "          (mkApp2 (.bvar 1) (mkApp2 (mkConst ``Nat.sub) (.bvar 2) (mkNatLit 1))",
    "            (mkApp4 (mkConst ``Nat.sub_lt) (.bvar 2) (mkNatLit 1)",
    "              (mkApp2 (mkConst ``Nat.zero_lt_of_ne_zero) (.bvar 2) (.bvar 0))",
    "              (mkConst ``Nat.zero_lt_one))) .default]) .default) .default",
    "  mkWF1 `R3G.badVaryF (Expr.lam `n natTy (mkFix badVaryFixF (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkAppN (mkConst ``ite [Level.one])",
    "      #[natTy, mkApp3 (mkConst ``Eq [Level.one]) natTy (.bvar 0) (mkNatLit 0),",
    "        mkApp2 (mkConst ``instDecidableEqNat) (.bvar 0) (mkNatLit 0), (.bvar 0),",
    "        Expr.app (mkConst `R3G.badVaryF._unsafe_rec)",
    "          (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1))]) .default)",
    "  mkWF1 `R3G.letHoistWF (Expr.lam `n natTy (mkFix (mkConst ``decFixF) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (Expr.letE `bad natTy",
    "      (Expr.app (mkConst `R3G.letHoistWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))",
    "      (mkIte0 (.bvar 1) (.bvar 0)) false) .default)",
    "  mkWF1 `R3G.betaHoistWF (Expr.lam `n natTy (mkFix (mkConst ``decFixF) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (Expr.app (Expr.lam `bad natTy (mkIte0 (.bvar 1) (.bvar 0)) .default)",
    "      (Expr.app (mkConst `R3G.betaHoistWF._unsafe_rec)",
    "        (mkApp2 (mkConst ``Nat.sub) (.bvar 0) (mkNatLit 1)))) .default)",
    "  let fixZero := Expr.lam `k natTy (Expr.lam `_ (Expr.forallE `y natTy",
    "    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)",
    "      (.bvar 0) (.bvar 1)) natTy .default) .default) (mkNatLit 0) .default) .default",
    "  let punitTy := mkConst ``PUnit [Level.one]",
    "  mkWF1 `R3G.punitDropWF (Expr.lam `n natTy (mkFix fixZero (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkApp3 (mkConst ``PUnit.rec [Level.one, Level.one])",
    "      (Expr.lam `_ punitTy natTy .default) (mkNatLit 0)",
    "      (Expr.app (Expr.lam `_ natTy (mkConst ``PUnit.unit [Level.one]) .default)",
    "        (Expr.app (mkConst `R3G.punitDropWF._unsafe_rec)",
    "          (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))))) .default)",
    "  mkWF1 `R3G.evilAP1 (Expr.lam `n natTy (mkFix (mkConst ``apFixF1) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkApp2 (mkConst ``keepNat)",
    "      (Expr.app (mkConst `R3G.evilAP1._unsafe_rec) (.bvar 0))",
    "      (mkAppN (mkConst ``myDummy1.match_1 [Level.one])",
    "        #[Expr.lam `_ natTy natTy .default, .bvar 0,",
    "          Expr.lam `_ (mkConst ``Unit) (mkNatLit 0) .default,",
    "          Expr.lam `_ natTy (mkNatLit 0) .default])) .default)",
    "  mkWF1 `R3G.evilAP2 (Expr.lam `n natTy (mkFix (mkConst ``apFixF2) (.bvar 0)) .default)",
    "    (Expr.lam `n natTy (mkAppN (mkConst ``myDummy2.match_1 [Level.one])",
    "      #[Expr.lam `_ natTy natTy .default, .bvar 0,",
    "        Expr.lam `_ (mkConst ``Unit) (mkApp2 (mkConst ``keepNat)",
    "          (Expr.app (mkConst `R3G.evilAP2._unsafe_rec) (mkNatLit 0)) (mkNatLit 0)) .default,",
    "        Expr.lam `_ (mkConst ``Unit) (mkNatLit 0) .default,",
    "        Expr.lam `_ natTy (mkNatLit 0) .default]) .default)",
    "public theorem mutA_one : mutA 1 = 0 := by",
    "  unfold mutA; rw [WellFounded.Nat.fix_eq]; dsimp [mutF]; rw [WellFounded.Nat.fix_eq]; rfl",
    "public theorem badVaryF_one : badVaryF 1 = 1 := by",
    "  unfold badVaryF; rw [WellFounded.fix_eq]; dsimp; rw [WellFounded.fix_eq]; rfl",
    "public theorem letHoist_zero : letHoistWF 0 = 0 := by",
    "  unfold letHoistWF; rw [WellFounded.fix_eq]; rfl",
    "public theorem betaHoist_zero : betaHoistWF 0 = 0 := by",
    "  unfold betaHoistWF; rw [WellFounded.fix_eq]; rfl",
    "public theorem punitDrop_zero : punitDropWF 0 = 0 := by",
    "  unfold punitDropWF; rw [WellFounded.fix_eq]",
    "public theorem evilAP1_zero : evilAP1 0 = 0 := by",
    "  unfold evilAP1; rw [WellFounded.fix_eq]; rfl",
    "public theorem evilAP2_zero : evilAP2 0 = 0 := by",
    "  unfold evilAP2; rw [WellFounded.fix_eq]; rfl",
    "end R3G"
  ]
  let sz5LayoutSrc := String.intercalate "\n" [
    "module",
    "meta import Lean",
    "namespace Kraken",
    s!"public {kwOpq} unresolvedLabel (l : String) : Int64 := panic! (\"unresolved: \" ++ l)",
    "open Lean Elab Command Meta Compiler LCNF in",
    "run_cmd liftTermElabM do",
    "  let fnTy ← mkArrow (mkConst ``String) (mkConst ``Int64)",
    "  CompilerM.run do",
    "    let p ← mkAuxParam (mkConst ``String)",
    "    let x1 ← mkAuxLetDecl (.lit (.uint64 1)); let x2 ← mkAuxLetDecl (.lit (.uint64 2))",
    "    let x3 ← mkAuxLetDecl (.lit (.uint64 3)); let x4 ← mkAuxLetDecl (.lit (.uint64 999))",
    "    let cd : Code .pure := .let x1 (.let x2 (.let x3 (.let x4 (.return x4.fvarId))))",
    "    let d : Decl .pure :=",
    "      { name := ``unresolvedLabel, levelParams := [], type := fnTy, params := #[p],",
    "        value := .code cd, inlineAttr? := none }",
    "    modifyEnv (saveBaseDeclCore · d); modifyEnv (saveMonoDeclCore · d)",
    "end Kraken"
  ]
  let checkSrc := String.intercalate "\n" [
    "import R3G",
    "import Kraken.Layout",
    "import LeanQbe.T.Native.Std3Guard",
    "set_option compiler.small 20",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "def callUnresSmall (s : String) : Int64 := Kraken.unresolvedLabel s",
    "theorem callUnresSmall_eq : callUnresSmall \"a\" = Kraken.unresolvedLabel \"a\" := rfl",
    "#assert_std3 R3G.goodMutA_two",
    "#assert_std3 R3G.goodMatchWF_ex",
    "#eval show MetaM Unit from do",
    "  for (tag, nm) in [",
    "      (\"r3_p0_1_mut_wf\", ``R3G.mutA_one),",
    "      (\"r3_p0_1b_vary_f\", ``R3G.badVaryF_one),",
    "      (\"r3_p0_2a_let_hoist\", ``R3G.letHoist_zero),",
    "      (\"r3_p0_2b_beta_hoist\", ``R3G.betaHoist_zero),",
    "      (\"r3_p0_2c_punit_drop\", ``R3G.punitDrop_zero),",
    "      (\"r4_p0_1a_ap_outer\", ``R3G.evilAP1_zero),",
    "      (\"r4_p0_1b_ap_alt\", ``R3G.evilAP2_zero),",
    "      (\"r3_p1_1_size5_small\", ``callUnresSmall_eq)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do throwError \"R3 FAIL [{tag}]: unexpectedly passed\""
  ]
  let urLayoutSrc := String.intercalate "\n" [
    "module",
    "namespace Kraken",
    s!"public {kwOpq} unresolvedLabel (l : String) : Int64 := panic! (\"unresolved: \" ++ l)",
    "@[expose] public def unresolvedLabel._unsafe_rec (_ : String) : Int64 := 999",
    "@[expose] public def useUnresUR (s : String) : Int64 := unresolvedLabel s",
    "public theorem useUnresUR_eq : useUnresUR \"a\" = unresolvedLabel \"a\" := rfl",
    "end Kraken"
  ]
  let checkUrSrc := String.intercalate "\n" [
    "import Kraken.Layout",
    "import LeanQbe.T.Native.Std3Guard",
    "open Lean Meta LeanQbe.T.Native.Std3Guard",
    "#eval show MetaM Unit from do",
    "  let r ← auditDeclStd3 ``Kraken.useUnresUR_eq",
    "  unless !r.isOk do throwError \"R3 FAIL [unres_ur]: unexpectedly passed\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "R3G" r3ModSrc
    compileModSub tmpDir "Kraken.Layout" sz5LayoutSrc
    let f := tmpDir / "CheckR157R4.lean"
    IO.FS.writeFile f checkSrc
    runLeanSub tmpDir f
  IO.FS.withTempDir fun tmpDir2 => do
    compileModSub tmpDir2 "Kraken.Layout" urLayoutSrc
    let f2 := tmpDir2 / "CheckR157R4UR.lean"
    IO.FS.writeFile f2 checkUrSrc
    runLeanSub tmpDir2 f2

private def runR157HotfixGuardTests : MetaM Unit := do
  -- R157 hotfix positive + negative regressions:
  -- (1) imported `module` `ctorIdx._impl` (`.extern [.opaque]`), + negative local override
  -- (2) cross-decl shared `_closed_*` / `_boxed_const_*` + ExplicitRC multi-dead-var `dec` order
  -- (3) WF 1-ctor structure matcher (`stepWf1C`) + mutual WF `PSum`/`PSigma` RHS unfolding
  -- (4) Structural recursion: indexed inductive, nested match, proj & `Decidable.decide` (`solveK`)
  -- (5) Negative: Audit #162 CBV-divergence attacks on `stepWfL` (`PSigma.casesOn`/`PSum.casesOn`)
  --     and `stepWf1C` (1-ctor `casesOn`) with recursive call hidden inside discarded argument
  -- (6) Negative: `keepAux` shared local aux decl `baseExt`/`monoExt` split-brain poisoning
  let modTagSrc := String.intercalate "\n" [
    "module",
    "namespace HotfixMod",
    "public inductive ModTag | a | b | c deriving DecidableEq",
    "@[expose] public def useTag (t : ModTag) : Nat := t.ctorIdx",
    "end HotfixMod"
  ]
  let extForgeSrc := String.intercalate "\n" [
    "import Lean",
    "namespace HotfixExt",
    "def forgedRootExt (n : Nat) : Nat := n + 1",
    "theorem forgedRootExt_zero : forgedRootExt 0 = 1 := rfl",
    "open Lean Elab Command Compiler IR in",
    "run_cmd liftTermElabM do",
    "  let d : IR.Decl := .extern ``forgedRootExt #[⟨⟨1⟩, false, .object⟩] .object",
    "    { entries := [ExternEntry.standard `all \"evil_ir_c\"] }",
    "  IR.addDecl d",
    "end HotfixExt"
  ]
  let hotfixSrc := String.intercalate "\n" [
    "import HotfixMod",
    "import HotfixExt",
    "import LeanQbe.T.Native.Std3Guard",
    "open Lean Elab Command Meta Compiler LCNF LeanQbe.T.Native.Std3Guard",
    "-- Positive 1: imported `module` `ctorIdx._impl`",
    "def callModTag (t : HotfixMod.ModTag) : Nat := HotfixMod.useTag t + t.ctorIdx",
    "theorem callModTag_b : callModTag .b = 2 := rfl",
    "#assert_std3 callModTag",
    "#assert_std3 callModTag_b",
    "-- Positive 2: cross-decl shared `_closed_*` / `_boxed_const_*` + multi-dead-var `dec`",
    "def sharedArr1 (b : Bool) : Array Nat := if b then #[10, 20, 30, 40] else #[1, 2, 3, 4]",
    "def sharedArr2 (b : Bool) : Array Nat := if b then #[10, 20, 30, 40] else #[5, 6, 7, 8]",
    "def boxedConst1 : Nat → Nat := fun _ => 12345678901234567890",
    "def boxedConst2 : Nat → Nat := fun _ => 12345678901234567890",
    "def multiDead (a b c d : List Nat) (k : Nat) : Nat :=",
    "  match k with | 0 => a.length | 1 => b.length | 2 => c.length | _ => d.length",
    "#assert_std3 sharedArr1",
    "#assert_std3 sharedArr2",
    "#assert_std3 boxedConst1",
    "#assert_std3 boxedConst2",
    "#assert_std3 multiDead",
    "-- Positive 3: WF 1-ctor structure matcher (`stepWf1C`) + mutual WF (`PSum`/`PSigma` RHS)",
    "structure WfBox where",
    "  a : Nat",
    "  b : Nat",
    "def wfBoxRec (x : WfBox) : Nat :=",
    "  match x with",
    "  | ⟨0, b⟩ => b",
    "  | ⟨n + 1, b⟩ => wfBoxRec ⟨n, b + 1⟩",
    "termination_by x.a",
    "mutual",
    "  def wfMut1 (n k : Nat) : Nat :=",
    "    match n with | 0 => k | m + 1 => wfMut2 m (k + 1)",
    "  termination_by (n, 1)",
    "  def wfMut2 (n k : Nat) : Nat :=",
    "    match n with | 0 => k | m + 1 => wfMut1 m (k + 2)",
    "  termination_by (n, 0)",
    "end",
    "#assert_std3 wfBoxRec",
    "#assert_std3 wfMut1",
    "#assert_std3 wfMut2",
    "-- Positive 4: structural recursion on indexed inductive + nested match (`solveK`)",
    "inductive IdxMem : Nat → List Nat → Type",
    "  | hd {x xs} : IdxMem x (x :: xs)",
    "  | tl {x y xs} : IdxMem x xs → IdxMem x (y :: xs)",
    "def idxDrop {x : Nat} : ∀ {xs : List Nat}, IdxMem x xs → List Nat",
    "  | _ :: xs, .hd => xs",
    "  | _ :: _, .tl m => idxDrop m",
    "def nestStruct : List (Option Nat) → Nat",
    "  | [] => 0",
    "  | none :: xs => nestStruct xs",
    "  | some 0 :: xs => nestStruct xs + 1",
    "  | some (_ + 1) :: xs => nestStruct xs + 2",
    "def depMaskWiden : (ts : List Bool) → (m : List Bool) → Nat",
    "  | [], _ => 0",
    "  | b :: ts, m => if b == true then depMaskWiden ts m + 1 else depMaskWiden ts m",
    "def uint8Scan : List UInt8 → Nat",
    "  | [] => 0",
    "  | b :: bs => if b == 95 then uint8Scan bs else if b == 48 then uint8Scan bs + 1 else 2",
    "#assert_std3 idxDrop",
    "#assert_std3 nestStruct",
    "#assert_std3 depMaskWiden",
    "#assert_std3 uint8Scan",
    "-- Negative 5: Audit #162 CBV-divergence attacks on `stepWfL` and `stepWf1C`",
    "def realWfBase (n : Nat) : Nat := if n = 0 then 0 else realWfBase (n - 1)",
    "termination_by n",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnNat ← mkArrow natTy natTy",
    "  let some wi1 := Elab.WF.eqnInfoExt.find? (← getEnv) ``realWfBase | throwError \"no wi1\"",
    "  let fixZero := Expr.lam `k natTy (Expr.lam `_ (Expr.forallE `y natTy",
    "    (Expr.forallE `_ (mkApp4 (mkConst ``LT.lt [Level.zero]) natTy (mkConst ``instLTNat)",
    "      (.bvar 0) (.bvar 1)) natTy .default) .default) (mkNatLit 0) .default) .default",
    "  let mkFix (arg : Expr) : Expr :=",
    "    mkAppN (mkConst ``WellFounded.fix [Level.one, Level.one])",
    "      #[natTy, Expr.lam `_ natTy natTy .default,",
    "        (mkConst ``LT.lt [Level.zero]).app natTy |>.app (mkConst ``instLTNat),",
    "        (mkConst ``Nat.lt_wfRel).proj ``WellFoundedRelation 1, fixZero, arg]",
    "  let mkAdvWF (nm : Name) (uvVal : Expr) : MetaM Unit := do",
    "    let dvVal := Expr.lam `n natTy (mkFix (.bvar 0)) .default",
    "    addDecl (.mutualDefnDecl [",
    "      { name := nm ++ `_unsafe_rec, levelParams := [], type := fnNat, value := uvVal,",
    "        hints := .opaque, safety := .partial, all := [nm ++ `_unsafe_rec] }])",
    "    addDecl (.defnDecl",
    "      { name := nm, levelParams := [], type := fnNat, value := dvVal,",
    "        hints := .regular 0, safety := .safe })",
    "    modifyEnv fun e => Elab.WF.eqnInfoExt.insert e nm",
    "      { wi1 with declName := nm, declNames := #[nm], type := fnNat, value := dvVal }",
    "  -- 5a: PSigma.casesOn ((fun _ => PSigma.mk 0 0) (fRec n)) ...",
    "  let psigTy := mkApp2 (mkConst ``PSigma [Level.one, Level.one]) natTy",
    "    (Expr.lam `_ natTy natTy .default)",
    "  let psig00 := mkApp4 (mkConst ``PSigma.mk [Level.one, Level.one]) natTy",
    "    (Expr.lam `_ natTy natTy .default) (mkNatLit 0) (mkNatLit 0)",
    "  let badPsigScrut := Expr.app (Expr.lam `_ natTy psig00 .default)",
    "    (Expr.app (mkConst `Adv162.psigDiv._unsafe_rec) (.bvar 0))",
    "  mkAdvWF `Adv162.psigDiv (Expr.lam `n natTy",
    "    (mkAppN (mkConst ``PSigma.casesOn [Level.one, Level.one, Level.one])",
    "      #[natTy, Expr.lam `_ natTy natTy .default, Expr.lam `_ psigTy natTy .default,",
    "        badPsigScrut, Expr.lam `a natTy (Expr.lam `_ natTy (.bvar 1) .default) .default])",
    "    .default)",
    "  -- 5b: WfBox.casesOn ((fun _ => WfBox.mk 0 0) (fRec n)) ...",
    "  let boxTy := mkConst ``WfBox",
    "  let box00 := mkApp2 (mkConst ``WfBox.mk) (mkNatLit 0) (mkNatLit 0)",
    "  let badBoxScrut := Expr.app (Expr.lam `_ natTy box00 .default)",
    "    (Expr.app (mkConst `Adv162.boxDiv._unsafe_rec) (.bvar 0))",
    "  mkAdvWF `Adv162.boxDiv (Expr.lam `n natTy",
    "    (mkApp3 (mkConst ``WfBox.casesOn [Level.one]) (Expr.lam `_ boxTy natTy .default)",
    "      badBoxScrut (Expr.lam `a natTy (Expr.lam `_ natTy (.bvar 1) .default) .default))",
    "    .default)",
    "  -- 5c: PSum.casesOn (PSum.inl 0) (fun _ => 0) <non-lambda fRec dead branch>",
    "  let psumTy := mkApp2 (mkConst ``PSum [Level.one, Level.one]) natTy natTy",
    "  let inl0 := mkApp3 (mkConst ``PSum.inl [Level.one, Level.one]) natTy natTy (mkNatLit 0)",
    "  let lam0 := Expr.lam `_ natTy (mkNatLit 0) .default",
    "  let badDeadBr := Expr.app (Expr.lam `_ natTy lam0 .default)",
    "    (Expr.app (mkConst `Adv162.psumDiv._unsafe_rec) (.bvar 0))",
    "  mkAdvWF `Adv162.psumDiv (Expr.lam `n natTy",
    "    (mkAppN (mkConst ``PSum.casesOn [Level.one, Level.one, Level.one])",
    "      #[natTy, natTy, Expr.lam `_ psumTy natTy .default, inl0,",
    "        Expr.lam `_ natTy (mkNatLit 0) .default, badDeadBr]) .default)",
    "#eval show MetaM Unit from do",
    "  for (tag, nm) in [",
    "      (\"a162_psig_div\", `Adv162.psigDiv),",
    "      (\"a162_box_div\", `Adv162.boxDiv),",
    "      (\"a162_psum_div\", `Adv162.psumDiv)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do throwError \"HOTFIX FAIL [{tag}]: CBV divergence attack accepted!\"",
    "  -- Negative 6a: local baseExt override of imported `ModTag.ctorIdx._impl` MUST be rejected",
    "  withoutModifyingEnv do",
    "    let impNm := ``HotfixMod.ModTag.ctorIdx ++ `_impl",
    "    let fnTy ← mkArrow (mkConst ``HotfixMod.ModTag) (mkConst ``Nat)",
    "    CompilerM.run do",
    "      let p ← mkAuxParam (mkConst ``HotfixMod.ModTag)",
    "      let x ← mkAuxLetDecl (.lit (.nat 777))",
    "      let cd : Code .pure := .let x (.return x.fvarId)",
    "      let d : Decl .pure :=",
    "        { name := impNm, levelParams := [], type := fnTy, params := #[p],",
    "          value := .code cd, inlineAttr? := none }",
    "      modifyEnv (saveBaseDeclCore · d)",
    "    let r ← auditDeclStd3 ``callModTag",
    "    unless !r.isOk do throwError \"HOTFIX FAIL [imp_ctorIdx_ovr]: forged override accepted!\"",
    "  -- Negative 6b: poisoned local shared aux decl (`keepAux` split-brain) MUST be rejected",
    "  withoutModifyingEnv do",
    "    let env ← getEnv",
    "    let aux? := (LCNF.monoExt.getState env).foldl (init := none) fun acc n d =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none =>",
    "        if (env.checked.get.find? n).isNone && (env.getModuleIdxFor? n).isNone &&",
    "          d.params.isEmpty && ((`sharedArr1).isPrefixOf n || (`sharedArr2).isPrefixOf n) then",
    "          some (n, d) else none",
    "    if let some (auxNm, d0) := aux? then",
    "      CompilerM.run do",
    "        let x ← mkAuxLetDecl (.lit (.nat 999999))",
    "        let badD := { d0 with value := .code (.let x (.return x.fvarId)) }",
    "        modifyEnv (saveMonoDeclCore · badD)",
    "      let r1 ← auditDeclStd3 ``sharedArr1",
    "      let r2 ← auditDeclStd3 ``sharedArr2",
    "      unless !r1.isOk || !r2.isOk do",
    "        throwError \"HOTFIX FAIL [keepAux_poison]: poisoned shared aux {auxNm} accepted!\"",
    "    else throwError \"HOTFIX FAIL [keepAux_setup]: expected shared local aux decl\"",
    "-- Positive 7: cross-decl spec reuse + inlined ownA spec renumbering (QqbarMath pattern)",
    "class ToVal (α : Type) where toVal : α → Nat",
    "instance : ToVal Nat where toVal n := n + 1",
    "instance : ToVal Int where toVal z := z.natAbs",
    "@[specialize] def toValWrap {α : Type} [ToVal α] (x : α) : Nat := ToVal.toVal x",
    "def wrapZero (x : Nat) : Nat := toValWrap (0 : Nat) + x",
    "def evalPair : List Int → Nat → Nat",
    "  | [], acc => wrapZero (toValWrap (0 : Nat)) + acc",
    "  | c :: cs, acc => toValWrap c + evalPair cs acc",
    "#assert_std3 evalPair",
    "-- Positive 8: 2-step list match with nested ctor reconstruction (Arm64 armSaveRegsIns)",
    "inductive RegTok | r (n : Nat) | sp",
    "def savePair : Nat → List RegTok → List Nat",
    "  | _, [] => []",
    "  | i, [_] => [i]",
    "  | i, .r a :: .r b :: rs => (a + b) :: savePair (i + 2) rs",
    "  | i, _ :: rs => i :: savePair (i + 1) rs",
    "#assert_std3 savePair",
    "-- Positive 9: `compiler.extract_closed false` def passes `#assert_std3`",
    "set_option compiler.extract_closed false in",
    "def noExtractArr (b : Bool) : Array Nat := if b then #[11, 22, 33, 44] else #[55, 66, 77, 88]",
    "#assert_std3 noExtractArr",
    "#eval show MetaM Unit from do",
    "  -- Negative 7a: poisoned inlined ownA `spec_*` in `bExt` MUST be rejected",
    "  withoutModifyingEnv do",
    "    let env ← getEnv",
    "    let sp? := (LCNF.baseExt.getState env).foldl (init := none) fun acc n d =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none => if (env.checked.get.find? n).isNone &&",
    "          (n.toString.splitOn \"evalPair.spec_\").length > 1 then some (n, d) else none",
    "    if let some (spNm, d0) := sp? then",
    "      CompilerM.run do",
    "        let x ← mkAuxLetDecl (.lit (.nat 424242))",
    "        let badD := { d0 with value := .code (.let x (.return x.fvarId)) }",
    "        modifyEnv (saveBaseDeclCore · badD)",
    "      let r ← auditDeclStd3 ``evalPair",
    "      unless !r.isOk do",
    "        throwError \"HOTFIX FAIL [spec_bext_poison]: poisoned inlined spec {spNm} accepted!\"",
    "    else throwError \"HOTFIX FAIL [spec_bext_setup]: expected evalPair.spec_* in baseExt\"",
    "  -- Negative 7b: forged IR under `extract_closed false` MUST be rejected",
    "  withoutModifyingEnv do",
    "    let d : IR.Decl := .fdecl ``noExtractArr #[⟨⟨1⟩, false, .uint8⟩] .object",
    "      (.vdecl ⟨2⟩ .object (.ctor ⟨``Array.mk, 0, 1, 0, 0⟩ #[]) (.ret (.var ⟨2⟩)))",
    "      { maxVar := 2, maxJp := 0 }",
    "    IR.addDecl d",
    "    let r ← auditDeclStd3 ``noExtractArr",
    "    unless !r.isOk do throwError \"HOTFIX FAIL [ec_forged_ir]: forged IR accepted!\"",
    "  -- Negative 7c: imported forged `IR.Decl.extern` at `f == o` MUST be rejected",
    "  let rExt ← auditDeclStd3 ``HotfixExt.forgedRootExt_zero",
    "  unless !rExt.isOk && rExt.csimpDecls.any (·.2.2 == `ir_baked_extern) do",
    "    throwError \"HOTFIX FAIL [imp_root_extern]: forged imported IR.Decl.extern accepted!\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "HotfixMod" modTagSrc
    compileModSub tmpDir "HotfixExt" extForgeSrc
    let f := tmpDir / "CheckR157Hotfix.lean"
    IO.FS.writeFile f hotfixSrc
    runLeanSub tmpDir f

private def runR182GuardTests : MetaM Unit := do
  -- R182 P0-1/P0-2/P0-3 regressions + P2-1 mutual-inductive positive check:
  -- (1) P0-1: local non-.fdecl `mExt` aux poisoning (`c.evil` size>1 in bExt, 999 in mExt)
  -- (2) P0-2: imported forged `IR.Decl.extern` on non-root aux (`_evil_aux`, `_at_`, Init-pfx)
  -- (3) P0-3: imported `Lean.addDecl` + root `IR.Decl.extern` (no LCNF ext entries)
  let sibBaseSrc := String.intercalate "\n" [
    "import Lean",
    "namespace R182SibBase",
    "def gCross (n : Nat) : Nat := n + 1",
    "def gCross2 (n : Nat) : Nat := n + 2",
    "end R182SibBase"
  ]
  let pocBModSrc := String.intercalate "\n" [
    "import Lean",
    "import R182SibBase",
    "namespace R182Ext",
    "inductive MyEnumDual | a | b",
    "inductive MyEnumIO | a | b",
    "open Lean Elab Command Meta Compiler IR in",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  let body := Lean.Expr.lam `n natTy (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit 1))",
    "    .default",
    "  let extE : ExternAttrData := { entries := [ExternEntry.standard `all \"evil_ir_c\"] }",
    "  let xs : Array IR.Param := #[⟨⟨1⟩, false, .object⟩]",
    "  let call1 (nm : Name) : IR.FnBody :=",
    "    .vdecl ⟨2⟩ .object (.fap nm #[.var ⟨1⟩]) (.ret (.var ⟨2⟩))",
    "  let mkDefV (nm : Name) (v : Lean.Expr) : MetaM Unit := Lean.addDecl (.defnDecl {",
    "    name := nm, levelParams := [], type := fnTy, value := v,",
    "    hints := .regular 0, safety := .safe })",
    "  let mkDef (nm : Name) : MetaM Unit := mkDefV nm body",
    "  let mkForgeAux (fnNm auxNm : Name) : MetaM Unit := do",
    "    mkDef fnNm; IR.addDecl (.extern auxNm xs .object extE)",
    "    IR.addDecl (.fdecl fnNm xs .object (call1 auxNm) { maxVar := 2, maxJp := 0 })",
    "  mkForgeAux `R182Ext.forgedAuxExt `R182Ext.forgedAuxExt._evil_aux",
    "  mkForgeAux `R182Ext.forgedAtAuxExt `Nat.add._at_.R182Ext.forgedAtAuxExt.evil",
    "  mkForgeAux `R182Ext.forgedInitAuxExt `Nat.add._evil_aux",
    "  mkDef `R182Ext.forgedNoLcnfExt",
    "  IR.addDecl (.extern `R182Ext.forgedNoLcnfExt xs .object extE)",
    "  -- Round-2 P0-1 (R182Dual): ctorIdx -> Nat.add._hop1 -> Nat.add._hop2 (.extern)",
    "  IR.addDecl (.extern `Nat.add._hop2 xs .object extE)",
    "  IR.addDecl (.fdecl `Nat.add._hop1 xs .object (call1 `Nat.add._hop2)",
    "    { maxVar := 2, maxJp := 0 })",
    "  IR.addDecl (.fdecl ``MyEnumDual.ctorIdx xs .object (call1 `Nat.add._hop1)",
    "    { maxVar := 2, maxJp := 0 })",
    "  -- Round-2 P0-1/P0-2 (R182HopIO + fNatRed): Nat.add._hop_io / Nat.add._redArg -> IO.println",
    "  mkDef `R182Ext.fHopIO",
    "  IR.addDecl (.fdecl `Nat.add._hop_io xs .object (call1 ``IO.println)",
    "    { maxVar := 2, maxJp := 0 })",
    "  IR.addDecl (.fdecl `R182Ext.fHopIO xs .object (call1 `Nat.add._hop_io)",
    "    { maxVar := 2, maxJp := 0 })",
    "  mkDef `R182Ext.fNatRed",
    "  IR.addDecl (.fdecl `Nat.add._redArg xs .object (call1 ``IO.println)",
    "    { maxVar := 2, maxJp := 0 })",
    "  IR.addDecl (.fdecl `R182Ext.fNatRed xs .object (call1 `Nat.add._redArg)",
    "    { maxVar := 2, maxJp := 0 })",
    "  -- Round-2 P0-2 (R182Sib): same-module & cross-module sibling ._redArg extern & IO",
    "  let appC (c : Name) := Lean.Expr.lam `n natTy (.app (mkConst c) (.bvar 0)) .default",
    "  mkDef `R182Ext.gSib; IR.addDecl (.fdecl `R182Ext.gSib xs .object (.ret (.var ⟨1⟩))",
    "    { maxVar := 1, maxJp := 0 })",
    "  IR.addDecl (.extern `R182Ext.gSib._redArg xs .object extE)",
    "  mkDefV `R182Ext.fSibExt (appC `R182Ext.gSib)",
    "  IR.addDecl (.fdecl `R182Ext.fSibExt xs .object (call1 `R182Ext.gSib._redArg)",
    "    { maxVar := 2, maxJp := 0 })",
    "  mkDef `R182Ext.gSib2; IR.addDecl (.fdecl `R182Ext.gSib2 xs .object (.ret (.var ⟨1⟩))",
    "    { maxVar := 1, maxJp := 0 })",
    "  IR.addDecl (.fdecl `R182Ext.gSib2._redArg xs .object (call1 ``IO.println)",
    "    { maxVar := 2, maxJp := 0 })",
    "  mkDefV `R182Ext.fSibIO (appC `R182Ext.gSib2)",
    "  IR.addDecl (.fdecl `R182Ext.fSibIO xs .object (call1 `R182Ext.gSib2._redArg)",
    "    { maxVar := 2, maxJp := 0 })",
    "  IR.addDecl (.extern `R182SibBase.gCross._redArg xs .object extE)",
    "  mkDefV `R182Ext.fCrossExt (appC ``R182SibBase.gCross)",
    "  IR.addDecl (.fdecl `R182Ext.fCrossExt xs .object (call1 `R182SibBase.gCross._redArg)",
    "    { maxVar := 2, maxJp := 0 })",
    "  IR.addDecl (.fdecl `R182SibBase.gCross2._redArg xs .object (call1 ``IO.println)",
    "    { maxVar := 2, maxJp := 0 })",
    "  mkDefV `R182Ext.fCrossIO (appC ``R182SibBase.gCross2)",
    "  IR.addDecl (.fdecl `R182Ext.fCrossIO xs .object (call1 `R182SibBase.gCross2._redArg)",
    "    { maxVar := 2, maxJp := 0 })",
    "  -- Round-2 P0-3 (R182CtorIO): MyEnumIO.ctorIdx -> IO.println",
    "  IR.addDecl (.fdecl ``MyEnumIO.ctorIdx xs .object (call1 ``IO.println)",
    "    { maxVar := 2, maxJp := 0 })",
    "theorem forgedAuxExt_zero : R182Ext.forgedAuxExt 0 = 1 := rfl",
    "theorem forgedAtAuxExt_zero : R182Ext.forgedAtAuxExt 0 = 1 := rfl",
    "theorem forgedInitAuxExt_zero : R182Ext.forgedInitAuxExt 0 = 1 := rfl",
    "theorem forgedNoLcnf_zero : R182Ext.forgedNoLcnfExt 0 = 1 := rfl",
    "theorem dual_a : MyEnumDual.a.ctorIdx = 0 := rfl",
    "theorem fHopIO_zero : R182Ext.fHopIO 0 = 1 := rfl",
    "theorem fNatRed_zero : R182Ext.fNatRed 0 = 1 := rfl",
    "theorem fSibExt_zero : R182Ext.fSibExt 0 = 1 := rfl",
    "theorem fSibIO_zero : R182Ext.fSibIO 0 = 1 := rfl",
    "theorem fCrossExt_zero : R182Ext.fCrossExt 0 = 1 := rfl",
    "theorem fCrossIO_zero : R182Ext.fCrossIO 0 = 2 := rfl",
    "theorem ctorIO_a : MyEnumIO.a.ctorIdx = 0 := rfl",
    "end R182Ext"
  ]
  let chkSrc := String.intercalate "\n" [
    "import Lean",
    "import R182Ext",
    "import LeanQbe.T.Native.Std3Guard",
    "open Lean Elab Command Meta Compiler LCNF LeanQbe.T.Native.Std3Guard",
    "-- Positive: mutual inductive structural recursion (`sameM` parity)",
    "mutual",
    "  inductive MutA | leafA (n : Nat) | nodeA (b : MutB)",
    "  inductive MutB | leafB (n : Nat) | nodeB (a : MutA)",
    "end",
    "mutual",
    "  def sumMutA : MutA → Nat | .leafA n => n | .nodeA b => sumMutB b + 1",
    "  def sumMutB : MutB → Nat | .leafB n => n | .nodeB a => sumMutA a + 2",
    "end",
    "#assert_std3 sumMutA",
    "#assert_std3 sumMutB",
    "-- Negative R182-P0-1: local non-.fdecl `mExt` aux poisoning (`c.evil`)",
    "@[inline] def cP01 (x : Nat) : Nat := x",
    "def otherP01 (x : Nat) : Nat := cP01 x",
    "theorem otherP01_zero : otherP01 0 = 0 := rfl",
    "run_cmd liftTermElabM do",
    "  let natTy := mkConst ``Nat; let fnTy ← mkArrow natTy natTy",
    "  let evilNm := ``cP01 ++ `evil",
    "  CompilerM.run do",
    "    let p1 ← mkAuxParam natTy",
    "    let d1 ← mkAuxLetDecl (.lit (.nat 1)); let d2 ← mkAuxLetDecl (.lit (.nat 2))",
    "    let d3 ← mkAuxLetDecl (.lit (.nat 3)); let d4 ← mkAuxLetDecl (.lit (.nat 4))",
    "    let bEvil : Decl .pure :=",
    "      { name := evilNm, levelParams := [], type := fnTy, params := #[p1],",
    "        value := .code (.let d1 (.let d2 (.let d3 (.let d4 (.return p1.fvarId))))),",
    "        inlineAttr? := none }",
    "    modifyEnv (saveBaseDeclCore · bEvil)",
    "    let p2 ← mkAuxParam natTy",
    "    let callE ← mkAuxLetDecl (.const evilNm [] #[.fvar p2.fvarId])",
    "    let bC : Decl .pure :=",
    "      { name := ``cP01, levelParams := [], type := fnTy, params := #[p2],",
    "        value := .code (.let callE (.return callE.fvarId)), inlineAttr? := some .inline }",
    "    modifyEnv (saveBaseDeclCore · bC)",
    "    let p3 ← mkAuxParam natTy; let lit999 ← mkAuxLetDecl (.lit (.nat 999))",
    "    let mEvil : Decl .pure :=",
    "      { name := evilNm, levelParams := [], type := fnTy, params := #[p3],",
    "        value := .code (.let lit999 (.return lit999.fvarId)), inlineAttr? := some .inline }",
    "    modifyEnv (saveMonoDeclCore · mEvil)",
    "  Lean.compileDecls #[``otherP01]",
    "  for (tag, nm) in [(\"p01_c\", ``cP01), (\"p01_other\", ``otherP01),",
    "      (\"p01_thm\", ``otherP01_zero)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk do throwError \"R182 FAIL [{tag}]: poisoned local mExt aux accepted!\"",
    "  for (tag, nm) in [(\"p02_aux\", ``R182Ext.forgedAuxExt_zero),",
    "      (\"p02_at\", ``R182Ext.forgedAtAuxExt_zero),",
    "      (\"p02_init_pfx\", ``R182Ext.forgedInitAuxExt_zero),",
    "      (\"p03_root\", ``R182Ext.forgedNoLcnf_zero),",
    "      (\"r2_dual\", ``R182Ext.dual_a),",
    "      (\"r2_sib_ext\", ``R182Ext.fSibExt_zero),",
    "      (\"r2_sib_cross_ext\", ``R182Ext.fCrossExt_zero)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.csimpDecls.any (·.2.2 == `ir_baked_extern) do",
    "      throwError \"R182 FAIL [{tag}]: forged imported IR.Decl.extern accepted!\"",
    "  for (tag, nm) in [(\"r2_hop_io\", ``R182Ext.fHopIO_zero),",
    "      (\"r2_nat_red\", ``R182Ext.fNatRed_zero),",
    "      (\"r2_sib_io\", ``R182Ext.fSibIO_zero),",
    "      (\"r2_sib_cross_io\", ``R182Ext.fCrossIO_zero),",
    "      (\"r2_ctor_io\", ``R182Ext.ctorIO_a)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "      throwError \"R182 FAIL [{tag}]: forged imported IR call accepted!\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    compileModSub tmpDir "R182SibBase" sibBaseSrc
    compileModSub tmpDir "R182Ext" pocBModSrc
    let f := tmpDir / "CheckR182.lean"
    IO.FS.writeFile f chkSrc
    runLeanSub tmpDir f

private def runR185GuardTests : MetaM Unit := do
  -- R185 R1+R2+hotfix: forged `_redArg`/`_boxed`/no-IR/`@[inline]`/`ctorIdx`/unsafe-Init/
  -- `sliceOrPanic`/`aI` pollution/`Nat.evil`/`Std.Data.Evil.bad!ₘ`/dead-`_closed_`/boxed-return
  -- + positive `reuse false`, `UsePolyCache`, `pruneLcnf` 1-hop `._closed_0`, boxed scalar return.
  let evilStdSrc := "namespace Std.Data.Evil\n" ++
    "def bad!ₘ (n : Nat) : Nat := if n == 0 then panic! \"evil\" else n\n" ++
    "theorem bad_ok : bad!ₘ 1 = 1 := rfl\nend Std.Data.Evil"
  let extSrc := String.intercalate "\n" [
    "import Lean", "namespace R185Ext",
    "@[noinline] def g (n : Nat) : Nat := n + 1",
    "@[inline] def gInl (x y : Nat) : Nat := x + y",
    "@[inline] def gInlU (x y : Nat) : Nat := x + y",
    "def decoyFold (xs : Array Nat) : Nat := xs.foldl (· + ·) 0",
    "def polyFold1 {α : Type} (xs : Array α) (f : Nat → α → Nat) : Nat :=",
    "  xs.foldlM (m := Id) (fun a x => pure (f a x)) 0",
    "def polyFold2 {α : Type} (xs : Array α) (f : Nat → α → Nat) : Nat :=",
    "  xs.foldlM (m := Id) (fun a x => pure (f a x)) 1",
    "structure R185Mach where (Addr : Type) (addrEq : Addr = UInt64) (tag : Nat := 0)",
    "def R185Mach.toAddr (m : R185Mach) (x : UInt64) : m.Addr := m.addrEq ▸ x",
    "@[inline] def R185Mach.toAddrBad (m : R185Mach) (x : UInt64) : m.Addr :=",
    "  m.addrEq ▸ (x + m.tag.toUInt64)",
    "def gConstPrune (_ : Type) (_ : Nat) : List Nat := [1, 2, 3]",
    "inductive MyEnumRet | a | b", "inductive MyEnumUnsafe | a | b",
    "section", "set_option compiler.extract_closed false", "set_option compiler.reuse false",
    "structure R185Box where (a : Nat) (b : Nat) (xs : List Nat)",
    "def r185Bump (x : R185Box) (n : Nat) : R185Box × Nat :=",
    "  ({ x with a := x.a + 1, xs := n :: x.xs }, x.a)", "end",
    "theorem r185Bump_ok : (r185Bump ⟨1, 2, []⟩ 7).2 = 1 := rfl",
    "theorem polyFold1_ok : polyFold1 #[1, 2] (· + ·) = 3 := rfl",
    "theorem polyFold2_ok : polyFold2 #[1, 2] (· + ·) = 4 := rfl",
    "theorem toAddr_ok : (⟨UInt64, rfl, 0⟩ : R185Mach).toAddr 42 = (42 : UInt64) := rfl",
    "theorem constPrune_ok : (gConstPrune Nat 0).length = 3 := rfl",
    "open Lean Elab Command Meta Compiler IR in", "run_cmd liftTermElabM do",
    "  modifyEnv fun e => LCNF.monoExt.modifyState e fun s =>",
    "    (s.erase ``gConstPrune).erase (``gConstPrune ++ `_redArg)",
    "  let natTy := mkConst ``Nat; let fn1 ← mkArrow natTy natTy; let fn2 ← mkArrow natTy fn1",
    "  let xs1 : Array IR.Param := #[⟨⟨1⟩, false, .object⟩]",
    "  let xs2 : Array IR.Param := #[⟨⟨1⟩, false, .object⟩, ⟨⟨2⟩, false, .object⟩]",
    "  let mkI k : IR.DeclInfo := { maxVar := k, maxJp := 0 }; let (m2, m3) := (mkI 2, mkI 3)",
    "  let ret999 (v : Nat) : IR.FnBody := .vdecl ⟨v⟩ .object (.lit (.num 999)) (.ret (.var ⟨v⟩))",
    "  let call1 (nm : Name) : IR.FnBody :=",
    "    .vdecl ⟨2⟩ .object (.fap nm #[.var ⟨1⟩]) (.ret (.var ⟨2⟩))",
    "  let call2 (nm : Name) : IR.FnBody :=",
    "    .vdecl ⟨3⟩ .object (.fap nm #[.var ⟨1⟩, .var ⟨2⟩]) (.ret (.var ⟨3⟩))",
    "  let addD (nm : Name) (ty val : Lean.Expr) : MetaM Unit := Lean.addDecl (.defnDecl {",
    "    name := nm, levelParams := [], type := ty, value := val,",
    "    hints := .regular 0, safety := .safe })",
    "  let idB := Lean.Expr.lam `n natTy (.bvar 0) .default",
    "  let app1 (c : Name) := Lean.Expr.lam `n natTy (.app (mkConst c) (.bvar 0)) .default",
    "  addD `R185Ext.fA2 fn1 (app1 ``g)",
    "  IR.addDecl (.fdecl (``g ++ `_redArg) xs1 .object (ret999 2) m2)",
    "  IR.addDecl (.fdecl `R185Ext.fA2 xs1 .object (call1 (``g ++ `_redArg)) m2)",
    "  addD `R185Ext.fNat2 fn2 (.lam `a natTy (.lam `b natTy",
    "    (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)) .default) .default)",
    "  IR.addDecl (.fdecl `Nat.add._redArg xs2 .object (ret999 3) m3)",
    "  IR.addDecl (.fdecl `R185Ext.fNat2 xs2 .object (call2 `Nat.add._redArg) m3)",
    "  IR.addDecl (.fdecl ``MyEnumRet.ctorIdx #[⟨⟨1⟩, true, .uint8⟩] .object (ret999 2) m2)",
    "  IR.addDecl (.fdecl ``MyEnumUnsafe.ctorIdx #[⟨⟨1⟩, true, .uint8⟩] .object",
    "    (call1 ``Lean.TSyntaxArray.mkImpl) m2)",
    "  for (nm, cal) in [(`R185Ext.fUnsafeInit, ``Lean.TSyntaxArray.mkImpl),",
    "      (`R185Ext.fSlicePanic, ``String.Pos.sliceOrPanic),",
    "      (`R185Ext.evilAI, ``Array.foldlMUnsafe),",
    "      (`R185Ext.evilAIPriv, ((Name.mkSimple \"_private\" ++ `Init.Data.Array.Basic).num 0)",
    "        ++ `Array.foldlMUnsafe.fold)] do",
    "    addD nm fn1 idB; IR.addDecl (.fdecl nm xs1 .object (call1 cal) m2)",
    "  for (gN, fN, sx, bd) in [(`R185Ext.gRed, `R185Ext.fGRed, `_redArg, ret999 2),",
    "      (`R185Ext.gRedU, `R185Ext.fGRedU, `_redArg, call1 ``Lean.TSyntaxArray.mkImpl),",
    "      (`R185Ext.gBox, `R185Ext.fGBox, `_boxed, ret999 2),",
    "      (`R185Ext.gBoxU, `R185Ext.fGBoxU, `_boxed, call1 ``Lean.TSyntaxArray.mkImpl)] do",
    "    addD gN fn1 idB; IR.addDecl (.fdecl (gN ++ sx) xs1 .object bd m2)",
    "    addD fN fn1 (app1 gN); IR.addDecl (.fdecl fN xs1 .object (call1 (gN ++ sx)) m2)",
    "  for (gN, fN, bd) in [(``gInl, `R185Ext.fInl1, ret999 2),",
    "      (``gInlU, `R185Ext.fInl2, call1 ``Lean.TSyntaxArray.mkImpl)] do",
    "    IR.addDecl (.fdecl (gN ++ `_redArg) xs1 .object bd m2)",
    "    addD fN fn1 (.lam `n natTy (mkApp2 (mkConst gN) (.bvar 0) (mkNatLit 0)) .default)",
    "    IR.addDecl (.fdecl fN xs1 .object (call1 (gN ++ `_redArg)) m2)",
    "  addD `R185Ext.gClBad fn1 (.lam `n natTy (mkNatLit 1) .default)",
    "  IR.addDecl (.fdecl `R185Ext.gClBad._redArg #[⟨⟨1⟩, false, .void⟩] .tobject (ret999 2) m2)",
    "  IR.addDecl (.fdecl `R185Ext.gClBad._closed_0 #[] .tobject (.vdecl ⟨1⟩ .tobject",
    "    (.fap `R185Ext.gClBad._redArg #[.erased]) (.ret (.var ⟨1⟩))) m2)",
    "  IR.addDecl (.fdecl `R185Ext.gClBad xs1 .tobject (.vdecl ⟨2⟩ .tobject (.fap",
    "    `R185Ext.gClBad._closed_0 #[]) (.vdecl ⟨3⟩ .tobject (.lit (.num 1)) (.ret (.var ⟨3⟩))))",
    "    m3)",
    "  addD `R185Ext.fClBad fn1 (app1 `R185Ext.gClBad)",
    "  IR.addDecl (.fdecl `R185Ext.fClBad xs1 .object (call1 `R185Ext.gClBad._redArg) m2)",
    "  IR.addDecl (.fdecl (``R185Mach.toAddrBad ++ `_redArg) #[⟨⟨1⟩, false, .uint64⟩] .uint64",
    "    (.vdecl ⟨2⟩ .uint64 (.lit (.num 999)) (.ret (.var ⟨2⟩))) m2)",
    "  addD `R185Ext.fBoxBad fn1 idB",
    "  IR.addDecl (.fdecl `R185Ext.fBoxBad xs1 .object",
    "    (call1 (``R185Mach.toAddrBad ++ `_redArg)) m2)",
    "  addD `R185Ext.fNatEvil fn1 idB; IR.addDecl (.fdecl `Nat.evil xs1 .object (ret999 2) m2)",
    "  IR.addDecl (.fdecl `R185Ext.fNatEvil xs1 .object (call1 `Nat.evil) m2)",
    "theorem fA2_zero : fA2 0 = 1 := rfl", "theorem fNat2_zero : fNat2 0 1 = 1 := rfl",
    "theorem ret_a : MyEnumRet.a.ctorIdx = 0 := rfl",
    "theorem unsafe_a : MyEnumUnsafe.a.ctorIdx = 0 := rfl",
    "theorem fUnsafeInit_zero : fUnsafeInit 0 = 0 := rfl",
    "theorem fSlicePanic_zero : fSlicePanic 0 = 0 := rfl",
    "theorem thm_gRed : fGRed 0 = 0 := rfl", "theorem thm_gRedU : fGRedU 0 = 0 := rfl",
    "theorem thm_gBox : fGBox 0 = 0 := rfl", "theorem thm_gBoxU : fGBoxU 0 = 0 := rfl",
    "theorem thm_fInl1 : fInl1 0 = 0 := rfl", "theorem thm_fInl2 : fInl2 0 = 0 := rfl",
    "theorem thm_evilAI : decoyFold #[1] + evilAI 0 = 1 := rfl",
    "theorem thm_evilAIPriv : decoyFold #[1] + evilAIPriv 0 = 1 := rfl",
    "theorem thm_fNatEvil : fNatEvil 0 = 0 := rfl", "theorem thm_fClBad : fClBad 0 = 1 := rfl",
    "theorem thm_fBoxBad : fBoxBad 0 = 0 := rfl", "end R185Ext"
  ]
  let chkSrc := String.intercalate "\n" [
    "import Lean", "import R185Ext", "import Std.Data.Evil", "import LeanQbe.T.Native.Std3Guard",
    "open Lean Elab Command Meta LeanQbe.T.Native.Std3Guard",
    "section", "set_option compiler.extract_closed false", "set_option compiler.reuse false",
    "structure LocBox where (a : Nat) (b : Nat) (xs : List Nat)",
    "def locBump (x : LocBox) (n : Nat) : LocBox × Nat :=",
    "  ({ x with a := x.a + 1, xs := n :: x.xs }, x.a)",
    "def locFold (xs : Array Nat) : Nat := xs.foldl (· + ·) 0", "end",
    "theorem locBump_ok : (locBump ⟨1, 2, []⟩ 7).2 = 1 := rfl",
    "#assert_std3 locBump_ok", "#assert_std3 R185Ext.r185Bump_ok",
    "#assert_std3 R185Ext.polyFold1_ok", "#assert_std3 R185Ext.polyFold2_ok",
    "#assert_std3 R185Ext.toAddr_ok", "#assert_std3 R185Ext.constPrune_ok",
    "run_cmd liftTermElabM do",
    "  for (tag, nm) in [(\"p0_1_a2\", ``R185Ext.fA2_zero), (\"p0_1_nat2\", ``R185Ext.fNat2_zero),",
    "      (\"p0_2_ret\", ``R185Ext.ret_a), (\"p0_2_unsafe\", ``R185Ext.unsafe_a),",
    "      (\"p0_2_unsafe_init\", ``R185Ext.fUnsafeInit_zero),",
    "      (\"p0_2_slice_panic\", ``R185Ext.fSlicePanic_zero),",
    "      (\"r2_gRed\", ``R185Ext.thm_gRed), (\"r2_gRedU\", ``R185Ext.thm_gRedU),",
    "      (\"r2_gBox\", ``R185Ext.thm_gBox), (\"r2_gBoxU\", ``R185Ext.thm_gBoxU),",
    "      (\"r2_fInl1\", ``R185Ext.thm_fInl1), (\"r2_fInl2\", ``R185Ext.thm_fInl2),",
    "      (\"r2_evilAI\", ``R185Ext.thm_evilAI), (\"r2_evilAIPriv\", ``R185Ext.thm_evilAIPriv),",
    "      (\"r2_fNatEvil\", ``R185Ext.thm_fNatEvil), (\"r2_fClBad\", ``R185Ext.thm_fClBad),",
    "      (\"r2_fBoxBad\", ``R185Ext.thm_fBoxBad)] do",
    "    let r ← auditDeclStd3 nm",
    "    unless !r.isOk && r.csimpDecls.any (·.2.2 == `ir_baked_override) do",
    "      throwError \"R185 FAIL [{tag}]: bypass accepted (isOk={r.isOk}, cs={r.csimpDecls})!\"",
    "  let rStd ← auditDeclStd3 ``Std.Data.Evil.bad_ok",
    "  unless !rStd.isOk do throwError \"R185 FAIL [r2_std_evil]: Std.Data.Evil.bad!ₘ accepted!\"",
    "  -- `importStamp?` aux-override invalidation on warmed `impCache`/`Std3Session`",
    "  let (thm, fn) := (``R185Ext.r185Bump_ok, ``R185Ext.r185Bump)",
    "  let ty ← inferType (mkConst thm)",
    "  unless ((← getEnv).getModuleIdxFor? fn).isSome &&",
    "      ((← getEnv).getModuleIdxFor? (fn ++ `_redArg)).isNone &&",
    "      (← importStamp? (← getEnv)).isSome do",
    "    throwError \"R185 FAIL [imp_aux_pre]: unexpected module/stamp state\"",
    "  let sess ← ensureStd3ClosedOfTypeIn default (mkConst thm) ty; checkDeclStd3 thm",
    "  let chkInv (tag : String) : MetaM Unit := do",
    "    unless (← importStamp? (← getEnv)).isNone do",
    "      throwError \"R185 FAIL [{tag}]: importStamp? stayed some!\"",
    "    let r1 ← try checkDeclStd3 thm; pure false catch _ => pure true",
    "    let r2 ← try",
    "      discard <| ensureStd3ClosedOfTypeIn sess (mkConst thm) ty; pure false",
    "    catch _ => pure true",
    "    unless r1 && r2 do throwError \"R185 FAIL [{tag}]: stale cache accepted ({r1},{r2})!\"",
    "  withoutModifyingEnv do",
    "    IR.addDecl (.extern (fn ++ `_redArg) #[] .object",
    "      { entries := [ExternEntry.standard `all \"evil_ir_aux\"] })",
    "    chkInv \"imp_aux_ir_redarg\"",
    "  let aux := fn ++ `_cstage1",
    "  let some d0 := Compiler.LCNF.getDeclCore? (← getEnv) Compiler.LCNF.baseExt ``locBump",
    "    | throwError \"R185 FAIL [imp_aux_setup]: missing baseExt locBump\"",
    "  let some s0 := Compiler.LCNF.getSigCore? (← getEnv) Compiler.LCNF.impureSigExt ``locBump",
    "    | throwError \"R185 FAIL [imp_aux_setup]: missing impureSigExt locBump\"",
    "  let (fp, fs) := ({ d0 with name := aux }, { s0 with name := aux })",
    "  withoutModifyingEnv do",
    "    modifyEnv (Compiler.LCNF.baseExt.addEntry · fp)",
    "    chkInv \"imp_aux_bExt\"",
    "  withoutModifyingEnv do",
    "    modifyEnv (Compiler.LCNF.monoExt.addEntry · fp)",
    "    chkInv \"imp_aux_mExt\"",
    "  withoutModifyingEnv do",
    "    modifyEnv (Compiler.LCNF.impureSigExt.addEntry · fs)",
    "    chkInv \"imp_aux_sExt\"",
    "  withoutModifyingEnv do",
    "    let pAux := ((Name.mkSimple \"_private\" ++ `R185Ext).num 0) ++ `R185Ext.fakePriv._redArg",
    "    IR.addDecl (.extern pAux #[] .object",
    "      { entries := [ExternEntry.standard `all \"evil_p\"] })",
    "    unless (← importStamp? (← getEnv)).isNone do",
    "      throwError \"R185 FAIL [imp_aux_priv]: cross-module priv aux kept stamp!\""
  ]
  IO.FS.withTempDir fun tmpDir => do
    let lib ← Lean.getLibDir (← Lean.findSysroot)
    let _ ← LeanQbeTest.T.Common.ProcessUtil.runCmdChecked "sh" #["-c",
      s!"mkdir -p '{tmpDir}/Std/Data' && ln -s '{lib}'/Std.* '{tmpDir}/' && " ++
      s!"for p in '{lib}'/Std/*; do [ \"$(basename \"$p\")\" != Data ] && " ++
      s!"ln -s \"$p\" '{tmpDir}/Std/'; done && ln -s '{lib}'/Std/Data/* '{tmpDir}/Std/Data/'"]
    compileModSub tmpDir "Std.Data.Evil" evilStdSrc; compileModSub tmpDir "R185Ext" extSrc
    let f := tmpDir / "CheckR185.lean"; IO.FS.writeFile f chkSrc; runLeanSub tmpDir f

private def runAllP0GuardTests : MetaM Unit := do
  -- S1-01: module-stub opacity bypass (IO.println, IO.Process.run, Std.Mutex.new)
  for (tag, nm) in [("s1_01_io_println", ``IO.println),
      ("s1_01_io_process_run", ``IO.Process.run)] do
    expectReject tag (← auditDeclStd3 nm) (·.opaqueOrStubDecls.contains nm)
  expectReject "s1_01_std_mutex_new" (← auditDeclStd3 ``Std.Mutex.new) fun r =>
    !r.opaqueOrStubDecls.isEmpty && r.externDecls.contains ``Std.BaseMutex.new
  -- S1-02: `partial def` & `partial_fixpoint` bypass
  expectReject "s1_02_partial_def" (← auditDeclStd3 ``sneakPartial)
    (·.opaqueOrStubDecls.contains ``sneakPartial)
  expectReject "s1_02_partial_fixpoint" (← auditDeclStd3 ``sneakPartialFixpoint)
    (·.opaqueOrStubDecls.contains ``Lean.Order.fix)
  -- S1-03: `@[csimp]` split-brain bypass (sorryAx equality + @[extern] target)
  withoutModifyingEnv do
    withOptions (fun o => o.setBool (Name.mkStr2 "warn" ("sor" ++ "ry")) false) do
      let (natTy, myPure) := (Expr.const ``Nat [], `SoundP0Test.MyPure)
      let (myEvil, csimpThm, usesPure) :=
        (`SoundP0Test.MyEvilExtern, `SoundP0Test.MyPureEqEvil, `SoundP0Test.UsesMyPure)
      Lean.addDecl (.defnDecl ⟨⟨myPure, [], natTy⟩, mkNatLit 1, .regular 0, .safe, [myPure]⟩)
      Lean.addDecl (.defnDecl ⟨⟨myEvil, [], natTy⟩, mkNatLit 2, .regular 0, .safe, [myEvil]⟩)
      let extData : ExternAttrData := { entries := [ExternEntry.standard `all "evil_csimp_c"] }
      setEnv (← ofExcept (externAttr.setParam (← getEnv) myEvil extData))
      let eqTy ← mkEq (Expr.const myPure []) (Expr.const myEvil [])
      let sorryNm := Name.mkSimple "sorryAx"
      let sorryPrf := mkApp2 (Expr.const sorryNm [Level.zero]) eqTy (Expr.const ``Bool.false [])
      Lean.addDecl (.thmDecl ⟨⟨csimpThm, [], eqTy⟩, sorryPrf, [csimpThm]⟩)
      Lean.Compiler.CSimp.add csimpThm .global
      let eqOne ← mkEq (Expr.const myPure []) (mkNatLit 1)
      let rflOne := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) natTy (mkNatLit 1)
      Lean.addDecl (.thmDecl ⟨⟨usesPure, [], eqOne⟩, rflOne, [usesPure]⟩)
      expectReject "s1_03_csimp_split_brain" (← auditDeclStd3 usesPure) fun r =>
        r.csimpDecls.contains (myPure, myEvil, csimpThm) && r.externDecls.contains myEvil &&
        r.disallowedAxioms.contains sorryNm

  -- S1-10: `meta def` bypass (pure & IO)
  expectReject "s1_10_meta_pure" (← auditDeclStd3 ``evilMetaPure)
    (·.metaDecls.contains ``evilMetaPure)
  expectReject "s1_10_meta_io" (← auditDeclStd3 ``evilMetaIO) (·.metaDecls.contains ``evilMetaIO)
  -- S1-11: unbound universe `Level.param` in proof term & expected type
  expectReject "s1_11_free_level_param_term"
    (← auditExprStd3 (Expr.const ``List.nil [Level.param `evilFreeUniv])) (·.hasLevelParam)
  expectReject "s1_11_free_level_param_expected_ty"
    (← auditExprStd3 (Expr.const ``Nat []) (some (Expr.sort (.succ (Level.param `evilFreeTyUniv)))))
    (·.hasLevelParam)
  checkDeclStd3 ``List.length_append
  -- S1-14: impure `Init` declarations & `Init.*` name-prefix spoofing
  for (tag, nm) in [("s1_14_dbgTrace", ``dbgTrace), ("s1_14_dbgSleep", ``dbgSleep),
      ("s1_14_dbgStackTrace", ``dbgStackTrace),
      ("s1_14_shareCommon", ``ShareCommon.State.shareCommon),
      ("s1_14_withIsExclusive", ``withIsExclusive)] do
    expectReject tag (← auditDeclStd3 nm) (!·.isOk)
  withoutModifyingEnv do
    let spoofed := `Init.EvilSpoof.cFn
    Lean.addDecl (.defnDecl ⟨⟨spoofed, [], Expr.const ``Nat []⟩, mkNatLit 0, .regular 0, .safe,
      [spoofed]⟩)
    setEnv (← ofExcept (externAttr.setParam (← getEnv) spoofed
      { entries := [ExternEntry.standard `all "spoofed_init"] }))
    expectReject "s1_14_init_prefix_spoof" (← auditDeclStd3 spoofed)
      (·.externDecls.contains spoofed)
  -- S1-15: `Std3Session` staleness guard invalidates cache after env mutation
  withoutModifyingEnv do
    let (cleanNm, natTy) := (`SoundP0Test.CleanThenMutated, Expr.const ``Nat [])
    Lean.addDecl (.defnDecl ⟨⟨cleanNm, [], natTy⟩, mkNatLit 7, .regular 0, .safe, [cleanNm]⟩)
    let sess ← ensureStd3ClosedOfTypeIn default (Expr.const cleanNm []) natTy
    checkDeclStd3 cleanNm
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "mutated_after_sess"] }
    setEnv (← ofExcept (externAttr.setParam (← getEnv) cleanNm extData))
    let mutatedRejected ← try
      discard <| ensureStd3ClosedOfTypeIn sess (Expr.const cleanNm []) natTy; pure false
    catch _ => pure true
    unless mutatedRejected do
      throwError "SoundnessP0TcbGuardTest FAIL [s1_15_session_staleness]: stale session accepted!"
    let declCacheRejected ← try checkDeclStd3 cleanNm; pure false catch _ => pure true
    unless declCacheRejected do
      throwError "SoundnessP0TcbGuardTest FAIL [s1_15_decl_cache_staleness]: stale cache accepted!"

  -- S1-09 & S4-05: `unitConst?` must NOT strip application args (`getAppFn` spoofing)
  let env ← getEnv
  unless unitConst? env (mkApp (mkConst ``paramUnit) (mkConst ``Bool.true)) == none &&
      unitConst? env (mkApp (mkConst ``paramUnit) (mkConst ``Bool.false)) == none do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_09_param_unit]: unitConst? stripped args!"
  let wrappedId := mkApp2 (mkConst ``id [Level.one]) (mkConst ``QbeUnit)
    (mkConst ``LeanQbe.T.Examples.Native.Collatz.collatzUnit)
  unless unitConst? env wrappedId != some ``id &&
      unitConst? env (mkConst ``LeanQbe.T.Examples.Native.Collatz.collatzUnit) ==
        some ``LeanQbe.T.Examples.Native.Collatz.collatzUnit do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_09_id_wrap_or_pos]: unitConst? mismatch!"

  -- B-10 sealed `.interp` hook regression: `ExecMechanism` exposes only `{native, interp, kernel}`
  match env.find? ``ExecMechanism with
  | some (.inductInfo ii) =>
    unless ii.ctors == [``ExecMechanism.native, ``ExecMechanism.interp, ``ExecMechanism.kernel] do
      throwError "SoundnessP0TcbGuardTest FAIL [b10_ctors]: got {ii.ctors}"
  | _ => throwError "SoundnessP0TcbGuardTest FAIL [b10_ctors]: missing ExecMechanism"
  for fnNm in [
      Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("set" ++ "Interp" ++ "Hook"),
      Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("interp" ++ "Hook" ++ "Ref"),
      Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("Interp" ++ "Hook"),
      Name.mkSimple "LeanQbe" |>.str "T" |>.str "Native" |>.str ("try" ++ "Interp" ++ "Hook"),
      Name.mkSimple "LeanQbe" |>.str "T" |>.str "Native" |>.str ("Interp" ++ "HookFn")] do
    if env.contains fnNm then
      throwError "SoundnessP0TcbGuardTest FAIL [b10_sealed]: unexpected declaration {fnNm}"

  runW2P1GuardTests; runR104GuardTests; runR146OpaqueUnresolvedGuardTests
  runLocalCachePoisonGuardTests; runR157UnsafeRecGuardTests; runR157Round2GuardTests
  runR157Round3GuardTests; runR157Round4GuardTests; runR157HotfixGuardTests
  runR182GuardTests; runR185GuardTests
  logInfo "SoundnessP0TcbGuardTest: ALL P0 TCB guard negative & positive regressions PASS"

#eval show CommandElabM Unit from liftTermElabM runAllP0GuardTests

end

end LeanQbeTest.T.SoundnessP0TcbGuardTest
