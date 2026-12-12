module

import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.InterpCodec
import LeanQbe.T.Native.Spec
import LeanQbe.T.Native.Std3Guard
import Std.Sync.Mutex
meta import Lean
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
  let leanBin := (← IO.getEnv "LEAN").getD ((← Lean.findSysroot) / "bin" / "lean").toString
  let curSp ← Lean.searchPathRef.get
  let runLean (dir : System.FilePath) (leanF : System.FilePath) : IO Unit := do
    let pathStr := System.SearchPath.toString (dir :: curSp)
    let out ← IO.Process.output {
      cmd := leanBin
      args := #["-R", dir.toString, leanF.toString]
      env := #[("LEAN_PATH", some pathStr)]
    }
    if out.exitCode != 0 then
      throw <| IO.userError s!"W2-P1 run `{leanF}` failed:\n{out.stdout}\n{out.stderr}"
  let compileMod (dir : System.FilePath) (modNm src : String) : IO Unit := do
    let leanF := dir / s!"{modNm}.lean"
    let oleanF := dir / s!"{modNm}.olean"
    IO.FS.writeFile leanF src
    let pathStr := System.SearchPath.toString (dir :: curSp)
    let out ← IO.Process.output {
      cmd := leanBin
      args := #["-R", dir.toString, "-o", oleanF.toString, leanF.toString]
      env := #[("LEAN_PATH", some pathStr)]
    }
    if out.exitCode != 0 then
      throw <| IO.userError s!"W2-P1 compile `{modNm}` failed:\n{out.stdout}\n{out.stderr}"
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
  let colAuditSrc := String.intercalate "\n" [
    "module",
    "import WrapA",
    "import WrapB",
    "import LeanQbe.T.Native.Std3Guard",
    "meta import Lean",
    "meta import WrapA",
    "meta import WrapB",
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
    "  unless stA.isSome && stB.isSome && stA != stB do",
    "    throwError \"R103 P0-1 FAIL: importStamp? did not advance envGen on priv replacement\"",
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

private def runAllP0GuardTests : MetaM Unit := do
  -- S1-01: module-stub opacity bypass (IO.println, IO.Process.run, Std.Mutex.new)
  for (tag, nm) in [
      ("s1_01_io_println", ``IO.println),
      ("s1_01_io_process_run", ``IO.Process.run)] do
    let rep ← auditDeclStd3 nm
    expectReject tag rep fun r => r.opaqueOrStubDecls.contains nm
  let repMutex ← auditDeclStd3 ``Std.Mutex.new
  expectReject "s1_01_std_mutex_new" repMutex fun r =>
    !r.opaqueOrStubDecls.isEmpty && r.externDecls.contains ``Std.BaseMutex.new

  -- S1-02: `partial def` & `partial_fixpoint` bypass
  let repPartial ← auditDeclStd3 ``sneakPartial
  expectReject "s1_02_partial_def" repPartial fun r =>
    r.opaqueOrStubDecls.contains ``sneakPartial
  let repPF ← auditDeclStd3 ``sneakPartialFixpoint
  expectReject "s1_02_partial_fixpoint" repPF fun r =>
    r.opaqueOrStubDecls.contains ``Lean.Order.fix

  -- S1-03: `@[csimp]` split-brain bypass (sorryAx equality + @[extern] target)
  withoutModifyingEnv do
    let warnOpt := Name.mkStr2 "warn" ("sor" ++ "ry")
    withOptions (fun o => o.setBool warnOpt false) do
      let natTy := Expr.const ``Nat []
      let myPure := `SoundP0Test.MyPure
      let myEvil := `SoundP0Test.MyEvilExtern
      let csimpThm := `SoundP0Test.MyPureEqEvil
      let usesPure := `SoundP0Test.UsesMyPure
      Lean.addDecl (.defnDecl {
        name := myPure, levelParams := [], type := natTy,
        value := mkNatLit 1, hints := .regular 0, safety := .safe
      })
      Lean.addDecl (.defnDecl {
        name := myEvil, levelParams := [], type := natTy,
        value := mkNatLit 2, hints := .regular 0, safety := .safe
      })
      let extData : ExternAttrData := { entries := [ExternEntry.standard `all "evil_csimp_c"] }
      setEnv (← ofExcept (externAttr.setParam (← getEnv) myEvil extData))
      let eqTy ← mkEq (Expr.const myPure []) (Expr.const myEvil [])
      let sorryNm := Name.mkSimple "sorryAx"
      let sorryPrf := mkApp2 (Expr.const sorryNm [Level.zero]) eqTy (Expr.const ``Bool.false [])
      Lean.addDecl (.thmDecl {
        name := csimpThm, levelParams := [], type := eqTy, value := sorryPrf
      })
      Lean.Compiler.CSimp.add csimpThm .global
      let eqOne ← mkEq (Expr.const myPure []) (mkNatLit 1)
      let rflOne := mkApp2 (Expr.const ``Eq.refl [Level.succ Level.zero]) natTy (mkNatLit 1)
      Lean.addDecl (.thmDecl {
        name := usesPure, levelParams := [], type := eqOne, value := rflOne
      })
      let repCsimp ← auditDeclStd3 usesPure
      expectReject "s1_03_csimp_split_brain" repCsimp fun r =>
        r.csimpDecls.contains (myPure, myEvil, csimpThm) &&
        r.externDecls.contains myEvil &&
        r.disallowedAxioms.contains sorryNm

  -- S1-10: `meta def` bypass (pure & IO)
  let repMetaPure ← auditDeclStd3 ``evilMetaPure
  expectReject "s1_10_meta_pure" repMetaPure fun r => r.metaDecls.contains ``evilMetaPure
  let repMetaIO ← auditDeclStd3 ``evilMetaIO
  expectReject "s1_10_meta_io" repMetaIO fun r => r.metaDecls.contains ``evilMetaIO

  -- S1-11: unbound universe `Level.param` in proof term & expected type
  let freeLvlExpr := Expr.const ``List.nil [Level.param `evilFreeUniv]
  let repLvl1 ← auditExprStd3 freeLvlExpr
  expectReject "s1_11_free_level_param_term" repLvl1 fun r => r.hasLevelParam
  let freeLvlTy := Expr.sort (.succ (Level.param `evilFreeTyUniv))
  let repLvl2 ← auditExprStd3 (Expr.const ``Nat []) (some freeLvlTy)
  expectReject "s1_11_free_level_param_expected_ty" repLvl2 fun r => r.hasLevelParam
  -- Positive check: polymorphic declaration whose `u` IS in `ci.levelParams` still passes
  checkDeclStd3 ``List.length_append

  -- S1-14: impure `Init` declarations & `Init.*` name-prefix spoofing
  for (tag, nm) in [
      ("s1_14_dbgTrace", ``dbgTrace),
      ("s1_14_dbgSleep", ``dbgSleep),
      ("s1_14_dbgStackTrace", ``dbgStackTrace),
      ("s1_14_shareCommon", ``ShareCommon.State.shareCommon),
      ("s1_14_withIsExclusive", ``withIsExclusive)] do
    let rep ← auditDeclStd3 nm
    expectReject tag rep fun r => !r.isOk
  withoutModifyingEnv do
    let spoofed := `Init.EvilSpoof.cFn
    Lean.addDecl (.defnDecl {
      name := spoofed, levelParams := [], type := Expr.const ``Nat [],
      value := mkNatLit 0, hints := .regular 0, safety := .safe
    })
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "spoofed_init"] }
    setEnv (← ofExcept (externAttr.setParam (← getEnv) spoofed extData))
    let repSpoof ← auditDeclStd3 spoofed
    expectReject "s1_14_init_prefix_spoof" repSpoof fun r => r.externDecls.contains spoofed

  -- S1-15: `Std3Session` staleness guard invalidates cache after env mutation
  withoutModifyingEnv do
    let cleanNm := `SoundP0Test.CleanThenMutated
    let natTy := Expr.const ``Nat []
    Lean.addDecl (.defnDecl {
      name := cleanNm, levelParams := [], type := natTy,
      value := mkNatLit 7, hints := .regular 0, safety := .safe
    })
    let sess ← ensureStd3ClosedOfTypeIn default (Expr.const cleanNm []) natTy
    checkDeclStd3 cleanNm
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "mutated_after_sess"] }
    setEnv (← ofExcept (externAttr.setParam (← getEnv) cleanNm extData))
    let mutatedRejected ← try
        let _ ← ensureStd3ClosedOfTypeIn sess (Expr.const cleanNm []) natTy
        pure false
      catch _ => pure true
    unless mutatedRejected do
      throwError "SoundnessP0TcbGuardTest FAIL [s1_15_session_staleness]: stale session accepted!"
    let declCacheRejected ← try
        checkDeclStd3 cleanNm
        pure false
      catch _ => pure true
    unless declCacheRejected do
      throwError "SoundnessP0TcbGuardTest FAIL [s1_15_decl_cache_staleness]: stale cache accepted!"

  -- S1-09 & S4-05: `unitConst?` must NOT strip application args (`getAppFn` spoofing)
  let env ← getEnv
  let uTrue := mkApp (mkConst ``paramUnit) (mkConst ``Bool.true)
  let uFalse := mkApp (mkConst ``paramUnit) (mkConst ``Bool.false)
  unless unitConst? env uTrue == none && unitConst? env uFalse == none do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_09_param_unit]: unitConst? stripped args!"
  let wrappedId := mkApp2 (mkConst ``id [Level.one]) (mkConst ``QbeUnit)
    (mkConst ``LeanQbe.T.Examples.Native.Collatz.collatzUnit)
  unless unitConst? env wrappedId != some ``id do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_09_id_wrap]: unitConst? returned `id`!"
  unless unitConst? env (mkConst ``LeanQbe.T.Examples.Native.Collatz.collatzUnit) ==
      some ``LeanQbe.T.Examples.Native.Collatz.collatzUnit do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_09_positive]: bare collatzUnit lost!"

  -- B-10 sealed `.interp` hook regression: `ExecMechanism` exposes only `{native, interp, kernel}`
  -- and no hook registration / bypass declarations exist in `ExecConfig`.
  match env.find? ``ExecMechanism with
  | some (.inductInfo ii) =>
    let expected := [``ExecMechanism.native, ``ExecMechanism.interp, ``ExecMechanism.kernel]
    unless ii.ctors == expected do
      throwError "SoundnessP0TcbGuardTest FAIL [b10_ctors]: got {ii.ctors}"
  | _ => throwError "SoundnessP0TcbGuardTest FAIL [b10_ctors]: missing ExecMechanism"
  let forbiddenHookNames : List Name := [
    Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("set" ++ "Interp" ++ "Hook"),
    Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("interp" ++ "Hook" ++ "Ref"),
    Name.mkSimple "LeanQbe" |>.str "Attest" |>.str ("Interp" ++ "Hook"),
    Name.mkSimple "LeanQbe" |>.str "T" |>.str "Native" |>.str ("try" ++ "Interp" ++ "Hook"),
    Name.mkSimple "LeanQbe" |>.str "T" |>.str "Native" |>.str ("Interp" ++ "HookFn")
  ]
  for fnNm in forbiddenHookNames do
    if env.contains fnNm then
      throwError "SoundnessP0TcbGuardTest FAIL [b10_sealed]: unexpected declaration {fnNm}"

  runW2P1GuardTests
  logInfo "SoundnessP0TcbGuardTest: ALL P0 TCB guard negative & positive regressions PASS"

#eval show CommandElabM Unit from liftTermElabM runAllP0GuardTests

end

end LeanQbeTest.T.SoundnessP0TcbGuardTest
