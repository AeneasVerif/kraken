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
   verifies `unit ≡ mkConst uc` and ABI output shapes in `tryInterpHook`, and tags hook hits with
   distinct `ExecMechanism.interpHook` provenance.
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
error: std3 guard failed for declaration `Std.Mutex.new` (14 violation(s)):
  - partial / opaque / unexposed declaration in transitive closure: Std.Mutex.new
  - partial / opaque / unexposed declaration in transitive closure: Std.BaseMutex
  - partial / opaque / unexposed declaration in transitive closure: IO.Ref
  - partial / opaque / unexposed declaration in transitive closure: IO.RealWorld
  - partial / opaque / unexposed declaration in transitive closure: IO.RealWorld.nonemptyType
  - partial / opaque / unexposed declaration in transitive closure: ST.Ref
  - partial / opaque / unexposed declaration in transitive closure: ST.Ref.mk
  - partial / opaque / unexposed declaration in transitive closure: ST.RefPointed
  - partial / opaque / unexposed declaration in transitive closure: BaseIO
  - partial / opaque / unexposed declaration in transitive closure: ST
  - partial / opaque / unexposed declaration in transitive closure: ST.Out
  - partial / opaque / unexposed declaration in transitive closure: ST.Out.mk
  - partial / opaque / unexposed declaration in transitive closure: ST.Internal.Void
  - partial / opaque / unexposed declaration in transitive closure: ST.Internal.Void.nonemptyType
-/
#guard_msgs in
#assert_std3 Std.Mutex.new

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
  fail_if_success assert_std3 sneakPartial
  fail_if_success assert_std3 sneakPartialFixpoint
  fail_if_success assert_std3 dbgTrace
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

private def runAllP0GuardTests : MetaM Unit := do
  -- S1-01: module-stub opacity bypass (IO.println, IO.Process.run, Std.Mutex.new)
  for (tag, nm) in [
      ("s1_01_io_println", ``IO.println),
      ("s1_01_io_process_run", ``IO.Process.run),
      ("s1_01_std_mutex_new", ``Std.Mutex.new)] do
    let rep ← auditDeclStd3 nm
    expectReject tag rep fun r => r.opaqueOrStubDecls.contains nm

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
    let extData : ExternAttrData := { entries := [ExternEntry.standard `all "mutated_after_sess"] }
    setEnv (← ofExcept (externAttr.setParam (← getEnv) cleanNm extData))
    let mutatedRejected ← try
        let _ ← ensureStd3ClosedOfTypeIn sess (Expr.const cleanNm []) natTy
        pure false
      catch _ => pure true
    unless mutatedRejected do
      throwError "SoundnessP0TcbGuardTest FAIL [s1_15_session_staleness]: stale session accepted!"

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

  -- S1-09 & S4-05 & S6-05: `tryInterpHook` verifies `unit ≡ mkConst uc`, validates output shapes,
  -- and returns distinct `ExecMechanism.interpHook` provenance
  let envPriv := env.setExporting false
  let colU := mkConst ``LeanQbe.T.Examples.Native.Collatz.collatzUnit
  let dummyAbi : NativeAbi := ⟨#[], #[8], #[(0, 8)]⟩
  let emptyAbi : NativeAbi := ⟨#[], #[], #[]⟩
  -- Spoofed `uc` with non-defeq `unit` (`uFalse` vs `collatzUnit`) must NOT match fast path
  let seenUcRef ← IO.mkRef (none : Option (Name × Nat))
  let probeHook : InterpHookFn := fun uc n _ _ _ => do
    seenUcRef.set (some (uc, n))
    return none
  let _ ← tryInterpHook (some probeHook) envPriv uFalse ``paramUnit (mkNatLit 12345)
    "collatz_check" emptyAbi #[]
  match ← seenUcRef.get with
  | some (ucGot, nGot) =>
    unless ucGot == .anonymous && nGot == 12345 do
      throwError "SoundnessP0TcbGuardTest FAIL [s4_05_spoofed_uc]: got ({ucGot}, {nGot})"
  | none => throwError "SoundnessP0TcbGuardTest FAIL [s4_05_spoofed_uc]: hook not called"

  -- Bad output count (`#[]` vs `abi.outs.size = 1`) must fail closed
  let badCountHook : InterpHookFn := fun _ _ _ _ _ => pure (some (1, #[]))
  let badCountRejected ← try
      let _ ← tryInterpHook (some badCountHook) envPriv colU
        ``LeanQbe.T.Examples.Native.Collatz.collatzUnit (mkNatLit 0) "collatz_check" dummyAbi #[]
      pure false
    catch _ => pure true
  unless badCountRejected do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_04_bad_out_count]: wrong output count accepted!"

  -- Bad output byte length (`3` bytes vs `8` bytes) must fail closed
  let badLenHook : InterpHookFn := fun _ _ _ _ _ => pure (some (1, #[⟨#[1, 2, 3]⟩]))
  let badLenRejected ← try
      let _ ← tryInterpHook (some badLenHook) envPriv colU
        ``LeanQbe.T.Examples.Native.Collatz.collatzUnit (mkNatLit 0) "collatz_check" dummyAbi #[]
      pure false
    catch _ => pure true
  unless badLenRejected do
    throwError "SoundnessP0TcbGuardTest FAIL [s1_04_bad_out_len]: wrong output length accepted!"

  -- Valid hook hit must report `ExecMechanism.interpHook` (distinct from `.interp`)
  let okHook : InterpHookFn := fun _ _ _ _ _ => pure (some (1, #[]))
  match ← tryInterpHook (some okHook) envPriv colU
      ``LeanQbe.T.Examples.Native.Collatz.collatzUnit (mkNatLit 0) "collatz_check" emptyAbi #[] with
  | .inl res =>
    unless res.mechanism == .interpHook && res.rc == 1 do
      throwError "SoundnessP0TcbGuardTest FAIL [s6_05_mech]: got {repr res.mechanism}"
  | .inr _ =>
    throwError "SoundnessP0TcbGuardTest FAIL [s6_05_mech]: expected hook hit"

  logInfo "SoundnessP0TcbGuardTest: ALL P0 TCB guard negative & positive regressions PASS"

#eval show CommandElabM Unit from liftTermElabM runAllP0GuardTests

end

end LeanQbeTest.T.SoundnessP0TcbGuardTest
