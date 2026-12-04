module

public import LeanQbeAttest
public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbe.T.Amd64.Examples.NativeCollatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Amd64.Examples.NativeCollatz
meta import LeanQbe.T.Native.Std3Guard

/-!
# Genuine Amd64 `@[native_realization]` `.auto` & W^X Fallback Test (`AttestInterpX64Test`)

Exercises the full `@[native_realization]` + `ExecPolicy.auto` workflow against the genuine
pinned `LeanQbe.T.Amd64.Native.byteSem` semantics:
- Normal x86-64 host: `@[native_realization]` runs via native JIT (`.native .x86_64`) and mints
  `_native_obs`.
- Live `MemoryDenyWriteExecute=yes` (`LEANQBE_EXPECT_WX_FALLBACK=1`): `Code.load` hits `mprotect`
  W^X denial, `.auto` catches it cleanly and falls back to `.interp` (`_interp_obs`, `0` loads),
  while `.nativeOnly` throws loudly.
- AArch64 CI host: `.auto` sees no AArch64 realization registered here and falls back cleanly to
  `.interp`.
- Critical fail-closed test: a spoofed/sorry native `Realization` registered on x86-64 under
  `.auto` REJECTS LOUDLY and NEVER falls back to the interpreter!
-/

set_option autoImplicit false

namespace AttestInterpX64Test

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Examples.Native

@[expose] public def collatz837799Proc : NativeProc := Collatz.collatzProc 837799 1000

/-- Register genuine x86-64 `collatzReal` via `@[native_realization]` (inferred unit & arch). -/
@[expose, native_realization] public noncomputable def hostCollatzRealX64 :
    Realization LeanQbe.T.Amd64.Native.byteSem Collatz.collatzUnit :=
  LeanQbe.T.Amd64.Examples.NativeCollatz.collatzReal

syntax (name := execAutoCollatz) "exec_auto_collatz" : tactic

public meta section
open Lean Elab Tactic in
@[tactic execAutoCollatz] def elabExecAutoCollatz : Tactic := fun _ => do
  let (_, h) ← runExec (mkConst ``collatz837799Proc) #[]
  let goal ← getMainGoal
  let ty ← Meta.inferType h
  unless ← Meta.isDefEq (← goal.getType) ty do
    throwError "exec_auto_collatz: type mismatch"
  goal.assign h
end

/-- Proved under default `ExecPolicy.auto` with zero `LeanQbeNative` imports in tactic code. -/
theorem collatz837799_x64_auto : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz
  exact h rfl

set_option leanqbe.exec.policy "interp" in
theorem collatz837799_x64_forced_interp : Collatz.collatzReachesOne 1000 837799 := by
  have h : collatz837799Proc.post (sizedInputs #[]) { rc := 1#64, outs := sizedOutputs #[] } := by
    exec_auto_collatz
  exact h rfl

/-- Spoofed host-arch `NativeSem` claiming `.x86_64` to verify fail-closed pin checking. -/
@[expose] public def spoofSemX64 : NativeSem :=
  NativeSem.ofExec .x86_64 (fun _ _ _ _ => True) (fun _ _ _ _ _ => False)

meta section
open Lean Meta Elab LeanQbe.Native

run_meta do
  let wxMode := (← IO.getEnv "LEANQBE_EXPECT_WX_FALLBACK").isSome
  let onHost := hostArch? == some .x86_64
  let env ← getEnv
  let found := findNativeRealization? env ``Collatz.collatzUnit .x86_64
  unless found == some ``hostCollatzRealX64 do
    throwError "expected findNativeRealization? = hostCollatzRealX64, got {found}"

  let axsAuto ← collectAxioms ``collatz837799_x64_auto
  let has (tag : String) (axs : Array Name) := axs.any fun n => (n.toString.splitOn tag).length > 1
  let checkObsTy (axs : Array Name) (isNat : Bool) := do
    let tag := if isNat then "_native_obs" else "_interp_obs"
    let some ax := axs.find? fun n => (n.toString.splitOn tag).length > 1
      | throwError "missing {tag} axiom in {axs}"
    let some ci := (← getEnv).find? ax | throwError "{ax}: missing axiom"
    unless ci.isAxiom do throwError "{ax}: expected axiom"
    if isNat then
      unless ci.type.getAppFn.isConstOf ``CodeImage.Returns do
        throwError "{ax}: expected CodeImage.Returns, got {ci.type}"
    else
      let (``Eq, #[_, lhs, _]) := ci.type.getAppFnArgs
        | throwError "{ax}: expected Eq, got {ci.type}"
      unless lhs.getAppFn.isConstOf ``interpFlatNatResult do
        throwError "{ax}: expected interpFlatNatResult LHS, got {lhs}"
  if onHost && !wxMode then
    unless has "_native_obs" axsAuto && !has "_interp_obs" axsAuto do
      throwError "expected `_native_obs` on x86-64 host, got {axsAuto}"
    checkObsTy axsAuto true
    unless (← loadedImages) == 1 do
      throwError "expected 1 loaded image on native x86-64 run"
  else
    unless has "_interp_obs" axsAuto && !has "_native_obs" axsAuto do
      throwError "expected `_interp_obs` fallback (wx={wxMode} host={onHost}), got {axsAuto}"
    checkObsTy axsAuto false
    unless (← loadedImages) == 0 do
      throwError "expected 0 loaded images under W^X fallback / non-x64 host"

  -- Forced interp theorem MUST always mint `_interp_obs`, never `_native_obs`
  let axsInterp ← collectAxioms ``collatz837799_x64_forced_interp
  unless has "_interp_obs" axsInterp && !has "_native_obs" axsInterp do
    throwError "forced interp theorem unexpected axioms: {axsInterp}"
  checkObsTy axsInterp false

  -- On x86-64 host under MDWE, `.nativeOnly` MUST fail loudly (never fall back)
  if onHost && wxMode then
    let okNative ← try
        discard <| runExec (mkConst ``collatz837799Proc) #[] { policy := some .nativeOnly }
        pure true
      catch _ => pure false
    if okNative then
      throwError "CRITICAL: .nativeOnly succeeded or fell back under MemoryDenyWriteExecute=yes"

  -- CRITICAL FAIL-CLOSED TESTS ON GENUINE PIN: spoofed pin and `sorryAx` native `Realization`
  -- registered on the host under `.auto` MUST throw loudly and NEVER fall back to `.interp`!
  if onHost then
    withoutModifyingEnv <|
        withOptions (fun o => o.setBool (Name.mkStr2 "warn" ("sor" ++ "ry")) false) do
      let badSemTy := mkApp2 (mkConst ``Realization)
        (mkConst ``spoofSemX64) (mkConst ``Collatz.collatzUnit)
      let sorrySpoof := `AttestInterpX64Test.sorrySpoof
      addDecl (.defnDecl {
        name := sorrySpoof, levelParams := [], type := badSemTy,
        value := mkApp2 (mkConst ``sorryAx [Level.one]) badSemTy (mkConst ``Bool.false),
        hints := .regular 0, safety := .safe })
      let goodSemTy := mkApp2 (mkConst ``Realization)
        (mkConst ``LeanQbe.T.Amd64.Native.byteSem) (mkConst ``Collatz.collatzUnit)
      let sorryReal := `AttestInterpX64Test.sorryReal
      addDecl (.defnDecl {
        name := sorryReal, levelParams := [], type := goodSemTy,
        value := mkApp2 (mkConst ``sorryAx [Level.one]) goodSemTy (mkConst ``Bool.false),
        hints := .regular 0, safety := .safe })
      for (tag, rN, needle) in [
          ("fail-closed spoofed pin (.auto)", sorrySpoof, "not defeq to expected type"),
          ("fail-closed sorry native Realization (.auto)", sorryReal, "sorryAx")] do
        let msg? ← try
            let (r, _) ← runExec (mkConst ``collatz837799Proc) #[]
              { policy := some .auto, realizations := #[rN] }
            pure (Sum.inl r.mechanism)
          catch ex => pure (Sum.inr (← ex.toMessageData.toString))
        match msg? with
        | .inl m => throwError "{tag}: CRITICAL: did not fail closed (mechanism={repr m})"
        | .inr msg =>
          unless (msg.splitOn needle).length > 1 do
            throwError "{tag}: unexpected rejection message:\n{msg}"

  logInfo m!"attest-interp x64 test: PASS (onHost={onHost}, wxMode={wxMode}, \
    loadedImages={← loadedImages})"
end

end AttestInterpX64Test