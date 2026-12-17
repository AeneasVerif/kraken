/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeAttest
public import AttestToy
public import LeanQbe.T.Examples.Native.Collatz
public meta import Lean
public meta import LeanQbeAttest
public meta import AttestToy
public meta import LeanQbe.T.Examples.Native.Collatz

/-!
# Shared Arch-Parametric Attestation Test Helpers (`AttestCommon`)

Shared pin-check (`runAttestPinTest`) and genuine `@[native_realization]` `.auto` / W^X fallback
/ fail-closed spoof-rejection (`runAttestInterpArchTest`) harnesses used by
`AttestPin{X64,Arm64}Test` and `AttestInterp{X64,Arm64}Test`.
-/

set_option autoImplicit false

namespace AttestCommon

open LeanQbe.T LeanQbe.T.Native LeanQbe.Attest
open LeanQbe.T.Examples.Native

/-- Shared Collatz `837799` `NativeProc` exercised by `AttestInterp{X64,Arm64}Test`. -/
@[expose] public def collatz837799Proc : NativeProc := Collatz.collatzProc 837799 1000

public meta section

open Lean Meta Elab Tactic LeanQbe.Native AttestTest

/-- Tactic body closing a `collatz837799Proc.post` goal via `LeanQbe.Attest.runExec`. -/
def elabExecAutoCollatz (tag : String) : Tactic := fun _ => do
  let (_, h) ← runExec (mkConst ``collatz837799Proc) #[]
  let goal ← getMainGoal
  let ty ← Meta.inferType h
  unless ← Meta.isDefEq (← goal.getType) ty do
    throwError "{tag}: type mismatch"
  goal.assign h

/-- Verify that `pinnedSems arch` names `byteSemName` in its defining module and that
production `runAttested` rejects toy realizations with zero loads. -/
def runAttestPinTest (arch : Arch) (label : String) (byteSemName : Name) : MetaM Unit := do
  let (pin, mod) := pinnedSems arch
  unless pin == byteSemName do
    throwError "pin table names {pin}, not the genuine constant"
  let env ← getEnv
  unless (env.getModuleIdxFor? pin).bind (env.header.moduleNames[·]?) == some mod do
    throwError "{pin} is not defined in module {mod}"
  let onHost := hostArch? == some arch
  let needle := if onHost then "not defeq to expected type"
    else "is not the constant defined in module"
  let count ← IO.mkRef 0
  for real in [host ``trapX64 ``trapArm64, host ``goodX64 ``goodArm64] do
    expectReject count "production runAttested, toy realization" needle <|
      runAttested (mkConst ``toyLenProc) real #[bytes [1, 2, 3]]
  let how := if onHost then "at the kernel type check" else "(the host's pin is absent)"
  logInfo m!"attest pin test ({label}): PASS (pin table = genuine constant and module; toy \
    realization rejected {how}, 0 images loaded)"

/-- Verify `@[native_realization]` `.auto`, forced `.interp`, live MDWE W^X fallback, and
fail-closed spoofed/`sorryAx` rejection for `arch`. -/
def runAttestInterpArchTest (arch : Arch) (label : String)
    (realName autoThm interpThm spoofSem byteSemName : Name) : MetaM Unit := do
  let wxMode := (← IO.getEnv "LEANQBE_EXPECT_WX_FALLBACK").isSome
  let onHost := hostArch? == some arch
  let env ← getEnv
  let nArch : NativeArch := match arch with | .x86_64 => .x86_64 | .aarch64 => .aarch64
  let found := findNativeRealization? env ``Collatz.collatzUnit nArch
  unless found == some realName do
    throwError "expected findNativeRealization? = {realName}, got {found}"

  let vk ← isVerifiedKernelMode
  let axsAuto ← collectAxioms autoThm
  let axsInterp ← collectAxioms interpThm
  if vk then
    for (tag, axs) in [("auto", axsAuto), ("interp", axsInterp)] do
      for ax in axs do
        unless Std3Guard.allowedStd3Axioms.contains ax do
          throwError "{tag} theorem has disallowed axiom {ax} (expected <= std3): {axs}"
    unless (← loadedImages) == 0 do
      throwError "expected 0 attest-side loadedImages under in-kernel Qbe3Wp JIT"
  else
    let has (tag : String) (axs : Array Name) :=
      axs.any fun n => (n.toString.splitOn tag).length > 1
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
        throwError "expected `_native_obs` on {label} host, got {axsAuto}"
      checkObsTy axsAuto true
      unless (← loadedImages) == 1 do
        throwError "expected 1 loaded image on native {label} run"
    else
      unless has "_interp_obs" axsAuto && !has "_native_obs" axsAuto do
        throwError "expected `_interp_obs` fallback (wx={wxMode} host={onHost}), got {axsAuto}"
      checkObsTy axsAuto false
      unless (← loadedImages) == 0 do
        throwError "expected 0 loaded images under W^X fallback / non-{label} host"
    unless has "_interp_obs" axsInterp && !has "_native_obs" axsInterp do
      throwError "forced interp theorem unexpected axioms: {axsInterp}"
    checkObsTy axsInterp false

  if onHost && wxMode then
    let okNative ← try
        discard <| runExec (mkConst ``collatz837799Proc) #[] { policy := some .nativeOnly }
        pure true
      catch _ => pure false
    if okNative then
      throwError "CRITICAL: .nativeOnly succeeded or fell back under MemoryDenyWriteExecute=yes"

  if onHost then
    withoutModifyingEnv <|
        withOptions (fun o => o.setBool (Name.mkStr2 "warn" "sorry") false) do
      let badSemTy := mkApp2 (mkConst ``Realization)
        (mkConst spoofSem) (mkConst ``Collatz.collatzUnit)
      let sorrySpoof := realName.appendAfter "_sorrySpoof"
      addDecl (.defnDecl {
        name := sorrySpoof, levelParams := [], type := badSemTy,
        value := mkApp2 (mkConst ``sorryAx [Level.one]) badSemTy (mkConst ``Bool.false),
        hints := .regular 0, safety := .safe })
      let goodSemTy := mkApp2 (mkConst ``Realization)
        (mkConst byteSemName) (mkConst ``Collatz.collatzUnit)
      let sorryReal := realName.appendAfter "_sorryReal"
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

  logInfo m!"attest-interp {label} test: PASS (onHost={onHost}, wxMode={wxMode}, \
    loadedImages={← loadedImages})"

end

end AttestCommon
