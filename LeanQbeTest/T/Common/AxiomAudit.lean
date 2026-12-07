module

public import Lean
public import LeanQbe.T.Native.Std3Guard
meta import Kraken.Mem
meta import LeanQbe.T.Native.Std3GuardElab

/-!
# Shared Axiom-Audit & Import-Isolation Helpers (`Common.AxiomAudit`)

Lightweight `Lean.CoreM` / `Lean.MetaM` helpers shared by architecture and backend regression
suites to verify standard-axiom purity (`<= std3`), non-`unsafe` declarations, and absence of
forbidden cross-architecture or retired transitive imports.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.AxiomAudit

open Lean

/-- Standard Lean kernel axioms permitted in verified compiler and backend theorems. -/
meta def allowedStdAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- True if module name `m` contains substring `sub`. -/
def modContains (m : Name) (sub : String) : Bool :=
  (m.toString.splitOn sub).length > 1

/-- True if `m` belongs to the Arm64 / AArch64 target stack. -/
def isForbiddenArmMod (m : Name) : Bool :=
  modContains m "Arm64" || m.toString.startsWith "Kraken.AArch64"

/-- True if `m` belongs to the x86-64 / Amd64 target stack. -/
def isForbiddenX64Mod (m : Name) : Bool :=
  modContains m "Amd64" || m.toString.startsWith "Kraken.X64"

/-- True if `m` pulls SIMD/vector ISel modules. -/
def isForbiddenVecMod (m : Name) : Bool :=
  modContains m "IselVec"

/-- True if `m` belongs to the retired `Vll` stack. -/
def isForbiddenVllMod (m : Name) : Bool :=
  modContains m "Vll"

/-- True if `m` belongs to Arm64 / AArch64 or retired `Vll`. -/
def isForbiddenArmOrVllMod (m : Name) : Bool :=
  isForbiddenArmMod m || isForbiddenVllMod m

/-- True if `m` belongs to Amd64 / X64 or retired `Vll`. -/
def isForbiddenX64OrVllMod (m : Name) : Bool :=
  isForbiddenX64Mod m || isForbiddenVllMod m

/-- Fail if any module in `mods` satisfies `pred`. -/
meta def checkNoForbiddenMods (label : String) (mods : Array Name)
    (pred : Name → Bool) : CoreM Unit := do
  let bad := mods.filter pred
  if !bad.isEmpty then
    throwError "{label} import closure contains forbidden modules: {bad.toList}"

private meta def modHasMeta (m : Name) (sub : String) : Bool :=
  (m.toString.splitOn sub).length > 1

private meta def isArmMeta (m : Name) : Bool :=
  modHasMeta m "Arm64" || m.toString.startsWith "Kraken.AArch64"

private meta def isX64Meta (m : Name) : Bool :=
  modHasMeta m "Amd64" || m.toString.startsWith "Kraken.X64"

private meta def isVllMeta (m : Name) : Bool :=
  modHasMeta m "Vll"

/-- Fail if the current environment's import closure contains Arm64 / AArch64 modules. -/
meta def checkEnvNoArm (label : String) : CoreM Unit := do
  checkNoForbiddenMods label (← getEnv).header.moduleNames isArmMeta

/-- Fail if the current environment's import closure contains Amd64 / X64 modules. -/
meta def checkEnvNoX64 (label : String) : CoreM Unit := do
  checkNoForbiddenMods label (← getEnv).header.moduleNames isX64Meta

/-- Fail if the current environment's import closure contains Arm64 / AArch64 or `Vll` modules. -/
meta def checkEnvNoArmOrVll (label : String) : CoreM Unit := do
  checkNoForbiddenMods label (← getEnv).header.moduleNames (fun m => isArmMeta m || isVllMeta m)

/-- Fail if the current environment's import closure contains Amd64 / X64 or `Vll` modules. -/
meta def checkEnvNoX64OrVll (label : String) : CoreM Unit := do
  checkNoForbiddenMods label (← getEnv).header.moduleNames (fun m => isX64Meta m || isVllMeta m)

/-- Verify every declaration in `targets` exists, is not `unsafe`, and uses only
`allowedStdAxioms`. -/
meta def checkAllowedAxioms (targets : List Name) : MetaM Unit := do
  let env ← getEnv
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    let badAx := axs.filter fun a => !allowedStdAxioms.contains a
    if !badAx.isEmpty then
      throwError "Declaration {nm} depends on disallowed axioms: {badAx.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then
      throwError "{nm} is unsafe"

/-- Verify every declaration in `targets` passes full `Std3Guard.checkDeclStd3` (`<= std3`,
`!isUnsafe`, closed C++ `Kernel.check`, and pure IR/`@[expose]` closure). -/
meta def checkDeclsStd3 (targets : List Name) : CoreM Unit := do
  for nm in targets do
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 nm

end LeanQbeTest.T.Common.AxiomAudit
