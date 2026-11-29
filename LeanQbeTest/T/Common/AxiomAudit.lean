module

public import Lean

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

/-- Fail if any module in `mods` satisfies `pred`. -/
meta def checkNoForbiddenMods (label : String) (mods : Array Name)
    (pred : Name → Bool) : CoreM Unit := do
  let bad := mods.filter pred
  if !bad.isEmpty then
    throwError "{label} import closure contains forbidden modules: {bad.toList}"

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

end LeanQbeTest.T.Common.AxiomAudit
