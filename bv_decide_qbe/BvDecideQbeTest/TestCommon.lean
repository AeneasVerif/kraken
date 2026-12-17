module

public import Lean
public import BvDecideQbe.FFI
public meta import Lean
public meta import LeanQbeAttest
public meta import BvDecideQbe.FFI

/-!
# Shared Test Helpers (`BvDecideQbeTest.TestCommon`)

Shared assertion helpers, axiom audits, and `CoreM` runner shared across
`BvDecideQbeTest.{AcMulTest,CegarEnhanceTest,CutTest,EncodeCexTest,FfiTest,UnitTest}`.
-/

set_option autoImplicit false

namespace BvDecideQbeTest.TestCommon

open Lean
open BvDecideQbe

public section

/-- Fail the test with `msg` when condition `b` is false. -/
def assertTrue (msg : String) (b : Bool) : IO Unit := do
  if !b then throw (IO.userError s!"ASSERTION FAILED: {msg}")

end

public meta section

/-- Standard Lean axioms allowed in every `bv_decide_qbe` theorem proof. -/
def stdAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Count per-goal `_leanqbe.bv_solve.ax` axioms present in `env`. -/
def countBvSolveAxioms (env : Environment) : Nat :=
  env.constants.fold (init := 0) fun acc name _ =>
    if name.toString.contains "_leanqbe.bv_solve.ax" then acc + 1 else acc

/-- Count `LeanQbeAttest` (`_interp_obs` / `_native_obs`) axioms present in `env`. -/
def countAttestObsAxioms (env : Environment) : Nat :=
  env.constants.fold (init := 0) fun acc name ci =>
    let s := name.toString
    if ci.isAxiom && (s.contains "_interp_obs" || s.contains "_native_obs") then acc + 1 else acc

/-- Validate `LeanQbeAttest` `.interp` observation axiom shape (`interpFlatNatResult ... = ...`).
-/
def isValidAttestInterpObsType (ty : Expr) : Bool :=
  match ty.getAppFnArgs with
  | (``Eq, #[_, lhs, _]) =>
    lhs.getAppFn.isConstOf `LeanQbe.T.Native.interpFlatNatResult
  | _ => false

/-- Validate `LeanQbeAttest` `.native` observation axiom shape (`CodeImage.Returns ...`). -/
def isValidAttestNativeObsType (ty : Expr) : Bool :=
  ty.getAppFn.isConstOf `LeanQbe.T.Native.CodeImage.Returns

/-- Assert `thmName` depends on zero axioms outside `stdAxioms`. -/
def assertZeroSolverAxioms (thmName : Name) : CoreM Unit := do
  let axs ← collectAxioms thmName
  for ax in axs do
    if !stdAxioms.contains ax then
      throwError "expected 0 solver axioms (<= std3) in {thmName}, found {ax}"

/-- Batched exact axiom collection for `names`: computes `collectAxiomsCore` in memory for every
constant and resolves the union of all `unresolved` imported declarations in a SINGLE
`CollectAxioms.handleRequest` pass (avoiding the O(N) `lake collect-axioms` subprocess storm under
Lean 4's module system while returning the exact same axiom sets as `Lean.collectAxioms`). -/
def collectAxiomsBatch (names : Array Name) : CoreM (Array (Array Name)) := do
  let env := (← getEnv).setExporting false
  let mut cores : Array CollectedAxioms := Array.mkEmpty names.size
  let mut unresSet : NameSet := {}
  for nm in names do
    let c ← collectAxiomsCore nm
    cores := cores.push c
    for u in c.unresolved do
      unresSet := unresSet.insert u
  let unresArr := unresSet.toArray
  let mut resolvedMap : Std.HashMap Name (Array Name) := {}
  unless unresArr.isEmpty do
    let req : CollectAxioms.Request := {
      imports := env.header.imports
      searchPath := (← searchPathRef.get).toArray
      consts := unresArr
    }
    let res ← (CollectAxioms.handleRequest req {} : IO _)
    for u in unresArr, axs in res do
      resolvedMap := resolvedMap.insert u axs
  let mut out : Array (Array Name) := Array.mkEmpty names.size
  for c in cores do
    let mut s : NameSet := c.axioms.foldl (init := {}) fun acc a => acc.insert a
    for u in c.unresolved do
      for a in resolvedMap.getD u #[] do
        s := s.insert a
    out := out.push (s.toArray.qsort Name.lt)
  return out

/-- Query `LeanQbe.Attest.isVerifiedKernelMode` from `CoreM`. -/
def isVerifiedKernelModeCore : CoreM Bool :=
  Meta.MetaM.run' LeanQbe.Attest.isVerifiedKernelMode

/-- Validate `axs` for `thmName`: strictly `<= std3` (`0` obs) in verified-kernel mode, or
`stdAxioms` + well-typed `LeanQbeAttest` `_interp_obs` / `_native_obs` in upstream-kernel mode. -/
def checkAttestOrStd3AxiomList (thmName : Name) (axs : Array Name) : CoreM Unit := do
  let vk ← isVerifiedKernelModeCore
  let env ← getEnv
  for ax in axs do
    if !stdAxioms.contains ax then
      if vk then
        throwError "expected 0 minted axioms (<= std3) in {thmName}, found {ax}"
      let s := ax.toString
      let some axInfo := env.find? ax
        | throwError "missing axiom info for {ax} in {thmName}"
      if s.contains "_interp_obs" then
        unless axInfo.isAxiom && isValidAttestInterpObsType axInfo.type do
          throwError "{ax}: invalid LeanQbeAttest _interp_obs axiom type shape"
      else if s.contains "_native_obs" then
        unless axInfo.isAxiom && isValidAttestNativeObsType axInfo.type do
          throwError "{ax}: invalid LeanQbeAttest _native_obs axiom type shape"
      else
        throwError "unexpected non-LeanQbeAttest axiom {ax} in {thmName}"

/-- Assert every theorem in `thmNames` depends on zero axioms outside `stdAxioms` (batched). -/
def assertZeroSolverAxiomsBatch (thmNames : Array Name) : CoreM Unit := do
  let allAxs ← collectAxiomsBatch thmNames
  for nm in thmNames, axs in allAxs do
    for ax in axs do
      if !stdAxioms.contains ax then
        throwError "expected 0 solver axioms (<= std3) in {nm}, found {ax}"

/-- Assert every theorem in `thmNames` satisfies `checkAttestOrStd3AxiomList` (batched). -/
def assertOnlyAttestOrStd3AxiomsBatch (thmNames : Array Name) : CoreM Unit := do
  let allAxs ← collectAxiomsBatch thmNames
  for nm in thmNames, axs in allAxs do
    checkAttestOrStd3AxiomList nm axs

/-- Assert `thmName` satisfies `checkAttestOrStd3AxiomList` (strictly ZERO `_leanqbe.*`). -/
def assertOnlyAttestOrStd3Axioms (thmName : Name) : CoreM Unit := do
  let axs := (← collectAxiomsBatch #[thmName])[0]!
  checkAttestOrStd3AxiomList thmName axs

/-- Assert `thmName` depends only on allowed axioms (strictly ZERO `_leanqbe.bv_solve.ax`). -/
def assertOnlyAllowedAxioms (thmName : Name) : CoreM Unit :=
  assertOnlyAttestOrStd3Axioms thmName

/-- Import `modName` and execute `core` as the standalone test binary entrypoint. -/
def runCoreMain (modName : Name) (fileName : String) (core : CoreM Unit) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let opts : Options := {}
  let env ← importModules #[{ module := modName }] opts
  let ctx : Core.Context := { fileName := fileName, fileMap := default }
  let ((), _) ← (core.toIO ctx { env := env })
  pure ()

end

end BvDecideQbeTest.TestCommon
