module

public import Lean
public import BvDecideQbe.FFI
public meta import Lean
public meta import BvDecideQbe.FFI

/-!
# Shared Test Helpers (`BvDecideQbeTest.TestCommon`)

Shared assertion helpers, axiom audits, and `CoreM` runner shared across
`BvDecideQbeTest.{AcMulTest,CegarEnhanceTest,CutTest,EncodeCexTest,FfiTest,UnitTest}`.
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.TestCommon

open Lean
open BvDecideQbe

/-- Fail the test with `msg` when condition `b` is false. -/
def assertTrue (msg : String) (b : Bool) : IO Unit := do
  if !b then throw (IO.userError s!"ASSERTION FAILED: {msg}")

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

/-- Assert `thmName` depends ONLY on `stdAxioms` and well-typed `LeanQbeAttest` observation axioms
(`_interp_obs` / `_native_obs`), with ZERO per-goal conclusion axioms
(`0` `_leanqbe.bv_solve.ax`, `0` `_leanqbe.arisca_wasm.ax`, `0` `_leanqbe.cec_check.ax`,
`0` `_leanqbe.arisca_check.ax`). -/
def assertOnlyAttestOrStd3Axioms (thmName : Name) : CoreM Unit := do
  let axs ← collectAxioms thmName
  let env ← getEnv
  for ax in axs do
    if !stdAxioms.contains ax then
      let s := ax.toString
      let some axInfo := env.find? ax
        | throwError "missing axiom info for {ax} in {thmName}"
      if s.contains "_interp_obs" then
        assertTrue s!"{ax}: valid LeanQbeAttest _interp_obs axiom type shape"
          (axInfo.isAxiom && isValidAttestInterpObsType axInfo.type)
      else if s.contains "_native_obs" then
        assertTrue s!"{ax}: valid LeanQbeAttest _native_obs axiom type shape"
          (axInfo.isAxiom && isValidAttestNativeObsType axInfo.type)
      else
        throwError "unexpected non-LeanQbeAttest axiom {ax} in {thmName}"

/-- Assert `thmName` depends only on `stdAxioms`, well-typed `LeanQbeAttest` observation axioms,
and well-typed `_leanqbe.{bv_solve,cec_check,arisca_check}.ax`s. -/
def assertOnlyAllowedAxioms (thmName : Name) : CoreM Unit := do
  let axs ← collectAxioms thmName
  let env ← getEnv
  for ax in axs do
    if !stdAxioms.contains ax then
      let s := ax.toString
      let some axInfo := env.find? ax
        | throwError "missing axiom info for {ax} in {thmName}"
      if s.contains "_leanqbe.bv_solve.ax" then
        assertTrue s!"{ax}: valid bv_solve axiom type shape"
          (isValidBvSolveAxiomType axInfo.type)
      else if s.contains "_leanqbe.cec_check.ax" then
        assertTrue s!"{ax}: valid cec_check axiom type shape"
          (isValidCecCheckAxiomType axInfo.type)
      else if s.contains "_leanqbe.arisca_check.ax" then
        assertTrue s!"{ax}: valid arisca_check axiom type shape"
          (isValidAriscaCheckAxiomType axInfo.type)
      else if s.contains "_interp_obs" then
        assertTrue s!"{ax}: valid LeanQbeAttest _interp_obs axiom type shape"
          (axInfo.isAxiom && isValidAttestInterpObsType axInfo.type)
      else if s.contains "_native_obs" then
        assertTrue s!"{ax}: valid LeanQbeAttest _native_obs axiom type shape"
          (axInfo.isAxiom && isValidAttestNativeObsType axInfo.type)
      else
        throwError "unexpected axiom {ax} in {thmName}"

/-- Import `modName` and execute `core` as the standalone test binary entrypoint. -/
def runCoreMain (modName : Name) (fileName : String) (core : CoreM Unit) : IO Unit := do
  let opts : Options := {}
  let env ← importModules #[{ module := modName }] opts
  let ctx : Core.Context := { fileName := fileName, fileMap := default }
  let ((), _) ← (core.toIO ctx { env := env })
  pure ()

end BvDecideQbeTest.TestCommon
