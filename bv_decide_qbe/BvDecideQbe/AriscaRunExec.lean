/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExecBridge
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm
public import LeanQbeAttest
public meta import Lean
public meta import Std.Sync.Mutex
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
public meta import LeanQbe.T.Amd64.Examples.NativeAriscaWasm
public meta import BvDecideQbe.AriscaRunExecBridge
public meta import BvDecideQbe.AriscaFFI
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Encode
public meta import BvDecideQbe.CecEncode
public meta import BvDecideQbe.CecHints
public meta import BvDecideQbe.Counterexample
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.Cegar
public meta import BvDecideQbe.TacticImpl
public meta import Lean.Elab.Tactic.BVDecide
public meta import Lean.Elab.ConfigEval
public meta import Lean.Elab.Tactic.Grind.Basic

/-!
# `runExec`-Backed ARiSCA Wasm Tactic & `bv_decide_qbe.arisca` Hook (`BvDecideQbe.AriscaRunExec`)

Routes both `arisca_wasm_decide` and `bv_decide_qbe`'s ARiSCA miter dispatch through
`LeanQbe.Attest.runExec` over the closed `425`-fn `shippedAriscaWasmUnit` (and pure-kernel
`<= std3` verification under `.kernelOnly`), eliminating ad-hoc per-goal conclusion axioms
(`0` axiom minting sites in this module):
- `.auto`: uses the host `@[native_realization]` for `shippedAriscaWasmUnit` directly via
  `LeanQbe.Attest.runExec` (`shippedAriscaRealX64 : Realization byteSem shippedAriscaWasmUnit`
  on Linux x86-64, minting `<= std3` + `_native_obs` with zero `AriscaFFI`/hook TCB); on hosts
  without a registered `@[native_realization]`, falls back cleanly to pure verified Lean
  `interpFlatCallBA` over Tier-0/0b (`<= std3` + `_interp_obs`).
- `.interpOnly`: executes strictly in pure verified Lean `interpFlatCallBA` over
  `shippedAriscaWasmUnit` (`0` FFI, `0` `Code.load`, only `<= std3` + `_interp_obs`).
- `.kernelOnly`: pure kernel `<= std3` (`0` custom axioms) via `Cec.unsat_of_verifyBvpFraig`
  (strictly fail-closed: never mints any observation or conclusion axiom).
- `.nativeOnly`: fail-closed `LeanQbe.Attest.runExec` `.nativeOnly` (`0` axioms on rejection).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open Lean
open Lean.Parser.Tactic
open LeanQbe.T.Native

/-- Configuration for `arisca_wasm_decide`, compatible with `BVDecideConfig` and `optConfig`.
Defaults `acNf := false` so algebraic miters genuinely exercise ARiSCA `runExec`. -/
structure AriscaWasmConfig extends Lean.Elab.Tactic.BVDecide.BVDecideConfig where
  acNf := false
  /-- Execution policy override (`none` resolves via `leanqbe.exec.policy`). -/
  policy : Option ExecPolicy := none
  /-- Maximum scratch workspace cap in bytes (default `1 GiB`). -/
  maxWorkBytes : Nat := 1024 * 1024 * 1024

instance : Coe Lean.Elab.Tactic.BVDecide.BVDecideConfig AriscaWasmConfig where
  coe cfg := { toBVDecideConfig := cfg }

/-- `runExec`-backed verified Wasm+ARiSCA decision tactic (`<= std3` + `LeanQbeAttest`, or pure
`<= std3` under `.kernelOnly`; zero per-goal conclusion axioms). -/
syntax (name := ariscaWasmDecideStx) "arisca_wasm_decide" optConfig (bvTypes)? : tactic

end BvDecideQbe

end

public meta section

namespace BvDecideQbe.AriscaRunExec

open Lean
open Lean.Meta
open Lean.Elab
open Lean.Elab.Tactic
open Lean.Elab.Tactic.BVDecide
open Lean.Meta.Tactic.BVDecide
open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open BvDecideQbe
open BvDecideQbe.AriscaRunExecBridge

private initialize gShippedAriscaFm : Std.Mutex (Option FlatModule) ← Std.Mutex.new none

/-- Lazily flatten and cache `shippedAriscaWasmUnit.mod` (`425` fns) once per Lean process
(guarded by `Std.Mutex` against parallel elaboration threads). -/
def getShippedAriscaFm : IO FlatModule :=
  gShippedAriscaFm.atomically do
    match ← get with
    | some fm => return fm
    | none =>
      let fm := FlatModule.ofModule shippedAriscaWasmUnit.mod
      set (some fm)
      return fm

private def findAttestObsAxiom (hPost : Expr) : Name :=
  (hPost.getUsedConstants.find? fun c =>
    let s := c.toString
    (s.splitOn "_interp_obs").length > 1 || (s.splitOn "_native_obs").length > 1).getD .anonymous

/-- Close `reflectedExpr.Unsat` in `O(1)` proof AST size from `runExec`'s `ariscaWasmPost` proof
and `FastParse.parsePackedWords`. -/
private def buildPackedAriscaUnsatProof (words : Array Nat) (hPost : Expr)
    (reflectedExpr : Expr) : Expr :=
  let wc := words.size
  let pk := packU32WordsArray words
  let n := pk + Nat.shiftLeft 1 (32 * wc)
  let wcE := mkRawNatLit wc
  let pkE := mkRawNatLit pk
  let nE := mkRawNatLit n
  let bvLogTy := mkConst ``BVLogicalExpr []
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
  let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
  let hbound := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat []) (mkRawNatLit 0)
  let hn := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat []) nE
  mkAppN (mkConst ``unsat_of_arisca_wasm_packed [])
    #[wcE, pkE, nE, reflectedExpr, hPost, hparse, hbound, hn]

/-- Invoke `LeanQbe.Attest.runExec` on `shippedAriscaProc wmemCap workCap`. -/
private def runExecAttested (wmemCap workCap : Nat) (progBA : ByteArray)
    (policy : ExecPolicy) : MetaM (ExecResult × Expr) :=
  let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wmemCap) (mkNatLit workCap)
  LeanQbe.Attest.runExec procE #[progBA] { policy := some policy }

private def mkRunExecWitness (words : Array Nat) (wmemCap workCap : Nat) (progBA : ByteArray)
    (policy : ExecPolicy) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => do
    let (res, hPost) ← runExecAttested wmemCap workCap progBA policy
    unless res.rc == 20 do
      throwError "arisca_wasm_decide: runExec returned rc={res.rc} (expected 20)"
    let axName := findAttestObsAxiom hPost
    return (axName, buildPackedAriscaUnsatProof words hPost reflectedExpr)

/-- Try pure verified Lean `interpFlatCallBA` on `shippedAriscaWasmUnit` over candidate
`(wmemCap, workCap)` tiers (zero FFI, zero `.so`, zero `Code.load`). -/
private def tryPureInterpTiers (progBA : ByteArray) (tiers : List (Nat × Nat)) (fuel : Nat) :
    IO (Option (Nat × Nat × Nat)) := do
  let fm ← getShippedAriscaFm
  let mut attempts : Nat := 0
  for (wm, wk) in tiers do
    attempts := attempts + 1
    match interpFlatCallBA fm "bv_solve_bytes_arisca_native"
        (ariscaWasmAbi wm wk) #[progBA] fuel with
    | .ok 20 outs =>
      if outs.isEmpty then
        return some (wm, wk, attempts)
    | _ => pure ()
  return none

/-- Whether the current host architecture has a registered `@[native_realization]` for
`shippedAriscaWasmUnit` (e.g. `shippedAriscaRealX64` on Linux x86-64). -/
def hostHasNativeAriscaRealization : MetaM Bool := do
  match LeanQbe.Native.hostArch? with
  | none => return false
  | some a =>
    let na : NativeArch := match a with | .x86_64 => .x86_64 | .aarch64 => .aarch64
    return (findNativeRealization? (← getEnv) ``shippedAriscaWasmUnit na).isSome

/-- Probe `shippedAriscaProc` across native `(wmemCap, workCap)` tiers via `probeExec` (`0` axioms)
and attest only accepted `rc == 20` runs via `LeanQbe.Attest.runExec`. -/
private def runNativeAriscaTiers (pol : ExecPolicy) (words : Array Nat) (progBA : ByteArray)
    (maxWorkBytes : UInt64) : MetaM (Option (UnsatWitness × ExecMechanism × Nat × Nat)) := do
  let cap := maxWorkBytes.toNat
  let mut tiers : Array (Nat × Nat) := #[]
  if cap >= tier0WorkCap then
    tiers := tiers.push (tier0WmemCap, tier0WorkCap)
  if cap >= tier0bWorkCap then
    tiers := tiers.push (tier0bWmemCap, tier0bWorkCap)
  for t in AriscaFFI.cappedAriscaTiers maxWorkBytes do
    let wk := min AriscaFFI.maxWasmMemCap.toNat (t.workBytes.toNat + 64)
    tiers := tiers.push (t.memCapBytes.toNat, wk)
  if tiers.isEmpty then
    tiers := #[(tier1WmemCap, tier1WorkCap)]
  let mut attempts : Nat := 0
  for (wm, wk) in tiers do
    attempts := attempts + 1
    let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wm) (mkNatLit wk)
    let res ← LeanQbe.Attest.probeExec procE #[progBA] #[] { policy := some pol }
    if res.rc == 20 then
      return some (mkRunExecWitness words wm wk progBA pol, res.mechanism, wk, attempts)
  return none

/-- Probe pure verified Lean `interpFlatCallBA` over Tier-0/0b and attest through `runExec`. -/
private def runPureInterpAriscaTiers (pol : ExecPolicy) (words : Array Nat) (progBA : ByteArray)
    (maxWorkBytes : UInt64) (fuel : Nat) :
    MetaM (Option (UnsatWitness × ExecMechanism × Nat × Nat)) := do
  let cap := maxWorkBytes.toNat
  let mut tiers : List (Nat × Nat) := []
  if cap >= tier0WorkCap then
    tiers := tiers ++ [(tier0WmemCap, tier0WorkCap)]
  if cap >= tier0bWorkCap then
    tiers := tiers ++ [(tier0bWmemCap, tier0bWorkCap)]
  match ← (tryPureInterpTiers progBA tiers fuel : IO _) with
  | some (wm, wk, attempts) =>
    return some (mkRunExecWitness words wm wk progBA pol, .interp, wk, attempts)
  | none => return none

/-- Solve a packed `BVP1` miter word array via `LeanQbe.Attest.runExec` over
`shippedAriscaWasmUnit` (or pure-kernel `<= std3` under `.kernelOnly`). Returns
`some (witness, mechanism, workBytesUsed, attempts)` iff accepted; never mints any axiom
on rejection or during probing. -/
def trySolveAriscaRunExec (words : Array Nat) (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) :
    MetaM (Option (UnsatWitness × ExecMechanism × Nat × Nat)) := do
  let some progBA := packWordsArrayU32LE words | return none
  let (pol, fuel) ← resolvePolicyFuel { policy := policyOverride? }
  match pol with
  | .kernelOnly =>
    -- Pure kernel `<= std3` (0 custom axioms): certify via verified kernel `Cec.verifyBvpFraig`.
    -- Strictly fail-closed: never mints an axiom and avoids kernel-reducing the 425-fn Wasm unit.
    if let some prob := encodeBvpWordsToCec2 words then
      if prob.gates.size <= defaultMaxKernelFraigGates then
        let hintOut := produceCec2Hints prob
        if let some (propFuel, proofSteps) := hintOut.fraigProof? then
          return some (mkFraigProofWitness words propFuel proofSteps, .kernel, 0, 1)
    return none
  | .nativeOnly =>
    runNativeAriscaTiers .nativeOnly words progBA maxWorkBytes
  | .interpOnly =>
    runPureInterpAriscaTiers .interpOnly words progBA maxWorkBytes fuel
  | .auto =>
    -- Prefer a registered host `@[native_realization]` (e.g. `shippedAriscaRealX64` on x86-64);
    -- on hosts without one, fall back to pure verified `interpFlatCallBA` over Tier-0/0b.
    if ← hostHasNativeAriscaRealization then
      runNativeAriscaTiers .auto words progBA maxWorkBytes
    else
      runPureInterpAriscaTiers .auto words progBA maxWorkBytes fuel

/-- `Prover.AriscaRunExecHook` implementation routing `bv_decide_qbe (arisca := true)` /
`set_option bv_decide_qbe.arisca true` through `LeanQbe.Attest.runExec` (`shippedAriscaWasmUnit`)
instead of minting `_leanqbe.bv_solve.ax`. -/
def ariscaRunExecProverHook : AriscaRunExecHook := fun words maxWorkBytes => do
  match ← trySolveAriscaRunExec words maxWorkBytes none with
  | some (witness, _, workUsed, attempts) => return some (witness, workUsed, attempts)
  | none => return none

/-! ## `bv_decide_qbe` Tactic Wrappers Activating `runExec` ARiSCA Dispatch -/

@[tactic bvDecideQbeStx]
def evalBvDecideQbeRunExec : Tactic := fun stx =>
  withAriscaRunExecHook ariscaRunExecProverHook (evalBvDecideQbe stx)

@[grind_tactic bvDecideQbeGrindStx]
def evalBvDecideQbeGrindRunExec : Grind.GrindTactic := fun stx =>
  withAriscaRunExecHook ariscaRunExecProverHook (evalBvDecideQbeGrind stx)

/-! ## `arisca_wasm_decide` Tactic Elaborator (`runExec` / `LeanQbeAttest`) -/

open scoped Lean.Elab.ConfigEval in
private local ensure_eval_expr_instance BvDecideQbe.AriscaWasmConfig

private def normalizeAriscaWasmConfigStx (item : Lean.Elab.ConfigEval.ConfigItem) : Term :=
  let val : Term := ⟨item.value⟩
  match val with
  | `({ $[$src:term with]? $[$fields:structInstField],* }) =>
    let fields' := fields.map fun (field : TSyntax `Lean.Parser.Term.structInstField) =>
      match field with
      | `(Parser.Term.structInstField| policy := .auto) =>
        Unhygienic.run
          `(Parser.Term.structInstField| policy := some LeanQbe.T.Native.ExecPolicy.auto)
      | `(Parser.Term.structInstField| policy := .nativeOnly) =>
        Unhygienic.run
          `(Parser.Term.structInstField| policy := some LeanQbe.T.Native.ExecPolicy.nativeOnly)
      | `(Parser.Term.structInstField| policy := .interpOnly) =>
        Unhygienic.run
          `(Parser.Term.structInstField| policy := some LeanQbe.T.Native.ExecPolicy.interpOnly)
      | `(Parser.Term.structInstField| policy := .kernelOnly) =>
        Unhygienic.run
          `(Parser.Term.structInstField| policy := some LeanQbe.T.Native.ExecPolicy.kernelOnly)
      | _ => field
    match src with
    | some s => Unhygienic.run `({ $s:term with $[$fields':structInstField],* })
    | none => Unhygienic.run `({ $[$fields':structInstField],* })
  | _ => val

declare_config_elab elabAriscaWasmConfig BvDecideQbe.AriscaWasmConfig where
  option config := fun _ item =>
    (Lean.Elab.ConfigEval.evalExprWithElab (normalizeAriscaWasmConfigStx item) :
      TermElabM AriscaWasmConfig)

private def isEmptyAriscaOptConfig (cfg : TSyntax `Lean.Parser.Tactic.optConfig) : Bool :=
  match cfg with
  | `(Lean.Parser.Tactic.optConfig| ) => true
  | _ => false

/-- Core `MetaM` entry point for `arisca_wasm_decide` on a `MVarId` goal. Returns
`Except CounterExample (Option ProveResult)` (`none` when closed by normalization). -/
def ariscaWasmDecideGoal (goal : MVarId) (cfg : AriscaWasmConfig := {})
    (types : Option (Array Name) := none) (axiomDeclRange? : Option Syntax := none) :
    MetaM (Except CounterExample (Option ProveResult)) := do
  let tacticCtx := mkQbeTacticContext cfg.toBVDecideConfig types
  runPlainGrindM do
    Normalize.PreProcessM.run' tacticCtx.preProcessContext (.mvarIdTarget goal) do
      let solved ← Normalize.bvNormalize
      if solved then return .ok none
      let g ← Normalize.PreProcessM.getTargetMVarId
      let rawHyps ← Normalize.PreProcessM.getHyps
      let hyps ← g.withContext <| elimSignExtendConds rawHyps
      ReifyM.run (hypotheses := hyps) (cfg := tacticCtx.config) do
        closeWithBVReflection g fun g' reflRes => do
          let bvExpr := reflRes.satExpr.bvExpr
          let some enc := BvDecideQbe.encodeForProver bvExpr
            | throwError "arisca_wasm_decide: BVLogicalExpr exceeds BVP1 32-bit limits"
          -- Fast deterministic 64-pattern simulation CEX bailout (0 axioms).
          let atomsAssignment ← ReifyM.atomsAssignmentMap
          if let some (_, eqs) := findSimCounterExample bvExpr enc.varTable atomsAssignment then
            let equations := eqs.filterMap fun (lhs, synth, rhs) =>
              if synth then none else some (lhs, rhs)
            return .error {
              goal := g'
              unusedHypotheses := reflRes.unusedHypotheses
              equations := equations
              functionAtoms := #[]
            }
          if (miterEqWidth? bvExpr).isNone then
            throwError
              "arisca_wasm_decide: goal did not reflect to a 1..128-bit BitVec equality miter"
          match ← trySolveAriscaRunExec enc.words cfg.maxWorkBytes.toUInt64 cfg.policy with
          | some (witness, _, workUsed, attempts) =>
            let res ← commitUnsatWitness g' reflRes witness workUsed attempts axiomDeclRange?
            return .ok (some res)
          | none =>
            throwError "arisca_wasm_decide: verified ARiSCA runExec did not accept the miter"

@[tactic ariscaWasmDecideStx]
def evalAriscaWasmDecide : Tactic := fun
  | `(tactic| arisca_wasm_decide $cfgStx:optConfig $[$types:bvTypes]?) => do
    let ref ← getRef
    let cfg ←
      if isEmptyAriscaOptConfig cfgStx then pure ({} : AriscaWasmConfig)
      else elabAriscaWasmConfig cfgStx
    let types ← elabBVDecideTypes types cfg.toBVDecideConfig
    liftMetaFinishingTactic fun goal => do
      match ← ariscaWasmDecideGoal goal cfg types (some ref) with
      | .ok _ => return
      | .error cex => throwCounterExample cex
  | _ => throwUnsupportedSyntax

end BvDecideQbe.AriscaRunExec

end
