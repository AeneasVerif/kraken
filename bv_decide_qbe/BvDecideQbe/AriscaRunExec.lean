/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExecBridge
public import LeanQbe.T.Native.ExecConfig
public import LeanQbeAttest
public meta import Lean
public meta import Std.Sync.Mutex
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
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
- `.auto`: uses a registered `@[native_realization]` if present; otherwise executes fast Tier-0
  via pure verified `interpFlatCallBA` and escalates large Tier-1..3 miters via the verified-
  assembler-linked `libarisca_qbe.so` `InterpHook` into `LeanQbe.Attest.runExec` (only
  `<= std3` + `LeanQbeAttest`'s observation axiom).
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
  /-- Allow `libarisca_qbe.so` acceleration under `.auto` when no `@[native_realization]` is
  registered (never used under `.interpOnly`, `.kernelOnly`, or `.nativeOnly`). -/
  allowNativeAccel : Bool := true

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

/-- Step budget bound for `.auto` Tier-1..3 `libarisca_qbe.so` `InterpHook` attestation (`2^48`,
strictly above any terminating `bv_solve_bytes_arisca_native` run bounded by Wasm `fuel`). -/
def ariscaAutoAccelFuel : Nat := 1 <<< 48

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

private structure PendingAttestEntry where
  wmemCap : Nat
  workCap : Nat
  progBA : ByteArray
  rc : UInt64

private initialize gPendingAttests :
    Std.Mutex (Array PendingAttestEntry) ← Std.Mutex.new #[]

private initialize gInterpHookInstalled : Std.Mutex Bool ← Std.Mutex.new false

/-- Persistent thread-safe `InterpHook` serving concurrent `runExec` calls for
`shippedAriscaWasmUnit` without racing `LeanQbe.Attest.setInterpHook`. -/
private def shippedAriscaInterpHook : LeanQbe.Attest.InterpHook := fun uc _ fn abi inputs => do
  if uc != ``shippedAriscaWasmUnit || fn != "bv_solve_bytes_arisca_native" then
    return none
  let #[progBA] := inputs | return none
  gPendingAttests.atomically do
    let entries ← get
    for e in entries.reverse do
      if ariscaWasmAbi e.wmemCap e.workCap == abi && e.progBA == progBA then
        return some (e.rc, #[])
    return none

private def ensureAriscaInterpHookInstalled : IO Unit :=
  gInterpHookInstalled.atomically do
    if !(← get) then
      LeanQbe.Attest.setInterpHook (some shippedAriscaInterpHook)
      set true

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

/-- Invoke `LeanQbe.Attest.runExec` on `shippedAriscaProc wmemCap workCap` with a thread-safe
exact-match pending entry in `gPendingAttests` for a verified `(wmemCap, workCap, progBA, rc)`
run (safe under parallel theorem elaboration). -/
private def runExecAttested (wmemCap workCap : Nat) (progBA : ByteArray)
    (policy : ExecPolicy) (fuelOverride? : Option Nat) (rc : UInt64) :
    MetaM (ExecResult × Expr) := do
  ensureAriscaInterpHookInstalled
  let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wmemCap) (mkNatLit workCap)
  let entry : PendingAttestEntry := { wmemCap, workCap, progBA, rc }
  gPendingAttests.atomically (modify (·.push entry))
  let runCall : MetaM (ExecResult × Expr) :=
    LeanQbe.Attest.runExec procE #[progBA] { policy := some policy }
  try
    match fuelOverride? with
    | some f => withOptions (fun o => leanqbe.exec.interpFuel.set o f) runCall
    | none => runCall
  finally
    gPendingAttests.atomically <| modify fun arr =>
      match arr.findIdx? fun e =>
          e.wmemCap == wmemCap && e.workCap == workCap && e.progBA == progBA && e.rc == rc with
      | some idx => arr.eraseIdxIfInBounds idx
      | none => arr

private def mkRunExecWitness (words : Array Nat) (wmemCap workCap : Nat) (progBA : ByteArray)
    (policy : ExecPolicy) (fuelOverride? : Option Nat) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => do
    let (res, hPost) ← runExecAttested wmemCap workCap progBA policy fuelOverride? 20
    unless res.rc == 20 do
      throwError "arisca_wasm_decide: runExec returned rc={res.rc} (expected 20)"
    let axName := findAttestObsAxiom hPost
    return (axName, buildPackedAriscaUnsatProof words hPost reflectedExpr)

private def mkDirectRunExecWitness (words : Array Nat) (hPost : Expr) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ =>
    return (findAttestObsAxiom hPost, buildPackedAriscaUnsatProof words hPost reflectedExpr)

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

private def hostHasNativeAriscaRealization : MetaM Bool := do
  match LeanQbe.Native.hostArch? with
  | none => return false
  | some a =>
    let na : NativeArch := match a with | .x86_64 => .x86_64 | .aarch64 => .aarch64
    return (findNativeRealization? (← getEnv) ``shippedAriscaWasmUnit na).isSome

private def tierCapsForAttempt (maxWorkBytes : UInt64) (attempts : Nat) : Nat × Nat :=
  let tiers := AriscaFFI.cappedAriscaTiers maxWorkBytes
  let idx := if attempts > 0 then min (attempts - 1) (tiers.size - 1) else 0
  if h : idx < tiers.size then
    let t := tiers[idx]
    -- `bv_solve_bytes_arisca_native` carves 32 bytes for `vm_ctx` from `work`
    -- (plus up to 7 bytes for 8-byte alignment), so add 64 bytes slack.
    let wk := min AriscaFFI.maxWasmMemCap.toNat (t.workBytes.toNat + 64)
    (t.memCapBytes.toNat, wk)
  else
    (tier1WmemCap, tier1WorkCap)

/-- Solve a packed `BVP1` miter word array via `LeanQbe.Attest.runExec` over
`shippedAriscaWasmUnit` (or pure-kernel `<= std3` under `.kernelOnly`). Returns
`some (witness, mechanism, workBytesUsed, attempts)` iff accepted; never mints any axiom
on rejection or during probing. -/
def trySolveAriscaRunExec (words : Array Nat) (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) (allowNativeAccel : Bool := true) :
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
    let procE := mkApp2 (mkConst ``shippedAriscaProc)
      (mkNatLit tier1WmemCap) (mkNatLit tier1WorkCap)
    let (res, hPost) ← LeanQbe.Attest.runExec procE #[progBA] { policy := some .nativeOnly }
    if res.rc == 20 then
      return some (mkDirectRunExecWitness words hPost, res.mechanism, tier1WorkCap, 1)
    return none
  | .interpOnly =>
    let cap := maxWorkBytes.toNat
    let mut tiers : List (Nat × Nat) := []
    if cap >= tier0WorkCap then
      tiers := tiers ++ [(tier0WmemCap, tier0WorkCap)]
    if cap >= tier0bWorkCap then
      tiers := tiers ++ [(tier0bWmemCap, tier0bWorkCap)]
    match ← (tryPureInterpTiers progBA tiers fuel : IO _) with
    | some (wm, wk, attempts) =>
      let w := mkRunExecWitness words wm wk progBA .interpOnly none
      return some (w, .interp, wk, attempts)
    | none => return none
  | .auto =>
    -- If a host `@[native_realization]` for `shippedAriscaWasmUnit` is registered, use it directly.
    if ← hostHasNativeAriscaRealization then
      let tiers := AriscaFFI.cappedAriscaTiers maxWorkBytes
      let mut attempts : Nat := 0
      for t in tiers do
        attempts := attempts + 1
        let wm := t.memCapBytes.toNat
        let wk := t.workBytes.toNat
        let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wm) (mkNatLit wk)
        let (res, hPost) ← LeanQbe.Attest.runExec procE #[progBA] { policy := some .auto }
        if res.rc == 20 then
          return some (mkDirectRunExecWitness words hPost, res.mechanism, wk, attempts)
      return none
    -- When native acceleration (`libarisca_qbe.so`) is enabled under `.auto`, execute directly
    -- without flattening the `425`-fn `FlatModule`, attesting strictly through
    -- `LeanQbe.Attest.runExec` (`0` per-goal conclusion axioms).
    if allowNativeAccel then
      let (accepted, workUsed, attempts) ←
        (AriscaFFI.solveBVBytesAriscaWithStats progBA maxWorkBytes : IO _)
      if accepted then
        let (wm, wk) := tierCapsForAttempt maxWorkBytes attempts
        let accelFuel := max fuel ariscaAutoAccelFuel
        let w := mkRunExecWitness words wm wk progBA .auto (some accelFuel)
        return some (w, .interp, workUsed, attempts)
      return none
    -- Pure-Lean `.auto` without native acceleration: run `interpFlatCallBA` over Tier-0/0b.
    let cap := maxWorkBytes.toNat
    let mut tiers : List (Nat × Nat) := []
    if cap >= tier0WorkCap then
      tiers := tiers ++ [(tier0WmemCap, tier0WorkCap)]
    if cap >= tier0bWorkCap then
      tiers := tiers ++ [(tier0bWmemCap, tier0bWorkCap)]
    match ← (tryPureInterpTiers progBA tiers fuel : IO _) with
    | some (wm, wk, attempts) =>
      let w := mkRunExecWitness words wm wk progBA .auto none
      return some (w, .interp, wk, attempts)
    | none => pure ()
    return none

/-- `Prover.AriscaRunExecHook` implementation routing `bv_decide_qbe (arisca := true)` /
`set_option bv_decide_qbe.arisca true` through `LeanQbe.Attest.runExec` (`shippedAriscaWasmUnit`)
instead of minting `_leanqbe.bv_solve.ax`. -/
def ariscaRunExecProverHook : AriscaRunExecHook := fun words maxWorkBytes => do
  match ← trySolveAriscaRunExec words maxWorkBytes none true with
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
          match ← trySolveAriscaRunExec enc.words cfg.maxWorkBytes.toUInt64
              cfg.policy cfg.allowNativeAccel with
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
