/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.FastParse
public import BvDecideQbe.AriscaRunExecBridge
public import BvDecideQbe.CecInterp
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import BvDecideQbeHost
public import Tier1.Host
public import Tier1.PostKit
public import LeanQbeAttest
public meta import Lean
public meta import Std.Sync.Mutex
public meta import BvDecideQbe.InterpFast
public meta import BvDecideQbe.CecInterp
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.FastInterp.Realization
public meta import LeanQbe.T.Examples.Native.CecProc
public meta import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public meta import BvDecideQbeHost
public meta import Tier1.Host
public meta import Tier1.PostKit
public meta import BvDecideQbe.FastParse
public meta import BvDecideQbe.AriscaRunExecBridge
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.BvSolveRunExec
public meta import BvDecideQbe.CecEncode
public meta import BvDecideQbe.CecHints
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.TacticImpl
public meta import Lean.Elab.Tactic.Grind.Basic
meta import LeanQbe.T.Native.Std3GuardElab

/-!
# `runExec`-Backed Combinational CEC Dispatch for `bv_decide_qbe.cec` (`BvDecideQbe.CecFFI`)

Routes `cec_decide`, `bv_decide_qbe (cec := true)`, `solveBvpCecWithStats`, and
`checkCecBytesWithStats` exclusively through `LeanQbe.Attest.runExec` / `probeExec` over
`cecProc` (`LeanQbe.T.Examples.Native.CecProc`, `520`-fn closed `cecUnit`, backed by
`Tier1.Host.Cec{X64,Arm64}` natively on Linux x86-64 / AArch64 and pure verified `.interp`
fallback via `cecInterpRealization`):
- Zero `@[extern]` C FFI shims and zero per-goal conclusion axioms.
- Miters `<= maxKernelFraigGates` (`256` gates default) close in-kernel via `Cec.verifyBvpFraig`
  (`<= std3`, `0` custom axioms).
- Larger miters probe via `LeanQbe.Attest.probeExec` (`0` axioms on CEX or rejection) and certify
  via `LeanQbe.Attest.runExec` + `unsat_of_cec_packed` (`<= std3 + LeanQbeAttest`).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.CecFFI

export BvDecideQbe.AriscaRunExecBridge (
  cecAcceptRc
  cecSatRc
  CecStatus
  CecStats
  estimateCecWorkBytes
  unsat_of_cec_packed
)

abbrev minWorkBytes : Nat := BvDecideQbe.AriscaRunExecBridge.cecMinWorkBytes
abbrev minInterpWorkBytes : Nat := BvDecideQbe.AriscaRunExecBridge.cecMinInterpWorkBytes
abbrev defaultMaxWorkBytes : UInt64 := BvDecideQbe.AriscaRunExecBridge.cecDefaultMaxWorkBytes

end BvDecideQbe.CecFFI

end

public meta section

namespace BvDecideQbe.CecFFI

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Native.CecProc
open BvDecideQbe
open BvDecideQbe.AriscaRunExecBridge

private def cecPadFiGuard : FiProcGuard cecUnit where
  fn := "cec_check_bytes"
  check abi inputs :=
    if hsz : abi.scratch.size = 1 then
      let wk := abi.scratch[0]'(by omega)
      if habi : abi = cecPadAbi wk then
        if hba : nativeArenaDomBA (cecPadAbi wk) inputs maxNativeArenaBytes = true then
          have hdom : cecPadDom wk (baInputs inputs) = true := nativeArenaDom_of_ba hba
          some ⟨habi ▸ QbeCallSpec.monoDom (fun _ hd => by
            have heq := of_decide_eq_true hd; subst heq; exact hdom)
            (cecPad_callSpec wk)⟩
        else none
      else none
    else none

private initialize gCecFi : Std.Mutex (Option CompiledProgram) ← Std.Mutex.new none

/-- Lazily compile and cache `Pack64VM` `CompiledProgram` for `cecUnit` (`520` fns) on a worker
task so `Std3Guard` IR closure scanning does not charge the caller's thread-local heartbeats. -/
private def getCecFi : IO CompiledProgram :=
  gCecFi.atomically do
    match ← get with
    | some cp => return cp
    | none =>
      let t ← IO.asTask do
        loadFastInterpProgram cecUnit cecUnit_externs {} #[cecPadFiGuard] 500_000_000
      match ← IO.ofExcept (← IO.wait t) with
      | .ok cp =>
        set (some cp)
        return cp
      | .error e =>
        throw (IO.userError s!"CecFFI: FastInterp compile failed: {repr e}")

/-- Warm `Std3Guard`'s process-wide `(ImportStamp, {})` closure cache for `cecProc` and
`cecInterpRealLit` on a worker task (`O(1)` when already warm, `0` main-thread heartbeats). -/
private def warmCecAttestStd3 : MetaM Unit := do
  let env ← getEnv
  let opts ← getOptions
  let hasNat ← Tier1.Host.hostHasNativeRealization ``cecUnit
  let t ← (IO.asTask (prio := .dedicated) do
    let act : CoreM Unit := do
      LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``cecProc
      unless hasNat do
        LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``BvDecideQbe.CecInterp.cecInterpRealLit
    let _ ← act.toIO { fileName := "<cec-std3>", fileMap := default, options := opts,
                       maxHeartbeats := 0 } { env } : IO _)
  IO.ofExcept (← (IO.wait t : IO _))

private initialize gCecStats : Std.Mutex CecStats ← Std.Mutex.new {}

/-- Read current diagnostic counters for CEC `probeExec`/`runExec` invocations. -/
def getCecStats : IO CecStats :=
  gCecStats.atomically get

/-- Reset diagnostic counters (used by tests). -/
def resetCecStats : IO Unit :=
  gCecStats.atomically (set ({} : CecStats))

/-- Whether the physical host has a registered `@[native_realization]` for `cecUnit`
(`cecRealX64` on Linux x86-64, `cecRealArm64` on Linux AArch64). -/
def hostHasNativeCecRealization : MetaM Bool :=
  Tier1.Host.hostHasNativeRealization ``cecUnit

def findAttestObsAxiom (hPost : Expr) : Name :=
  (hPost.getUsedConstants.find? fun c =>
    let s := c.toString
    (s.splitOn "_interp_obs").length > 1 || (s.splitOn "_native_obs").length > 1).getD .anonymous

/-- Close `reflectedExpr.Unsat` in `O(1)` proof AST size from `runExec`'s `cecPost` proof
and `FastParse.parsePackedWords`. -/
def buildPackedCecUnsatProof (words : Array Nat) (hPost : Expr)
    (reflectedExpr : Expr) : MetaM Expr := do
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let (sb0, sb1, outsE) := (parts.inSbs[0]!, parts.inSbs[1]!, parts.outsE)
  let wc := words.size
  let pk := packU32WordsArray words
  let wcE := mkRawNatLit wc
  let pkE := mkRawNatLit pk
  let bvLogTy := mkConst ``BVLogicalExpr []
  let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
  let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
  let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
  let sbTy := mkConst ``SizedBytes []
  let optSbTy := mkApp (mkConst ``Option [0]) sbTy
  let someSb0 := mkApp2 (mkConst ``Option.some [0]) sbTy sb0
  let hprob := mkApp2 (mkConst ``Eq.refl [1]) optSbTy someSb0
  return mkAppN (mkConst ``unsat_of_cec_packed [])
    #[wcE, pkE, reflectedExpr, sb0, sb1, outsE, hPost, hparse, hprob]

private def withAttestHeartbeats {α : Type} (act : MetaM α) : MetaM α := do
  let cctx ← readThe Core.Context
  let cstate ← getThe Core.State
  let mctx ← readThe Meta.Context
  let mstate ← getThe Meta.State
  let t ← (IO.asTask (prio := .dedicated) do
    (act.run mctx mstate).toIO { cctx with maxHeartbeats := 0 } cstate : IO _)
  match ← (IO.wait t : IO _) with
  | .ok ((val, mstate'), cstate') =>
    set (mstate' : Meta.State)
    set (cstate' : Core.State)
    return val
  | .error e =>
    throwError "{e}"

private def mkCecRunExecWitness (words : Array Nat) (workCap : Nat)
    (probBA hintsBA : ByteArray) (cfg : ExecConfig) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => withAttestHeartbeats do
    warmCecAttestStd3
    let procE := mkApp (mkConst ``cecProc) (mkNatLit workCap)
    let (res, hPost) ← LeanQbe.Attest.runExec procE #[probBA, hintsBA] cfg
    unless res.rc == cecAcceptRc do
      throwError "cec_decide: runExec returned rc={res.rc} (expected 20)"
    let axName := findAttestObsAxiom hPost
    return (axName, ← buildPackedCecUnsatProof words hPost reflectedExpr)

/-- Check a `CEC2` problem buffer against an untrusted `CEH2` hints buffer via
`LeanQbe.Attest.probeExec` over `cecProc` (`0` axioms minted during probing), retrying `2x`
workspace up to `min cecDefaultMaxWorkBytes maxWorkBytes` on rejection.
Returns `(status, workBytesUsed, attempts)`. -/
def checkCecBytesWithStats (prob hints : ByteArray)
    (initWorkBytes : Nat := cecMinWorkBytes)
    (maxWorkBytes : UInt64 := cecDefaultMaxWorkBytes)
    (cfg : ExecConfig := {}) : MetaM (CecStatus × Nat × Nat) := do
  let (pol, _) ← resolvePolicyFuel cfg
  let hasNat ← hostHasNativeCecRealization
  let useInterpSizing := pol == .interpOnly || (pol == .auto && !hasNat)
  let floorBytes := if useInterpSizing then cecMinInterpWorkBytes else cecMinWorkBytes
  let clampedMax := min cecDefaultMaxWorkBytes.toNat (max floorBytes maxWorkBytes.toNat)
  let initBytes := min clampedMax (max floorBytes initWorkBytes)
  let maxGrow := if useInterpSizing then initBytes * 64 else initBytes * 8
  let mut curBytes := initBytes
  let mut attempts := 0
  let mut lastStatus : CecStatus := .reject
  let mut usedBytes := curBytes
  let useFiProbe := pol == .auto && !hasNat
  let fiCp? ← if useFiProbe then some <$> (getCecFi : IO _) else pure none
  let pad0 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
  let rem8 := (8 + prob.size + hints.size) % 8
  let tailPad := ByteArray.mk (Array.replicate ((8 - rem8) % 8) 0)
  for _ in [:8] do
    Core.checkSystem "bv_decide_qbe.cec"
    attempts := attempts + 1
    let rc ← match fiCp? with
      | some cp =>
        match ← (cp.runRaw "cec_check_bytes" (cecPadAbi curBytes)
            #[pad0, prob, hints, tailPad] none : IO _) with
        | .ok out => pure out.rc
        | .error _ => pure 0
      | none =>
        warmCecAttestStd3
        let procE := mkApp (mkConst ``cecProc) (mkNatLit curBytes)
        let res ← withAttestHeartbeats <|
          LeanQbe.Attest.probeExec procE #[prob, hints] #[] cfg
        pure res.rc
    usedBytes := curBytes
    if rc == cecAcceptRc then
      lastStatus := .accept
      break
    else if rc == cecSatRc then
      lastStatus := .sat
      break
    else
      lastStatus := .reject
      if curBytes >= clampedMax || curBytes >= maxGrow then
        break
      curBytes := min clampedMax (curBytes * 2)
  (gCecStats.atomically do
    modify fun s => {
      calls := s.calls + 1
      accepts := s.accepts + (if lastStatus == .accept then 1 else 0)
      sats := s.sats + (if lastStatus == .sat then 1 else 0)
      rejects := s.rejects + (if lastStatus == .reject then 1 else 0)
    } : IO Unit)
  return (lastStatus, usedBytes, attempts)

/-- Convenience wrapper returning only `CecStatus` (`0` axioms minted). -/
def checkCecBytes (prob hints : ByteArray)
    (initWorkBytes : Nat := cecMinWorkBytes)
    (maxWorkBytes : UInt64 := cecDefaultMaxWorkBytes)
    (cfg : ExecConfig := {}) : MetaM CecStatus := do
  return (← checkCecBytesWithStats prob hints initWorkBytes maxWorkBytes cfg).1

end BvDecideQbe.CecFFI

namespace BvDecideQbe

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open LeanQbe.T.Native
open BvDecideQbe.AriscaRunExecBridge
open BvDecideQbe.CecFFI

private def nextPow2Cec (n : Nat) : Nat :=
  if n <= 1 then 1 else 1 <<< (Nat.log2 (n - 1) + 1)

/-- Size `.interp` CEC scratch workspace so `sub_avail >= 768 KiB` whenever Kitten local cone SAT
may run (avoiding slow Tier-2 `kissat_solve_bytes` fallback on `128`-bit miters while staying
compact at `1..2 MiB`). -/
private def estimateInterpCecWorkBytes (nPi nGates nOut : Nat) (isCexOnly : Bool) : Nat :=
  let origLen := nPi + 1 + nGates
  let newCap := ((origLen + 4 * nOut + 1) / 2) * 2
  let htCap := max 16 (nextPow2Cec (2 * newCap))
  let fixedAig := 1024 + origLen * 12 + newCap * 20 + htCap * 4 + nOut * 8
  if isCexOnly then
    nextPow2Cec (max cecMinInterpWorkBytes (fixedAig + 1024))
  else
    let dimacsWant := min (128 * newCap + 128) (4 * 1024 * 1024)
    let want := fixedAig + dimacsWant + 768 * 1024
    nextPow2Cec (max LeanQbe.T.Examples.Native.CecProc.cecWorkCapKitten want)

/-- Certified `BVP1` CEC v2 solver entrypoint routed exclusively through kernel `verifyBvpFraig`
(`<= maxKernelFraigGates`, `<= std3`) and `LeanQbe.Attest.runExec` over `cecProc`
(`<= std3 + LeanQbeAttest`, zero per-goal conclusion axioms). -/
def solveBvpCecWithStats (words : Array Nat)
    (maxWorkBytes : UInt64 := BvDecideQbe.defaultMaxWorkBytes)
    (maxKernelFraigGates : Nat := defaultMaxKernelFraigGates)
    (cfg : ExecConfig := {}) : MetaM CecSolveOutcome := do
  let t0 ← IO.monoNanosNow
  let some prob := encodeBvpWordsToCec2 words
    | return { result := .reject }
  let t1 ← IO.monoNanosNow
  let hintOut := produceCec2Hints prob
  let t2 ← IO.monoNanosNow
  let (pol, _) ← resolvePolicyFuel cfg
  if pol == .kernelOnly then
    let res : CecSolveResult :=
      if let some cexWs := hintOut.cexWords? then
        .sat (some cexWs)
      else if prob.gates.size <= maxKernelFraigGates then
        match hintOut.fraigProof? with
        | some (propFuel, proofSteps) =>
          .unsat (mkFraigProofWitness words propFuel proofSteps) true
        | none => .reject
      else
        .reject
    return {
      result := res
      nPi := prob.nPi
      aigGates := prob.gates.size
      nOut := prob.outs.size
      hintsBytes := hintOut.bytes.size
      nMerged := hintOut.nMerged
      nOps := hintOut.nOps
      bitblastNs := t1 - t0
      hintGenNs := t2 - t1
      cecVerifyNs := 0
      workBytesUsed := 0
      attempts := 1
    }
  if prob.gates.size <= maxKernelFraigGates then
    if let some (propFuel, proofSteps) := hintOut.fraigProof? then
      return {
        result := .unsat (mkFraigProofWitness words propFuel proofSteps) true
        nPi := prob.nPi
        aigGates := prob.gates.size
        nOut := prob.outs.size
        hintsBytes := hintOut.bytes.size
        nMerged := hintOut.nMerged
        nOps := hintOut.nOps
        bitblastNs := t1 - t0
        hintGenNs := t2 - t1
        cecVerifyNs := 0
        workBytesUsed := 0
        attempts := 1
      }
  let hasNat ← hostHasNativeCecRealization
  let useInterp := pol == .interpOnly || (pol == .auto && !hasNat)
  let initCecWork :=
    if useInterp then
      estimateInterpCecWorkBytes prob.nPi prob.gates.size prob.outs.size hintOut.cexWords?.isSome
    else estimateCecWorkBytes prob.nPi prob.gates.size prob.outs.size
  let (status, workUsed, attempts) ←
    checkCecBytesWithStats prob.bytes hintOut.bytes initCecWork maxWorkBytes cfg
  let t3 ← IO.monoNanosNow
  let res : CecSolveResult :=
    match status with
    | .accept =>
      match (if prob.gates.size <= maxKernelFraigGates then hintOut.fraigProof? else none) with
      | some (propFuel, proofSteps) =>
        .unsat (mkFraigProofWitness words propFuel proofSteps) true
      | none =>
        .unsat (mkCecRunExecWitness words workUsed prob.bytes hintOut.bytes cfg) false
    | .sat => .sat hintOut.cexWords?
    | .reject => .reject
  return {
    result := res
    nPi := prob.nPi
    aigGates := prob.gates.size
    nOut := prob.outs.size
    hintsBytes := hintOut.bytes.size
    nMerged := hintOut.nMerged
    nOps := hintOut.nOps
    bitblastNs := t1 - t0
    hintGenNs := t2 - t1
    cecVerifyNs := t3 - t2
    workBytesUsed := workUsed
    attempts := attempts
  }

/-- `Prover.CecRunExecHook` implementation routing `cec_decide` and `bv_decide_qbe (cec := true)`
through `solveBvpCecWithStats` (`LeanQbe.Attest.runExec` over `cecProc`). -/
def cecRunExecProverHook : CecRunExecHook :=
  fun words maxWorkBytes maxKernelFraigGates =>
    solveBvpCecWithStats words maxWorkBytes maxKernelFraigGates

@[tactic bvDecideQbeStx]
def evalBvDecideQbeCecRunExec : Tactic := fun stx =>
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withCecRunExecHook cecRunExecProverHook (evalBvDecideQbe stx)

@[grind_tactic bvDecideQbeGrindStx]
def evalBvDecideQbeGrindCecRunExec : Grind.GrindTactic := fun stx =>
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withCecRunExecHook cecRunExecProverHook (evalBvDecideQbeGrind stx)

end BvDecideQbe

end
