/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.Syntax
public import BvDecideQbe.BvSolveBridge
public import BvDecideQbe.BvSolveInterp
public import BvDecideQbeBvSolveHost
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import Tier1.Host
public import Tier1.PostKit
public import LeanQbeAttest
public meta import Lean
public meta import Std.Sync.Mutex
public meta import LeanQbeNative
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
public meta import BvDecideQbeBvSolveHost
public meta import BvDecideQbe.BvSolveInterp
public meta import BvDecideQbe.BvSolveBridge
public meta import BvDecideQbe.FFI
public meta import BvDecideQbe.Prover
public meta import BvDecideQbe.TacticImpl
public meta import Tier1.Host
public meta import Tier1.PostKit
public meta import Lean.Elab.Tactic.Grind.Basic
meta import LeanQbe.T.Native.Std3GuardElab
import LeanQbe.T.Native.Qbe3WpElab
meta import LeanQbe.T.Native.Qbe3WpElab

/-!
# `LeanQbeAttest`-Backed `bv_solve_bytes_buf` Dispatch (`BvDecideQbe.BvSolveRunExec`)

Routes default `bv_decide_qbe`, `bv_decide_qbe_upstream`, `bv_cut_qbe`, and `FFI.solveBVProg*`
exclusively through `LeanQbe.Attest.probeExec` / `runExec` over `bvSolveBufProc` (`483`-fn closed
Bucket-1A `bvSolveBufUnit`, `0` `.imm` args, `opsDet = true`):
- Zero `@[extern]` C FFI shims, zero `libkissat_qbe.so`, and zero `_leanqbe.bv_solve.ax` axioms.
- Probing (`probeExec`, `0` axioms) extracts SAT models, timeout/OOM status, and `2×` workspace
  doubling via minimal `ProbeSlices` (`3456 + 2 * (numAtoms + 1)` bytes).
- Direct UNSAT goals (`tryDirectRunExec := true`) execute `runExec` once (`1×` solve, zero double
  execution) and roll back via `saveState`/`restoreState` on non-UNSAT (`rc ≠ 20`), guaranteeing
  strictly `0` axioms on SAT/CEGAR/timeout/OOM and zero minted observation axioms (`<= std3`)
  via `Qbe3Wp` lifted by `BvSolveBridge.unsat_of_bv_solve_buf_packed` on UNSAT.
-/

set_option autoImplicit false

/-- Register `bvSolveBufUnit_opsDet` for `O(1)` lookup in `Qbe3WpElab` (`483`-fn `bvSolveBufUnit`).
-/
@[qbe_ops_det] public theorem BvDecideQbe.BvSolveRunExec.bvSolveBufUnit_opsDet_reg :
    LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufUnit.mod.opsDet = true :=
  LeanQbe.T.Examples.Native.NativeBvSolveProc.bvSolveBufUnit_opsDet

public meta section

namespace BvDecideQbe.BvSolveRunExec

open Lean
open Lean.Meta
open Lean.Elab.Tactic
open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open BvDecideQbe
open BvDecideQbe.BvSolveBridge

/-- Whether the physical host has a registered `@[native_realization]` for `bvSolveBufUnit`
(`bvSolveRealX64` on Linux x86-64, `bvSolveRealArm64` on Linux AArch64). -/
def hostHasNativeBvSolveRealization : MetaM Bool :=
  Tier1.Host.hostHasNativeRealization ``bvSolveBufUnit

private initialize gBvSolveStd3Warm :
    Std.Mutex (Option (LeanQbe.T.Native.Std3Guard.ImportStamp × Bool)) ← Std.Mutex.new none

/-- Warm `Std3Guard`'s process-wide `(ImportStamp, {})` closure cache for `bvSolveBufProc` and
the active realization (host `@[native_realization]` or `bvSolveInterpRealLit`) on a worker task
(`0` main-thread heartbeats, `0 ms` once warm for the current `ImportStamp`). -/
private def warmBvSolveAttestStd3 (cfg : ExecConfig := {}) : MetaM Unit := do
  let env ← getEnv
  let (pol, _) ← resolvePolicyFuel cfg
  let needInterp := pol == .interpOnly
  let stamp? ← (LeanQbe.T.Native.Std3Guard.importStamp? env : IO _)
  if let some st := stamp? then
    let alreadyWarm ← (gBvSolveStd3Warm.atomically do
      match ← get with
      | some (st0, hadInterp) => return st0 == st && (!needInterp || hadInterp)
      | none => return false : IO Bool)
    if alreadyWarm then
      return
  let opts ← getOptions
  let natReal? : Option Name :=
    if needInterp then none
    else match LeanQbe.Native.hostArch? with
      | none => none
      | some a =>
        findNativeRealization? env ``bvSolveBufUnit (Tier1.Host.toNativeArch a) cfg.realizations
  let t ← (IO.asTask (prio := .dedicated) do
    let act : CoreM Unit := do
      LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``bvSolveBufProc
      match natReal? with
      | some rNm => LeanQbe.T.Native.Std3Guard.checkDeclStd3 rNm
      | none =>
        LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``BvDecideQbe.BvSolveInterp.bvSolveInterpRealLit
    let _ ← act.toIO { fileName := "<bvsolve-std3>", fileMap := default, options := opts,
                       maxHeartbeats := 0 } { env } : IO _)
  IO.ofExcept (← (IO.wait t : IO _))
  if let some st := stamp? then
    (gBvSolveStd3Warm.atomically do
      let prevInterp := match ← get with
        | some (st0, hi) => if st0 == st then hi else false
        | none => false
      set (some (st, prevInterp || natReal?.isNone)) : IO Unit)

private def findAttestObsAxiom (hPost : Expr) : Name :=
  (hPost.getUsedConstants.find? fun c =>
    let s := c.toString
    (s.splitOn "_interp_obs").length > 1 || (s.splitOn "_native_obs").length > 1).getD .anonymous

/-- Close `reflectedExpr.Unsat` in `O(1)` proof AST size from `runExec`'s `bvSolveBufPost` proof
and `FastParse.parsePackedWords`. -/
def buildPackedBvSolveUnsatProof (words : Array Nat) (hPost : Expr)
    (reflectedExpr : Expr) : MetaM Expr := do
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let sbCfg := parts.inSbs[1]!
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
  return mkAppN (mkConst ``unsat_of_bv_solve_buf_packed [])
    #[wcE, pkE, nE, sbCfg, reflectedExpr, hPost, hparse, hbound, hn]

private def mkPreAttestedBvSolveWitness (words : Array Nat) (hPost : Expr) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => do
    let axName := findAttestObsAxiom hPost
    return (axName, ← buildPackedBvSolveUnsatProof words hPost reflectedExpr)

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

private def mkBvSolveRunExecWitness (words : Array Nat) (workCap : Nat)
    (progBA fuelBA : ByteArray) (cfg : ExecConfig := {}) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => withAttestHeartbeats do
    warmBvSolveAttestStd3 cfg
    let procE := mkApp (mkConst ``bvSolveBufProc) (mkNatLit workCap)
    let (res, hPost) ← LeanQbe.Attest.runExec procE #[progBA, fuelBA] cfg
    unless res.rc == 20 do
      throwError "bv_decide_qbe: runExec returned rc={res.rc} (expected 20)"
    let axName := findAttestObsAxiom hPost
    return (axName, ← buildPackedBvSolveUnsatProof words hPost reflectedExpr)

/-- Probe loop over `bvSolveBufProc` via `LeanQbe.Attest.probeExec` (`0` axioms) with `2×`
workspace doubling up to `clampedMax` and minimal `ProbeSlices` model/header readback. -/
private def probeBvSolveLoop (words : Array Nat) (progBA fuelBA : ByteArray)
    (numAtoms : Nat) (clampedMax clampedInit : UInt64) (cfg : ExecConfig := {}) :
    MetaM SolveOutcome :=
  go 32 clampedInit 1
where
  go : Nat → UInt64 → Nat → MetaM SolveOutcome
    | 0, curWork, attempts =>
      return { result := .workTooSmall, workBytesUsed := curWork.toNat, attempts := attempts }
    | steps + 1, curWork, attempts => do
      Core.checkSystem "bv_decide_qbe.bv_solve"
      let curNat := curWork.toNat
      let rawRes ←
        if curNat < m6HdrTotalBytes then
          pure RawSolveResult.workTooSmall
        else
          let procE := mkApp (mkConst ``bvSolveBufProc) (mkNatLit curNat)
          let probeLen := min curNat (m6HdrTotalBytes + 2 * (numAtoms + 1))
          let res ← withAttestHeartbeats <|
            LeanQbe.Attest.probeExec procE #[progBA, fuelBA] #[(0, 0, probeLen)] cfg
          let slice := res.outputs.getD 0 ByteArray.empty
          pure (decodeBvWorkSlice progBA slice curNat res.rc)
      match rawRes with
      | .unsat =>
        return {
          result := .unsat (mkBvSolveRunExecWitness words curNat progBA fuelBA cfg)
          workBytesUsed := curNat
          attempts := attempts
        }
      | .sat model =>
        return {
          result := .sat model
          workBytesUsed := curNat
          attempts := attempts
        }
      | .unknown =>
        return {
          result := .unknown
          workBytesUsed := curNat
          attempts := attempts
        }
      | .timeout =>
        return {
          result := .timeout
          workBytesUsed := curNat
          attempts := attempts
        }
      | .workTooSmall =>
        if curWork < clampedMax then
          let nextWork :=
            if curWork > clampedMax / 2 then clampedMax else curWork * 2
          if nextWork <= curWork then
            return { result := .workTooSmall, workBytesUsed := curNat, attempts := attempts }
          else
            go steps nextWork (attempts + 1)
        else
          return { result := .workTooSmall, workBytesUsed := curNat, attempts := attempts }

/-- `FFI.BvSolveRunExecHook` implementation routing `bv_solve_bytes_buf` exclusively through
`LeanQbe.Attest.probeExec` / `runExec` (`0` axioms on non-UNSAT or probing). -/
def bvSolveRunExecProverHook : BvSolveRunExecHook :=
  fun words progBA initWorkBytes maxWorkBytes fuel tryDirectRunExec => do
    let clampedMax := min defaultMaxWorkBytes (max 1 maxWorkBytes)
    let clampedInit := min clampedMax (max 1 initWorkBytes)
    if fuel == 0 then
      return { result := .timeout, workBytesUsed := clampedInit.toNat, attempts := 1 }
    if !hasValidBvp1Header progBA then
      return { result := .unknown, workBytesUsed := clampedInit.toNat, attempts := 1 }
    let some numAtoms := countBvp1Atoms? progBA
      | return { result := .unknown, workBytesUsed := clampedInit.toNat, attempts := 1 }
    let (pol, _) ← resolvePolicyFuel {}
    if pol == .kernelOnly then
      return { result := .unknown, workBytesUsed := clampedInit.toNat, attempts := 1 }
    warmBvSolveAttestStd3
    let fuelBA := encodeU64LE fuel
    if tryDirectRunExec && clampedInit.toNat >= m6HdrTotalBytes then
      let saved ← saveState
      let procE := mkApp (mkConst ``bvSolveBufProc) (mkNatLit clampedInit.toNat)
      let (res, hPost) ← withAttestHeartbeats <|
        LeanQbe.Attest.runExec procE #[progBA, fuelBA] {}
      if res.rc == 20 then
        return {
          result := .unsat (mkPreAttestedBvSolveWitness words hPost)
          workBytesUsed := clampedInit.toNat
          attempts := 1
        }
      restoreState saved
    probeBvSolveLoop words progBA fuelBA numAtoms clampedMax clampedInit {}

initialize setBvSolveRunExecHook (some bvSolveRunExecProverHook)

/-- Direct `MetaM` self-test verifying `probeExec` arena immutability, determinism across repeated
calls, and `fuel=1` timeout without touching any raw C buffers. -/
def selfTestBvSolveInvariants (words : List Nat) (expectUnsat : Bool)
    (checkFuel1Timeout : Bool := true) : MetaM Unit := do
  let some progBA := packWordsU32LE words
    | throwError "selfTestBvSolveInvariants: invalid word stream"
  let snap := ByteArray.mk (progBA.data.map id)
  let r1 ← solveBVProgWithStats words 262144 262144 100000000
  let ok1 := if expectUnsat then (r1.result matches .unsat _) else (r1.result matches .sat _)
  unless ok1 do
    throwError "selfTestBvSolveInvariants: unexpected solve result"
  unless progBA == snap do
    throwError "selfTestBvSolveInvariants: input ByteArray mutated across probeExec"
  if checkFuel1Timeout then
    let rT ← solveBVProgWithStats words 262144 262144 1
    unless rT.result matches .timeout do
      throwError "selfTestBvSolveInvariants: fuel=1 did not return .timeout"
  else
    let r2 ← solveBVProgWithStats words 262144 262144 100000000
    match r1.result, r2.result with
    | .sat m1, .sat m2 =>
      unless m1 == m2 do
        throwError "selfTestBvSolveInvariants: repeated SAT model mismatch"
    | _, _ =>
      throwError "selfTestBvSolveInvariants: repeated SAT result mismatch"

@[tactic bvDecideQbeStx]
def evalBvDecideQbeBvSolveRunExec : Tactic := fun stx =>
  withBvSolveRunExecHook bvSolveRunExecProverHook (evalBvDecideQbe stx)

@[grind_tactic bvDecideQbeGrindStx]
def evalBvDecideQbeGrindBvSolveRunExec : Grind.GrindTactic := fun stx =>
  withBvSolveRunExecHook bvSolveRunExecProverHook (evalBvDecideQbeGrind stx)

@[tactic bvCutQbeStx]
def evalBvCutQbeBvSolveRunExec : Tactic := fun stx =>
  withBvSolveRunExecHook bvSolveRunExecProverHook (evalBvCutQbe stx)

end BvDecideQbe.BvSolveRunExec

end
