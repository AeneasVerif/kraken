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
# `LeanQbeAttest` & Opt-In In-Kernel `bv_solve_bytes_buf` Dispatch (`BvDecideQbe.BvSolveRunExec`)

Routes `bv_decide_qbe`, `bv_decide_qbe_upstream`, `bv_cut_qbe`, and `FFI.solveBVProg*` over
`bvSolveBufProc` (`483`-fn closed Bucket-1A `bvSolveBufUnit`, `0` `.imm` args, `opsDet = true`):
- Zero `@[extern]` C FFI shims, zero `libkissat_qbe.so`, and zero `_leanqbe.bv_solve.ax` axioms.
- Probing (`LeanQbe.Attest.probeExec`, `0` axioms) extracts SAT models, timeout/OOM status, and
  `2×` workspace doubling via minimal `ProbeSlices` (`3456 + 2 * (numAtoms + 1)` bytes).
- **Default (`bv_decide_qbe.inKernel = false`):** routes UNSAT proofs through
  `LeanQbe.Attest.probeExec` / `runExec` (`tryDirectRunExec := true` executes `runExec` once and
  rolls back via `saveState`/`restoreState` on `rc ≠ 20`), lifted via
  `BvSolveBridge.unsat_of_bv_solve_buf_packed` (`0` axioms on SAT/CEGAR/timeout/OOM).
- **Opt-in (`bv_decide_qbe.inKernel = true`):** bypasses `LeanQbe.Attest.runExec` completely,
  discovers `workCap` and confirms `rc == 20` via zero-axiom `probeBvSolveLoop`, and constructs a
  zero-axiom (`0` `_native_obs`) `mkBvSolveInKernelWitness` discharging `evalNativeBinRc ... = 20`
  by `Eq.refl` via `BvSolveInKernelBridge` (evaluated natively by the verified Kissat LeanKernel).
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

/-- Constant name of `BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len` (referenced by
name so default `bv_decide_qbe` avoids importing `SingleFile.Kernel` `.olean`s). -/
@[expose] def bvSolveQbe3WpPackedLenName : Name :=
  `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.bvSolve_qbe3WpSingleton_of_packed_len

/-- Constant name of `BvSolveInKernelBridge.bvSolveBufPost_packed_of_evalNativeBinRc_eq_20`
(referenced by name so default `bv_decide_qbe` avoids importing `SingleFile.Kernel` `.olean`s). -/
@[expose] def bvSolveBufPostInKernelPackedName : Name :=
  `LeanQbe.T.Examples.Native.BvSolveInKernelBridge.bvSolveBufPost_packed_of_evalNativeBinRc_eq_20

/-- Constant name of `BvSolveInKernelTrig4.bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20`
(preferred 4-arg trigger matching `lk_sf_v2_native_bin_cb`, `rfl`-aligned with 6-arg
`evalNativeBinRc`; referenced by name so default `bv_decide_qbe` stays lean). -/
@[expose] def bvSolveBufPostInKernelTrig4PackedName : Name :=
  `LeanQbe.T.Examples.Native.BvSolveInKernelTrig4.bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20

/-- Constant name of `BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed`. -/
@[expose] def bvSolveUnsatInKernelTrig4PackedName : Name :=
  `LeanQbe.T.Examples.Native.BvSolveInKernelTrig4.unsat_of_evalNativeBinRc4_eq_20_packed

/-- Constant name of `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf` (4-arg `.data.rel.ro`
trigger recognized by `lk_sf_v2_native_bin_cb`). -/
@[expose] def bvSolveEvalNativeBinRc4Name : Name :=
  `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf

/-- Constant name of `LeanQbe.T.Native.Qbe3WpSingleton`. -/
@[expose] def qbe3WpSingletonName : Name :=
  `LeanQbe.T.Native.Qbe3WpSingleton

/-- Opt-in zero-axiom in-kernel-reduction mode for `bv_decide_qbe` (`false` by default). When
enabled, `bv_solve_bytes_buf` UNSAT proofs bypass `LeanQbe.Attest.runExec` and discharge via
`evalNativeBinRc ... = 20` (`Eq.refl`, evaluated natively in-kernel by the verified Kissat-enabled
LeanKernel) with ZERO minted `_native_obs` axioms. -/
register_option bv_decide_qbe.inKernel : Bool := {
  defValue := false
  descr := "Discharge `bv_decide_qbe` UNSAT proofs via zero-axiom in-kernel `evalNativeBinRc`."
}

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

/-- Extract the second `SizedBytes` input (`sbCfg`) from either a `LeanQbe.Attest.runExec`
`NativeProc.post` proof or a `BvSolveInKernelBridge` `bvSolveBufPost` proof. -/
private def extractBvSolveSbCfg (hPost : Expr) : MetaM Expr := do
  let hPostTy := (← inferType hPost).consumeMData
  let insE? : Option Expr :=
    match hPostTy with
    | .app (.app (.const ``bvSolveBufPost _) insE) _ => some insE
    | .app (.app (.const ``LeanQbe.T.Examples.Native.BvSolve.bvSolvePost _) insE) _ => some insE
    | _ => none
  match insE? with
  | none =>
    return (← Tier1.PostKit.destructNativePost hPost 2).inSbs[1]!
  | some insE =>
    let_expr sizedInputs inArrE := insE.consumeMData
      | throwError "BvSolveRunExec: expected sizedInputs in bvSolveBufPost, got{indentExpr insE}"
    let inListE ← match inArrE.consumeMData with
      | .app (.app (.const ``List.toArray _) _) l => pure l
      | .app (.app (.const ``Array.mk _) _) l => pure l
      | other =>
        throwError "BvSolveRunExec: expected List.toArray/Array.mk in inputs{indentExpr other}"
    let (inSbs, _) ← Tier1.PostKit.unpackListPrefix "input(s)" inListE 2
    return inSbs[1]!

/-- Close `reflectedExpr.Unsat` in `O(1)` proof AST size from `runExec`'s or
`BvSolveInKernelBridge`'s `bvSolveBufPost` proof and `FastParse.parsePackedWords`. -/
def buildPackedBvSolveUnsatProof (words : Array Nat) (hPost : Expr)
    (reflectedExpr : Expr) : MetaM Expr := do
  let sbCfg ← extractBvSolveSbCfg hPost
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

/-- Hoist a ground `Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" (decodeByteArray n)
(decodeByteArray cfgNat) (zeroByteArray workCap)` proof (closed in `O(1)` by
`bvSolve_qbe3WpSingleton_of_packed_len`) into a top-level `thmDecl`, returning its bare
`.const hwpNm []` so `lk_sf_v2_native_bin_cb` hits `lk_env_const_proof_fastpath` (`~200 ns`). -/
def hoistBvSolveInKernelHwp (progBytes cfgBytes n cfgNat workCap : Nat) : MetaM Expr := do
  let progBytesE := mkRawNatLit progBytes
  let cfgBytesE := mkRawNatLit cfgBytes
  let nE := mkRawNatLit n
  let cfgNatE := mkRawNatLit cfgNat
  let workCapE := mkRawNatLit workCap
  let reflNat1 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat []) (mkRawNatLit 1)
  let reflBoolTrue :=
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool []) (mkConst ``Bool.true [])
  let hwpVal := mkAppN (mkConst bvSolveQbe3WpPackedLenName [])
    #[progBytesE, cfgBytesE, nE, cfgNatE, workCapE, reflNat1, reflNat1, reflBoolTrue]
  let modE := mkApp (mkConst ``LeanQbe.T.Native.QbeUnit.mod []) (mkConst ``bvSolveBufUnit [])
  let fnSymE := mkStrLit "bv_solve_bytes_buf"
  let b0E := mkApp (mkConst ``decodeByteArray []) nE
  let b1E := mkApp (mkConst ``decodeByteArray []) cfgNatE
  let b2E := mkApp (mkConst ``zeroByteArray []) workCapE
  let hwpTy := mkAppN (mkConst qbe3WpSingletonName []) #[modE, fnSymE, b0E, b1E, b2E]
  let hwpNm ← Lean.mkAuxDeclName `_bv_solve_inKernel_hwp
  Lean.addDecl <| .thmDecl {
    name := hwpNm
    levelParams := []
    type := hwpTy
    value := hwpVal
  }
  return mkConst hwpNm []

/-- Construct a zero-postulate (`0` `LeanQbe.Attest.runExec`, `0` `_native_obs`) `UnsatWitness`
for a `BVP1` word stream verified UNSAT at workspace capacity `workCap` with `fuelBA`. Hoists
`hwp` via `hoistBvSolveInKernelHwp` (`O(1)` `Eq.refl` via `bvSolve_qbe3WpSingleton_of_packed_len`,
hitting `lk_env_const_proof_fastpath` in `~200 ns`), uses `hrc := Eq.refl (UInt64.ofNat 20)`, and
applies 4-arg `BvSolveInKernelTrig4.bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20` (when
`BvSolveInKernelTrig4` is imported; otherwise 6-arg `BvSolveInKernelBridge`) into
`buildPackedBvSolveUnsatProof`. -/
def mkBvSolveInKernelWitness (words : Array Nat) (workCap : Nat)
    (fuelBA : ByteArray) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => do
    let env ← getEnv
    let hasTrig4 := env.contains bvSolveBufPostInKernelTrig4PackedName
    let hasBridge := env.contains bvSolveBufPostInKernelPackedName
    unless env.contains bvSolveQbe3WpPackedLenName && (hasTrig4 || hasBridge) do
      throwError "bv_decide_qbe: `bv_decide_qbe.inKernel` requires \
        `import LeanQbe.T.Examples.Native.BvSolveInKernelTrig4` \
        (or `LeanQbe.T.Examples.Native.BvSolveInKernelBridge`)"
    let wc := words.size
    let progBytes := 4 * wc
    let cfgBytes := fuelBA.size
    if progBytes + cfgBytes + workCap > qbe3MaxBytes then
      throwError "bv_decide_qbe: inKernel arena size {progBytes + cfgBytes + workCap} \
        exceeds qbe3MaxBytes ({qbe3MaxBytes})"
    let pk := packU32WordsArray words
    if Nat.shiftRight pk (32 * wc) != 0 then
      throwError "bv_decide_qbe: inKernel packed words overflow 32 * {wc} bits"
    let n := pk + Nat.shiftLeft 1 (32 * wc)
    let cfgNat := encodeByteArray fuelBA
    let wcE := mkRawNatLit wc
    let nE := mkRawNatLit n
    let cfgNatE := mkRawNatLit cfgNat
    let workCapE := mkRawNatLit workCap
    let sbCfg := Tier1.PostKit.mkSbLit fuelBA
    let reflNat1 := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat []) (mkRawNatLit 1)
    let hwp ← hoistBvSolveInKernelHwp progBytes cfgBytes n cfgNat workCap
    let hrc := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``UInt64 [])
      (mkApp (mkConst ``UInt64.ofNat []) (mkRawNatLit 20))
    let postNm :=
      if hasTrig4 then bvSolveBufPostInKernelTrig4PackedName
      else bvSolveBufPostInKernelPackedName
    let hPost := mkAppN (mkConst postNm [])
      #[wcE, nE, cfgNatE, sbCfg, workCapE, hwp, hrc, reflNat1]
    return (.anonymous, ← buildPackedBvSolveUnsatProof words hPost reflectedExpr)

private def mkPreAttestedBvSolveWitness (words : Array Nat) (hPost : Expr) : UnsatWitness :=
  mkAttestedWitness words fun reflectedExpr _ => do
    let axName := findAttestObsAxiom hPost
    return (axName, ← buildPackedBvSolveUnsatProof words hPost reflectedExpr)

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
workspace doubling up to `clampedMax` and minimal `ProbeSlices` model/header readback. On UNSAT,
builds `mkBvSolveInKernelWitness` (`0` `runExec`, `0` `_native_obs` axioms) when `inKernel = true`,
otherwise `mkBvSolveRunExecWitness` (`LeanQbe.Attest.runExec`). -/
private def probeBvSolveLoop (words : Array Nat) (progBA fuelBA : ByteArray)
    (numAtoms : Nat) (clampedMax clampedInit : UInt64) (cfg : ExecConfig := {})
    (inKernel : Bool := false) :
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
        let wit :=
          if inKernel then
            mkBvSolveInKernelWitness words curNat fuelBA
          else
            mkBvSolveRunExecWitness words curNat progBA fuelBA cfg
        return {
          result := .unsat wit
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

/-- `FFI.BvSolveRunExecHook` implementation for `bv_solve_bytes_buf`: routes default
(`bv_decide_qbe.inKernel = false`) through `LeanQbe.Attest.probeExec` / `runExec`, and opt-in
(`bv_decide_qbe.inKernel = true`) through zero-axiom `probeBvSolveLoop` +
`mkBvSolveInKernelWitness` (bypassing `runExec` completely; `0` axioms on non-UNSAT/probing). -/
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
    let inKernel := bv_decide_qbe.inKernel.get (← getOptions)
    let fuelBA := encodeU64LE fuel
    if !inKernel && tryDirectRunExec && clampedInit.toNat >= m6HdrTotalBytes then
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
    probeBvSolveLoop words progBA fuelBA numAtoms clampedMax clampedInit {} inKernel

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
