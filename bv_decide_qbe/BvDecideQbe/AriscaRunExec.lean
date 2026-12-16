/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExecBridge
public import BvDecideQbe.AriscaCheckInterp
public import BvDecideQbe.CecFFI
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public import LeanQbe.T.Examples.Native.AriscaWasmShippedDet
public import BvDecideQbeHost
public import Tier1.Host
public import Tier1.PostKit
public import LeanQbeAttest
public meta import Lean
public meta import Std.Sync.Mutex
public meta import BvDecideQbe.InterpFast
public meta import BvDecideQbe.AriscaCheckInterp
public meta import LeanQbeAttest
public meta import LeanQbe.T.Native.ExecConfig
public meta import LeanQbe.T.FastInterp.Realization
public meta import LeanQbe.T.Examples.Native.AriscaWasmShipped
public meta import LeanQbe.T.Examples.Native.AriscaCheck
public meta import LeanQbe.T.Examples.Native.BvDecideUnitsDet
public meta import LeanQbe.T.Examples.Native.AriscaWasmShippedDet
public meta import BvDecideQbeHost
public meta import Tier1.Host
public meta import Tier1.PostKit
public meta import BvDecideQbe.AriscaRunExecBridge
public meta import BvDecideQbe.CecFFI
public meta import BvDecideQbe.BvSolveRunExec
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

Routes `arisca_wasm_decide`, `bv_decide_qbe`'s ARiSCA miter dispatch, and `T2a`
`checkBvpAriscaCertWithStats` (`arisca_check_bytes`) exclusively through `LeanQbe.Attest.runExec`
over `shippedAriscaWasmUnit` (`425` fns) and `ariscaUnit` (`45` fns), plus pure-kernel `<= std3`
verification under `.kernelOnly` (`0` axiom minting sites in this module):
- `.auto`: uses the host `@[native_realization]` directly via `LeanQbe.Attest.runExec`
  (`shippedAriscaRealX64` on Linux x86-64; `ariscaReal` on Linux x86-64 / AArch64; `cecRealX64` /
  `cecRealArm64` via `BvDecideQbe.CecFFI`, minting `<= std3` + `_native_obs`); on hosts without a
  registered `@[native_realization]`, falls back cleanly to pure verified Lean `interpFlatCallBA`
  over Tier-0/0b (`<= std3` + `_interp_obs`).
- `.interpOnly`: executes strictly in pure verified Lean `interpFlatCallBA` (`0` FFI, `0`
  `Code.load`, only `<= std3` + `_interp_obs`).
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
open LeanQbe.T.Exec
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.Native.AriscaWasm
open LeanQbe.T.Examples.Native.AriscaWasmShipped
open LeanQbe.T.Examples.Native.AriscaCheck
open BvDecideQbe
open BvDecideQbe.AriscaRunExecBridge
open BvDecideQbe.CecFFI (findAttestObsAxiom)

private initialize gAriscaStats : Std.Mutex AriscaStats ← Std.Mutex.new {}

/-- Read current ARiSCA `probeExec` invocation counters. -/
def getAriscaStats : IO AriscaStats :=
  gAriscaStats.atomically get

/-- Reset ARiSCA diagnostic counters. -/
def resetAriscaStats : IO Unit :=
  gAriscaStats.atomically (set ({} : AriscaStats))

private def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  (((((((ba.push v.toUInt8)
    |>.push (v >>> 8).toUInt8)
    |>.push (v >>> 16).toUInt8)
    |>.push (v >>> 24).toUInt8)
    |>.push (v >>> 32).toUInt8)
    |>.push (v >>> 40).toUInt8)
    |>.push (v >>> 48).toUInt8)
    |>.push (v >>> 56).toUInt8

private def padTo8 (ba : ByteArray) : ByteArray := Id.run do
  let rem := ba.size % 8
  if rem == 0 then return ba
  let mut out := ba
  for _ in [:8 - rem] do
    out := out.push 0
  return out

private initialize gShippedAriscaFm : Std.Mutex (Option FlatModule) ← Std.Mutex.new none

/-- Lazily decode and cache `shippedAriscaWasmUnit.mod` (`425` fns) once per Lean process. -/
def getShippedAriscaFm : IO FlatModule :=
  gShippedAriscaFm.atomically do
    match ← get with
    | some fm => return fm
    | none =>
      let fm := FlatModule.ofModule shippedAriscaWasmUnit.mod
      set (some fm)
      return fm

private def ariscaWasmFiGuard : FiProcGuard shippedAriscaWasmUnit where
  fn := "bv_solve_bytes_arisca_native"
  check abi inputs :=
    if hsz : abi.scratch.size = 2 then
      let wm := abi.scratch[0]'(by omega)
      let wk := abi.scratch[1]'(by omega)
      let P := shippedAriscaProc wm wk
      if habi : abi = P.abi then
        if hba : nativeArenaDomBA P.abi inputs maxNativeArenaBytes = true then
          have hdom : P.dom (baInputs inputs) = true := nativeArenaDom_of_ba hba
          some ⟨habi ▸ QbeCallSpec.monoDom (fun _ hd => by
            have heq := of_decide_eq_true hd; subst heq; exact hdom)
            (P.spec.mono (fun _ _ _ _ => trivial))⟩
        else none
      else none
    else none

private def ariscaWasmPadFiGuard : FiProcGuard shippedAriscaWasmUnit where
  fn := "bv_solve_bytes_arisca_native"
  check abi inputs :=
    if hsz : abi.scratch.size = 2 then
      let wm := abi.scratch[0]'(by omega)
      let wk := abi.scratch[1]'(by omega)
      if habi : abi = ariscaWasmPadAbi wm wk then
        if hba : nativeArenaDomBA (ariscaWasmPadAbi wm wk) inputs maxNativeArenaBytes = true then
          have hdom : ariscaWasmPadDom wm wk (baInputs inputs) = true := nativeArenaDom_of_ba hba
          some ⟨habi ▸ QbeCallSpec.monoDom (fun _ hd => by
            have heq := of_decide_eq_true hd; subst heq; exact hdom)
            (shippedAriscaWasmPad_callSpec wm wk)⟩
        else none
      else none
    else none

private initialize gShippedAriscaFi : Std.Mutex (Option CompiledProgram) ← Std.Mutex.new none

/-- Lazily compile and cache `Pack64VM` `CompiledProgram` for `shippedAriscaWasmUnit`. -/
private def getShippedAriscaFi : IO CompiledProgram :=
  gShippedAriscaFi.atomically do
    match ← get with
    | some cp => return cp
    | none =>
      match ← loadFastInterpProgram shippedAriscaWasmUnit shippedAriscaWasmUnit_externs
          {} #[ariscaWasmFiGuard, ariscaWasmPadFiGuard] 500_000_000 with
      | .ok cp =>
        set (some cp)
        return cp
      | .error e =>
        throw (IO.userError s!"AriscaRunExec: FastInterp compile failed: {repr e}")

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

/-- Invoke `LeanQbe.Attest.runExec` on `shippedAriscaProc wmemCap workCap`. -/
private def runExecAttested (wmemCap workCap : Nat) (progBA : ByteArray)
    (policy : ExecPolicy) : MetaM (ExecResult × Expr) :=
  let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wmemCap) (mkNatLit workCap)
  withAttestHeartbeats <| LeanQbe.Attest.runExec procE #[progBA] { policy := some policy }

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
def hostHasNativeAriscaRealization : MetaM Bool :=
  Tier1.Host.hostHasNativeRealization ``shippedAriscaWasmUnit

/-- Candidate native `(wmemCap, workCap)` tiers for `shippedAriscaProc` capped by `maxWorkBytes`. -/
def candidateNativeAriscaTiers (maxWorkBytes : UInt64) : Array (Nat × Nat) := Id.run do
  let cap := maxWorkBytes.toNat
  let mut tiers : Array (Nat × Nat) := #[]
  if cap >= tier0WorkCap then
    tiers := tiers.push (tier0WmemCap, tier0WorkCap)
  if cap >= tier0bWorkCap then
    tiers := tiers.push (tier0bWmemCap, tier0bWorkCap)
  for t in cappedAriscaTiers maxWorkBytes do
    let wk := min maxWasmMemCap.toNat t.workBytes.toNat
    tiers := tiers.push (t.memCapBytes.toNat, wk)
  if tiers.isEmpty then
    tiers := #[(tier1WmemCap, tier1WorkCap)]
  return tiers

/-- Candidate `Pack64VM` `(wmemCap, workCap, fuel)` tiers for fast in-process probing and
untrusted `ART v1.5` certificate extraction capped by `maxWorkBytes`. -/
private def candidateFiAriscaTiers (maxWorkBytes : UInt64) : Array (Nat × Nat × UInt64) := Id.run do
  let cap := maxWorkBytes.toNat
  let mut tiers : Array (Nat × Nat × UInt64) := #[]
  let fastWm := 8 * 1024 * 1024
  let fastWk := 4 * 1024 * 1024
  if cap >= fastWm then
    tiers := tiers.push (fastWm, fastWk, 500_000_000)
  for t in cappedAriscaTiers maxWorkBytes do
    let wk := min maxWasmMemCap.toNat t.workBytes.toNat
    let wm := t.memCapBytes.toNat
    if tiers.all (fun (wm0, wk0, _) => wm0 != wm || wk0 != wk) then
      tiers := tiers.push (wm, wk, t.fuel)
  if tiers.isEmpty && cap >= tier0bWmemCap then
    tiers := #[(tier0bWmemCap, tier0bWorkCap, 500_000_000)]
  return tiers

/-- Probe `shippedAriscaProc` on `progBA` via `probeExec` (or `Pack64VM` / `.interp` fallback)
without minting any axioms. Returns `(accepted, workBytesUsed, attempts)`. -/
def probeAriscaBytesWithStats (progBA : ByteArray)
    (maxWorkBytes : UInt64 := BvDecideQbe.defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM (Bool × Nat × Nat) := do
  let (pol, fuel) ← resolvePolicyFuel { policy := policyOverride? }
  let hasNat ← hostHasNativeAriscaRealization
  if pol == .nativeOnly || (pol == .auto && hasNat) then
    let tiers := candidateNativeAriscaTiers maxWorkBytes
    let mut attempts : Nat := 0
    let mut lastWork : Nat := 0
    for (wm, wk) in tiers do
      Core.checkSystem "bv_decide_qbe.arisca"
      attempts := attempts + 1
      lastWork := wk
      let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wm) (mkNatLit wk)
      let res ← withAttestHeartbeats <|
        LeanQbe.Attest.probeExec procE #[progBA] #[] { policy := some pol }
      if res.rc == 20 then
        return (true, wk, attempts)
    return (false, lastWork, attempts)
  else if pol == .auto then
    let cp ← (getShippedAriscaFi : IO _)
    let pad0 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
    let tiers := candidateFiAriscaTiers maxWorkBytes
    let mut attempts : Nat := 0
    let mut lastWork : Nat := 0
    for (wm, wk, _) in tiers do
      attempts := attempts + 1
      lastWork := wk
      match ← (cp.runRaw "bv_solve_bytes_arisca_native"
          (ariscaWasmPadAbi wm wk) #[pad0, progBA] none : IO _) with
      | .ok out =>
        if out.rc == 20 then
          return (true, wk, attempts)
      | .error _ => pure ()
    return (false, lastWork, attempts)
  else if pol == .interpOnly then
    let cap := maxWorkBytes.toNat
    let mut tiers : List (Nat × Nat) := []
    if cap >= tier0bWorkCap then
      tiers := tiers ++ [(tier0bWmemCap, tier0bWorkCap)]
    if cap >= tier0WorkCap then
      tiers := tiers ++ [(tier0WmemCap, tier0WorkCap)]
    match ← (tryPureInterpTiers progBA tiers fuel : IO _) with
    | some (_, wk, attempts) => return (true, wk, attempts)
    | none => return (false, 0, tiers.length)
  else
    return (false, 0, 0)

/-- Validate a packed `BVP1` miter header, probe via `probeAriscaBytesWithStats` (`0` axioms
minted), and update diagnostic `gAriscaStats`. Returns `(accepted, workBytesUsed, attempts)`. -/
def solveBVBytesAriscaWithStats (prog : ByteArray)
    (maxWorkBytes : UInt64 := BvDecideQbe.AriscaRunExecBridge.defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM (Bool × Nat × Nat) := do
  if !hasValidBvp1Header prog then
    return (false, 0, 0)
  let (accepted, workUsed, attempts) ←
    probeAriscaBytesWithStats prog maxWorkBytes policyOverride?
  (gAriscaStats.atomically do
    modify fun s => {
      calls := s.calls + attempts
      accepts := s.accepts + (if accepted then 1 else 0)
    } : IO Unit)
  return (accepted, workUsed, attempts)

/-- Probe a packed `BVP1` miter via `LeanQbe.Attest.probeExec` over `shippedAriscaWasmUnit`. -/
def solveBVBytesArisca (prog : ByteArray)
    (maxWorkBytes : UInt64 := BvDecideQbe.AriscaRunExecBridge.defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM Bool := do
  return (← solveBVBytesAriscaWithStats prog maxWorkBytes policyOverride?).1

/-- Probe `shippedAriscaProc` across native `(wmemCap, workCap)` tiers via `probeExec` (`0` axioms)
and attest only accepted `rc == 20` runs via `LeanQbe.Attest.runExec`. -/
private def runNativeAriscaTiers (pol : ExecPolicy) (words : Array Nat) (progBA : ByteArray)
    (maxWorkBytes : UInt64) : MetaM (Option (UnsatWitness × ExecMechanism × Nat × Nat)) := do
  let tiers := candidateNativeAriscaTiers maxWorkBytes
  let mut attempts : Nat := 0
  for (wm, wk) in tiers do
    Core.checkSystem "bv_decide_qbe.arisca"
    attempts := attempts + 1
    let procE := mkApp2 (mkConst ``shippedAriscaProc) (mkNatLit wm) (mkNatLit wk)
    let res ← withAttestHeartbeats <|
      LeanQbe.Attest.probeExec procE #[progBA] #[] { policy := some pol }
    if res.rc == 20 then
      return some (mkRunExecWitness words wm wk progBA pol, res.mechanism, wk, attempts)
  return none

/-- Probe pure verified Lean `interpFlatCallBA` over Tier-0b/0 and attest through `runExec`. -/
private def runPureInterpAriscaTiers (pol : ExecPolicy) (words : Array Nat) (progBA : ByteArray)
    (maxWorkBytes : UInt64) (fuel : Nat) :
    MetaM (Option (UnsatWitness × ExecMechanism × Nat × Nat)) := do
  let cap := maxWorkBytes.toNat
  let mut tiers : List (Nat × Nat) := []
  if cap >= tier0bWorkCap then
    tiers := tiers ++ [(tier0bWmemCap, tier0bWorkCap)]
  if cap >= tier0WorkCap then
    tiers := tiers ++ [(tier0WmemCap, tier0WorkCap)]
  match ← (tryPureInterpTiers progBA tiers fuel : IO _) with
  | some (wm, wk, attempts) =>
    return some (mkRunExecWitness words wm wk progBA pol, .interp, wk, attempts)
  | none => return none

private initialize gFiArtCache :
    Std.Mutex (Array (ByteArray × ByteArray × Nat)) ← Std.Mutex.new #[]

/-- Generate an untrusted `ART v1.5` certificate for `aigBA = encodeBvpWordsToAigerMiter words`
using `arisca_full_solve_and_check_bytes` in `Pack64VM`. Returns `some (artBA, wk, attempts)`. -/
private def extractFiArtCertForAiger (aigBA : ByteArray) (maxWorkBytes : UInt64) :
    IO (Option (ByteArray × Nat × Nat)) := do
  let cached? ← gFiArtCache.atomically do
    return (← get).find? fun (k, _, wk) => k == aigBA && wk ≤ maxWorkBytes.toNat
  if let some (_, artBA, wk) := cached? then
    return some (artBA, wk, 1)
  let cp ← getShippedAriscaFi
  let pad0 := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0]
  let aigPad := padTo8 aigBA
  let bdescOff := 8 + aigPad.size
  let vmCtxOff := bdescOff + 24
  let wmemOff := vmCtxOff + 24
  let bdescBA := pushU64LE (pushU64LE (pushU64LE ByteArray.empty 8) aigBA.size.toUInt64) 2
  let tiers := candidateFiAriscaTiers maxWorkBytes
  let mut attempts : Nat := 0
  for (wm, wk, tfuel) in tiers do
    if wm > 0x110000 + 128 then
      attempts := attempts + 1
      let vmCtxBA := pushU64LE (pushU64LE (pushU64LE ByteArray.empty wmemOff.toUInt64)
        wm.toUInt64) wm.toUInt64
      let abi := NativeAbi.ofArgs
        #[.ptr 2, .ptr 3, .imm tfuel, .scratchPtr 1, .scratchLen 1] #[wm, wk]
      let probeLen := min (wm - 0x110000) (32 * 1024 * 1024)
      match ← cp.runRaw "arisca_full_solve_and_check_bytes" abi
          #[pad0, aigPad, bdescBA, vmCtxBA] (some #[(0, 0x110000, probeLen)]) with
      | .ok out =>
        if out.rc == 20 && out.outputs.size == 1 then
          let slice := out.outputs[0]!
          if readU32LE slice 0 == 0x30474941 then
            let nI := (readU32LE slice 8).toNat
            let nA := (readU32LE slice 12).toNat
            let nO := (readU32LE slice 16).toNat
            let artOff := (((32 + 8 * (nI + nA + 1) + 4 * nO) + 7) / 8) * 8
            if artOff + 40 ≤ slice.size && readU32LE slice artOff == 0x31545241 then
              let nw := (readU32LE slice (artOff + 36)).toNat
              let artLen := 4 * nw
              if artLen >= 40 && artOff + artLen ≤ slice.size then
                let artBA := slice.extract artOff (artOff + artLen)
                gFiArtCache.atomically <| modify (·.push (aigBA, artBA, wk))
                return some (artBA, wk, attempts)
      | .error _ => pure ()
  return none

/-- Certify `(words, aigBA, art)` via `LeanQbe.Attest.runExec` over `ariscaProc` (`45`-fn
`ariscaUnit`, zero Wasm execution in the verifier), returning `(witness, mechanism, workLen)` on
acceptance (`rc == 20`, `SPEC_MITER = 2`) and `0` axioms on rejection. -/
def checkAigerAriscaCertCore (words : Array Nat) (aigBA art : ByteArray)
    (workBytes : UInt64 := 4 * 1024 * 1024) (cfg : ExecConfig := {}) :
    MetaM (Option (UnsatWitness × ExecMechanism × Nat)) := do
  if art.size < 12 || readU32LE art 8 != 2 then
    return none
  let (pol, _) ← resolvePolicyFuel cfg
  let hasNat ← Tier1.Host.hostHasNativeRealization ``ariscaUnit
  let useInterp := pol == .interpOnly || (pol == .auto && !hasNat)
  let maxCap := max BvDecideQbe.AriscaRunExecBridge.minWorkBytes workBytes.toNat
  let initLen :=
    if useInterp then
      min maxCap (max (256 * 1024) (64 * (aigBA.size + art.size)))
    else
      maxCap
  let mut curLen := initLen
  let mut acceptedMech? : Option ExecMechanism := none
  for _ in [:5] do
    Core.checkSystem "bv_decide_qbe.arisca"
    let procE := mkApp (mkConst ``ariscaProc) (mkNatLit curLen)
    let probeRes ← withAttestHeartbeats <|
      LeanQbe.Attest.probeExec procE #[aigBA, art] #[] cfg
    if probeRes.rc == 20 then
      acceptedMech? := some probeRes.mechanism
      break
    if curLen >= maxCap then
      break
    curLen := min maxCap (curLen * 2)
  let some mech := acceptedMech? | return none
  let workLen := curLen
  let procE := mkApp (mkConst ``ariscaProc) (mkNatLit workLen)
  let wit := mkAttestedWitness words fun reflectedExpr _ => do
    let (res, hPost) ← withAttestHeartbeats <|
      LeanQbe.Attest.runExec procE #[aigBA, art] cfg
    unless res.rc == 20 do
      throwError "arisca_check: runExec returned rc={res.rc} (expected 20)"
    let parts ← Tier1.PostKit.destructNativePost hPost 2
    let (sbAig, sbArt, outsE) := (parts.inSbs[0]!, parts.inSbs[1]!, parts.outsE)
    let wcE := mkRawNatLit words.size
    let pkE := mkRawNatLit (packU32WordsArray words)
    let bvLogTy := mkConst ``BVLogicalExpr []
    let optBvLogTy := mkApp (mkConst ``Option [0]) bvLogTy
    let someExpr := mkApp2 (mkConst ``Option.some [0]) bvLogTy reflectedExpr
    let hparse := mkApp2 (mkConst ``Eq.refl [1]) optBvLogTy someExpr
    let sbTy := mkConst ``SizedBytes []
    let optSbTy := mkApp (mkConst ``Option [0]) sbTy
    let someSbAig := mkApp2 (mkConst ``Option.some [0]) sbTy sbAig
    let haig := mkApp2 (mkConst ``Eq.refl [1]) optSbTy someSbAig
    let hlen := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool []) (mkConst ``Bool.true [])
    let hspec := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat []) (mkRawNatLit 2)
    let prf := mkAppN (mkConst ``unsat_of_arisca_check_packed [])
      #[wcE, pkE, reflectedExpr, sbAig, sbArt, outsE, hPost, hparse, haig, hlen, hspec]
    return (findAttestObsAxiom hPost, prf)
  return some (wit, mech, workLen)

/-- Solve a packed `BVP1` miter word array via `LeanQbe.Attest.runExec` over
`shippedAriscaWasmUnit` / `ariscaUnit` (or pure-kernel `<= std3` under `.kernelOnly`). Returns
`some (witness, mechanism, workBytesUsed, attempts)` iff accepted; never mints any axiom
on rejection or during probing. -/
def trySolveAriscaRunExec (words : Array Nat)
    (maxWorkBytes : UInt64 := BvDecideQbe.defaultMaxWorkBytes)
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
    if ← hostHasNativeAriscaRealization then
      runNativeAriscaTiers .auto words progBA maxWorkBytes
    else
      if let some aigBA := encodeBvpWordsToAigerMiter words then
        let tFi ← (IO.asTask (prio := .dedicated) do
          extractFiArtCertForAiger aigBA maxWorkBytes : IO _)
        if let some (artBA, wk, attempts) ← (IO.ofExcept (← IO.wait tFi) : IO _) then
          if let some (wit, mech, _) ←
              checkAigerAriscaCertCore words aigBA artBA wk.toUInt64 { policy := some .auto } then
            return some (wit, mech, wk, attempts)
      runPureInterpAriscaTiers .auto words progBA maxWorkBytes fuel

/-- `Prover.AriscaRunExecHook` implementation routing `bv_decide_qbe (arisca := true)` /
`set_option bv_decide_qbe.arisca true` through `LeanQbe.Attest.runExec` (`shippedAriscaWasmUnit`)
instead of minting `_leanqbe.bv_solve.ax`. -/
def ariscaRunExecProverHook : AriscaRunExecHook := fun words maxWorkBytes => do
  match ← trySolveAriscaRunExec words maxWorkBytes none with
  | some (witness, _, workUsed, attempts) => return some (witness, workUsed, attempts)
  | none => return none

/-! ## `bv_decide_qbe` Tactic Wrappers Activating Both CEC & ARiSCA `runExec` Dispatch -/

@[tactic bvDecideQbeStx]
def evalBvDecideQbeRunExec : Tactic := fun stx =>
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withCecRunExecHook cecRunExecProverHook <|
      withAriscaRunExecHook ariscaRunExecProverHook (evalBvDecideQbe stx)

@[grind_tactic bvDecideQbeGrindStx]
def evalBvDecideQbeGrindRunExec : Grind.GrindTactic := fun stx =>
  withBvSolveRunExecHook BvSolveRunExec.bvSolveRunExecProverHook <|
    withCecRunExecHook cecRunExecProverHook <|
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
      let epr := (← get).eprBvProblem
      ReifyM.run (hypotheses := hyps) (cfg := tacticCtx.config) (epr := epr) do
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

namespace BvDecideQbe

open Lean
open Lean.Meta
open LeanQbe.T.Native
open BvDecideQbe.AriscaRunExecBridge
open BvDecideQbe.AriscaRunExec

/-- Shared `T2a` `arisca_check_bytes` certification entrypoint routed through
`LeanQbe.Attest.runExec` over `ariscaProc` (`45`-fn `ariscaUnit`, zero Wasm execution, zero
per-goal conclusion axioms). Encodes `words` into canonical binary AIGER via
`encodeBvpWordsToAigerMiter`, probes `(aigBA, art)` via `probeExec` (`0` axioms on rejection),
and on acceptance (`20` with `SPEC_MITER = 2`) returns an `UnsatWitness` closing via
`unsat_of_arisca_check_packed` (`<= std3 + LeanQbeAttest`). -/
def checkBvpAriscaCertWithStats (words : Array Nat) (art : ByteArray)
    (workBytes : UInt64 := 4 * 1024 * 1024) (cfg : ExecConfig := {}) :
    MetaM (Option (UnsatWitness × Nat × Nat)) := do
  let some aigBA := encodeBvpWordsToAigerMiter words
    | return none
  match ← checkAigerAriscaCertCore words aigBA art workBytes cfg with
  | some (wit, _, workLen) => return some (wit, workLen, 1)
  | none => return none

/-- Certify a `BVP1` miter `Array Nat` word stream via `LeanQbe.Attest.runExec` over
`shippedAriscaWasmUnit` (`0` `_leanqbe.bv_solve.ax`). -/
def solveBVProgArrayAriscaWithStats (words : Array Nat)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) :
    MetaM (Option (UnsatWitness × Nat × Nat)) := do
  match ← trySolveAriscaRunExec words maxWorkBytes policyOverride? with
  | some (wit, _, workUsed, attempts) => return some (wit, workUsed, attempts)
  | none => return none

/-- Certify a `BVP1` miter `List Nat` word stream via `LeanQbe.Attest.runExec` over
`shippedAriscaWasmUnit` (`0` `_leanqbe.bv_solve.ax`). -/
def solveBVProgArisca (words : List Nat)
    (maxWorkBytes : UInt64 := defaultMaxWorkBytes)
    (policyOverride? : Option ExecPolicy := none) : MetaM (Option UnsatWitness) := do
  return (·.1) <$> (← solveBVProgArrayAriscaWithStats words.toArray maxWorkBytes policyOverride?)

end BvDecideQbe

end
