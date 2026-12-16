/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbeTest.TestCommon
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbeTest.TestCommon

/-!
# End-to-End `runExec` / `LeanQbeAttest` Suite for `arisca_wasm_decide` (`AriscaRunExecTest`)

Verifies that `arisca_wasm_decide` and `bv_decide_qbe (arisca := true)` prove BitVec goals
through `LeanQbe.Attest.runExec` over `shippedAriscaWasmUnit` (`425` fns) across all execution
policies with **ZERO per-goal conclusion axioms**:
1. `.auto` (default & explicit `(policy := .auto)`): `<= std3 + LeanQbeAttest` (`_interp_obs` or
   `_native_obs`), `0` `_leanqbe.{bv_solve,arisca_wasm,cec_check,arisca_check}.ax`.
2. `.interpOnly` (explicit `(policy := .interpOnly)` & `set_option leanqbe.exec.policy "interp"`):
   pure verified Lean `interpFlatCallBA` on `shippedAriscaWasmUnit` (running the real `310`-fn
   C++20 Wasm guest + `115`-fn ARiSCA host), `0` FFI calls, `loadedImages == 0`, strictly
   `<= std3 + _interp_obs`.
3. `.kernelOnly` (explicit `(policy := .kernelOnly)` & `set_option leanqbe.exec.policy "kernel"`):
   pure kernel `<= std3` (`[propext, Classical.choice, Quot.sound]`, ZERO custom axioms).
4. `bv_decide_qbe (arisca := some true)` under `.auto`, `.interpOnly`, and `.kernelOnly`.
5. Fail-closed negative checks: false miter returns counterexample (`0` axioms), `.nativeOnly`
   uses `shippedAriscaRealX64` (`_native_obs`) when registered on the host and rejects cleanly
   without a host `@[native_realization]` (`0` axioms), and an unverified native realization
   passed to `runAttested` ALWAYS rejects cleanly (`0` axioms).
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.AriscaRunExecTest

open Lean
open Lean.Meta
open BvDecideQbe
open BvDecideQbe.AriscaRunExec
open BvDecideQbeTest.TestCommon

/-! ## 1. `arisca_wasm_decide` in `.auto` Mode (`<= std3 + LeanQbeAttest`) -/

theorem auto_mul_comm_8 (a b : BitVec 8) : a * b = b * a := by
  arisca_wasm_decide (policy := .auto)

theorem auto_mul_comm_16 (a b : BitVec 16) : a * b = b * a := by
  arisca_wasm_decide

theorem auto_mba_add_8 (a b : BitVec 8) :
    (a ^^^ b) + 2#8 * (a &&& b) = a + b := by
  arisca_wasm_decide

theorem auto_mba_mul_8 (a b c : BitVec 8) :
    ((a ^^^ b) + 2#8 * (a &&& b)) * c = a * c + b * c := by
  arisca_wasm_decide

theorem auto_uint16_mul_comm (a b : UInt16) : a * b = b * a := by
  arisca_wasm_decide

/-! ## 2. `arisca_wasm_decide` in `.interpOnly` Mode (Pure Verified `interpFlatCallBA`) -/

/-- Real `310`-fn C++20 Wasm guest + `115`-fn ARiSCA host running inside pure verified
`interpFlatCallBA` via `LeanQbe.Attest.runExec` (`0` FFI, `0` `Code.load`). -/
theorem interp_mul_comm_2 (a b : BitVec 2) : a * b = b * a := by
  arisca_wasm_decide (policy := .interpOnly)

section AmbientInterpOption
set_option leanqbe.exec.policy "interp"

theorem interp_option_mba_add_2 (a b : BitVec 2) :
    (a ^^^ b) + 2#2 * (a &&& b) = a + b := by
  arisca_wasm_decide

theorem bvdq_arisca_interp_mul_comm_2 (a b : BitVec 2) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

end AmbientInterpOption

/-! ## 3. `arisca_wasm_decide` in `.kernelOnly` Mode (Pure `<= std3`, ZERO Custom Axioms) -/

theorem kernel_mul_comm_2 (a b : BitVec 2) : a * b = b * a := by
  arisca_wasm_decide (policy := .kernelOnly)

theorem kernel_mba_add_2 (a b : BitVec 2) :
    (a ^^^ b) + 2#2 * (a &&& b) = a + b := by
  arisca_wasm_decide (policy := .kernelOnly)

theorem kernel_mba_add_4 (a b : BitVec 4) :
    (a ^^^ b) + 2#4 * (a &&& b) = a + b := by
  arisca_wasm_decide (policy := .kernelOnly)

section AmbientKernelOption
set_option leanqbe.exec.policy "kernel"

theorem kernel_option_mul_comm_2 (a b : BitVec 2) : a * b = b * a := by
  arisca_wasm_decide

theorem bvdq_arisca_kernel_mul_comm_2 (a b : BitVec 2) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

end AmbientKernelOption

/-! ## 4. `bv_decide_qbe (arisca := true)` in `.auto` Mode (`runExec` Hook) -/

theorem bvdq_arisca_auto_mul_comm_16 (a b : BitVec 16) : a * b = b * a := by
  bv_decide_qbe (arisca := some true) (ariscaProbeMs := some 0) -acNf

/-! ## 5. Visible `#print axioms` Checks (Zero Per-Goal Conclusion Axioms) -/

#print axioms auto_mul_comm_8
#print axioms interp_mul_comm_2
#print axioms kernel_mul_comm_2
#print axioms bvdq_arisca_auto_mul_comm_16
#print axioms bvdq_arisca_interp_mul_comm_2
#print axioms bvdq_arisca_kernel_mul_comm_2

/-! ## 6. Programmatic Axiom Audits, Zero-FFI `.interpOnly`, & Negative Security Checks -/

meta section

private def assertNoPerGoalConclusionAxioms (thmName : Name) : CoreM Unit := do
  assertOnlyAttestOrStd3Axioms thmName
  let axs ← collectAxioms thmName
  for ax in axs do
    let s := ax.toString
    assertTrue s!"{thmName}: forbidden per-goal conclusion axiom {ax}"
      (!s.contains "_leanqbe.")

private def assertHasInterpObs (thmName : Name) : CoreM Unit := do
  assertNoPerGoalConclusionAxioms thmName
  let axs ← collectAxioms thmName
  assertTrue s!"{thmName}: expected LeanQbeAttest _interp_obs axiom"
    (axs.any fun nm => nm.toString.contains "_interp_obs")

private def assertHasNativeObs (thmName : Name) : CoreM Unit := do
  assertNoPerGoalConclusionAxioms thmName
  let axs ← collectAxioms thmName
  assertTrue s!"{thmName}: expected LeanQbeAttest _native_obs axiom"
    (axs.any fun nm => nm.toString.contains "_native_obs")
  assertTrue s!"{thmName}: unexpected _interp_obs when native realization active"
    (!axs.any fun nm => nm.toString.contains "_interp_obs")

private def assertHasAttestObs (thmName : Name) : CoreM Unit := do
  assertNoPerGoalConclusionAxioms thmName
  let axs ← collectAxioms thmName
  assertTrue s!"{thmName}: expected LeanQbeAttest observation axiom"
    (axs.any fun nm =>
      let s := nm.toString
      s.contains "_interp_obs" || s.contains "_native_obs")

private def runAllCore : CoreM Unit := do
  let hasNativeReal ← MetaM.run' hostHasNativeAriscaRealization
  let autoThms : Array Name := #[
    ``auto_mul_comm_8, ``auto_mul_comm_16, ``auto_mba_add_8, ``auto_mba_mul_8,
    ``auto_uint16_mul_comm, ``bvdq_arisca_auto_mul_comm_16
  ]
  let interpThms : Array Name := #[
    ``interp_mul_comm_2, ``interp_option_mba_add_2, ``bvdq_arisca_interp_mul_comm_2
  ]
  let kernelThms : Array Name := #[
    ``kernel_mul_comm_2, ``kernel_mba_add_2, ``kernel_mba_add_4,
    ``kernel_option_mul_comm_2, ``bvdq_arisca_kernel_mul_comm_2
  ]
  let allAxs ← collectAxiomsBatch (autoThms ++ interpThms ++ kernelThms)
  let checkNoPerGoal (nm : Name) (axs : Array Name) : CoreM Unit := do
    checkAttestOrStd3AxiomList nm axs
    for ax in axs do
      assertTrue s!"{nm}: forbidden per-goal conclusion axiom {ax}"
        (!ax.toString.contains "_leanqbe.")
  -- 1. `.auto` theorems: `_native_obs` on hosts with `shippedAriscaRealX64` (x86-64),
  --    strictly `<= std3 + LeanQbeAttest`, ZERO per-goal conclusion axioms
  for i in [:autoThms.size] do
    let nm := autoThms[i]!
    let axs := allAxs[i]!
    checkNoPerGoal nm axs
    if hasNativeReal then
      assertTrue s!"{nm}: expected LeanQbeAttest _native_obs axiom"
        (axs.any (·.toString.contains "_native_obs"))
      assertTrue s!"{nm}: unexpected _interp_obs when native realization active"
        (!axs.any (·.toString.contains "_interp_obs"))
    else
      assertTrue s!"{nm}: expected LeanQbeAttest observation axiom"
        (axs.any fun a => a.toString.contains "_interp_obs" || a.toString.contains "_native_obs")

  -- 2. `.interpOnly` theorems: strictly `<= std3 + _interp_obs`, ZERO per-goal axioms
  let o1 := autoThms.size
  for i in [:interpThms.size] do
    let nm := interpThms[i]!
    let axs := allAxs[o1 + i]!
    checkNoPerGoal nm axs
    assertTrue s!"{nm}: expected LeanQbeAttest _interp_obs axiom"
      (axs.any (·.toString.contains "_interp_obs"))

  -- 3. `.kernelOnly` theorems: strictly `<= std3`, ZERO custom axioms
  let o2 := o1 + interpThms.size
  for i in [:kernelThms.size] do
    let nm := kernelThms[i]!
    for ax in allAxs[o2 + i]! do
      if !stdAxioms.contains ax then
        throwError "expected 0 solver axioms (<= std3) in {nm}, found {ax}"

  -- 4. Runtime verification: `.interpOnly` makes 0 FFI calls and 0 Code.load calls
  MetaM.run' do
    let bv2Ty := mkApp (mkConst ``BitVec) (mkNatLit 2)
    let mulComm2 ← withLocalDeclD `a bv2Ty fun a =>
      withLocalDeclD `b bv2Ty fun b => do
        mkForallFVars #[a, b] (← mkEq (← mkAppM ``HMul.hMul #[a, b]) (← mkAppM ``HMul.hMul #[b, a]))
    let ffiBefore := (← getAriscaStats).calls
    let imgsBefore ← LeanQbe.Attest.loadedImages
    let mvar ← mkFreshExprMVar mulComm2
    let rInterp ← ariscaWasmDecideGoal mvar.mvarId! { policy := some .interpOnly }
    match rInterp with
    | .ok (some _) => pure ()
    | _ => throwError "expected .interpOnly MetaM proof of mulComm2"
    assertTrue "interpOnly made 0 AriscaFFI calls" ((← getAriscaStats).calls == ffiBefore)
    assertTrue "interpOnly made 0 Code.load calls" ((← LeanQbe.Attest.loadedImages) == imgsBefore)

    -- 5. Negative test: false miter returns CounterExample and mints 0 axioms
    let bv16Ty := mkApp (mkConst ``BitVec) (mkNatLit 16)
    let badMul16 ← withLocalDeclD `a bv16Ty fun a =>
      withLocalDeclD `b bv16Ty fun b => do
        let ab ← mkAppM ``HMul.hMul #[a, b]
        let ba ← mkAppM ``HMul.hMul #[b, a]
        let one16 ← mkAppOptM ``OfNat.ofNat #[some bv16Ty, some (mkNatLit 1), none]
        mkForallFVars #[a, b] (← mkEq ab (← mkAppM ``HAdd.hAdd #[ba, one16]))
    let bvAx0 := countBvSolveAxioms (← getEnv)
    let attAx0 := countAttestObsAxioms (← getEnv)
    let mBad ← mkFreshExprMVar badMul16
    match ← ariscaWasmDecideGoal mBad.mvarId! { policy := some .auto } with
    | .error cex =>
      assertTrue "false miter returned non-empty counterexample" (!cex.equations.isEmpty)
    | .ok _ => throwError "false miter unexpectedly proved UNSAT"
    assertTrue "false miter minted 0 bv_solve axioms" (countBvSolveAxioms (← getEnv) == bvAx0)
    assertTrue "false miter minted 0 attest axioms" (countAttestObsAxioms (← getEnv) == attAx0)

    -- 6. `.nativeOnly` check: succeeds with `_native_obs` when a host `@[native_realization]`
    --    is registered (`shippedAriscaRealX64` on x86-64), else rejects (`0` axioms);
    --    an invalid realization passed to `runAttested` ALWAYS rejects cleanly (`0` axioms).
    let mNat ← mkFreshExprMVar mulComm2
    if hasNativeReal then
      let attBeforeNat := countAttestObsAxioms (← getEnv)
      let ffiBeforeNat := (← getAriscaStats).calls
      let rNat ← ariscaWasmDecideGoal mNat.mvarId! { policy := some .nativeOnly }
      match rNat with
      | .ok (some _) => pure ()
      | _ => throwError "expected .nativeOnly MetaM proof of mulComm2 via shippedAriscaRealX64"
      assertTrue ".nativeOnly made 0 AriscaFFI calls"
        ((← getAriscaStats).calls == ffiBeforeNat)
      assertTrue ".nativeOnly minted 0 bv_solve axioms"
        (countBvSolveAxioms (← getEnv) == bvAx0)
      assertTrue ".nativeOnly minted 1 attest observation axiom"
        (countAttestObsAxioms (← getEnv) == attBeforeNat + 1)
    else
      let natRejected ←
        try
          let _ ← ariscaWasmDecideGoal mNat.mvarId! { policy := some .nativeOnly }
          pure false
        catch _ =>
          pure true
      assertTrue ".nativeOnly rejected cleanly without host realization" natRejected
      assertTrue ".nativeOnly rejection minted 0 bv_solve axioms"
        (countBvSolveAxioms (← getEnv) == bvAx0)
      assertTrue ".nativeOnly rejection minted 0 attest axioms"
        (countAttestObsAxioms (← getEnv) == attAx0)

    let attBeforeInvalid := countAttestObsAxioms (← getEnv)
    let badProcE := Lean.mkApp2
      (Lean.mkConst ``BvDecideQbe.AriscaRunExecBridge.shippedAriscaProc)
      (Lean.mkNatLit LeanQbe.T.Examples.Native.AriscaWasm.tier0WmemCap)
      (Lean.mkNatLit LeanQbe.T.Examples.Native.AriscaWasm.tier0WorkCap)
    let invalidRejected ←
      try
        let _ ← LeanQbe.Attest.runAttested badProcE
          (Lean.mkConst ``BvDecideQbe.AriscaRunExecBridge.shippedAriscaProc) #[ByteArray.empty]
        pure false
      catch _ =>
        pure true
    assertTrue "invalid realization in runAttested rejected" invalidRejected
    assertTrue "invalid realization minted 0 attest axioms"
      (countAttestObsAxioms (← getEnv) == attBeforeInvalid)

  IO.println "AriscaRunExecTest: ALL PASSED (auto, interpOnly, kernelOnly, negative; 0 per-goal ax)"

#eval withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) runAllCore

end

end BvDecideQbeTest.AriscaRunExecTest
