/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe
public import BvDecideQbe.AriscaRunExec
public import BvDecideQbe.AriscaFFI
public import BvDecideQbeTest.TestCommon
public meta import BvDecideQbe.AriscaRunExec
public meta import BvDecideQbe.AriscaFFI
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
5. Fail-closed negative checks: false miter returns counterexample (`0` axioms) and `.nativeOnly`
   without a registered `@[native_realization]` rejects (`0` axioms).
-/

set_option autoImplicit false

public section

namespace BvDecideQbeTest.AriscaRunExecTest

open Lean
open Lean.Meta
open BvDecideQbe
open BvDecideQbe.AriscaFFI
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
      (!s.contains "_leanqbe.bv_solve.ax" &&
       !s.contains "_leanqbe.arisca_wasm.ax" &&
       !s.contains "_leanqbe.cec_check.ax" &&
       !s.contains "_leanqbe.arisca_check.ax")

private def assertHasInterpObs (thmName : Name) : CoreM Unit := do
  assertNoPerGoalConclusionAxioms thmName
  let axs ← collectAxioms thmName
  assertTrue s!"{thmName}: expected LeanQbeAttest _interp_obs axiom"
    (axs.any fun nm => nm.toString.contains "_interp_obs")

private def assertHasAttestObs (thmName : Name) : CoreM Unit := do
  assertNoPerGoalConclusionAxioms thmName
  let axs ← collectAxioms thmName
  assertTrue s!"{thmName}: expected LeanQbeAttest observation axiom"
    (axs.any fun nm =>
      let s := nm.toString
      s.contains "_interp_obs" || s.contains "_native_obs")

private def runAllCore : CoreM Unit := do
  -- 1. `.auto` theorems: strictly `<= std3 + LeanQbeAttest`, ZERO per-goal conclusion axioms
  for nm in #[
    ``auto_mul_comm_8, ``auto_mul_comm_16, ``auto_mba_add_8, ``auto_mba_mul_8,
    ``auto_uint16_mul_comm, ``bvdq_arisca_auto_mul_comm_16
  ] do
    assertHasAttestObs nm

  -- 2. `.interpOnly` theorems: strictly `<= std3 + _interp_obs`, ZERO per-goal axioms
  for nm in #[
    ``interp_mul_comm_2, ``interp_option_mba_add_2, ``bvdq_arisca_interp_mul_comm_2
  ] do
    assertHasInterpObs nm

  -- 3. `.kernelOnly` theorems: strictly `<= std3`, ZERO custom axioms
  for nm in #[
    ``kernel_mul_comm_2, ``kernel_mba_add_2, ``kernel_mba_add_4,
    ``kernel_option_mul_comm_2, ``bvdq_arisca_kernel_mul_comm_2
  ] do
    assertZeroSolverAxioms nm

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

    -- 6. Negative test: `.nativeOnly` without a host `@[native_realization]` rejects (0 axioms)
    let mNat ← mkFreshExprMVar mulComm2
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

  IO.println "AriscaRunExecTest: ALL PASSED (auto, interpOnly, kernelOnly, negative; 0 per-goal ax)"

#eval runAllCore

end

end BvDecideQbeTest.AriscaRunExecTest
