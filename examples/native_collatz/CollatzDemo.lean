module

public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbeAttest
import CollatzHost
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.Collatz
meta import CollatzHost

/-!
# End-to-End Mechanism-Agnostic Execution Showcase (`CollatzDemo`)

Unified Collatz showcase running on `LeanQbe.Attest.runExec` (`attest/LeanQbeAttest.lean`),
written once with zero ISA / `LeanQbeNative` imports:
1. `collatzProc` (`LeanQbe.T.Examples.Native.Collatz`) is arch-free (`<= std3`).
2. `CollatzHost` optionally registers `@[native_realization]` for the host architecture on Linux
   x86-64 / AArch64 (`host/none` registers nothing, falling back seamlessly to `.interp`).
3. `native_collatz` delegates all guards (`Std3Guard`, pinned semantics check, kernel `isDefEq`,
   kernel WHNF extraction, native JIT / verified interpreter / `.kernelOnly`) to
   `LeanQbe.Attest.runExec`.
-/

set_option autoImplicit false

namespace CollatzDemo

open Lean Lean.Meta Lean.Elab.Tactic
open LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz

/-! ## 1. Mechanism-Agnostic Attested Tactic (`native_collatz`) -/

meta section

private def runExecCollatz (fuelNat nNat : Nat) : MetaM (ExecMechanism × Expr) := do
  unless nNat < 2 ^ 64 && fuelNat < 2 ^ 64 do
    throwError "native_collatz: inputs ({nNat}, {fuelNat}) exceed u64"
  let nExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit nNat)
  let fuelExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit fuelNat)
  let procE := mkApp2 (mkConst ``collatzProc) nExpr fuelExpr
  let (res, hPost) ← LeanQbe.Attest.runExec procE #[]
  let rc := res.rc
  unless rc == 1 do
    throwError "native_collatz: collatz_check({nNat}, {fuelNat}) returned {rc} (expected 1)"
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
  let hRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero])
    (mkApp (mkConst ``BitVec) (mkNatLit 64)) rcE
  let prf := mkApp hPost hRfl
  return (res.mechanism, prf)

end

public section

/-- Close a concrete goal `collatzReachesOne fuel n` via `LeanQbe.Attest.runExec`. -/
syntax "native_collatz" : tactic

end

elab_rules : tactic
  | `(tactic| native_collatz) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let_expr collatzReachesOne fuelE nE := target
      | throwError "native_collatz: expected goal `collatzReachesOne fuel n`, got {target}"
    let some fuelNat ← (Meta.evalNat fuelE).run
      | throwError "native_collatz: `fuel` must be a concrete Nat literal"
    let some nNat ← (Meta.evalNat nE).run
      | throwError "native_collatz: `n` must be a concrete Nat literal"
    let (_, prf) ← runExecCollatz fuelNat nNat
    closeMainGoal `native_collatz prf

/-! ## 2. Live End-to-End Attested Proofs & Axiom Audits -/

public section

/-- `27` reaches `1` in `111` Collatz steps (checked with fuel `200`). -/
theorem collatz_27 : collatzReachesOne 200 27 := by native_collatz

/-- `837799` reaches `1` in `524` Collatz steps (checked with fuel `1000`). -/
theorem collatz_837799 : collatzReachesOne 1000 837799 := by native_collatz

/-- Negative test: insufficient fuel (`50 < 111`) fails cleanly without minting any axiom. -/
theorem collatz_27_fuel50_rejected : True := by
  fail_if_success
    have : collatzReachesOne 50 27 := by native_collatz
  trivial

end

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n
  let imgs ← LeanQbe.Attest.loadedImages
  let (mech, _) ← runExecCollatz 200 27
  let expectNat := mech matches .native _
  if expectNat then
    unless imgs == 1 do throwError "expected loadedImages=1 for {repr mech}, got {imgs}"
  else
    unless imgs == 0 do throwError "expected loadedImages=0 for {repr mech}, got {imgs}"
  for thm in [``collatz_27, ``collatz_837799] do
    let axs ← collectAxioms thm
    if expectNat then
      unless axs.any isNatObs && !axs.any isIntObs do
        throwError "{thm}: expected _native_obs axiom, got {axs}"
    else if mech == .interp then
      unless axs.any isIntObs && !axs.any isNatObs do
        throwError "{thm}: expected _interp_obs axiom, got {axs}"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  let rejAxs ← collectAxioms ``collatz_27_fuel50_rejected
  for ax in rejAxs do
    unless allowedStd3Axioms.contains ax do
      throwError "collatz_27_fuel50_rejected: unexpected axiom {ax}"
  IO.println s!"CollatzDemo (mechanism={repr mech}, loadedImages={imgs}): \
collatz_27 & collatz_837799 attested PASS"

#print axioms collatz_27
#print axioms collatz_837799
#print axioms collatz_27_fuel50_rejected

end CollatzDemo
