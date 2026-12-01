module

public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbeAttest
import CollatzHost
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.Collatz
meta import CollatzHost

/-!
# End-to-End Attested Native Execution Showcase (`CollatzDemo`)

Unified Collatz showcase running on `LeanQbe.Attest.runAttested` (`attest/LeanQbeAttest.lean`),
supporting both x86-64 and AArch64 closed realizations via `CollatzHost`:
1. `collatzProc` (`LeanQbe.T.Examples.Native.Collatz`) is arch-free (`<= std3`).
2. `hostCollatzReal` (`CollatzHost`) selects the host architecture's closed `Realization`
   (`0` `hbuild` hypotheses, kernel-checked by `x64_native_image` / `arm64_image_check`).
3. `native_collatz` delegates all guards (`Std3Guard`, pinned semantics check, kernel `isDefEq`,
   kernel WHNF image extraction, cached `Code.load`, `Code.run`, and `_native_obs` minting) to
   `LeanQbe.Attest.runAttested`.
-/

set_option autoImplicit false

namespace CollatzDemo

open Lean Lean.Meta Lean.Elab.Tactic
open LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz

/-! ## 1. Attested Native Tactic (`native_collatz`) -/

meta section

private def runAttestedCollatz (fuelNat nNat : Nat) : MetaM Expr := do
  unless nNat < 2 ^ 64 && fuelNat < 2 ^ 64 do
    throwError "native_collatz: inputs ({nNat}, {fuelNat}) exceed u64"
  let nExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit nNat)
  let fuelExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit fuelNat)
  let procE := mkApp2 (mkConst ``collatzProc) nExpr fuelExpr
  let realE := mkConst ``CollatzDemo.hostCollatzReal
  let (res, hPost) ← LeanQbe.Attest.runAttested procE realE #[]
  let rc := res.rc
  unless rc == 1 do
    throwError "native_collatz: collatz_check({nNat}, {fuelNat}) returned {rc} (expected 1)"
  let rcE := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
  let hRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero])
    (mkApp (mkConst ``BitVec) (mkNatLit 64)) rcE
  let prf := mkApp hPost hRfl
  check prf
  return prf

end

public section

/-- Close a concrete goal `collatzReachesOne fuel n` via `LeanQbe.Attest.runAttested`. -/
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
    let prf ← runAttestedCollatz fuelNat nNat
    closeMainGoal `native_collatz prf

/-! ## 2. Live End-to-End Attested Proofs & Axiom Audits -/

public section

/-- `27` reaches `1` in `111` Collatz steps (checked natively with fuel `200`). -/
theorem collatz_27 : collatzReachesOne 200 27 := by native_collatz

/-- `837799` reaches `1` in `524` Collatz steps (checked natively with fuel `1000`). -/
theorem collatz_837799 : collatzReachesOne 1000 837799 := by native_collatz

/-- Negative test: insufficient fuel (`50 < 111`) fails cleanly without minting any axiom. -/
theorem collatz_27_fuel50_rejected : True := by
  fail_if_success
    have : collatzReachesOne 50 27 := by native_collatz
  trivial

end

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let isObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  for thm in [``collatz_27, ``collatz_837799] do
    let axs ← collectAxioms thm
    unless axs.any isObs do throwError "{thm}: expected a _native_obs axiom"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  let rejAxs ← collectAxioms ``collatz_27_fuel50_rejected
  for ax in rejAxs do
    unless allowedStd3Axioms.contains ax do
      throwError "collatz_27_fuel50_rejected: unexpected axiom {ax}"
  let arch := LeanQbe.Native.hostArch?
  IO.println s!"CollatzDemo ({repr arch}): collatz_27 & collatz_837799 attested PASS"

#print axioms collatz_27
#print axioms collatz_837799
#print axioms collatz_27_fuel50_rejected

end CollatzDemo
