module

public import LeanQbe.T.Examples.Native.Collatz
public import LeanQbeAttest
public import Tier1.Host.None
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Examples.Native.Collatz
public meta import Tier1.Host.None

/-!
# End-to-End Mechanism-Agnostic Execution Showcase (`Examples.NativeCollatz`)

Arch-free Collatz tactic (`native_collatz`), audit helper (`auditCollatzDemo`), and `Tier1.Host.None`
(`.interp` fallback) showcase theorems. Native JIT showcases live in
`Examples.NativeCollatzX64` and `Examples.NativeCollatzArm64`.
-/

set_option autoImplicit false

namespace CollatzDemo

open Lean Lean.Meta Lean.Elab.Tactic
open LeanQbe.T.Native LeanQbe.T.Examples.Native.Collatz

/-! ## 1. Mechanism-Agnostic Attested Tactic (`native_collatz`) -/

public meta section

def runExecCollatz (fuelNat nNat : Nat) : MetaM (ExecMechanism × Expr) := do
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

open LeanQbe.T.Native.Std3Guard in
def auditCollatzDemo (posThms : List Name) (rejThm : Name) : MetaM Unit := do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n
  let imgs ← LeanQbe.Attest.loadedImages
  let (mech, _) ← runExecCollatz 200 27
  let expectNat := mech matches .native _
  if vk then
    unless imgs == 0 do throwError "expected loadedImages=0 for {repr mech}, got {imgs}"
  else if expectNat then
    unless imgs == 1 do throwError "expected loadedImages=1 for {repr mech}, got {imgs}"
  else
    unless imgs == 0 do throwError "expected loadedImages=0 for {repr mech}, got {imgs}"
  for thm in posThms do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      if expectNat then
        unless axs.any isNatObs && !axs.any isIntObs do
          throwError "{thm}: expected _native_obs axiom, got {axs}"
      else if mech == .interp then
        unless axs.any isIntObs && !axs.any isNatObs do
          throwError "{thm}: expected _interp_obs axiom, got {axs}"
      for ax in axs do
        unless isObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  let rejAxs ← collectAxioms rejThm
  for ax in rejAxs do
    unless allowedStd3Axioms.contains ax do
      throwError "{rejThm}: unexpected axiom {ax}"
  IO.println s!"CollatzDemo (mechanism={repr mech}, loadedImages={imgs}, vk={vk}): \
collatz_27 & collatz_837799 PASS"

end

public section

/-- Close a concrete goal `collatzReachesOne fuel n` via `LeanQbe.Attest.runExec`. -/
syntax "native_collatz" : tactic

end

public meta section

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

end

/-! ## 2. Reusable Showcase Macro & Arch-Free (`Tier1.Host.None` → `.interp`) Proofs -/

public section
syntax "emit_native_collatz_demo" : command
end

public meta section
macro_rules
  | `(emit_native_collatz_demo) => do
    let t1 := Lean.mkIdent `collatz_27
    let t2 := Lean.mkIdent `collatz_837799
    let t3 := Lean.mkIdent `collatz_27_fuel50_rejected
    `(public section
      public theorem $t1 : LeanQbe.T.Examples.Native.Collatz.collatzReachesOne 200 27 := by
        native_collatz
      public theorem $t2 : LeanQbe.T.Examples.Native.Collatz.collatzReachesOne 1000 837799 := by
        native_collatz
      public theorem $t3 : True := by
        fail_if_success
          have : LeanQbe.T.Examples.Native.Collatz.collatzReachesOne 50 27 := by native_collatz
        trivial
      end
      run_meta CollatzDemo.auditCollatzDemo [``$t1, ``$t2] ``$t3
      #print axioms $t1
      #print axioms $t2
      #print axioms $t3)
end

emit_native_collatz_demo

end CollatzDemo
