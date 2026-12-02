module

public import WordLoopQbeCollatz
public import LeanQbeAttest
import WordLoopHost
meta import Lean
meta import LeanQbeAttest
meta import WordLoopQbeCollatz
meta import WordLoopHost

/-!
# Running the compiled Collatz checker

`qbe_collatz` closes a goal `collatzReachesOne fuel n` by running the translated `collatz_check`
through LeanQbe's attestation hook `LeanQbe.Attest.runExec`. Where `WordLoopHost` has compiled the
module for the build machine, the run is native; elsewhere it falls back to LeanQbe's verified
interpreter of the same module. Either way the result enters the proof as one observation axiom,
`_native_obs` or `_interp_obs`.
-/

namespace WordLoop.Collatz.Qbe

open Lean Lean.Meta Lean.Elab.Tactic
open LeanQbe.T.Native

public section

/-- Close `collatzReachesOne fuel n`, for literals `fuel` and `n`, by attested execution of the
translated `collatz_check`. -/
syntax "qbe_collatz" : tactic

end

elab_rules : tactic
  | `(tactic| qbe_collatz) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let_expr collatzReachesOne fuelE nE := target
      | throwError "qbe_collatz: expected a goal `collatzReachesOne fuel n`"
    let some fuel ← (Meta.evalNat fuelE).run
      | throwError "qbe_collatz: `fuel` must be a literal"
    let some n ← (Meta.evalNat nE).run
      | throwError "qbe_collatz: `n` must be a literal"
    unless n < 2 ^ 64 && fuel < 2 ^ 64 do
      throwError "qbe_collatz: `n` and `fuel` must fit in 64 bits"
    let u64 (k : Nat) := mkApp (mkConst ``UInt64.ofNat) (mkNatLit k)
    let proc := mkApp2 (mkConst ``collatzProc) (u64 n) (u64 fuel)
    let (res, hPost) ← LeanQbe.Attest.runExec proc #[]
    unless res.rc == 1 do
      throwError "qbe_collatz: collatz_check({n}, {fuel}) returned {res.rc}, not 1"
    let word := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let one := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
    let hRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero]) word one
    closeMainGoal `qbe_collatz (mkApp hPost hRfl)

public section

/-- `27` reaches `1` (in 111 steps). -/
theorem collatz_27 : collatzReachesOne 200 27 := by qbe_collatz

/-- `837799` reaches `1` (in 524 steps). -/
theorem collatz_837799 : collatzReachesOne 1000 837799 := by qbe_collatz

/-- Too little fuel: the run returns `0`, and the tactic fails. -/
example : True := by
  fail_if_success have : collatzReachesOne 50 27 := by qbe_collatz
  trivial

end

#print axioms collatz_27
#print axioms collatz_837799

end WordLoop.Collatz.Qbe
