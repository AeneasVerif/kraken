module

public import WordLoop
public meta import Lean
public meta import WordLoop

/-!
# Running a program inside a proof: `word_exec` and `word_exec!`

`word_exec h := m args` runs the program `m` on the closed arguments `args` and adds the
hypothesis `h : Program.exec m args = Res.ok v`, where `v` is the value the run returned.
`Program.exec_sound` then turns `h` into the program's postcondition for `v`.

Neither tactic is trusted. Each only *finds* `v`, by evaluating `Program.exec m args` with the Lean
compiler, and then has a standard tactic *prove* the run:

| Tactic       | The run is proved by | Trusted beyond the Lean kernel         |
|--------------|----------------------|----------------------------------------|
| `word_exec`  | `decide +kernel`     | nothing                                |
| `word_exec!` | `native_decide`      | the Lean compiler and its evaluator    |

`word_exec!` is the fast one. Its proof depends on the one axiom that `native_decide` adds, which
states that deciding the hypothesis `h` evaluates to `true`. A wrong `v` makes either tactic fail.
-/

namespace WordLoop

public section

/-- `word_exec h := m args` adds `h : Program.exec m args = Res.ok v` for the value `v` that the
run returns, proved by kernel evaluation. -/
syntax (name := wordExec) "word_exec " ident " := " term:max ppSpace term:max : tactic

/-- `word_exec! h := m args` is `word_exec` with the run proved by `native_decide`: much faster,
but trusts the Lean compiler. -/
syntax (name := wordExecCompiled) "word_exec! " ident " := " term:max ppSpace term:max : tactic

end

public meta section

open Lean Elab Tactic

/-- Find the value `v` by compiled evaluation, then prove `Program.exec m args = Res.ok v` with
the tactic `prove`. -/
private unsafe def wordExecWith (prove : TacticM (TSyntax `tactic)) : Tactic := fun stx =>
  withMainContext do
    let (h, m, args) := ((⟨stx[1]⟩ : Ident), (⟨stx[3]⟩ : Term), (⟨stx[4]⟩ : Term))
    let run ← instantiateMVars (← Term.elabTermAndSynthesize (← `(Program.exec $m $args)) none)
    if run.hasMVar || run.hasFVar then
      throwErrorAt stx "word_exec: the program and its arguments must be closed terms"
    let resTy := mkApp (mkConst ``Res) (mkApp (mkConst ``BitVec) (mkNatLit 64))
    let v ← match ← Meta.evalExpr (Res (BitVec 64)) resTy run with
      | .ok v => pure (Syntax.mkNumLit (toString v.toNat))
      | .stuck => throwErrorAt stx "word_exec: the run hit undefined behavior"
      | .outOfFuel => throwErrorAt stx "word_exec: the run exhausted its loop fuel"
    let prove ← prove
    evalTactic (← `(tactic| have $h : Program.exec $m $args = Res.ok $v:num#64 := by $prove:tactic))

@[tactic wordExec] unsafe def evalWordExec : Tactic :=
  wordExecWith `(tactic| decide +kernel)

@[tactic wordExecCompiled] unsafe def evalWordExecCompiled : Tactic :=
  wordExecWith `(tactic| native_decide)

end

end WordLoop
