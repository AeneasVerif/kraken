module

public import LeanQbe.T.Logic.FrameCalc.Std
meta import LeanQbe.T.Logic.FrameCalc.Std
public import Kraken.SeparationMem

/-!
# framecalc v2: the test-only let-stepper

`lstep` steps one `let` binder at the head of the goal, in one `GrindContextM` session (§12):

* `let x := m.loadInt a n`: frame `(Eq (?bs.At a) ⋆ ?R) m` with `?bs.length = n` (private
  unknowns of the session), apply Kraken's `Mem.loadInt_sep`, add `x := …` and
  `hx : x = some (Int.ofBytes bs)` to the context. Exactly one hypothesis about `m` must frame the
  footprint, unless `lstep using h` selects one.
* `let m' := m.storeInt a n v`: frame the footprint against **every** hypothesis about `m`; for each
  one that frames, apply `Mem.storeInt_sep` and repack, giving a hypothesis about `m'`. The others
  stay about `m` and are reported.

Witnesses and local definitions framecalc adds (e.g. carved payloads named by `let`s in the
`Bytes` lemmas) stay in the context of the continuation goal.
-/

set_option autoImplicit false

namespace FCLetStepper

meta section

open Lean Meta Elab Tactic

initialize registerTraceClass `lstep

def stepLoad (nm : Name) (ty val body m a n : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let f ← FC.Store.frameAccess m a n using?
  FC.Store.keepOpening f
  let hload ← FC.withCtx do
    let hlw ← mkDecideProof (← mkAppM ``LE.le #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
    mkAppM ``Mem.loadInt_sep #[f.bs, a, n, f.R, m, f.hmem, f.hlen, hlw]
  let x ← FC.addLet nm ty val
  let hxTy ← FC.withCtx do
    let some (_, _, rhs) := (← inferType hload).eq? | throwError "lstep: unexpected load lemma"
    mkEq x rhs
  let hx ← FC.withCtx (mkExpectedTypeHint hload hxTy)
  discard <| FC.addHave `hx hxTy hx
  FC.newCont (body.instantiate1 x)

def stepStore (nm : Name) (ty val body m a n v : Expr) (using? : Option Expr) :
    FC.GrindContextM Expr := do
  let framed ← FC.Store.frameAccessAll m a n using?
  if framed.isEmpty then
    throwError "lstep: no hypothesis about {m} frames the store at {a}"
  let m' ← FC.addLet nm ty val
  FC.Store.addPostFacts m a n v m' framed
  FC.newCont (body.instantiate1 m')

end

public section

open Lean Meta Elab Tactic

syntax (name := lstepTac) "lstep" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| lstep $[using $u]?) => withMainContext do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let .letE nm xTy val body _ := ty | throwError "lstep: expected a `let` goal"
    let using? ← u.mapM (fun t => FC.elabUsing t)
    let args := val.getAppArgs
    let (kind, k) : String × FC.GrindContextM Expr ←
      if val.isAppOfArity ``Mem.loadInt 4 then
        pure ("load", stepLoad nm xTy val body args[1]! args[2]! args[3]! using?)
      else if val.isAppOfArity ``Mem.storeInt 5 then
        pure ("store", stepStore nm xTy val body args[1]! args[2]! args[3]! args[4]! using?)
      else throwError "lstep: expected `Mem.loadInt` or `Mem.storeInt`, got{indentExpr val}"
    let residual ← withTraceNode `lstep (fun _ => return m!"{kind}") do
      FC.runSession g {} k
    replaceMainGoal residual

end

end FCLetStepper
