/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
public meta import Lean
public meta import Lean.Elab.Tactic.Basic

/-!
# Hint-Unfolding Tactic Elaborator (`Bitblast.Build.CertElab`)

Holds `kb_hints_unfold` in an `[M3]`-allowlisted `*Elab` module while keeping
`Bitblast/Build/CertHelpers.lean` zero-`meta` (`<= 52` `[M3]`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.CertElab

open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open Lean Elab Tactic Meta

/-- Close `lhs = chunksHints ...` for oracle prefix `mod` by swapping `_decH`'s `_mkBTGo` with
`btFuel` once before unfolding `mod.hints` / `mod.hint_*` and running kernel `Eq.refl`. -/
elab "kb_hints_unfold" mod:ident : tactic => do
  let pfx := mod.getId
  let decNm := pfx ++ `_decH
  let rbtNm := pfx ++ `_rBTrie
  let mkNm := pfx ++ `_mkBTGo
  let env ← getEnv
  let legacyInline := env.contains rbtNm && env.contains mkNm
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := tgt.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt}"
  let mut toUnfold : Array Name := #[]
  let mut seen : NameSet := {}
  let mut queue : List Name := lhs.getUsedConstants.toList
  while !queue.isEmpty do
    let c := queue.head!
    queue := queue.tail!
    let skipDec := legacyInline && (c == decNm || c == rbtNm || c == mkNm)
    if !seen.contains c && pfx.isPrefixOf c && !skipDec then
      seen := seen.insert c
      toUnfold := toUnfold.push c
      if let some ci := env.find? c then
        if let some val := ci.value? then
          for d in val.getUsedConstants do
            if pfx.isPrefixOf d && !seen.contains d then
              queue := d :: queue
  let deltaList ← toUnfold.mapM (fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
  if legacyInline then
    let mkRep ← Elab.Term.elabTerm
      (← `(fun i t f acc => btFuel (t + f + 1) i t f acc)) none
    let some decInfo := env.find? decNm | throwError "unknown {decNm}"
    let some decBody := decInfo.value? | throwError "no value for {decNm}"
    let decWithRbt ← Meta.deltaExpand decBody (· == rbtNm)
    let decFuel := decWithRbt.replace
      (fun e => if e.isConstOf mkNm then some mkRep else none)
    let hDecTy ← mkEq (mkConst decNm) decFuel
    let hDecMVar ← mkFreshExprMVar hDecTy
    let gs ← getGoals
    setGoals [hDecMVar.mvarId!]
    evalTactic (← `(tactic|
      (have h_mk : $(mkIdent mkNm) = fun i t f acc => btFuel (t + f + 1) i t f acc :=
        btFuel_mk $(mkIdent mkNm)
          (fun i t f acc => by conv => lhs; unfold $(mkIdent mkNm); rfl)
       funext chunks
       dsimp only [$(mkIdent decNm):ident, $(mkIdent rbtNm):ident]
       rw [h_mk]
       try rfl)))
    setGoals gs
    let g' ← goal.assert (Name.mkSimple "h_dec") hDecTy hDecMVar
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']
    if !deltaList.isEmpty then
      evalTactic (← `(tactic| dsimp only [$[$deltaList],*]))
    evalTactic (← `(tactic| try rw [h_dec]))
  else
    if !deltaList.isEmpty then
      evalTactic (← `(tactic| dsimp only [$[$deltaList],*]))
  let goal' ← getMainGoal
  let tgt' ← instantiateMVars (← goal'.getType)
  let some (α, lhs', rhs') := tgt'.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt'}"
  if lhs'.hasExprMVar || rhs'.hasExprMVar then
    throwError "kb_hints_unfold: goal contains metavariables"
  let u ← getLevel α
  goal'.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs')
  replaceMainGoal []

end LeanQbe.T.Examples.Bitblast.Build.CertElab
