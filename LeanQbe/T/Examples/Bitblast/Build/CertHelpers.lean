/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLink
public import LeanQbe.T.MainCertSeg
public meta import Lean
public meta import Lean.Elab.Tactic.Basic

/-!
# Leaf Certificate Helpers for Bitblast LinkedCert Assembly (`Bitblast.Build.CertHelpers`)

Provides `chunksHints_append`, `SegChunks` concatenation helpers, structural `btFuel`, and the
`kb_hints_unfold` tactic without editing `MainCertCore.lean` so `Kissat/Build/*` keeps 100%
`~/.cache/lake` reuse.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Build.CertHelpers

open LeanQbe.T
open Lean Elab Tactic Meta

theorem chunksHints_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (cs₁ cs₂ : List (CompiledChunk T lt exits nX)),
      chunksHints (cs₁ ++ cs₂) = chunksHints cs₁ ++ chunksHints cs₂
  | [], _ => rfl
  | c :: cs₁, cs₂ => by
    show c.hints ++ chunksHints (cs₁ ++ cs₂) = (c.hints ++ chunksHints cs₁) ++ chunksHints cs₂
    rw [chunksHints_append cs₁ cs₂, List.append_assoc]

theorem chunksHints_allChunks_nil {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} :
    chunksHints (SegChunks.allChunks ([] : List (SegChunks T lt exits nX maxB))) = [] := rfl

theorem chunksHints_allChunks_cons {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX maxB : Nat} (s : SegChunks T lt exits nX maxB)
    (ss : List (SegChunks T lt exits nX maxB)) :
    chunksHints (SegChunks.allChunks (s :: ss)) =
      chunksHints s.chunks ++ chunksHints (SegChunks.allChunks ss) := by
  change chunksHints (s.chunks ++ SegChunks.allChunks ss) = _
  exact chunksHints_append s.chunks (SegChunks.allChunks ss)

theorem hints_singleton_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a : List T.Hints} {s : SegChunks T lt exits nX maxB}
    (ha : a = chunksHints s.chunks) :
    a = chunksHints (SegChunks.allChunks [s]) := by
  rw [chunksHints_allChunks_cons, chunksHints_allChunks_nil, List.append_nil, ha]

theorem hints_cons_eq {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a b : List T.Hints} {s : SegChunks T lt exits nX maxB}
    {ss : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints s.chunks)
    (hb : b = chunksHints (SegChunks.allChunks ss)) :
    a ++ b = chunksHints (SegChunks.allChunks (s :: ss)) := by
  rw [chunksHints_allChunks_cons, ha, hb]

theorem hints_append_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX maxB : Nat}
    {a b : List T.Hints} {ss₁ ss₂ : List (SegChunks T lt exits nX maxB)}
    (ha : a = chunksHints (SegChunks.allChunks ss₁))
    (hb : b = chunksHints (SegChunks.allChunks ss₂)) :
    a ++ b = chunksHints (SegChunks.allChunks (ss₁ ++ ss₂)) := by
  rw [SegChunks.allChunks_append, chunksHints_append, ha, hb]

/-- Structural fuel-bounded version of oracle `_mkBTGo` for fast kernel conversion checks. -/
@[expose] def btFuel : Nat → Nat → Nat → Nat → Trie Bool → Trie Bool
  | 0, _, _, _, acc => acc
  | k + 1, i, t, f, acc =>
    if t = 0 ∧ f = 0 then acc
    else
      let acc' := if t % 2 == 1 then acc.insert i true
        else if f % 2 == 1 then acc.insert i false else acc
      btFuel k (i + 1) (t / 2) (f / 2) acc'

private theorem btFuel_go (go : Nat → Nat → Nat → Trie Bool → Trie Bool)
    (hgo : ∀ i t f acc, go i t f acc =
      if _h : t = 0 ∧ f = 0 then acc
      else
        let acc' := if t % 2 == 1 then acc.insert i true
          else if f % 2 == 1 then acc.insert i false else acc
        go (i + 1) (t / 2) (f / 2) acc')
    (k i t f : Nat) (acc : Trie Bool) (hk : t + f ≤ k) :
    go i t f acc = btFuel (k + 1) i t f acc := by
  induction k generalizing i t f acc with
  | zero =>
    have ht : t = 0 := by omega
    have hf : f = 0 := by omega
    subst ht hf
    rw [hgo]; simp [btFuel]
  | succ k ih =>
    rw [hgo]
    by_cases h0 : t = 0 ∧ f = 0
    · simp [h0, btFuel]
    · simp only [h0, ↓reduceDIte, ↓reduceIte, btFuel]
      apply ih
      omega

theorem btFuel_mk (go : Nat → Nat → Nat → Trie Bool → Trie Bool)
    (hgo : ∀ i t f acc, go i t f acc =
      if _h : t = 0 ∧ f = 0 then acc
      else
        let acc' := if t % 2 == 1 then acc.insert i true
          else if f % 2 == 1 then acc.insert i false else acc
        go (i + 1) (t / 2) (f / 2) acc') :
    go = fun i t f acc => btFuel (t + f + 1) i t f acc := by
  funext i t f acc
  exact btFuel_go go hgo (t + f) i t f acc (Nat.le_refl _)

/-- Close `lhs = chunksHints ...` for oracle prefix `mod` by swapping `_decH`'s `_mkBTGo` with
`btFuel` once before unfolding `mod.hints` / `mod.hint_*` and running kernel `Eq.refl`. -/
elab "kb_hints_unfold" mod:ident : tactic => do
  let pfx := mod.getId
  let decNm := pfx ++ `_decH
  let rbtNm := pfx ++ `_rBTrie
  let mkNm := pfx ++ `_mkBTGo
  let env ← getEnv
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
    if !seen.contains c && pfx.isPrefixOf c &&
        c != decNm && c != rbtNm && c != mkNm then
      seen := seen.insert c
      toUnfold := toUnfold.push c
      if let some ci := env.find? c then
        if let some val := ci.value? then
          for d in val.getUsedConstants do
            if pfx.isPrefixOf d && !seen.contains d then
              queue := d :: queue
  let deltaList ← toUnfold.mapM (fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident))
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
  let goal' ← getMainGoal
  let tgt' ← instantiateMVars (← goal'.getType)
  let some (α, lhs', rhs') := tgt'.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt'}"
  if lhs'.hasExprMVar || rhs'.hasExprMVar then
    throwError "kb_hints_unfold: goal contains metavariables"
  let u ← getLevel α
  goal'.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs')
  replaceMainGoal []

end LeanQbe.T.Examples.Bitblast.Build.CertHelpers
