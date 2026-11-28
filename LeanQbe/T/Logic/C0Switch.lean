module

public import LeanQbe.T.Logic.C0HeadStepRules
import LeanQbe.T.Logic.C0HeadStepTactics
meta import LeanQbe.T.Logic.C0HeadStepTactics
meta import Lean

/-!
# Structured `switch` Verification Helper (`C0Switch`)

Provides:
* `memberIdx` / `memberIdx_lt`: 0-based position of a `Member` witness in a group signature.
* `wp_join_switch`: specialized `wp_join_dag` ranking forward switch-arm fallthroughs by
  `sig.length - 1 - memberIdx i`, so arm `i` may fall through or jump to any later arm `j`
  (`memberIdx i < memberIdx j`).
* `c0_switch_dispatch`: opens a switch-arm `.group` with `wp_join_switch`, splits the arm proof
  obligations across `Member` constructors (keeping each arm's WP goal clean and flat), and
  steps the `.cmp .eq` dispatch ladder in `entry` to discharge branch leaves.
* `c0_switch_next`: closes a forward switch fallthrough jump using the inductive jump hypothesis
  in context.
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-- 0-based index of a `Member` witness in a signature list. -/
@[expose] def memberIdx {α : Type} : {a : α} → {as : List α} → Member a as → Nat
  | _, _, .here => 0
  | _, _, .there i => memberIdx i + 1

theorem memberIdx_lt {α : Type} : {a : α} → {as : List α} → (i : Member a as) →
    memberIdx i < as.length
  | _, _ :: _, .here => Nat.zero_lt_succ _
  | _, _ :: _, .there i => Nat.succ_lt_succ (memberIdx_lt i)

/-- Specialized `wp_join_dag` for switch arm groups ordered sequentially.
An arm at index `i` may jump/fall through to any strictly later arm `j`
(`memberIdx i < memberIdx j`), modeling contiguous C switch fallthrough chains with zero code
duplication. -/
theorem wp_join_switch {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont sig → Blocks Val Cont rs sig}
    {entry : Tup Cont sig → Expr Val Cont rs}
    (Specs : Tup Cont sig)
    (hblocks : ∀ (Js : Tup Cont sig) {ts} (i : Member ts sig),
      (∀ {ts'} (j : Member ts' sig), memberIdx i < memberIdx j →
        ∀ xs' ml', Specs.get j xs' ml' → Js.get j xs' ml') →
      ∀ xs ml, Specs.get i xs ml → wp Γ Q X (Blocks.get (bodies Js) i xs) ml)
    (hentry : ∀ (Js : Tup Cont sig),
      (∀ {ts} (i : Member ts sig) xs ml, Specs.get i xs ml → Js.get i xs ml) →
      wp Γ Q X (entry Js) m) :
    wp Γ Q X (.group (sig := sig) bodies entry) m :=
  wp_join_dag Specs (fun i => sig.length - 1 - memberIdx i)
    (fun Js _ i hrec xs ml hsp =>
      hblocks Js i (fun j hij =>
        hrec j (by
          have hi := memberIdx_lt i
          have hj := memberIdx_lt j
          omega)) xs ml hsp)
    hentry

theorem tupGet_here {α : Type} {f : α → Type} {a : α} {as : List α}
    (x : f a) (xs : Tup f as) : Tup.get (as := a :: as) (x, xs) .here = x := rfl

theorem tupGet_there {α : Type} {f : α → Type} {a b : α} {as : List α}
    (x : f b) (xs : Tup f as) (i : Member a as) :
    Tup.get (as := b :: as) (x, xs) (.there i) = Tup.get xs i := rfl

end

public section

open Lean Meta Elab Tactic

private meta def mkMemberTermStx : Nat → MetaM (TSyntax `term)
  | 0 => `(Member.here)
  | n + 1 => do
    let inner ← mkMemberTermStx n
    `(Member.there $inner)

private meta def listLenOpt (fuel : Nat) (e : Lean.Expr) : MetaM (Option Nat) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e ← whnf e
    if e.isAppOfArity ``List.nil 1 then return some 0
    else if e.isAppOfArity ``List.cons 3 then
      match ← listLenOpt fuel e.appArg! with
      | some n => return some (n + 1)
      | none => return none
    else return none

private meta def isJumpRecDecl (ty : Lean.Expr) : MetaM (Option Nat) :=
  forallTelescopeReducing ty fun fvars _ => do
    if fvars.size != 6 then return none
    let jTy ← whnf (← inferType fvars[1]!)
    if !jTy.isAppOfArity ``Member 3 then return none
    let rawLt ← inferType fvars[2]!
    let whLt ← whnf rawLt
    if rawLt.isAppOfArity ``LT.lt 4 || rawLt.isAppOfArity ``Nat.lt 2 ||
       whLt.isAppOfArity ``LT.lt 4 || whLt.isAppOfArity ``Nat.lt 2 ||
       whLt.isAppOfArity ``Nat.le 2 then
      listLenOpt 256 (jTy.getArg! 2)
    else
      return none

private meta def findMemberFVar? (g : MVarId) : MetaM (Option FVarId) :=
  g.withContext do
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← whnf decl.type
      if ty.isAppOfArity ``Member 3 then
        return some decl.fvarId
    return none

private meta def isJumpAllDecl (ty : Lean.Expr) : MetaM (Option Nat) :=
  forallTelescopeReducing ty fun fvars concl => do
    if fvars.size != 5 then return none
    let jTy ← whnf (← inferType fvars[1]!)
    if !jTy.isAppOfArity ``Member 3 then return none
    let concl ← whnf concl
    let fn := concl.getAppFn
    if fn.isFVar || fn.isConstOf ``LeanQbe.T.Tup.get then
      listLenOpt 256 (jTy.getArg! 2)
    else
      return none

/-- Close a fallthrough/jump goal in a `wp_join_switch` arm body using the forward-jump
hypothesis in context (`∀ {ts'} (j : Member ts' sig), memberIdx i < memberIdx j → ...`). -/
elab "c0_switch_next" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut found : Option (Name × Nat) := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some len ← isJumpRecDecl decl.type then
      found := some (decl.userName, len)
  let some (hName, len) := found
    | throwError "c0_switch_next: could not find switch forward-jump hypothesis in context"
  let hIdent := mkIdent hName
  try evalTactic (← `(tactic| dsimp only [wp])) catch _ => pure ()
  for d in [:len] do
    let mStx ← mkMemberTermStx d
    let saved ← saveState
    try
      evalTactic (← `(tactic| (
        apply ($hIdent $mStx (by simp only [memberIdx]; omega))
        try simp only [tupGet_here, tupGet_there])))
      return
    catch _ =>
      restoreState saved
  throwError "c0_switch_next: no forward switch arm index matched jump target"

/-- Discharge a jump leaf in `wp_join_switch`'s `entry` using the `hJs` hypothesis in context. -/
elab "c0_switch_leaf" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut found : Option (Name × Nat) := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some len ← isJumpAllDecl decl.type then
      found := some (decl.userName, len)
  let some (hName, len) := found
    | throwError "c0_switch_leaf: could not find switch entry jump hypothesis in context"
  let hIdent := mkIdent hName
  try evalTactic (← `(tactic| dsimp only [wp])) catch _ => pure ()
  for d in [:len] do
    let mStx ← mkMemberTermStx d
    let saved ← saveState
    try
      evalTactic (← `(tactic| (
        apply ($hIdent $mStx)
        try simp only [tupGet_here, tupGet_there])))
      return
    catch _ =>
      restoreState saved
  throwError "c0_switch_leaf: no switch arm index matched jump target"

/-- Apply `wp_join_switch Specs` to a switch-arm `.group` goal, split `hblocks` into one flat
WP goal per arm block, and step `entry` through the `.cmp .eq` dispatch ladder down to branch
leaves. -/
elab "c0_switch_dispatch" specs:term : tactic => do
  evalTactic (← `(tactic| apply wp_join_switch $specs))
  let gs ← getGoals
  if gs.length != 2 then return
  let gBlocks := gs[0]!
  let gEntry := gs[1]!
  let hrecId := mkIdent `hrec
  let xsId := mkIdent `xs
  let mlId := mkIdent `ml
  let hspId := mkIdent `hsp
  let JsId := mkIdent `Js
  let hJsId := mkIdent `hJs
  setGoals [gBlocks]
  evalTactic (← `(tactic| intro $JsId _ts i))
  let mut armGoals : List MVarId := []
  let mut work ← getGoals
  let mut fuel := 128
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := work[0]!
    setGoals [g]
    let saved ← saveState
    try
      let some fvarId ← findMemberFVar? g
        | do armGoals := armGoals ++ [g]; work := work.tail!; continue
      let sub ← g.cases fvarId
      match sub.toList with
      | [] =>
        work := work.tail!
      | [sHere] =>
        setGoals [sHere.mvarId]
        evalTactic (← `(tactic| (
          intro $hrecId $xsId $mlId $hspId
          try simp only [Blocks.get_here, Blocks.get_there, tupGet_here, tupGet_there,
            memberIdx] at *)))
        armGoals := armGoals ++ (← getGoals)
        work := work.tail!
      | [sHere, sThere] =>
        setGoals [sHere.mvarId]
        evalTactic (← `(tactic| (
          intro $hrecId $xsId $mlId $hspId
          try simp only [Blocks.get_here, Blocks.get_there, tupGet_here, tupGet_there,
            memberIdx] at *)))
        armGoals := armGoals ++ (← getGoals)
        work := sThere.mvarId :: work.tail!
      | _ =>
        restoreState saved
        armGoals := armGoals ++ [g]
        work := work.tail!
    catch _ =>
      restoreState saved
      armGoals := armGoals ++ [g]
      work := work.tail!
  armGoals := armGoals ++ work
  setGoals [gEntry]
  evalTactic (← `(tactic| (
    intro $JsId $hJsId
    try c0_hsteps_nogrp
    all_goals (try c0_switch_leaf))))
  let entryGoals ← getGoals
  setGoals (armGoals ++ entryGoals)

end

end LeanQbe.T
