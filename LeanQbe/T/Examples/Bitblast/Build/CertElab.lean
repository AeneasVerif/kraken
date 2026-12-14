/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Build.CertHelpers
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Delta
public meta import Lean.Meta.Tactic.Refl
public meta import Lean.Meta.Tactic.Rewrite
public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Unfold

/-!
# Hint-Unfolding & Slice Elaborator (`Bitblast.Build.CertElab`)

Holds `kb_hints_unfold` and `def_kb_hints_slice` in an `[M3]`-allowlisted `*Elab` module while
keeping `Bitblast/Build/CertHelpers.lean` zero-`meta` (`<= 52` `[M3]`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Build.CertElab

public section

/-- Close `lhs = chunksHints ...` for oracle prefix `mod` by swapping `_decH`'s `_mkBTGo` with
`btFuel` once before unfolding `mod.hints` / `mod.hint_*` and running kernel `Eq.refl`. -/
syntax (name := kbHintsUnfoldTac) "kb_hints_unfold" ident : tactic

/-- Proves `lhs = chunksHints (SegChunks.allChunks segs)` by slicing `oracle.hints` at `offset`
according to `counts` and discharging each chunk via `kb_hints_unfold`. -/
syntax (name := defKbHintsSliceCmd) "def_kb_hints_slice " ("(" ident " := " term ")")* : command

end

meta section

open LeanQbe.T.Examples.Bitblast.Build.CertHelpers
open Lean Elab Tactic Meta Command

private def dsimpUnfoldDecls (g : MVarId) (decls : List Name) : MetaM (Option MVarId) := do
  if decls.isEmpty then return some g
  g.withContext do
    let mut thms : SimpTheorems := {}
    for n in decls do thms ← thms.addDeclToUnfold n
    let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[thms])
    return (← Meta.dsimpGoal g ctx (simplifyTarget := true)).1

private def proveKbHintsUnfold (pfx : Name) : TacticM Unit := do
  let (decNm, rbtNm, mkNm) := (pfx ++ `_decH, pfx ++ `_rBTrie, pfx ++ `_mkBTGo)
  let env ← getEnv
  let legacyInline := env.contains rbtNm && env.contains mkNm
  let mut goal ← getMainGoal
  let tgt ← goal.withContext (instantiateMVars (← goal.getType))
  let some (_, lhs, _) := tgt.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt}"
  let mut toUnfold : List Name := []
  let mut seen : NameSet := {}
  let mut queue : List Name := lhs.getUsedConstants.toList
  while !queue.isEmpty do
    let c := queue.head!; queue := queue.tail!
    let skipDec := legacyInline && (c == decNm || c == rbtNm || c == mkNm)
    if !seen.contains c && pfx.isPrefixOf c && !skipDec then
      seen := seen.insert c; toUnfold := c :: toUnfold
      if let some ci := env.find? c then
        if let some val := ci.value? then
          for d in val.getUsedConstants do
            if pfx.isPrefixOf d && !seen.contains d then queue := d :: queue
  if legacyInline then
    let (hDecTy, hDecPf) ← goal.withContext do
      let app1 := mkApp (mkConst ``btFuel_mk) (mkConst mkNm)
      let .forallE _ hgoTy hMkTy _ ← whnf (← inferType app1)
        | throwError "kb_hints_unfold: unexpected btFuel_mk type"
      let some (_, _, mkRep) := hMkTy.consumeMData.eq?
        | throwError "kb_hints_unfold: unexpected btFuel_mk codomain"
      let hgoMV ← mkFreshExprMVar hgoTy
      let (_, gHgo) ← hgoMV.mvarId!.intros
      gHgo.withContext do
        let some (_, hL, hR) := (← gHgo.getType).consumeMData.eq? | failure
        let r ← Meta.unfold hL mkNm
        gHgo.assign (← mkExpectedTypeHint (r.proof?.getD (← mkEqRefl hL)) (← mkEq hL hR))
      let hMk := mkApp app1 (← instantiateMVars hgoMV)
      let some decBody := (env.find? decNm).bind (·.value?)
        | throwError "kb_hints_unfold: missing body for {decNm}"
      let decFuel := (← Meta.deltaExpand decBody (· == rbtNm)).replace
        fun e => if e.isConstOf mkNm then some mkRep else none
      let hDecTy ← mkEq (mkConst decNm) decFuel
      let hDecMV ← mkFreshExprMVar hDecTy
      let [gFun] ← hDecMV.mvarId!.apply (mkConst ``funext) | failure
      let (_, g0) ← gFun.intro1P
      if let some g1 ← dsimpUnfoldDecls g0 [decNm, rbtNm] then
        let rwR ← g1.withContext (g1.rewrite (← g1.getType) hMk)
        let g2 ← g1.replaceTargetEq rwR.eNew rwR.eqProof
        try g2.refl catch _ => pure ()
      return (hDecTy, ← instantiateMVars hDecMV)
    let (hDecFv, g1) ← (← goal.assert (Name.mkSimple "h_dec") hDecTy hDecPf).intro1P
    let some g2 ← dsimpUnfoldDecls g1 toUnfold | replaceMainGoal []; return
    let s ← saveState
    goal ← try
      let rwR ← g2.withContext (g2.rewrite (← g2.getType) (.fvar hDecFv))
      if rwR.mvarIds.isEmpty then g2.replaceTargetEq rwR.eNew rwR.eqProof
      else restoreState s; pure g2
    catch _ => restoreState s; pure g2
  else
    let some g2 ← dsimpUnfoldDecls goal toUnfold | replaceMainGoal []; return
    goal := g2
  let tgt' ← goal.withContext (instantiateMVars (← goal.getType))
  let some (α, lhs', rhs') := tgt'.consumeMData.eq?
    | throwError "kb_hints_unfold: goal is not eq{indentExpr tgt'}"
  if lhs'.hasExprMVar || rhs'.hasExprMVar then
    throwError "kb_hints_unfold: goal contains metavariables"
  goal.withContext do
    goal.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs')
  replaceMainGoal []

@[tactic kbHintsUnfoldTac] public def evalKbHintsUnfold : Tactic := fun stx =>
  proveKbHintsUnfold stx[1].getId

private def rootIdent (n : Name) : Ident := mkIdent (`_root_ ++ n)

private partial def parseListConstNames (e : _root_.Lean.Expr)
    (acc : Array Name := #[]) : MetaM (Option (Array Name)) := do
  let e := (← Meta.whnf e).consumeMData
  if e.isAppOfArity ``List.nil 1 then return some acc
  else if e.isAppOfArity ``List.cons 3 then
    let h := (e.getArg! 1).consumeMData
    let some c := (if h.isConst then some h.constName! else none) | return none
    parseListConstNames (e.getArg! 2) (acc.push c)
  else return none

private def parseTermListLit (t : Term) : CommandElabM (Array Term) := do
  match t with | `([$ts:term,*]) => return ts.getElems | _ => throwErrorAt t "expected `[...]`"

private def asIdent (cmd : String) (k : Name) (t : Term) : CommandElabM Ident :=
  if t.raw.isIdent then return ⟨t.raw⟩ else throwErrorAt t "{cmd}: '{k}' must be an identifier"

private def parseKvs (cmd : String) (allowed : List Name) (kvStxs : Array Syntax) :
    CommandElabM (Array (Name × Term)) := do
  let mut out : Array (Name × Term) := #[]
  for kv in kvStxs do
    let (kStx, v) : (Ident × Term) := (⟨kv[1]⟩, ⟨kv[3]⟩); let k := kStx.getId
    if !allowed.contains k then throwErrorAt kStx "{cmd}: unknown option '{k}'"
    if out.any (·.1 == k) then throwErrorAt kStx "{cmd}: duplicate option '{k}'"
    out := out.push (k, v)
  return out

private def sliceAllowedOpts : List Name :=
  [`target, `oracle, `offset, `counts, `segs, `segsExpr, `lhs, `thm]

@[command_elab defKbHintsSliceCmd] public def evalDefKbHintsSlice : CommandElab := fun stx => do
  let cmd := "def_kb_hints_slice"
  let kvs ← parseKvs cmd sliceAllowedOpts stx[1].getArgs
  let opt (k : Name) : Option Term := (kvs.find? (·.1 == k)).map (·.2)
  let req (k : Name) : CommandElabM Term := do
    let some v := opt k | throwError "{cmd}: missing required option '{k}'"
    return v
  let target ← req `target
  let oracle ← asIdent cmd `oracle (← req `oracle)
  let offset ← match opt `offset with
    | some t =>
      let some n := t.raw.isNatLit? | throwErrorAt t "offset must be a Nat literal"
      pure n
    | none => pure 0
  let counts ← (← parseTermListLit (← req `counts)).mapM fun x => do
    let some n := x.raw.isNatLit? | throwErrorAt x "expected Nat literal"
    return n
  let segs ← parseTermListLit (← req `segs)
  let segsExpr? := opt `segsExpr
  let lhs? ← (opt `lhs).mapM (asIdent cmd `lhs)
  let thmId ← asIdent cmd `thm (← req `thm)
  if counts.isEmpty || counts.size != segs.size then
    throwError "{cmd}: counts and segs must be non-empty and equal length"
  let fullHints ← liftCoreM <| Lean.resolveGlobalConstNoOverload (mkIdent (oracle.getId ++ `hints))
  let some val := ((← getEnv).find? fullHints).bind (·.value?)
    | throwError "unknown oracle hints '{fullHints}'"
  let some allHints ← liftCoreM <| Meta.MetaM.run' <| parseListConstNames val
    | throwError "oracle hints '{fullHints}' is not a literal constant list"
  let total := counts.foldl (· + ·) 0
  if offset + total > allHints.size then
    throwError "{cmd}: [{offset}..{offset + total}] out of range ({allHints.size})"
  let mut (pos, flatIds, partIds) := (offset, (#[] : Array Term), (#[] : Array Ident))
  let oraclePfxId := mkIdent fullHints.getPrefix
  for i in [:counts.size] do
    let c := counts[i]!
    let mut gIds : Array Term := #[]
    for j in [:c] do
      let hintId : Term := rootIdent allHints[pos + j]!
      flatIds := flatIds.push hintId; gIds := gIds.push hintId
    pos := pos + c
    let gTerm ← `([$[$gIds],*]); let pId := mkIdent (Name.mkSimple s!"_h_{thmId.getId}_{i}")
    partIds := partIds.push pId
    elabCommand (← `(command|
      private theorem $pId : $gTerm = LeanQbe.T.chunksHints (($(segs[i]!)).chunks) := by
        kb_hints_unfold $oraclePfxId))
  if let some lhsId := lhs? then
    elabCommand (← `(command|
      @[expose] def $lhsId : List ($target).toIsa.Hints := [$[$flatIds],*]))
  let lhsHead : Term := match lhs? with | some l => l | none => rootIdent fullHints
  let rhsSegs : Term := segsExpr?.getD (← `([$[$segs],*]))
  let mut pf : Term ← `(LeanQbe.T.Examples.Bitblast.Build.CertHelpers.hints_singleton_eq
    (T := $target) $(partIds.back!))
  for i in [1:partIds.size] do
    pf ← `(LeanQbe.T.Examples.Bitblast.Build.CertHelpers.hints_cons_eq
      (T := $target) $(partIds[partIds.size - 1 - i]!) $pf)
  elabCommand (← `(command|
    theorem $thmId :
        $lhsHead = LeanQbe.T.chunksHints (LeanQbe.T.SegChunks.allChunks $rhsSegs) := $pf))

end

end LeanQbe.T.Examples.Bitblast.Build.CertElab
