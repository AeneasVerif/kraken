/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `StateLens` Focus/Unfocus, Context Boxing, & `c0_state_lens!` Engine (`StateLensTactics`)

Internal `meta` implementation of `focus_slice`, `unfocus_slice`, `fbox_ctx`, `funbox_ctx`,
`@[frameproc]`/`@[frametproc]` `Ws` handlers, and `c0_state_lens!`, imported via private
`meta import` by `LeanQbe.T.Logic.FrameCalcExt.StateLens` so compiled IR stays out of
`StateLens.olean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext
open Std Std.ExtHashMap LeanQbe.T

meta section
open Lean Elab Meta Tactic Command
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)
public def isWsProtectedName (n : Name) : Bool :=
  n == ``Ws.At || n == ``Ws.Rest || n == ``Ws.Sub || n == ``Ws.sepL
private def isPrimitiveHeadName (n : Name) : Bool :=
  n ∈ [`LeanQbe.T.bytes, `LeanQbe.T.region, `LeanQbe.T.cell, `LeanQbe.T.cell64,
    `LeanQbe.T.array, `LeanQbe.T.array64, ``Eq, ``Std.ExtHashMap.sep, ``Std.ExtHashMap.emp]
private def optApp (fn : Name) (xs : Array Lean.Expr) : MetaM Lean.Expr :=
  mkAppOptM fn (xs.map some)
private def mkHintEq (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
private def wsArgs5 (e : Lean.Expr) : Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr :=
  (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
private def wsAtArgs (e : Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ι := e.getArg! 0
  return (ι, e.getArg! 1, ← synthInstance (← mkAppM ``DecidableEq #[ι]), e.getArg! 2, e.getArg! 3)
private def liftGrindMVar (k : MVarId → TermElabM MVarId) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g (← g.mvarId.getDecl).lctx
    [← k g.mvarId])
private partial def splitSepTreeAtoms (e : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepTreeAtoms e.appArg! (splitSepTreeAtoms e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then acc else acc.push e
private def matchWsExpr? (decl : Name) (arity : Nat) (e0 : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let e := e0.consumeMData.headBeta
  if e.isAppOfArity decl arity then return some e
  let eW ← withReducible (whnf e); return if eW.isAppOfArity decl arity then some eW else none
private partial def treeContainsWs (wantRest : Bool) (e : Lean.Expr) : MetaM Bool :=
  (splitSepTreeAtoms e).anyM fun a => return (← matchWsExpr? (if wantRest then ``Ws.Rest
    else ``Ws.At) (if wantRest then 6 else 4) a).isSome
private def findWsHyp (mvarId : MVarId) (wantRest : Bool) (hIdent? : Option Ident) :
    MetaM LocalDecl := mvarId.withContext do
  let lctx ← getLCtx
  if let some id := hIdent? then
    return ← (lctx.findFromUserName? id.getId).getDM (throwError "unknown `{id}`")
  let mut cands : Array (LocalDecl × Lean.Expr) := #[]
  for d in lctx do
    if !d.isImplementationDetail && !d.isAuxDecl then
      if let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type) then
        if ← treeContainsWs wantRest pred then cands := cands.push (d, mem)
  match cands with
  | #[(d, _)] => return d
  | #[] => throwError "no hyp containing `{if wantRest then "Ws.Rest" else "Ws.At"}`"
  | _ =>
    let tgt ← instantiateMVars (← mvarId.getType)
    let active := cands.filter fun (_, mem) =>
      let m0 := mem.consumeMData
      m0.isFVar && tgt.containsFVar m0.fvarId!
    if let #[(d, _)] := active then return d
    throwError "multiple workspace hyps; specify `at <hyp>`"
private def simpSetGetOnce (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  if e.isAppOfArity ``SetLens.get 5 && (e.getArg! 3).isAppOfArity ``SetLens.set 6 then
    let (sl, sA, i) := (e.getArg! 2, e.getArg! 3, e.getArg! 4)
    let (slS, sB, j, v) := (sA.getArg! 2, sA.getArg! 3, sA.getArg! 4, sA.getArg! 5)
    if sl == slS || (← withNewMCtxDepth (isDefEq sl slS)) then
      if j == i || (← withNewMCtxDepth (withReducible (isDefEq j i))) then
        return (v, some (← mkExpectedTypeHint (← mkAppM ``SetLens.get_set_self #[sl, sB, j, v])
          (← mkEq e v)))
      if let some hne ← try pure (some (← mkDecideProof (← mkAppM ``Ne #[i, j])))
          catch _ => pure none then
        let tgt ← mkAppM ``SetLens.get #[sl, sB, i]
        return (tgt, some (← mkExpectedTypeHint
          (← mkAppM ``SetLens.get_set_ne #[sl, sB, j, i, v, hne]) (← mkEq e tgt)))
  return (e, none)
private def simpSetGetLoop (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let mut cur := e; let mut pfAcc : Option Lean.Expr := none
  for _ in [:32] do
    let (vNext, h?) ← simpSetGetOnce cur
    let some h := h? | break
    pfAcc ← FC.pTrans pfAcc (some h); cur := vNext
  return (cur, pfAcc)

private def unfoldProjStep? (h : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some fn := h.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? fn | return none
  let args := h.getAppArgs; if args.size ≤ info.numParams then return none
  let major := args[info.numParams]!
  let majorUnf := (← withDefault (unfoldDefinition? major)).getD major
  let hWith := mkAppN h.getAppFn (args.set! info.numParams majorUnf.headBeta)
  let some hUnf ← withDefault (unfoldDefinition? hWith) | return none
  let red := (← withDefault (whnfCore hUnf)).cleanupAnnotations.headBeta
  return if red != h then some red else none

private def reduceSetGet? (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  unless e.isAppOfArity ``SetLens.get 5 do return (e, none)
  let some e1 ← unfoldProjStep? e | return (e, none)
  if (e1.getAppFn.constName?.map (· == ``Ws.Store.get)).getD false then
    return (e1, some (← mkHintEq e e1))
  let sArg := (e.getArg! 3).consumeMData
  let isSetSt := (sArg.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false
  let e2 := ((← if isSetSt then withDefault (whnf e1) else withReducible (whnf e1))
    ).cleanupAnnotations.headBeta
  if e2 != e && !e2.isAppOfArity ``SetLens.get 5 then return (e2, some (← mkHintEq e e2))
  return (e, none)

private def normFocusedAtomExpr (e0 : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let mut cur := e0
  for _ in [:32] do
    let h := cur.consumeMData.headBeta
    if h.isAppOfArity ``SetLens.pred 5 then
      let (vC0, vPf0?) ← simpSetGetLoop (h.getArg! 4)
      let (vC, vPf1?) ← reduceSetGet? vC0
      if (← FC.pTrans vPf0? vPf1?).isSome then
        let pref := mkAppN h.getAppFn (h.getAppArgs.extract 0 4)
        cur := mkApp pref vC; continue
    if (h.getAppFn.constName?.map isPrimitiveHeadName).getD false then cur := h; break
    match ← reduceMatcher? h with
    | .reduced h' => cur := h'.headBeta
    | _ =>
      if let some hp ← unfoldProjStep? h then cur := hp
      else if let some u ← withDefault (unfoldDefinition? h) then
        let u' := (← withDefault (whnfCore u)).cleanupAnnotations.headBeta
        if u' != h then cur := u' else cur := h; break
      else cur := h; break
  if cur == e0 then return (cur, none) else return (cur, some (← mkHintEq e0 cur))
private def proveLocalOrDecide? (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for d in (← getLCtx) do
    if !d.isImplementationDetail then
      if ← withNewMCtxDepth (isDefEq (← instantiateMVars d.type) prop) then return some d.toExpr
  try pure (some (← mkDecideProof prop)) catch _ => pure none
private def proveLocalOrDecide (prop : Lean.Expr) : MetaM Lean.Expr := do
  (← proveLocalOrDecide? prop).getDM (throwError "cannot decide `{prop}`")
private partial def proveAgreePeel (ι σ dec L hid : Lean.Expr) (sl? : Option Lean.Expr)
    (base cur : Lean.Expr) (fuel : Nat := 32) : MetaM (Option Lean.Expr) := do
  if ← withNewMCtxDepth (withDefault (isDefEq base cur)) then
    return some (← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, base])
  if fuel == 0 then return none
  let some sl := sl? | return none
  let c := cur.consumeMData; let fnOk := c.isAppOfArity ``SetLens.set 6 ||
    ((c.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false && c.getAppNumArgs ≥ 3)
  if fnOk then
    let a := c.getAppArgs; let (s', t, v) := (a[a.size - 3]!, a[a.size - 2]!, a.back!)
    if ← withNewMCtxDepth (withDefault (isDefEq cur (← optApp ``SetLens.set
        #[ι, σ, sl, s', t, v]))) then
      if let some hM ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[hid, t]) then
        if let some hS ← proveAgreePeel ι σ dec L hid sl? base s' (fuel - 1) then
          return some (← mkExpectedTypeHint (← optApp ``SetLens.agreeOutside_set_of_mem
            #[ι, σ, dec, sl, hid, base, s', t, hM, v, hS])
            (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, base, cur]))
  return none
private def proveAgreeOutsideMeta? (ι σ dec L hid s₀ s₁ : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
  if let some p ← proveAgreePeel ι σ dec L hid sl? s₀ s₁ then return some p
  if let some p ← proveAgreePeel ι σ dec L hid sl? s₁ s₀ then
    return some (← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, hid, s₁, s₀, p])
  return none
private partial def replaceInSepTree {m} [Monad m] [MonadLiftT MetaM m] (tree : Lean.Expr)
    (isMatch : Lean.Expr → m Bool) (buildRepl : Lean.Expr → m (Lean.Expr × Lean.Expr)) :
    m (Option (Lean.Expr × Lean.Expr)) := do
  let t := tree.consumeMData
  if t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 2 then
    let (sepFn, l, r) := (t.appFn!.appFn!, t.appFn!.appArg!, t.appArg!)
    if let some (l', hl) ← replaceInSepTree l isMatch buildRepl then
      return some (mkApp2 sepFn l' r, ← liftM (mkCongrFun (← mkCongrArg sepFn hl) r))
    if let some (r', hr) ← replaceInSepTree r isMatch buildRepl then
      return some (mkApp2 sepFn l r', ← liftM (mkCongrArg (mkApp sepFn l) hr))
    return none
  if ← isMatch t then return some (← buildRepl t) else return none
private def tagMemNeProofs (tagsList : Lean.Expr) (tags : Array Lean.Expr) :
    MetaM (Array Lean.Expr × Array Lean.Expr) := do
  let mut memPfs := #[]; let mut nePfs := #[]
  for t in tags do
    memPfs := memPfs.push (← proveLocalOrDecide (← mkAppM ``Membership.mem #[tagsList, t]))
  for a in [:tags.size] do
    for b in [a + 1 : tags.size] do
      nePfs := nePfs.push (← proveLocalOrDecide (← mkAppM ``Ne #[tags[a]!, tags[b]!]))
  return (memPfs, nePfs)
private def mkArityApp (d1 d2 d3 : Name) (pfx tags memPfs nePfs extra : Array Lean.Expr) :
    MetaM Lean.Expr :=
  let (decl, args) := match tags.size with
    | 1 => (d1, pfx ++ #[tags[0]!, memPfs[0]!] ++ extra)
    | 2 => (d2, pfx ++ #[tags[0]!, tags[1]!, memPfs[0]!, memPfs[1]!, nePfs[0]!] ++ extra)
    | _ => (d3, pfx ++ #[tags[0]!, tags[1]!, tags[2]!, memPfs[0]!, memPfs[1]!, memPfs[2]!,
        nePfs[0]!, nePfs[1]!, nePfs[2]!] ++ extra)
  optApp decl args
private def normFocusPrefix (eqFocus : Lean.Expr) (nAtoms : Nat) :
    MetaM (Lean.Expr × Lean.Expr) := do
  let rhsRaw := (← inferType eqFocus).eq?.get!.2.2.consumeMData
  let sepC := rhsRaw.appFn!.appFn!
  let rhsAtoms := splitSepTreeAtoms rhsRaw
  let mut cleanAtoms := #[]; let mut atomEqs := #[]
  for i in [:nAtoms] do
    let (c, h?) ← normFocusedAtomExpr rhsAtoms[i]!
    cleanAtoms := cleanAtoms.push c; atomEqs := atomEqs.push h?
  let mut curPf := eqFocus; let mut newRhs := rhsAtoms.back!
  for idxRev in [:cleanAtoms.size] do
    let i := cleanAtoms.size - 1 - idxRev; let nextTree := mkApp2 sepC cleanAtoms[i]! newRhs
    if let some hA := atomEqs[i]! then
      let mut outer ← mkCongrFun (← mkCongrArg sepC hA) newRhs
      for jRev in [:i] do outer ← mkCongrArg (mkApp sepC rhsAtoms[i - 1 - jRev]!) outer
      curPf ← mkEqTrans curPf outer
    newRhs := nextTree
  return (newRhs, curPf)
private def alignWsExpr (decl : Name) (arity : Nat) (atomExpr : Lean.Expr) :
    MetaM (Lean.Expr × Option Lean.Expr) := do
  let some ws ← matchWsExpr? decl arity atomExpr | throwError "expected `{decl}` atom"
  let eq? ← if ws == atomExpr then pure none else pure (some (← mkHintEq atomExpr ws))
  return (ws, eq?)
private def elabTagTerm (stx : TSyntax `term) (ι : Lean.Expr) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx (some ι); Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
private def buildSubListAndProofs (ι tagsList : Lean.Expr) (tags memPfs nePfs : Array Lean.Expr) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let .succ u ← getLevel ι | throwError "StateLens: invalid tag universe for `{ι}`"
  let n := tags.size
  let neIdx (a b : Nat) : Nat := Id.run do
    let mut off := 0
    for r in [:a] do
      off := off + (n - 1 - r)
    return off + (b - a - 1)
  let nilE := mkApp (mkConst ``List.nil [u]) ι
  let mut curList := nilE
  let mut curSub ← optApp ``Ws.subset_nil #[ι, tagsList]
  let mut curNodup ← optApp ``Ws.nodup_nil #[ι]
  for revA in [:n] do
    let a := n - 1 - revA
    let ta := tags[a]!
    let mut tailList := nilE
    let mut hNot ← optApp ``Ws.not_mem_nil #[ι, ta]
    for revB in [:n - 1 - a] do
      let b := n - 1 - revB
      let tb := tags[b]!
      let hne := nePfs[neIdx a b]!
      hNot ← optApp ``Ws.not_mem_cons #[ι, ta, tb, tailList, hne, hNot]
      tailList ← mkAppM ``List.cons #[tb, tailList]
    curNodup ← optApp ``Ws.nodup_cons_of #[ι, ta, curList, hNot, curNodup]
    curSub ← optApp ``Ws.subset_cons #[ι, ta, curList, tagsList, memPfs[a]!, curSub]
    curList ← mkAppM ``List.cons #[ta, curList]
  return (curList, curSub, curNodup)

private def mkSepRightTree (atoms : Array Lean.Expr) (tail : Lean.Expr) : MetaM Lean.Expr := do
  let mut acc := tail
  for revI in [:atoms.size] do
    let i := atoms.size - 1 - revI
    acc ← mkAppM ``Std.ExtHashMap.sep #[atoms[i]!, acc]
  return acc

private def mkFocusEqAny (ι σ dec L s : Lean.Expr) (sl? : Option Lean.Expr)
    (tagsList : Lean.Expr) (tags memPfs nePfs : Array Lean.Expr) : MetaM Lean.Expr := do
  if tags.size ≤ 3 then
    return ← match sl? with
      | some sl =>
        mkArityApp ``SetLens.focus1 ``SetLens.focus2 ``SetLens.focus3
          #[ι, σ, dec, sl, s] tags memPfs nePfs #[]
      | none =>
        mkArityApp ``Ws.focus1 ``Ws.focus2 ``Ws.focus3
          #[ι, σ, dec, L, s] tags memPfs nePfs #[]
  let (subListE, hsub, hnd) ← buildSubListAndProofs ι tagsList tags memPfs nePfs
  let lhs ← optApp ``Ws.At #[ι, σ, L, s]
  let restE ← optApp ``Ws.Rest #[ι, σ, dec, L, s, subListE]
  let rawAtoms ← tags.mapM fun t => match sl? with
    | some sl => do
      let v ← optApp ``SetLens.get #[ι, σ, sl, s, t]
      optApp ``SetLens.pred #[ι, σ, sl, t, v]
    | none => optApp ``StateLens.atom #[ι, σ, L, t, s]
  let explicitRhs ← mkSepRightTree rawAtoms restE
  let rawPf ← match sl? with
    | some sl => optApp ``SetLens.focusSubRight #[ι, σ, dec, sl, s, subListE, hsub, hnd]
    | none => optApp ``Ws.focusSubRight #[ι, σ, dec, L, s, subListE, hsub, hnd]
  mkExpectedTypeHint rawPf (← mkEq lhs explicitRhs)

private def mkUnfocusEqAny (ι σ dec L s₀ sNew hidden tagsList : Lean.Expr)
    (tags memPfs nePfs : Array Lean.Expr) (hAgree : Lean.Expr) : MetaM Lean.Expr := do
  if tags.size ≤ 3 then
    return ← mkArityApp ``Ws.unfocus1 ``Ws.unfocus2 ``Ws.unfocus3
      #[ι, σ, dec, L, s₀, sNew] tags memPfs nePfs #[hAgree]
  let (subListE, hsub, hnd) ← buildSubListAndProofs ι tagsList tags memPfs nePfs
  let hSubUse ← if subListE == hidden then pure hsub
    else mkExpectedTypeHint hsub (← mkAppM ``HasSubset.Subset #[hidden, tagsList])
  let hNdUse ← if subListE == hidden then pure hnd
    else mkExpectedTypeHint hnd (← mkAppM ``List.Nodup #[hidden])
  let rawAtoms ← tags.mapM fun t => optApp ``StateLens.atom #[ι, σ, L, t, sNew]
  let restE ← optApp ``Ws.Rest #[ι, σ, dec, L, s₀, hidden]
  let explicitLhs ← mkSepRightTree rawAtoms restE
  let rhs ← optApp ``Ws.At #[ι, σ, L, sNew]
  let rawPf ← optApp ``Ws.unfocusSubRight #[ι, σ, dec, L, s₀, sNew, hidden, hSubUse, hNdUse, hAgree]
  mkExpectedTypeHint rawPf (← mkEq explicitLhs rhs)

private def focusBuildRepl (atomExpr : Lean.Expr) (tagStxs : Array (TSyntax `term)) :
    TermElabM (Lean.Expr × Lean.Expr) := do
  let (wsAt, wsEqAtom?) ← alignWsExpr ``Ws.At 4 atomExpr
  let (ι, σ, dec, L, s) ← wsAtArgs wsAt
  if tagStxs.isEmpty then throwError "focus_slice: expected at least 1 tag"
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
  let tagsList ← match sl? with
    | some sl => optApp ``SetLens.tags #[ι, σ, sl] | none => optApp ``StateLens.tags #[ι, σ, L]
  let tags ← tagStxs.mapM (elabTagTerm · ι)
  let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
  let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsList tags memPfs nePfs
  let (newRhs, curPf) ← normFocusPrefix eqFocus tags.size
  return (newRhs, ← FC.pGet (← FC.pTrans wsEqAtom? (some curPf)) atomExpr)
private def focusRestBuildRepl (atomExpr : Lean.Expr) (tagStx : TSyntax `term) :
    TermElabM (Lean.Expr × Lean.Expr) := do
  let (wsRest, wsEqAtom?) ← alignWsExpr ``Ws.Rest 6 atomExpr
  let (ι, σ, dec, L, s) := wsArgs5 wsRest; let hidden := wsRest.getArg! 5
  let t ← elabTagTerm tagStx ι
  let tagsList ← optApp ``StateLens.tags #[ι, σ, L]
  let hj ← proveLocalOrDecide (← mkAppM ``Membership.mem #[tagsList, t])
  let hnin ← proveLocalOrDecide (← mkAppM ``Not #[← mkAppM ``Membership.mem #[hidden, t]])
  let (newRhs, curPf) ← normFocusPrefix
    (← optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidden, t, hj, hnin]) 1
  return (newRhs, ← FC.pGet (← FC.pTrans wsEqAtom? (some curPf)) atomExpr)
private def unpackFocusTags (t : TSyntax `term) : Array (TSyntax `term) :=
  match t with | `([$ts,*]) => ts.getElems | _ => #[t]
private def runFocusSliceCore (mvarId : MVarId) (tagStxs : Array (TSyntax `term))
    (hIdent? : Option Ident) : TermElabM MVarId := mvarId.withContext do
  let d ← try findWsHyp mvarId false hIdent? catch _ => findWsHyp mvarId true hIdent?
  let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type)
    | throwError "focus_slice: `{d.userName}` is not a spatial hyp"
  let isAt ← treeContainsWs false pred
  if !isAt && tagStxs.size != 1 then throwError "focus_slice on `Ws.Rest` takes 1 tag"
  let check := fun e => return (← matchWsExpr? (if isAt then ``Ws.At else ``Ws.Rest)
    (if isAt then 4 else 6) e).isSome
  let repl := if isAt then (focusBuildRepl · tagStxs) else (focusRestBuildRepl · tagStxs[0]!)
  let some (pred', eqPred) ← replaceInSepTree pred check repl
    | throwError "focus_slice: no workspace atom in `{d.userName}`"
  let pf ← mkEqMP (← mkCongrFun eqPred mem) d.toExpr
  let (_, m') ← mvarId.note d.userName pf (mkApp pred' mem); m'.clear d.fvarId
public def evalFocusSliceImpl (t : TSyntax `term) (h? : Option Ident) : TacticM Unit := do
  replaceMainGoal [← runFocusSliceCore (← getMainGoal) (unpackFocusTags t) h?]
public def evalGrindFocusSliceImpl (t : TSyntax `term) (h? : Option Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFocusSliceCore · (unpackFocusTags t) h?)
/-! ### 4.2 `unfocus_slice` Implementation -/
private partial def evalListExpr? (e : Lean.Expr) (fuel : Nat := 64) :
    MetaM (Option (Array Lean.Expr)) := do
  if fuel == 0 then return none
  let cur ← withDefault (whnf e)
  if cur.isAppOfArity ``List.nil 1 then return some #[]
  if cur.isAppOfArity ``List.cons 3 then
    return (← evalListExpr? (cur.getArg! 2) (fuel - 1)).map (#[cur.getArg! 1] ++ ·)
  return none
private def matchSliceAtomForTag (sl tagExpr srcAtom : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let slTy ← whnf (← inferType sl); let (ι, σ) := (slTy.getArg! 0, slTy.getArg! 1)
  let predPref ← mkAppOptM ``SetLens.pred #[some ι, some σ, some sl, some tagExpr]
  let valTy := (← whnf (← inferType predPref)).bindingDomain!
  let mkRes := fun v hPref => do
    let vT ← mkExpectedTypeHint v valTy
    let (_, eqR?) ← normFocusedAtomExpr (mkApp predPref vT)
    return (vT, ← FC.pGet (← FC.pTrans (some hPref) (← FC.pSymm eqR?)) srcAtom)
  let vMv ← mkFreshExprMVar valTy
  let (patClean, _) ← normFocusedAtomExpr (mkApp predPref vMv); let saved ← saveState
  if ← withDefault (isDefEq patClean srcAtom) then
    let vVal ← instantiateMVars vMv
    if !vVal.hasExprMVar then
      let vT ← mkExpectedTypeHint vVal valTy
      let (cleanR, _) ← normFocusedAtomExpr (mkApp predPref vT)
      if ← withDefault (isDefEq srcAtom cleanR) then
        return some (← mkRes vT (← mkHintEq srcAtom cleanR))
  restoreState saved
  if srcAtom.getAppFn == patClean.getAppFn && srcAtom.getAppNumArgs == patClean.getAppNumArgs then
    let (sa, pa) := (srcAtom.getAppArgs, patClean.getAppArgs)
    if sa.size ≥ 2 then
      let mut hCong ← mkEqRefl srcAtom.getAppFn; let mut ok := true
      for k in [:sa.size - 1] do
        if ← withDefault (isDefEq sa[k]! pa[k]!) then
          hCong ← mkCongr hCong (← mkHintEq sa[k]! pa[k]!)
        else ok := false; break
      if ok && (← withDefault (isDefEq vMv sa.back!)) then
        let vT ← mkExpectedTypeHint (← instantiateMVars vMv) valTy
        let (cleanR, _) ← normFocusedAtomExpr (mkApp predPref vT)
        let hEq ← mkExpectedTypeHint (← mkCongrFun hCong vT) (← mkEq srcAtom cleanR)
        return some (← mkRes vT hEq)
  restoreState saved; return none
private def findUnusedAtom {α : Type _} (atoms : Array Lean.Expr) (used : Array Bool)
    (matchFn : Lean.Expr → MetaM (Option α)) : MetaM (Option (Nat × α)) := do
  for idx in [:atoms.size] do
    if !used[idx]! then if let some v ← matchFn atoms[idx]! then return some (idx, v)
  return none
private def unfocusInferSetLens (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst L sl s₀ hidden : Lean.Expr) (tags : Array Lean.Expr) :
    MetaM (Lean.Expr × Array Nat × Array Lean.Expr × Lean.Expr) := do
  let mut used := Array.replicate atoms.size false |>.set! restIdx true
  let mut idxs := #[]; let mut vals := #[]; let mut atomEqs := #[]
  for t in tags do
    let some (idx, vVal, eqPf) ← findUnusedAtom atoms used (matchSliceAtomForTag sl t)
      | throwError "unfocus_slice: missing atom for `{t}`"
    used := used.set! idx true; idxs := idxs.push idx
    vals := vals.push vVal; atomEqs := atomEqs.push eqPf
  let mut sCur := s₀; let mut hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, decInst, L, hidden, s₀]
  for r in [:tags.size] do
    let (t, v) := (tags[r]!, vals[r]!)
    let curGet ← optApp ``SetLens.get #[ι, σ, sl, sCur, t]
    unless ← withNewMCtxDepth (isDefEq curGet v) do
      let hMem ← proveLocalOrDecide (← mkAppM ``Membership.mem #[hidden, t])
      hAgr ← optApp ``SetLens.agreeOutside_set_of_mem
        #[ι, σ, decInst, sl, hidden, s₀, sCur, t, hMem, v, hAgr]
      sCur ← optApp ``SetLens.set #[ι, σ, sl, sCur, t, v]
  let mut fullEqs := #[]
  for r in [:tags.size] do
    let (t, v) := (tags[r]!, vals[r]!)
    let (vRes, hGet?) ← simpSetGetLoop (← optApp ``SetLens.get #[ι, σ, sl, sCur, t])
    unless ← withDefault (isDefEq vRes v) do throwError "unfocus_slice: tag mismatch `{t}`"
    let hEqTail ← if vRes == v then pure none else pure (some (← mkHintEq vRes v))
    let eqRight ← (← FC.pSymm (← FC.pTrans hGet? hEqTail)).mapM fun hv => do
      mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, t]) hv
    fullEqs := fullEqs.push (← FC.pGet (← FC.pTrans (some atomEqs[r]!) eqRight) atoms[idxs[r]!]!)
  return (sCur, idxs, fullEqs, hAgr)
private def unfocusExplicitState (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst L s₀ hidden : Lean.Expr) (tags : Array Lean.Expr) (stx : Term) :
    TermElabM (Lean.Expr × Array Nat × Array Lean.Expr × Lean.Expr) := do
  let sExpr ← instantiateMVars (← Term.elabTerm stx (some σ))
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut used := Array.replicate atoms.size false |>.set! restIdx true
  let mut idxs := #[]; let mut fullEqs := #[]
  for t in tags do
    let patRaw ← optApp ``StateLens.atom #[ι, σ, L, t, sExpr]
    let (patClean, eqPat?) ← normFocusedAtomExpr patRaw
    let some (idx, pf) ← findUnusedAtom atoms used (fun atom => do
        if ← withDefault (isDefEq atom patClean) then
          return some (← FC.pGet (← FC.pTrans (some (← mkHintEq atom patClean))
            (← FC.pSymm eqPat?)) patRaw)
        return none) | throwError "unfocus_slice: `{t}` mismatches `{sExpr}`"
    used := used.set! idx true; idxs := idxs.push idx; fullEqs := fullEqs.push pf
  let hAgr ← if let some p ← proveAgreeOutsideMeta? ι σ decInst L hidden s₀ sExpr then pure p else
    let mAgr ← mkFreshExprMVar (← optApp ``Ws.AgreeOutside #[ι, σ, decInst, L, hidden, s₀, sExpr])
    let gs ← Tactic.run mAgr.mvarId! (evalTactic (← `(tactic|
      intro k hk hnin; simp_all only [SetLens.get_set_self, SetLens.get_set_ne];
      try cases k <;> simp_all)))
    unless gs.isEmpty do throwError "unfocus_slice: cannot prove `AgreeOutside`"
    instantiateMVars mAgr
  return (sExpr, idxs, fullEqs, hAgr)
private def runUnfocusSliceCore (mvarId : MVarId) (sNewStx? : Option Term)
    (hIdent? : Option Ident) : TermElabM MVarId := mvarId.withContext do
  let d ← findWsHyp mvarId true hIdent?
  let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type)
    | throwError "unfocus_slice: `{d.userName}` is not a spatial hyp"
  let sc ← FC.mkSepCtx (← inferType mem); let (atoms, hCanon) ← sc.toCanon pred
  let some (restIdx, wsRest) ← findUnusedAtom atoms (Array.replicate atoms.size false)
      (matchWsExpr? ``Ws.Rest 6) | throwError "unfocus_slice: no `Ws.Rest` atom"
  let (ι, σ, dec, L, s₀) := wsArgs5 wsRest; let hidden := wsRest.getArg! 5
  let some tags ← evalListExpr? hidden | throwError "unfocus_slice: bad hidden tag list"
  if tags.isEmpty then throwError "unfocus_slice: expected at least 1 hidden tag"
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
  let (sNew, matchedIdxs, srcAtomEqs, hAgree) ← match sl?, sNewStx? with
    | some sl, none => unfocusInferSetLens atoms restIdx ι σ dec L sl s₀ hidden tags
    | _, some stx => unfocusExplicitState atoms restIdx ι σ dec L s₀ hidden tags stx
    | none, none => throwError "unfocus_slice: pass `(s' := ...)` for non-`SetLens` ws"
  let tagsList ← optApp ``StateLens.tags #[ι, σ, L]
  let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
  let eqUnf ← mkUnfocusEqAny ι σ dec L s₀ sNew hidden tagsList tags memPfs nePfs hAgree
  let frontIdxs := matchedIdxs.push restIdx
  let otherIdxs := (Array.range atoms.size).filter (!frontIdxs.contains ·)
  let hPerm ← FC.pTrans hCanon (← sc.permute atoms (frontIdxs ++ otherIdxs))
  let pf0 ← FC.castHeap d.toExpr hPerm mem
  let (frontAtoms, otherAtoms) := (frontIdxs.map (atoms[·]!), otherIdxs.map (atoms[·]!))
  let pfFront ← if otherAtoms.isEmpty then pure pf0
    else FC.castHeap pf0 (← FC.pSymm (← sc.appendCanon frontAtoms otherAtoms)) mem
  let restEq ← if wsRest == atoms[restIdx]! then pure none
    else pure (some (← mkHintEq atoms[restIdx]! wsRest))
  let frontTgt := (← tags.mapM fun t => optApp ``StateLens.atom #[ι, σ, L, t, sNew]).push wsRest
  let hCA ← sc.atomsCongr frontAtoms frontTgt (srcAtomEqs.map some ++ #[restEq])
  let hFront ← FC.pTrans hCA (some eqUnf); let atAtom ← optApp ``Ws.At #[ι, σ, L, sNew]
  let (finalPred, pfFinal) ← if otherAtoms.isEmpty then
      pure (atAtom, ← FC.castHeap pfFront hFront mem)
    else let op := sc.canon otherAtoms; pure (mkApp2 sc.sepFn atAtom op,
      ← FC.castHeap pfFront (← sc.congrSep (sc.canon frontAtoms) op hFront none) mem)
  let (_, m') ← mvarId.note d.userName pfFinal (mkApp finalPred mem); m'.clear d.fvarId
public def evalUnfocusSliceImpl (st? : Option Term) (h? : Option Ident) : TacticM Unit := do
  replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) st? h?]
public def evalGrindUnfocusSliceImpl (st? : Option Term) (h? : Option Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runUnfocusSliceCore · st? h?)
/-! ### 4.3 `fbox_ctx` / `funbox_ctx` Implementation -/
private def isLightPureProp (ty0 : Lean.Expr) : Bool :=
  let ty := ty0.consumeMData
  if ty.isAppOfArity ``Eq 3 then let a := (ty.getArg! 0).consumeMData; !a.isForall && !a.isProp
  else if ty.isAppOfArity ``Ne 3 || ty.isAppOfArity ``LT.lt 4 ||
      ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``GE.ge 4 then true
  else match ty.not? with
    | some inner => let i := inner.consumeMData
      i.isAppOfArity ``Eq 3 || i.isAppOfArity ``LT.lt 4 || i.isAppOfArity ``LE.le 4
    | none => false
private def boxHypsCore (mvarId : MVarId) (boxName : Name) (decls : Array LocalDecl) :
    MetaM MVarId := mvarId.withContext do
  if decls.isEmpty then return mvarId
  let mut conjTy ← instantiateMVars decls.back!.type; let mut conjPf := decls.back!.toExpr
  for idxRev in [:decls.size - 1] do
    let d := decls[decls.size - 2 - idxRev]!; let ty ← instantiateMVars d.type
    conjPf := mkApp4 (mkConst ``And.intro) ty conjTy d.toExpr conjPf
    conjTy := mkApp2 (mkConst ``And) ty conjTy
  let (_, m1) ← mvarId.note boxName (mkApp2 (mkConst ``CtxBox.intro) conjTy conjPf)
    (mkApp (mkConst ``CtxBox) conjTy)
  m1.tryClearMany (decls.map (·.fvarId))
private def runFboxCtx (mvarId : MVarId) (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    TermElabM MVarId := mvarId.withContext do
  let lctx ← getLCtx; let mut idSet : Std.HashSet FVarId := {}; let mut expl := #[]
  for id in ids do
    let some d := lctx.findFromUserName? id.getId | throwError "fbox_ctx: unknown `{id}`"
    if explicit then
      unless ← isProp (← instantiateMVars d.type) do throwError "fbox_ctx: `{id}` is not `Prop`"
      expl := expl.push d
    else idSet := idSet.insert d.fvarId
  if explicit then return ← boxHypsCore mvarId boxName expl
  let tgt ← instantiateMVars (← mvarId.getType); let mut toBox := #[]
  for d in lctx do
    if d.isImplementationDetail || d.isAuxDecl || d.isLet || idSet.contains d.fvarId then continue
    let ty ← instantiateMVars d.type; let tyC := ty.consumeMData
    if !(← isProp ty) || tyC.isAppOfArity ``CtxBox 1 || tyC.isAppOfArity ``FC.Later 1 then continue
    if !(← FC.isSpatialHyp ty) && !isLightPureProp ty && !tgt.containsFVar d.fvarId then
      toBox := toBox.push d
  boxHypsCore mvarId boxName toBox
private partial def unpackBoxConj (mvarId : MVarId) (pf ty : Lean.Expr) (names : List Name)
    (idx : Nat) : MetaM MVarId := do
  let tyC := ty.consumeMData
  if tyC.isAppOfArity ``And 2 && (names.isEmpty || names.length > 1) then
    let (lhs, rhs) := (tyC.appFn!.appArg!, tyC.appArg!)
    let (nm, rest) := match names with | n :: ns => (n, ns) | [] => (.mkSimple s!"hbox_{idx}", [])
    let (_, m1) ← mvarId.note nm (mkApp3 (mkConst ``And.left) lhs rhs pf) lhs
    unpackBoxConj m1 (mkApp3 (mkConst ``And.right) lhs rhs pf) rhs rest (idx + 1)
  else
    let (_, m1) ← mvarId.note (names.head?.getD (.mkSimple s!"hbox_{idx}")) pf ty; return m1
private def runFunboxCtxCore (mvarId : MVarId) (boxId? : Option Ident) (outIds : Array Ident) :
    TermElabM MVarId := mvarId.withContext do
  let lctx ← getLCtx
  let d ← match boxId? with
    | some bid => (lctx.findFromUserName? bid.getId).getDM (throwError "unknown `{bid}`")
    | none => match ← lctx.foldlM (init := #[]) (fun acc ld => do
          if !ld.isImplementationDetail && !ld.isAuxDecl &&
              (← instantiateMVars ld.type).consumeMData.isAppOfArity ``CtxBox 1 then
            return acc.push ld else return acc) with
      | #[d] => pure d | #[] => throwError "no `CtxBox`"
      | _ => throwError "multiple `CtxBox` hyps; pass name"
  let tyC := (← instantiateMVars d.type).consumeMData
  unless tyC.isAppOfArity ``CtxBox 1 do throwError "funbox_ctx: not `CtxBox`"
  let m1 ← unpackBoxConj mvarId (mkApp2 (mkConst ``CtxBox.elim) tyC.appArg! d.toExpr) tyC.appArg!
    (outIds.toList.map (·.getId)) 0
  m1.clear d.fvarId
public def evalFboxCtxImpl (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    TacticM Unit := do
  replaceMainGoal [← runFboxCtx (← getMainGoal) boxName explicit ids]
public def evalGrindFboxCtxImpl (boxName : Name) (explicit : Bool) (ids : Array Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFboxCtx · boxName explicit ids)
public def evalFunboxCtxImpl (boxId? : Option Ident) (outIds : Array Ident) : TacticM Unit := do
  replaceMainGoal [← runFunboxCtxCore (← getMainGoal) boxId? outIds]
public def evalGrindFunboxCtxImpl (boxId? : Option Ident) (outIds : Array Ident) :
    GrindTacticM Unit :=
  liftGrindMVar (runFunboxCtxCore · boxId? outIds)
/-! ### 4.4 `@[frameproc]` Protection & Auto-Carve for `Ws.At` / `Ws.Rest` / `Ws.Sub` -/
public def wsSubProcImpl : FC.FrameProc := fun _ => pure .noProgress
private partial def extractTargetAddr? (tgt : Lean.Expr) : Option Lean.Expr :=
  let t := tgt.consumeMData.headBeta; let (fn, args) := (t.getAppFn, t.getAppArgs)
  if fn.isConstOf ``LeanQbe.T.bytes || fn.isConstOf ``LeanQbe.T.region ||
      fn.isConstOf ``LeanQbe.T.cell64 || fn.isConstOf ``LeanQbe.T.array64 then args[0]?
  else if fn.isConstOf ``LeanQbe.T.cell || fn.isConstOf ``LeanQbe.T.array ||
      fn.isConstOf ``List.At then args[1]?
  else if fn.isConstOf ``Eq && args.size ≥ 2 then extractTargetAddr? args.back! else none
private def mkWsCastLam (dom eqPf : Lean.Expr) : MetaM Lean.Expr :=
  withLocalDeclD `m (mkApp (mkConst ``Mem) (mkNatLit 64)) fun m =>
    withLocalDeclD `h (mkApp dom m) fun hh => do
      mkLambdaFVars #[m, hh] (← FC.castHeap hh (some eqPf) m)
private partial def replaceSepTail (tree srcTail hTail : Lean.Expr) (n : Nat) :
    MetaM (Lean.Expr × Lean.Expr) := do
  if n == 0 then return (srcTail, hTail)
  let (sepC, aL, r) := (tree.appFn!.appFn!, tree.appFn!.appArg!, tree.appArg!)
  let (r', hR) ← replaceSepTail r srcTail hTail (n - 1)
  return (mkApp2 sepC aL r', ← mkCongrArg (mkApp sepC aL) hR)
private def carveWsSlice (isRest : Bool) : FC.FrameProc := fun inp => do
  let some tgtAddr := extractTargetAddr? (← instantiateMVars inp.tgt) | return .noProgress
  let some ws ← FC.withCtx (matchWsExpr? (if isRest then ``Ws.Rest else ``Ws.At)
    (if isRest then 6 else 4) inp.src) | return .noProgress
  let (ι, σ, dec, L, s, hid, hidE) ← FC.withCtx do
    if isRest then
      let (ι, σ, d, L, s) := wsArgs5 ws; let hE := ws.getArg! 5
      return (ι, σ, d, L, s, ← evalListExpr? hE 64, hE)
    else
      let (ι, σ, d, L, s) ← wsAtArgs ws
      return (ι, σ, d, L, s, some #[], mkApp (mkConst ``List.nil [.zero]) ι)
  let some hid := hid | return .noProgress
  let tagsE ← FC.withCtx (optApp ``StateLens.tags #[ι, σ, L])
  let some allTags ← FC.withCtx (evalListExpr? tagsE 64) | return .noProgress
  let mayOwn ← FC.addrMayOwnAddrHookRef.get; let mut hits := #[]
  for t in allTags do
    if isRest && (← FC.withCtx (hid.anyM (withNewMCtxDepth <| isDefEq · t))) then continue
    let stA ← FC.withCtx (optApp ``StateLens.atom #[ι, σ, L, t, s])
    let (cleanA, eqA?) ← FC.withCtx (normFocusedAtomExpr stA)
    let some sAddr := extractTargetAddr? cleanA | continue
    let sameTy ← FC.withCtx (withNewMCtxDepth (isDefEq (← inferType sAddr) (← inferType tgtAddr)))
    if sameTy && (sAddr == tgtAddr ||
        (← FC.proveArgEq? sAddr tgtAddr (useSolver := false)).isSome ||
        (← mayOwn sAddr tgtAddr)) then hits := hits.push (t, cleanA, eqA?)
  let #[(tHit, cleanA, eqA?)] := hits | return .noProgress
  let some hMem ← FC.withCtx (proveLocalOrDecide? (← mkAppM ``Membership.mem #[tagsE, tHit]))
    | return .noProgress
  let hNin? ← if isRest then FC.withCtx do
    proveLocalOrDecide? (← mkAppM ``Not #[← mkAppM ``Membership.mem #[hidE, tHit]]) else pure none
  if isRest && hNin?.isNone then return .noProgress
  FC.withCtx do
    let eqF ← if isRest then
        optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidE, tHit, hMem, hNin?.get!]
      else optApp ``Ws.focus1 #[ι, σ, dec, L, s, tHit, hMem]
    let rhsRaw := (← inferType eqF).eq?.get!.2.2.consumeMData
    let restA := (splitSepTreeAtoms rhsRaw).back!; let sepC := rhsRaw.appFn!.appFn!
    let (rhs, eqFull) ← match eqA? with
      | none => pure (rhsRaw, eqF)
      | some eqA => pure (mkApp2 sepC cleanA restA,
          ← mkEqTrans eqF (← mkCongrFun (← mkCongrArg sepC eqA) restA))
    return .rewrite rhs eqFull m!"StateLens focus {tHit}" fun outs => do
      let #[atomOut, restOut] := outs | return none
      unless ← withReducible (isDefEq restOut restA) do return none
      let mkImp := fun eqL? eqU => do
        let h1 ← match eqL? with
          | some eqL => mkEqTrans (← mkCongrFun (← mkCongrArg sepC eqL) restOut) eqU
          | none => pure eqU
        mkWsCastLam (mkApp2 sepC atomOut restOut) h1
      if ← withNewMCtxDepth (withReducible (isDefEq atomOut cleanA)) then
        let newH ← mkAppM ``List.cons #[tHit, hidE]
        let hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, newH, s]
        let eqU ← if isRest then
            optApp ``Ws.unfocusRest1 #[ι, σ, dec, L, s, s, hidE, tHit, hMem, hNin?.get!, hAgr]
          else optApp ``Ws.unfocus1 #[ι, σ, dec, L, s, s, tHit, hMem, hAgr]
        let res ← if isRest then optApp ``Ws.Rest #[ι, σ, dec, L, s, hidE]
          else optApp ``Ws.At #[ι, σ, L, s]
        return some (res, ← mkImp (← liftM (eqA?.mapM mkEqSymm)) eqU, #[])
      if L.isAppOfArity ``SetLens.toStateLens 3 then
        let sl := L.getArg! 2
        let some (vVal, eqOut) ← matchSliceAtomForTag sl tHit atomOut | return none
        let some hMemSl ← proveLocalOrDecide? (← mkAppM ``Membership.mem
            #[← optApp ``SetLens.tags #[ι, σ, sl], tHit]) | return none
        let sRaw ← optApp ``SetLens.set #[ι, σ, sl, s, tHit, vVal]
        let s' ← match ← unfoldProjStep? sRaw with
          | some u => pure (if u.getAppFn.isConstOf ``Ws.Store.set then sRaw else u)
          | none => pure sRaw
        let eqU0 ← if isRest then (optApp ``SetLens.unfocusRest1_set
            #[ι, σ, dec, sl, s, hidE, tHit, hMemSl, hNin?.get!, vVal])
          else optApp ``SetLens.unfocus1_set #[ι, σ, dec, sl, s, tHit, hMemSl, vVal]
        let mkR := fun st => if isRest then optApp ``Ws.Rest #[ι, σ, dec, L, st, hidE]
          else optApp ``Ws.At #[ι, σ, L, st]
        let (res, eqU) ← if s' == sRaw then pure (← mkR sRaw, eqU0) else
          let (r0, r1) := (← mkR sRaw, ← mkR s')
          pure (r1, ← mkEqTrans eqU0 (← mkHintEq r0 r1))
        return some (res, ← mkImp (some eqOut) eqU, #[])
      return none
public def wsRestProcImpl : FC.FrameProc := carveWsSlice true
public def wsAtFrameProcImpl : FC.FrameProc := carveWsSlice false
public def wsAtTProcImpl : FC.TargetProc := fun inp => do
  let tgt ← instantiateMVars inp.tgt
  let some wsTgt ← FC.withCtx (matchWsExpr? ``Ws.At 4 tgt) | return .noProgress
  let (ι, σ, dec, L, sTgt) ← FC.withCtx (wsAtArgs wsTgt)
  let tagsE ← FC.withCtx (optApp ``StateLens.tags #[ι, σ, L])
  for src0 in inp.srcs do
    let src ← instantiateMVars src0
    let some wsRest ← FC.withCtx (matchWsExpr? ``Ws.Rest 6 src) | continue
    let (_, _, _, L', sRest) := wsArgs5 wsRest; let hidE := wsRest.getArg! 5
    unless ← FC.withCtx (withNewMCtxDepth (isDefEq L L')) do continue
    let some tags ← FC.withCtx (evalListExpr? hidE 64) | continue
    if tags.isEmpty then continue
    let res? ← FC.withCtx do
      try
        let (memPfs, nePfs) ← tagMemNeProofs tagsE tags
        let eqF ← mkFocusEqAny ι σ dec L sTgt none tagsE tags memPfs nePfs
        let (rhs0, eq0) ← normFocusPrefix eqF tags.size
        let restOrig := (splitSepTreeAtoms rhs0).back!
        let (rhsF, eqAll) ← if restOrig == src then pure (rhs0, eq0) else do
          let some hAgr ← proveAgreeOutsideMeta? ι σ dec L hidE sTgt sRest | throwError "agree"
          let hRC ← optApp ``Ws.rest_congr #[ι, σ, dec, L, hidE, sTgt, sRest, hAgr]
          let hR0 ← optApp ``Ws.Rest #[ι, σ, dec, L, sRest, hidE]
          let hTail ← FC.pGet (← FC.pTrans (some hRC) (some (← mkHintEq hR0 src))) restOrig
          let (r', hR) ← replaceSepTail rhs0 src hTail tags.size; pure (r', ← mkEqTrans eq0 hR)
        let eqFull ← if wsTgt == tgt then pure eqAll else
          FC.pGet (← FC.pTrans (some (← mkHintEq tgt wsTgt)) (some eqAll)) tgt
        return some (rhsF, ← mkWsCastLam rhsF (← mkEqSymm eqFull), tags.size)
      catch _ => pure none
    if let some (rhsF, imp, k) := res? then return .split rhsF imp m!"StateLens expand {k}"
  return .noProgress
/-! ### 4.5 `c0_state_lens!` Command Elaborator -/
private structure ParsedLensField where
  name : Name
  valTySrc : String
  predSrc : String
private def renderTerm (stx : TSyntax `term) : CommandElabM String :=
  return (← liftCoreM (Lean.PrettyPrinter.ppTerm stx)).pretty
private def parseLensBinder (stx : TSyntax `c0LensBinder) :
    CommandElabM (String × List String) := do
  let (ids, ty, l, r) ← match stx with
    | `(c0LensBinder| ($ids* : $ty)) => pure (ids, ty, "(", ")")
    | `(c0LensBinder| {$ids* : $ty}) => pure (ids, ty, "{", "}")
    | _ => throwErrorAt stx "c0_state_lens!: invalid binder"
  let nms := ids.toList.map (·.getId.toString)
  return (s!"{l}{" ".intercalate nms} : {← renderTerm ty}{r}", nms)
private def parseLensField (stx : TSyntax `c0LensField) : CommandElabM ParsedLensField := do
  let `(c0LensField| $nm:ident : $kindStx:c0LensKind) := stx | throwErrorAt stx "invalid field"
  let n := nm.getId
  match kindStx with
  | `(c0LensKind| $k:ident at $a:term) =>
    let aS ← renderTerm a; let T := "LeanQbe.T."
    let tbl := #[("u64", "List (BitVec 64)", s!"{T}array64 ({aS})"),
      ("u32", "List (BitVec 32)", s!"{T}array (t := {T}i32) ({aS})"),
      ("u16", "List (BitVec 16)", s!"{T}array (t := {T}i16) ({aS})"),
      ("u8", "List (BitVec 8)", s!"{T}array (t := {T}i8) ({aS})"),
      ("bytes", "List UInt8", s!"{T}bytes ({aS})"), ("cell64", "BitVec 64", s!"{T}cell64 ({aS})"),
      ("cell32", "BitVec 32", s!"{T}cell (t := {T}i32) ({aS})")]
    let some (_, vt, p) := tbl.find? (·.1 == k.getId.toString)
      | throwErrorAt k "c0_state_lens!: unknown slice kind `{k}`"
    return ⟨n, vt, p⟩
  | `(c0LensKind| slice ($vt) $p) => return ⟨n, ← renderTerm vt, ← renderTerm p⟩
  | _ => throwErrorAt kindStx "c0_state_lens!: unsupported slice kind"
private def emitCmdStr (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s "<c0_state_lens!>" with
  | .ok cmdStx => elabCommand cmdStx
  | .error err => throwError "c0_state_lens!: generated code error: {err}\n{s}"
private def elabC0StateLensCore (wsIdent : Ident) (bStxs : Array (TSyntax `c0LensBinder))
    (fieldStxs : Array (TSyntax `c0LensField)) (visMode : Option Bool) : CommandElabM Unit := do
  let fl := (← fieldStxs.mapM parseLensField).toList; let parsedBs ← bStxs.mapM parseLensBinder
  let joinS := fun (xs : List String) => if xs.isEmpty then "" else " " ++ " ".intercalate xs
  let bStr := joinS (parsedBs.toList.map (·.1))
  let bApp := joinS (parsedBs.toList.flatMap (·.2))
  let isPub := visMode.getD (← getScope).isPublic
  let (dMod, tMod) := if visMode == some false then ("private ", "private ")
    else (if isPub then "@[expose] public " else "", if isPub then "public " else "")
  let ws := wsIdent.getId.toString; let j := " | ".intercalate
  let ofParams := " ".intercalate (fl.map fun f => s!"({f.name} : {f.valTySrc})")
  let base := #[
    s!"{dMod}inductive {ws}.Tag where | {j (fl.map (·.name.toString))} deriving DecidableEq, Repr",
    s!"{dMod}def {ws}.Tag.all : List {ws}.Tag := [" ++
      ", ".intercalate (fl.map ("." ++ ·.name.toString)) ++ "]",
    s!"{tMod}theorem {ws}.Tag.all_nodup : {ws}.Tag.all.Nodup := by decide",
    s!"{tMod}theorem {ws}.Tag.mem_all (t : {ws}.Tag) : t ∈ {ws}.Tag.all := by cases t <;> decide",
    s!"@[reducible] {dMod}def {ws}.Val : {ws}.Tag → Type | " ++
      j (fl.map fun f => s!".{f.name} => {f.valTySrc}"),
    s!"{dMod}structure {ws} where fn : (t : {ws}.Tag) → {ws}.Val t",
    s!"@[reducible] {dMod}def {ws}.get (s : {ws}) (t : {ws}.Tag) : {ws}.Val t := s.fn t",
    s!"{dMod}def {ws}.set (s : {ws}) (t : {ws}.Tag) (v : {ws}.Val t) : {ws} :=" ++
      " ⟨fun j => if h : j = t then h ▸ v else s.fn j⟩",
    s!"{dMod}def {ws}.ofFn (f : (t : {ws}.Tag) → {ws}.Val t) : {ws} := ⟨f⟩",
    s!"{dMod}def {ws}.ofFields {ofParams} : {ws} := ⟨fun | " ++
      s!"{j (fl.map fun f => s!".{f.name} => {f.name}")}⟩",
    s!"@[simp] {tMod}theorem {ws}.get_set_self (s : {ws}) (t : {ws}.Tag) (v : {ws}.Val t) : " ++
      s!"(s.set t v).get t = v := by simp [{ws}.get, {ws}.set]",
    s!"@[simp] {tMod}theorem {ws}.get_set_ne (s : {ws}) \{t₁ t₂ : {ws}.Tag} " ++
      s!"(h : t₂ ≠ t₁) (v : {ws}.Val t₁) : (s.set t₁ v).get t₂ = s.get t₂ := by " ++
      s!"simp [{ws}.get, {ws}.set, h]",
    s!"{dMod}def {ws}.pred{bStr} : (t : {ws}.Tag) → {ws}.Val t → Mem 64 → Prop | " ++
      j (fl.map fun f => s!".{f.name}, v => ({f.predSrc}) v"),
    s!"{dMod}def {ws}.lens{bStr} : LeanQbe.T.FC.Ext.SetLens {ws}.Tag {ws} := " ++
      s!"\{ tags := {ws}.Tag.all, nodup := {ws}.Tag.all_nodup, Val := {ws}.Val, " ++
      s!"get := {ws}.get, set := {ws}.set, pred := {ws}.pred{bApp}, " ++
      s!"get_set_self := {ws}.get_set_self, get_set_ne := fun s _ _ v h => {ws}.get_set_ne s h v }",
    s!"@[reducible] {dMod}def {ws}.At{bStr} (s : {ws}) : Mem 64 → Prop := " ++
      s!"LeanQbe.T.FC.Ext.Ws.At ({ws}.lens{bApp}).toStateLens s"]
  (fl.foldl (init := base) fun acc f => acc.push
    s!"@[reducible] {dMod}def {ws}.{f.name} (s : {ws}) : {f.valTySrc} := s.fn .{f.name}" |>.push
    (s!"{tMod}theorem {ws}.pred_{f.name}{bStr} (v : {f.valTySrc}) : " ++
      s!"({ws}.lens{bApp}).pred .{f.name} v = ({f.predSrc}) v := rfl")).forM emitCmdStr
public def elabC0StateLensImpl (wsIdent : Ident) (bStxs : Array (TSyntax `c0LensBinder))
    (fieldStxs : Array (TSyntax `c0LensField)) (visMode : Option Bool) : CommandElabM Unit :=
  elabC0StateLensCore wsIdent bStxs fieldStxs visMode
end
end LeanQbe.T.FC.Ext
