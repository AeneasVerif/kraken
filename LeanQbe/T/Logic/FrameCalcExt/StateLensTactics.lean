/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensLemmas
import LeanQbe.T.Logic.FrameCalcExt.ListSimp
public meta import LeanQbe.T.Logic.FrameCalcExt.ListSimp
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalcExt.StateLensCmdTactics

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
open Lean Elab Meta Tactic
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
private partial def splitSepTreeAtomsM (e0 : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    MetaM (Array Lean.Expr) := do
  let e := e0.consumeMData.headBeta
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    let acc1 ← splitSepTreeAtomsM e.appFn!.appArg! acc
    splitSepTreeAtomsM e.appArg! acc1
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    return acc
  else
    let eW := (← withReducible (whnf e)).consumeMData.headBeta
    if eW.getAppFn.isConstOf ``Std.ExtHashMap.sep && eW.getAppNumArgs ≥ 2 then
      let acc1 ← splitSepTreeAtomsM eW.appFn!.appArg! acc
      splitSepTreeAtomsM eW.appArg! acc1
    else if eW.getAppFn.isConstOf ``Std.ExtHashMap.emp then
      return acc
    else
      return acc.push e
private def matchWsExpr? (decl : Name) (arity : Nat) (e0 : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let e := e0.consumeMData.headBeta
  if e.isAppOfArity decl arity then return some e
  let eW ← withReducible (whnf e); return if eW.isAppOfArity decl arity then some eW else none
private partial def treeContainsWs (wantRest : Bool) (e : Lean.Expr) : MetaM Bool := do
  (← splitSepTreeAtomsM e).anyM fun a => return (← matchWsExpr? (if wantRest then ``Ws.Rest
    else ``Ws.At) (if wantRest then 6 else 4) a).isSome
private def lctxDecls : MetaM (Array LocalDecl) := do
  let mut acc : Array LocalDecl := #[]
  for d in (← getLCtx) do
    unless d.isImplementationDetail || d.isAuxDecl do
      acc := acc.push d
  return acc
private def findWsHyp (mvarId : MVarId) (wantRest : Bool) (hIdent? : Option Ident) :
    MetaM LocalDecl := mvarId.withContext do
  let lctx ← getLCtx
  if let some id := hIdent? then
    return ← (lctx.findFromUserName? id.getId).getDM (throwError "unknown `{id}`")
  let mut cands : Array (LocalDecl × Lean.Expr) := #[]
  for d in (← lctxDecls) do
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
private def extractSetLensSet? (ι σ sl sA : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let c := sA.consumeMData
  if c.isAppOfArity ``SetLens.set 6 then
    let slS := c.getArg! 2
    if sl == slS || (← withNewMCtxDepth (isDefEq sl slS)) then
      return some (c.getArg! 3, c.getArg! 4, c.getArg! 5)
    return none
  let fnOk := (c.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false &&
    c.getAppNumArgs ≥ 3
  if fnOk then
    let a := c.getAppArgs
    let (sB, j, v) := (a[a.size - 3]!, a[a.size - 2]!, a.back!)
    let saved ← saveState
    try
      let setE ← optApp ``SetLens.set #[ι, σ, sl, sB, j, v]
      if ← withNewMCtxDepth (withDefault (isDefEq sA setE)) then
        return some (sB, j, v)
      restoreState saved
    catch _ =>
      restoreState saved
      return none
  return none

private def simpSetGetOnce (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  if e.isAppOfArity ``SetLens.get 5 then
    let (ι, σ, sl, sA, i) :=
      (e.getArg! 0, e.getArg! 1, e.getArg! 2, e.getArg! 3, e.getArg! 4)
    if let some (sB, j, v) ← extractSetLensSet? ι σ sl sA then
      if j == i || (← withNewMCtxDepth (withReducible (isDefEq j i))) then
        return (v, some (← mkExpectedTypeHint (← mkAppM ``SetLens.get_set_self #[sl, sB, j, v])
          (← mkEq e v)))
      if let some hne ← try
            let pf ← mkDecideProof (← mkAppM ``Ne #[i, j])
            if ← isTypeCorrect pf then pure (some pf) else pure none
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

private def reduceSetGet? (e : Lean.Expr) (forceDefault : Bool := false) :
    MetaM (Lean.Expr × Option Lean.Expr) := do
  unless e.isAppOfArity ``SetLens.get 5 do return (e, none)
  let some e1 ← unfoldProjStep? e | return (e, none)
  if (e1.getAppFn.constName?.map (· == ``Ws.Store.get)).getD false then
    return (e1, some (← mkHintEq e e1))
  let sArg := (e.getArg! 3).consumeMData
  let isSetSt := forceDefault ||
    (sArg.getAppFn.constName?.map (·.toString.endsWith ".set")).getD false
  let e2 := ((← if isSetSt then withDefault (whnf e1) else withReducible (whnf e1))
    ).cleanupAnnotations.headBeta
  if e2 != e && !e2.isAppOfArity ``SetLens.get 5 then return (e2, some (← mkHintEq e e2))
  return (e, none)

private def normFocusedAtomExpr (e0 : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr) := do
  let mut cur := e0
  let mut defStart := e0
  let mut pfAcc : Option Lean.Expr := none
  for _ in [:32] do
    let h := cur.consumeMData.headBeta
    if h.isAppOfArity ``SetLens.pred 5 then
      let (vC0, vPf0?) ← simpSetGetLoop (h.getArg! 4)
      let (vC, vPf1?) ← reduceSetGet? vC0 vPf0?.isSome
      if let some pfV ← FC.pTrans vPf0? vPf1? then
        let hDef? ← if h == defStart then pure none else pure (some (← mkHintEq defStart h))
        pfAcc ← FC.pTrans pfAcc hDef?
        let pref := mkAppN h.getAppFn (h.getAppArgs.extract 0 4)
        let next := mkApp pref vC
        let pfStep ← mkExpectedTypeHint (← mkCongrArg pref pfV) (← mkEq h next)
        pfAcc ← FC.pTrans pfAcc (some pfStep)
        cur := next; defStart := next; continue
    if (h.getAppFn.constName?.map isPrimitiveHeadName).getD false then cur := h; break
    match ← reduceMatcher? h with
    | .reduced h' => cur := h'.headBeta
    | _ =>
      if let some hp ← unfoldProjStep? h then cur := hp
      else if let some u ← withDefault (unfoldDefinition? h) then
        let u' := (← withDefault (whnfCore u)).cleanupAnnotations.headBeta
        if u' != h then cur := u' else cur := h; break
      else cur := h; break
  if cur == e0 && pfAcc.isNone then return (cur, none)
  let hTail? ← if cur == defStart then pure none else pure (some (← mkHintEq defStart cur))
  return (cur, ← FC.pTrans pfAcc hTail?)
private def proveLocalOrDecide? (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for d in (← lctxDecls) do
    if ← withNewMCtxDepth (isDefEq (← instantiateMVars d.type) prop) then return some d.toExpr
  try
    let pf ← mkDecideProof prop
    if ← isTypeCorrect pf then return some pf else return none
  catch _ => return none
private def proveLocalOrDecide (prop : Lean.Expr) : MetaM Lean.Expr := do
  (← proveLocalOrDecide? prop).getDM (throwError "cannot decide `{prop}`")
private partial def evalListExpr? (e : Lean.Expr) (fuel : Nat := 64) :
    MetaM (Option (Array Lean.Expr)) := do
  if fuel == 0 then return none
  let cur ← withDefault (whnf e)
  if cur.isAppOfArity ``List.nil 1 then return some #[]
  if cur.isAppOfArity ``List.cons 3 then
    return (← evalListExpr? (cur.getArg! 2) (fuel - 1)).map (#[cur.getArg! 1] ++ ·)
  return none

private def proveSubset? (ι sub hid : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let tgt ← mkAppM ``HasSubset.Subset #[sub, hid]
  if ← withNewMCtxDepth (withReducible (isDefEq sub hid)) then
    let pf ← withLocalDeclD `x ι fun x => do
      withLocalDeclD `hx (← mkAppM ``Membership.mem #[sub, x]) fun hx =>
        mkLambdaFVars #[x, hx] hx
    return some (← mkExpectedTypeHint pf tgt)
  if let some h ← proveLocalOrDecide? tgt then return some h
  let some elems ← evalListExpr? sub 64 | return none
  let .succ u ← getLevel ι | return none
  let mut curList := mkApp (mkConst ``List.nil [u]) ι
  let mut curPf ← optApp ``Ws.subset_nil #[ι, hid]
  for revI in [:elems.size] do
    let x := elems[elems.size - 1 - revI]!
    let some hMem ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[hid, x]) | return none
    curPf ← optApp ``Ws.subset_cons #[ι, x, curList, hid, hMem, curPf]
    curList ← mkAppM ``List.cons #[x, curList]
  if ← withNewMCtxDepth (withDefault (isDefEq (← inferType curPf) tgt)) then
    return some (← mkExpectedTypeHint curPf tgt)
  return none

private partial def peelAgreeSets (ι σ dec L hid : Lean.Expr) (sl? : Option Lean.Expr)
    (cur : Lean.Expr) (fuel : Nat := 32) : MetaM (Lean.Expr × Option Lean.Expr) := do
  if fuel == 0 then return (cur, none)
  let some sl := sl? | return (cur, none)
  if let some (s', t, v) ← extractSetLensSet? ι σ sl cur then
    if let some hM ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[hid, t]) then
      let (base, pf'?) ← peelAgreeSets ι σ dec L hid sl? s' (fuel - 1)
      let hS ← match pf'? with
        | some p => pure p
        | none => optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, base]
      let pf ← mkExpectedTypeHint (← optApp ``SetLens.agreeOutside_set_of_mem
        #[ι, σ, dec, sl, hid, base, s', t, hM, v, hS])
        (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, base, cur])
      return (base, some pf)
  return (cur, none)

private def extractGetState? (e : Lean.Expr) : Option Lean.Expr :=
  let c := e.consumeMData
  if c.isAppOfArity ``SetLens.get 5 then some (c.getArg! 3)
  else if (c.getAppFn.constName?.map (·.toString.endsWith ".get")).getD false &&
      c.getAppNumArgs ≥ 2 then
    some (c.getArg! (c.getAppNumArgs - 2))
  else none

private def collectLocalAgreeEdges (ι σ dec L hid : Lean.Expr) (sl? : Option Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in (← lctxDecls) do
    let ty ← withReducible (whnf (← instantiateMVars d.type))
    if ty.isAppOfArity ``Ws.AgreeOutside 7 then
      let (L', sub', a, b) := (ty.getArg! 3, ty.getArg! 4, ty.getArg! 5, ty.getArg! 6)
      if ← withNewMCtxDepth (isDefEq L L') then
        let saved ← saveState
        let mut matched := false
        try
          let pf? ← if ← withNewMCtxDepth (withReducible (isDefEq sub' hid)) then
              pure (some (← mkExpectedTypeHint d.toExpr
                (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, a, b])))
            else if let some hsub ← proveSubset? ι sub' hid then
              pure (some (← mkExpectedTypeHint (← optApp ``Ws.AgreeOutside.mono
                #[ι, σ, dec, L, sub', hid, a, b, hsub, d.toExpr])
                (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, a, b])))
            else pure none
          if let some pf := pf? then
            edges := edges.push (a, b, pf)
            let pfSymm ← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, hid, a, b, pf]
            edges := edges.push (b, a, pfSymm)
            matched := true
        catch _ => pure ()
        unless matched do restoreState saved
    else if let some sl := sl? then
      if let .forallE _ dTy (.forallE _ _ (.forallE _ notMemTy body _) _) _ := ty then
        if ← withNewMCtxDepth (isDefEq dTy ι) then
          if let some notInner := notMemTy.consumeMData.not? then
            let nmC := notInner.consumeMData
            if nmC.isAppOfArity ``Membership.mem 5 && !(nmC.getArg! 3).hasLooseBVars then
              let sub' := nmC.getArg! 3
              if let some (_, lhs, rhs) := body.consumeMData.eq? then
                if let (some b, some a) := (extractGetState? lhs, extractGetState? rhs) then
                  if !a.hasLooseBVars && !b.hasLooseBVars then
                    let saved ← saveState
                    let mut matched := false
                    try
                      if (← withNewMCtxDepth (isDefEq (← inferType a) σ)) &&
                          (← withNewMCtxDepth (isDefEq (← inferType b) σ)) then
                        if let some hsub ← proveSubset? ι sub' hid then
                          let fnApp ← optApp ``SetLens.agreeOutside_of_get_eq
                            #[ι, σ, dec, sl, sub', a, b]
                          if let .forallE _ argTy _ _ := ← inferType fnApp then
                            if ← withNewMCtxDepth (withDefault (isDefEq ty argTy)) then
                              let pfSub := mkApp fnApp (← mkExpectedTypeHint d.toExpr argTy)
                              let pf ← mkExpectedTypeHint (← optApp ``Ws.AgreeOutside.mono
                                #[ι, σ, dec, L, sub', hid, a, b, hsub, pfSub])
                                (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, a, b])
                              edges := edges.push (a, b, pf)
                              let pfSymm ← optApp ``Ws.AgreeOutside.symm
                                #[ι, σ, dec, L, hid, a, b, pf]
                              edges := edges.push (b, a, pfSymm)
                              matched := true
                    catch _ => pure ()
                    unless matched do restoreState saved
  return edges

private def searchAgreePath (ι σ dec L hid sStart sEnd : Lean.Expr)
    (edges : Array (Lean.Expr × Lean.Expr × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  if ← withNewMCtxDepth (withDefault (isDefEq sStart sEnd)) then
    return some (← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, sStart])
  if edges.isEmpty then return none
  let mut visited : Array Lean.Expr := #[sStart]
  let mut queue : Array (Lean.Expr × Option Lean.Expr × Nat) := #[(sStart, none, 0)]
  let mut head : Nat := 0
  while head < queue.size && visited.size < 32 do
    let (cur, pfCur?, depth) := queue[head]!
    head := head + 1
    if depth ≥ 6 then continue
    for (u, v, pfUV) in edges do
      if ← withNewMCtxDepth (withDefault (isDefEq cur u)) then
        let pfStep ← match pfCur? with
          | none => pure pfUV
          | some p => optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, sStart, cur, v, p, pfUV]
        if ← withNewMCtxDepth (withDefault (isDefEq v sEnd)) then
          return some (← mkExpectedTypeHint pfStep
            (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, sStart, sEnd]))
        let seen ← visited.anyM fun w => withNewMCtxDepth (withDefault (isDefEq w v))
        if !seen then
          visited := visited.push v
          queue := queue.push (v, some pfStep, depth + 1)
  return none

private def proveAgreeOutsideMeta? (ι σ dec L hid s₀ s₁ : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if ← withNewMCtxDepth (withDefault (isDefEq s₀ s₁)) then
    return some (← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, s₀])
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
  let (b₀, pf₀?) ← peelAgreeSets ι σ dec L hid sl? s₀
  let (b₁, pf₁?) ← peelAgreeSets ι σ dec L hid sl? s₁
  let combine (pfMid? : Option Lean.Expr) : MetaM Lean.Expr := do
    let pfLeft? ← match pf₀? with
      | some p0 => pure (some (← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, hid, b₀, s₀, p0]))
      | none => pure none
    let pf01? ← match pfLeft?, pfMid? with
      | some pL, some pM =>
        pure (some (← optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, s₀, b₀, b₁, pL, pM]))
      | some pL, none => pure (some pL)
      | none, some pM => pure (some pM)
      | none, none => pure none
    let pfAll ← match pf01?, pf₁? with
      | some pA, some p1 =>
        optApp ``Ws.AgreeOutside.trans #[ι, σ, dec, L, hid, s₀, b₁, s₁, pA, p1]
      | some pA, none => pure pA
      | none, some p1 => pure p1
      | none, none => optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, hid, s₀]
    mkExpectedTypeHint pfAll (← optApp ``Ws.AgreeOutside #[ι, σ, dec, L, hid, s₀, s₁])
  if ← withNewMCtxDepth (withDefault (isDefEq b₀ b₁)) then
    return some (← combine none)
  let edges ← collectLocalAgreeEdges ι σ dec L hid sl?
  if let some pfMid ← searchAgreePath ι σ dec L hid b₀ b₁ edges then
    return some (← combine (some pfMid))
  -- Also try searching directly from `s₀` to `s₁` in case a local hyp mentions a `.set` state.
  if let some pfDirect ← searchAgreePath ι σ dec L hid s₀ s₁ edges then
    return some pfDirect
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
  if ← isMatch t then return some (← buildRepl t)
  let tW ← liftM (do return (← withReducible (whnf t)).consumeMData.headBeta)
  if tW.getAppFn.isConstOf ``Std.ExtHashMap.sep && tW.getAppNumArgs ≥ 2 then
    if let some (r', hr) ← replaceInSepTree tW isMatch buildRepl then
      let eqTW ← liftM (mkHintEq t tW)
      return some (r', ← liftM (mkEqTrans eqTW hr))
  return none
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
private def matchSliceAtomForTag (sl tagExpr srcAtom : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let slTy ← whnf (← inferType sl); let (ι, σ) := (slTy.getArg! 0, slTy.getArg! 1)
  let predPref ← mkAppOptM ``SetLens.pred #[some ι, some σ, some sl, some tagExpr]
  let valTy := (← whnf (← inferType predPref)).bindingDomain!
  let mkRes := fun v hPref => do
    let (_, eqR?) ← normFocusedAtomExpr (mkApp predPref v)
    return (v, ← FC.pGet (← FC.pTrans (some hPref) (← FC.pSymm eqR?)) srcAtom)
  let savedOuter ← saveState
  let isUnitVal ← withNewMCtxDepth (withDefault (isDefEq valTy (mkConst ``Unit)))
  let vMv ← if isUnitVal then pure (mkConst ``Unit.unit) else mkFreshExprMVar valTy
  let (patClean, _) ← normFocusedAtomExpr (mkApp predPref vMv); let saved ← saveState
  if ← withDefault (isDefEq patClean srcAtom) then
    let vVal ← instantiateMVars vMv
    if !vVal.hasExprMVar then
      let (cleanR, _) ← normFocusedAtomExpr (mkApp predPref vVal)
      if ← withDefault (isDefEq srcAtom cleanR) then
        return some (← mkRes vVal (← mkHintEq srcAtom cleanR))
  restoreState saved
  if srcAtom.getAppFn == patClean.getAppFn && srcAtom.getAppNumArgs == patClean.getAppNumArgs then
    let (sa, pa) := (srcAtom.getAppArgs, patClean.getAppArgs)
    if sa.size ≥ 2 then
      let mut hCong? : Option Lean.Expr := none
      let mut lhsCur := srcAtom.getAppFn
      let mut ok := true
      for k in [:sa.size - 1] do
        if sa[k]! == pa[k]! then
          if let some hc := hCong? then hCong? := some (← mkCongrFun hc sa[k]!)
        else if ← withDefault (isDefEq sa[k]! pa[k]!) then
          let hBase ← match hCong? with
            | some hc => pure hc
            | none => mkEqRefl lhsCur
          let fnTy ← whnf (← inferType lhsCur)
          let isDep := match fnTy with | .forallE _ _ b _ => b.hasLooseBVar 0 | _ => false
          if isDep then
            hCong? := some (← mkExpectedTypeHint (← mkEqRefl (mkApp lhsCur pa[k]!))
              (← mkEq (mkApp lhsCur sa[k]!) (mkApp lhsCur pa[k]!)))
          else
            hCong? := some (← mkCongr hBase (← mkHintEq sa[k]! pa[k]!))
        else ok := false; break
        lhsCur := mkApp lhsCur sa[k]!
      if ok && (← withDefault (isDefEq vMv sa.back!)) then
        let vVal ← instantiateMVars vMv
        let (cleanR, _) ← normFocusedAtomExpr (mkApp predPref vVal)
        let hCong ← match hCong? with
          | some hc => pure hc
          | none => mkEqRefl lhsCur
        let hEq ← mkExpectedTypeHint (← mkCongrFun hCong vVal) (← mkEq srcAtom cleanR)
        return some (← mkRes vVal hEq)
  restoreState savedOuter; return none
private def findUnusedAtom {α : Type _} (atoms : Array Lean.Expr) (used : Array Bool)
    (matchFn : Lean.Expr → MetaM (Option α)) : MetaM (Option (Nat × α)) := do
  for idx in [:atoms.size] do
    if !used[idx]! then if let some v ← matchFn atoms[idx]! then return some (idx, v)
  return none
private def reduceStructProjsOnce (e : Lean.Expr) : MetaM Lean.Expr := do
  let fn := e.getAppFn
  let some ctorName := fn.constName? | return e
  let some (.ctorInfo _) := (← getEnv).find? ctorName | return e
  let args ← e.getAppArgs.mapM fun a => do
    let a1 := a.consumeMData
    if a1.isProj then
      return (← withReducible (whnf a1)).cleanupAnnotations.headBeta
    if let some pFn := a1.getAppFn.constName? then
      if (← getProjectionFnInfo? pFn).isSome then
        return (← withReducible (whnf a1)).cleanupAnnotations.headBeta
    return a
  return mkAppN fn args
private def isClassicFnWrapperStruct (σ : Lean.Expr) : MetaM Bool := do
  let .const sName _ := (← withReducible (whnf σ)).getAppFn | return false
  let env ← getEnv
  return isStructure env sName && getStructureFields env sName == #[`fn]
private def reduceSetLensSetExpr (e : Lean.Expr) (preserveClassicSet : Bool := false) :
    MetaM Lean.Expr := do
  let some e1 ← unfoldProjStep? e | return e
  if e1.getAppFn.isConstOf ``Ws.Store.set then return e
  let e2 := (← withReducible (whnf e1)).cleanupAnnotations.headBeta
  match ← reduceMatcher? e2 with
  | .reduced e3 => reduceStructProjsOnce e3.cleanupAnnotations.headBeta
  | _ =>
    if preserveClassicSet then return e
    let res := if e2 != e && !e2.isAppOfArity ``SetLens.set 6 then e2 else e1
    reduceStructProjsOnce res
private def unfocusInferSetLens (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst L sl s₀ hidden : Lean.Expr) (tags : Array Lean.Expr)
    (preserveClassicSet : Bool := false) :
    MetaM (Lean.Expr × Lean.Expr × Array Nat × Array Lean.Expr × Lean.Expr) := do
  let mut used := Array.replicate atoms.size false |>.set! restIdx true
  let mut idxs := #[]; let mut vals := #[]; let mut atomEqs := #[]
  for t in tags do
    let some (idx, vVal, eqPf) ← findUnusedAtom atoms used (matchSliceAtomForTag sl t)
      | throwError "unfocus_slice: missing atom for `{t}`"
    used := used.set! idx true; idxs := idxs.push idx
    let vForSet ← if preserveClassicSet then
        let vTy ← inferType vVal
        let valTy ← optApp ``SetLens.Val #[ι, σ, sl, t]
        if ← withNewMCtxDepth (withReducible (isDefEq vTy valTy)) then pure vVal
        else mkExpectedTypeHint vVal valTy
      else pure vVal
    vals := vals.push vForSet
    let eqCast? ← if vForSet == vVal then pure none
      else
        let predF ← optApp ``SetLens.pred #[ι, σ, sl, t]
        pure (some (← mkCongrArg predF (← mkHintEq vVal vForSet)))
    atomEqs := atomEqs.push (← FC.pGet (← FC.pTrans (some eqPf) eqCast?) atoms[idx]!)
  let mut sCur := s₀; let mut sClean := s₀
  let mut hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, decInst, L, hidden, s₀]
  for r in [:tags.size] do
    let (t, v) := (tags[r]!, vals[r]!)
    let curGet ← optApp ``SetLens.get #[ι, σ, sl, sCur, t]
    unless ← withNewMCtxDepth (isDefEq curGet v) do
      let hMem ← proveLocalOrDecide (← mkAppM ``Membership.mem #[hidden, t])
      hAgr ← optApp ``SetLens.agreeOutside_set_of_mem
        #[ι, σ, decInst, sl, hidden, s₀, sCur, t, hMem, v, hAgr]
      sCur ← optApp ``SetLens.set #[ι, σ, sl, sCur, t, v]
      let sCleanRaw ← optApp ``SetLens.set #[ι, σ, sl, sClean, t, v]
      sClean ← reduceSetLensSetExpr sCleanRaw preserveClassicSet
  let mut fullEqs := #[]
  for r in [:tags.size] do
    let (t, v) := (tags[r]!, vals[r]!)
    let (vRes, hGet?) ← simpSetGetLoop (← optApp ``SetLens.get #[ι, σ, sl, sCur, t])
    unless ← withDefault (isDefEq vRes v) do throwError "unfocus_slice: tag mismatch `{t}`"
    let hEqTail ← if vRes == v then pure none else pure (some (← mkHintEq vRes v))
    let eqRight ← (← FC.pSymm (← FC.pTrans hGet? hEqTail)).mapM fun hv => do
      mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, t]) hv
    fullEqs := fullEqs.push (← FC.pGet (← FC.pTrans (some atomEqs[r]!) eqRight) atoms[idxs[r]!]!)
  let sDisp := if sClean == sCur then sCur else sClean.replace fun e =>
    if e.isAppOfArity ``id 2 then some e.appArg! else none
  return (sCur, sDisp, idxs, fullEqs, hAgr)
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
    let gs ← Tactic.run mAgr.mvarId! <| FC.Head.evalTacticStr
      "intro k hk hnin; \
       simp_all only [LeanQbe.T.FC.Ext.SetLens.get_set_self, \
         LeanQbe.T.FC.Ext.SetLens.get_set_ne]; \
       try cases k <;> simp_all"
    unless gs.isEmpty do throwError "unfocus_slice: cannot prove `AgreeOutside`"
    instantiateMVars mAgr
  return (sExpr, idxs, fullEqs, hAgr)
private def replaceHypHideOld (mvarId : MVarId) (oldFid : FVarId) (nm : Name)
    (newTy newPf : Lean.Expr) : MetaM (MVarId × FVarId) := mvarId.withContext do
  let mAssert ← mvarId.assert nm newTy newPf
  let (newFv, mIntro) ← mAssert.intro1P
  let dIntro ← mIntro.getDecl
  let lctx' := dIntro.lctx.setKind oldFid .implDetail
  let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
    .syntheticOpaque dIntro.userName
  mIntro.assign mClean
  return (mClean.mvarId!, newFv)
private def tryUnfocusSetLensDirect? (atoms : Array Lean.Expr) (restIdx : Nat)
    (ι σ decInst _L sl s₀ tagsList : Lean.Expr) (tags : Array Lean.Expr)
    (preserveClassicSet : Bool := false) :
    MetaM (Option (Lean.Expr × Lean.Expr × Array Nat ×
      Array Lean.Expr × Array Lean.Expr × Lean.Expr)) := do
  unless tags.size ≥ 1 && tags.size ≤ 3 do return none
  let mut used := Array.replicate atoms.size false |>.set! restIdx true
  let mut idxs : Array Nat := #[]
  let mut vals : Array Lean.Expr := #[]
  let mut atomEqs : Array Lean.Expr := #[]
  let mut changed : Array Bool := #[]
  let mut tgtAtoms : Array Lean.Expr := #[]
  for t in tags do
    let some (idx, vVal, eqPf) ← findUnusedAtom atoms used (matchSliceAtomForTag sl t)
      | return none
    used := used.set! idx true
    idxs := idxs.push idx
    let vForSet ← if preserveClassicSet then
        let vTy ← inferType vVal
        let valTy ← optApp ``SetLens.Val #[ι, σ, sl, t]
        if ← withNewMCtxDepth (withReducible (isDefEq vTy valTy)) then pure vVal
        else mkExpectedTypeHint vVal valTy
      else pure vVal
    vals := vals.push vForSet
    let curGet ← optApp ``SetLens.get #[ι, σ, sl, s₀, t]
    let isSame ← withNewMCtxDepth (isDefEq curGet vVal)
    changed := changed.push (!isSame)
    if isSame then
      let predRaw ← optApp ``SetLens.pred #[ι, σ, sl, t, curGet]
      let eqTail? ← if vVal == curGet then pure none
        else
          let predF ← optApp ``SetLens.pred #[ι, σ, sl, t]
          pure (some (← mkCongrArg predF (← mkHintEq vVal curGet)))
      atomEqs := atomEqs.push (← FC.pGet (← FC.pTrans (some eqPf) eqTail?) atoms[idx]!)
      tgtAtoms := tgtAtoms.push predRaw
    else
      let eqCast? ← if vForSet == vVal then pure none
        else
          let predF ← optApp ``SetLens.pred #[ι, σ, sl, t]
          pure (some (← mkCongrArg predF (← mkHintEq vVal vForSet)))
      atomEqs := atomEqs.push (← FC.pGet (← FC.pTrans (some eqPf) eqCast?) atoms[idx]!)
      tgtAtoms := tgtAtoms.push (← optApp ``SetLens.pred #[ι, σ, sl, t, vForSet])
  let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
  let mkDisp (s : Lean.Expr) : MetaM Lean.Expr := reduceSetLensSetExpr s preserveClassicSet
  let res? : Option (Lean.Expr × Lean.Expr × Lean.Expr) ← match tags.size with
    | 1 =>
      let (t0, v0, h0) := (tags[0]!, vals[0]!, memPfs[0]!)
      if !changed[0]! then
        let eqU ← optApp ``SetLens.unfocus1_same #[ι, σ, decInst, sl, s₀, t0, h0]
        pure (some (s₀, s₀, eqU))
      else
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s₀, t0, v0]
        let eqU ← optApp ``SetLens.unfocus1_set #[ι, σ, decInst, sl, s₀, t0, h0, v0]
        pure (some (sNew, ← mkDisp sNew, eqU))
    | 2 =>
      let (t0, t1) := (tags[0]!, tags[1]!)
      let (v0, v1) := (vals[0]!, vals[1]!)
      let (h0, h1, h01) := (memPfs[0]!, memPfs[1]!, nePfs[0]!)
      match changed[0]!, changed[1]! with
      | false, false =>
        let eqU ← optApp ``SetLens.unfocus2_same #[ι, σ, decInst, sl, s₀, t0, t1, h0, h1, h01]
        pure (some (s₀, s₀, eqU))
      | false, true =>
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s₀, t1, v1]
        let eqU ← optApp ``SetLens.unfocus2_set_right
          #[ι, σ, decInst, sl, s₀, t0, t1, h0, h1, h01, v1]
        pure (some (sNew, ← mkDisp sNew, eqU))
      | true, false =>
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s₀, t0, v0]
        let eqU ← optApp ``SetLens.unfocus2_set_left
          #[ι, σ, decInst, sl, s₀, t0, t1, h0, h1, h01, v0]
        pure (some (sNew, ← mkDisp sNew, eqU))
      | true, true =>
        let s1 ← optApp ``SetLens.set #[ι, σ, sl, s₀, t0, v0]
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s1, t1, v1]
        let d1 ← mkDisp s1
        let dNew ← mkDisp (← optApp ``SetLens.set #[ι, σ, sl, d1, t1, v1])
        let eqU ← optApp ``SetLens.unfocus2_set
          #[ι, σ, decInst, sl, s₀, t0, t1, h0, h1, h01, v0, v1]
        pure (some (sNew, dNew, eqU))
    | 3 =>
      let (t0, t1, t2) := (tags[0]!, tags[1]!, tags[2]!)
      let (v0, v1, v2) := (vals[0]!, vals[1]!, vals[2]!)
      let (h0, h1, h2) := (memPfs[0]!, memPfs[1]!, memPfs[2]!)
      let (h01, h02, h12) := (nePfs[0]!, nePfs[1]!, nePfs[2]!)
      match changed[0]!, changed[1]!, changed[2]! with
      | false, false, false =>
        let eqU ← optApp ``SetLens.unfocus3_same
          #[ι, σ, decInst, sl, s₀, t0, t1, t2, h0, h1, h2, h01, h02, h12]
        pure (some (s₀, s₀, eqU))
      | false, false, true =>
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s₀, t2, v2]
        let eqU ← optApp ``SetLens.unfocus3_set_last
          #[ι, σ, decInst, sl, s₀, t0, t1, t2, h0, h1, h2, h01, h02, h12, v2]
        pure (some (sNew, ← mkDisp sNew, eqU))
      | true, true, true =>
        let s1 ← optApp ``SetLens.set #[ι, σ, sl, s₀, t0, v0]
        let s2 ← optApp ``SetLens.set #[ι, σ, sl, s1, t1, v1]
        let sNew ← optApp ``SetLens.set #[ι, σ, sl, s2, t2, v2]
        let d1 ← mkDisp s1
        let d2 ← mkDisp (← optApp ``SetLens.set #[ι, σ, sl, d1, t1, v1])
        let dNew ← mkDisp (← optApp ``SetLens.set #[ι, σ, sl, d2, t2, v2])
        let eqU ← optApp ``SetLens.unfocus3_set
          #[ι, σ, decInst, sl, s₀, t0, t1, t2, h0, h1, h2, h01, h02, h12, v0, v1, v2]
        pure (some (sNew, dNew, eqU))
      | _, _, _ => pure none
    | _ => pure none
  let some (sNew, sDisplay0, eqUnf0) := res? | return none
  -- If `reduceSetLensSetExpr` reduced to a struct update (for `on <Struct>` lenses), strip any
  -- `id` type-hint wrappers from `sDisplay0`; otherwise preserve `sNew` with its `sl.Val t` hint
  -- so classic `*_set_*` simp lemmas (e.g. `DivModNb2.submulWinWs_set_qWin`) match at reducible
  -- transparency!
  let sDisplay := if sDisplay0 == sNew then sNew else sDisplay0.replace fun e =>
    if e.isAppOfArity ``id 2 then some e.appArg! else none
  return some (sNew, sDisplay, idxs, atomEqs, tgtAtoms, eqUnf0)
private def runUnfocusSliceCore (mvarId : MVarId) (sNewStx? : Option Term)
    (hIdent? : Option Ident) (declOv? : Option LocalDecl := none)
    (hideOld : Bool := false) :
    TermElabM MVarId := mvarId.withContext do
  let d ← match declOv? with
    | some d => pure d
    | none => findWsHyp mvarId true hIdent?
  let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type)
    | throwError "unfocus_slice: `{d.userName}` is not a spatial hyp"
  let sc ← FC.mkSepCtx (← inferType mem)
  let (atoms0, hCanon0) ← sc.toCanon pred
  let (atoms, hCanon, restIdx, wsRest) ←
    match ← findUnusedAtom atoms0 (Array.replicate atoms0.size false)
        (matchWsExpr? ``Ws.Rest 6) with
    | some (ri, wr) => pure (atoms0, hCanon0, ri, wr)
    | none =>
      let (atomsR, hCanonR) ← sc.toCanonReducible pred
      let some (ri, wr) ← findUnusedAtom atomsR (Array.replicate atomsR.size false)
          (matchWsExpr? ``Ws.Rest 6) | throwError "unfocus_slice: no `Ws.Rest` atom"
      pure (atomsR, hCanonR, ri, wr)
  let (ι, σ, dec, L, s₀) := wsArgs5 wsRest; let hidden := wsRest.getArg! 5
  let some tags ← evalListExpr? hidden | throwError "unfocus_slice: bad hidden tag list"
  if tags.isEmpty then throwError "unfocus_slice: expected at least 1 hidden tag"
  let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
  let tagsList ← match sl? with
    | some sl => optApp ``SetLens.tags #[ι, σ, sl]
    | none => optApp ``StateLens.tags #[ι, σ, L]
  let preserveClassicSet := !hideOld && (← isClassicFnWrapperStruct σ)
  let direct? ← match sl?, sNewStx? with
    | some sl, none =>
      tryUnfocusSetLensDirect? atoms restIdx ι σ dec L sl s₀ tagsList tags preserveClassicSet
    | _, _ => pure none
  let (sNew, sDisplay, matchedIdxs, srcAtomEqs, frontTgtPrefix, eqUnf0) ← match direct? with
    | some r => pure r
    | none =>
      let (sNew, sDisplay, matchedIdxs, srcAtomEqs, hAgree) ← match sl?, sNewStx? with
        | some sl, none =>
          unfocusInferSetLens atoms restIdx ι σ dec L sl s₀ hidden tags preserveClassicSet
        | _, some stx => do
          let (sn, mi, se, ha) ← unfocusExplicitState atoms restIdx ι σ dec L s₀ hidden tags stx
          pure (sn, sn, mi, se, ha)
        | none, none => throwError "unfocus_slice: pass `(s' := ...)` for non-`SetLens` ws"
      let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
      let eqU ← mkUnfocusEqAny ι σ dec L s₀ sNew hidden tagsList tags memPfs nePfs hAgree
      let pref ← tags.mapM fun t => optApp ``StateLens.atom #[ι, σ, L, t, sNew]
      pure (sNew, sDisplay, matchedIdxs, srcAtomEqs, pref, eqU)
  let atAtomRaw ← optApp ``Ws.At #[ι, σ, L, sNew]
  let atAtom ← if sDisplay == sNew then pure atAtomRaw else optApp ``Ws.At #[ι, σ, L, sDisplay]
  let eqUnf ← if sDisplay == sNew then pure eqUnf0
    else mkEqTrans eqUnf0 (← mkHintEq atAtomRaw atAtom)
  let frontIdxs := matchedIdxs.push restIdx
  let otherIdxs := (Array.range atoms.size).filter (!frontIdxs.contains ·)
  let hPerm ← FC.pTrans hCanon (← sc.permute atoms (frontIdxs ++ otherIdxs))
  let pf0 ← FC.castHeap d.toExpr hPerm mem
  let (frontAtoms, otherAtoms) := (frontIdxs.map (atoms[·]!), otherIdxs.map (atoms[·]!))
  let pfFront ← if otherAtoms.isEmpty then pure pf0
    else FC.castHeap pf0 (← FC.pSymm (← sc.appendCanon frontAtoms otherAtoms)) mem
  let restEq ← if wsRest == atoms[restIdx]! then pure none
    else pure (some (← mkHintEq atoms[restIdx]! wsRest))
  let frontTgt := frontTgtPrefix.push wsRest
  let hCA ← sc.atomsCongr frontAtoms frontTgt (srcAtomEqs.map some ++ #[restEq])
  let hFront ← FC.pTrans hCA (some eqUnf)
  let (finalPred, pfFinal) ← if otherAtoms.isEmpty then
      pure (atAtom, ← FC.castHeap pfFront hFront mem)
    else let op := sc.canon otherAtoms; pure (mkApp2 sc.sepFn atAtom op,
      ← FC.castHeap pfFront (← sc.congrSep (sc.canon frontAtoms) op hFront none) mem)
  if hideOld then
    return (← replaceHypHideOld mvarId d.fvarId d.userName (mkApp finalPred mem) pfFinal).1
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
  for d in (← lctxDecls) do
    if d.isLet || idSet.contains d.fvarId then continue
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
private partial def peelAddrAddPrefixes (e0 : Lean.Expr) (acc : Array Lean.Expr := #[]) :
    Array Lean.Expr :=
  let e := e0.consumeMData
  let acc1 := acc.push e
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let lhs := e.getArg! 4
    let rhs := e.getArg! 5
    let acc2 := peelAddrAddPrefixes lhs acc1
    let r := rhs.consumeMData
    let acc3 :=
      if r.isAppOfArity ``HAdd.hAdd 6 then
        acc2.push (mkAppN e.getAppFn (e.getAppArgs.set! 5 (r.getArg! 4)))
      else acc2
    if r.isAppOfArity ``BitVec.ofNat 2 then
      let nE := (r.getArg! 1).consumeMData
      let firstNat? :=
        if nE.isAppOfArity ``HAdd.hAdd 6 then some (nE.getArg! 4)
        else if nE.isAppOfArity ``Nat.add 2 then some (nE.getArg! 0)
        else none
      match firstNat? with
      | some a =>
        let rA := mkApp2 r.getAppFn (r.getArg! 0) a
        acc3.push (mkAppN e.getAppFn (e.getAppArgs.set! 5 rA))
      | none => acc3
    else acc3
  else acc1
private partial def addrAddDepth (e0 : Lean.Expr) : Nat :=
  let e := e0.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    1 + addrAddDepth (e.getArg! 4)
  else 1
private def addrConstOff? (e0 : Lean.Expr) : Option (Lean.Expr × Nat) :=
  let e := e0.consumeMData
  match FC.affineLit e with
  | some (base, 64, c) => some (base, c)
  | some _ => none
  | none =>
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then none
    else some (e, 0)
private partial def expandLocalAddrOnce (e0 : Lean.Expr) (fuel : Nat := 4) :
    MetaM Lean.Expr := do
  if fuel == 0 then return e0
  let e := e0.consumeMData
  if e.isFVar then
    if let some v ← e.fvarId!.getValue? then
      return ← expandLocalAddrOnce (← instantiateMVars v) (fuel - 1)
    for d in (← lctxDecls) do
      if let some (_, l, r) := (← instantiateMVars d.type).consumeMData.eq? then
        if l.consumeMData == e && !r.containsFVar e.fvarId! then
          return ← expandLocalAddrOnce r (fuel - 1)
        if r.consumeMData == e && !l.containsFVar e.fvarId! then
          return ← expandLocalAddrOnce l (fuel - 1)
    return e
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let lhs' ← expandLocalAddrOnce (e.getArg! 4) (fuel - 1)
    let rhs' ← expandLocalAddrOnce (e.getArg! 5) (fuel - 1)
    if lhs' != e.getArg! 4 || rhs' != e.getArg! 5 then
      return mkAppN e.getAppFn ((e.getAppArgs.set! 4 lhs').set! 5 rhs')
  return e
/-- Compare `sAddr` against `tgtAddr`, returning an ownership score `(tier, specificity)`:
- `(4, 0)`: exact match (`sAddr = tgtAddr`)
- `(3, depth)`: deep additive prefix (`depth ≥ 2`, e.g. `workPtr + wl.factOff` for `... + i*4`)
- `(2, cS)`: constant-offset range (`tgt = base + cT`, `s = base + cS`, `cS ≤ cT`)
- `(1, 1)`: shallow additive prefix (`depth = 1`, e.g. `p0` for `p0 + i*8`)
- `none`: no structural prefix/range match. -/
private def scoreAddrMatch {m} [Monad m] [MonadLiftT MetaM m]
    (eqCheck : Lean.Expr → Lean.Expr → m Bool)
    (sAddr tgtAddr : Lean.Expr) (tgtPrefixes : Array Lean.Expr)
    (tgtConst? : Option (Lean.Expr × Nat)) : m (Option (Nat × Nat)) := do
  if sAddr == tgtAddr || (← eqCheck sAddr tgtAddr) then
    return some (4, 0)
  let d := addrAddDepth sAddr
  if d ≥ 2 then
    for p in tgtPrefixes do
      if sAddr == p || (← eqCheck sAddr p) then
        return some (3, d)
  if let (some (tBase, tOff), some (sBase, sOff)) := (tgtConst?, addrConstOff? sAddr) then
    if sOff ≤ tOff && (sBase == tBase || (← eqCheck sBase tBase)) then
      return some (2, sOff)
  for p in tgtPrefixes do
    if sAddr == p || (← eqCheck sAddr p) then
      return some (1, d)
  return none
private def scoreGt (a b : Nat × Nat) : Bool :=
  a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)
private def carveWsSlice (isRest : Bool) : FC.FrameProc := fun inp => do
  let some tgtAddr := extractTargetAddr? (← instantiateMVars inp.tgt) | return .noProgress
  let some (ws, wsEq?) ← FC.withCtx do
      try
        let head := if isRest then ``Ws.Rest else ``Ws.At
        some <$> alignWsExpr head (if isRest then 6 else 4) inp.src
      catch _ => pure none
    | return .noProgress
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
  let mayOwn ← FC.addrMayOwnAddrHookRef.get
  let bucketKey ← FC.addrBaseBucketKeyHookRef.get
  let tgtKey? ← bucketKey tgtAddr
  let tgtPrefixes := peelAddrAddPrefixes tgtAddr
  let tgtConst? := addrConstOff? tgtAddr
  let eqCheck (a b : Lean.Expr) : FC.GrindContextM Bool := do
    if a == b then return true
    return (← FC.proveArgEq? a b (useSolver := false)).isSome
  let mut bestScore? : Option (Nat × Nat) := none
  let mut scoredHits : Array (Lean.Expr × Lean.Expr × Option Lean.Expr) := #[]
  let mut bucketHits := #[]
  let mut fuzzyHits := #[]
  for t in allTags do
    if isRest && (← FC.withCtx (hid.anyM (withNewMCtxDepth <| isDefEq · t))) then continue
    let stA ← FC.withCtx (optApp ``StateLens.atom #[ι, σ, L, t, s])
    let (cleanA, eqA?) ← FC.withCtx (normFocusedAtomExpr stA)
    let some sAddr := extractTargetAddr? cleanA | continue
    let sameTy ← FC.withCtx (withNewMCtxDepth (isDefEq (← inferType sAddr) (← inferType tgtAddr)))
    unless sameTy do continue
    if let some sc ← scoreAddrMatch eqCheck sAddr tgtAddr tgtPrefixes tgtConst? then
      match bestScore? with
      | none => bestScore? := some sc; scoredHits := #[(t, cleanA, eqA?)]
      | some bs =>
        if scoreGt sc bs then bestScore? := some sc; scoredHits := #[(t, cleanA, eqA?)]
        else if sc == bs then scoredHits := scoredHits.push (t, cleanA, eqA?)
    else
      let sameBucket ← match tgtKey? with
        | some tk => pure ((← bucketKey sAddr) == some tk)
        | none => pure false
      if sameBucket then
        bucketHits := bucketHits.push (t, cleanA, eqA?)
      else if ← mayOwn sAddr tgtAddr then
        fuzzyHits := fuzzyHits.push (t, cleanA, eqA?)
  let chosen :=
    if !scoredHits.isEmpty then scoredHits
    else if !bucketHits.isEmpty then bucketHits
    else fuzzyHits
  let #[(tHit, cleanA, eqA?)] := chosen | return .noProgress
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
    let (rhs, eqFull0) ← match eqA? with
      | none => pure (rhsRaw, eqF)
      | some eqA => pure (mkApp2 sepC cleanA restA,
          ← mkEqTrans eqF (← mkCongrFun (← mkCongrArg sepC eqA) restA))
    let eqFull ← FC.pGet (← FC.pTrans wsEq? (some eqFull0)) inp.src
    return .rewrite rhs eqFull m!"StateLens focus {tHit}" fun outs => do
      let #[atomOut, restOut] := outs | return none
      let newH ← mkAppM ``List.cons #[tHit, hidE]
      let sameRest ← withNewMCtxDepth (withReducible (isDefEq restOut restA))
      let (sRest, restOutEq?) ← if sameRest then
          pure (s, none)
        else
          let some wsRestOut ← matchWsExpr? ``Ws.Rest 6 restOut | return none
          let (_, _, _, L', sR) := wsArgs5 wsRestOut
          let hidR := wsRestOut.getArg! 5
          unless ← withNewMCtxDepth (isDefEq L L') do return none
          unless ← withNewMCtxDepth (withReducible (isDefEq hidR newH)) do return none
          let canonRest ← optApp ``Ws.Rest #[ι, σ, dec, L, sR, newH]
          let rEq? ← if restOut == canonRest then pure none
            else pure (some (← mkHintEq restOut canonRest))
          pure (sR, rEq?)
      let mkImp := fun (eqL? eqR? : Option Lean.Expr) (eqU : Lean.Expr) => do
        let hSep? ← match eqL?, eqR? with
          | some eqL, some eqR => pure (some (← mkCongr (← mkCongrArg sepC eqL) eqR))
          | some eqL, none => pure (some (← mkCongrFun (← mkCongrArg sepC eqL) restOut))
          | none, some eqR => pure (some (← mkCongrArg (mkApp sepC atomOut) eqR))
          | none, none => pure none
        let h1 ← match hSep? with
          | some hSep => mkEqTrans hSep eqU
          | none => pure eqU
        mkWsCastLam (mkApp2 sepC atomOut restOut) h1
      let mkResPred := fun st => if isRest then optApp ``Ws.Rest #[ι, σ, dec, L, st, hidE]
        else optApp ``Ws.At #[ι, σ, L, st]
      if sameRest && (← withNewMCtxDepth (withReducible (isDefEq atomOut cleanA))) then
        let hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, newH, s]
        let eqU ← if isRest then
            optApp ``Ws.unfocusRest1 #[ι, σ, dec, L, s, s, hidE, tHit, hMem, hNin?.get!, hAgr]
          else optApp ``Ws.unfocus1 #[ι, σ, dec, L, s, s, tHit, hMem, hAgr]
        return some (← mkResPred s, ← mkImp (← liftM (eqA?.mapM mkEqSymm)) none eqU, #[])
      if L.isAppOfArity ``SetLens.toStateLens 3 then
        let sl := L.getArg! 2
        let some (vVal, eqOut) ← matchSliceAtomForTag sl tHit atomOut | return none
        -- If `sl.get sRest tHit` already equals `vVal` (read-only outer tag in a multi-slice
        -- call), repack directly to `sRest` without emitting a redundant `.set`.
        let getRest ← optApp ``SetLens.get #[ι, σ, sl, sRest, tHit]
        let (vSimp, hGet?) ← simpSetGetLoop getRest
        if ← withNewMCtxDepth (withDefault (isDefEq vSimp vVal)) then
          let hTail? ← if vSimp == vVal then pure none else pure (some (← mkHintEq vSimp vVal))
          let hEqVal? ← FC.pSymm (← FC.pTrans hGet? hTail?)
          let eqPred? ← hEqVal?.mapM fun hv => do
            mkCongrArg (← optApp ``SetLens.pred #[ι, σ, sl, tHit]) hv
          let eqAtom ← FC.pGet (← FC.pTrans (some eqOut) eqPred?) atomOut
          let hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, newH, sRest]
          let eqU ← if isRest then
              optApp ``Ws.unfocusRest1
                #[ι, σ, dec, L, sRest, sRest, hidE, tHit, hMem, hNin?.get!, hAgr]
            else optApp ``Ws.unfocus1 #[ι, σ, dec, L, sRest, sRest, tHit, hMem, hAgr]
          return some (← mkResPred sRest, ← mkImp (some eqAtom) restOutEq? eqU, #[])
        let some hMemSl ← proveLocalOrDecide? (← mkAppM ``Membership.mem
            #[← optApp ``SetLens.tags #[ι, σ, sl], tHit]) | return none
        let sRaw ← optApp ``SetLens.set #[ι, σ, sl, sRest, tHit, vVal]
        let s' ← reduceSetLensSetExpr sRaw
        let eqU0 ← if isRest then (optApp ``SetLens.unfocusRest1_set
            #[ι, σ, dec, sl, sRest, hidE, tHit, hMemSl, hNin?.get!, vVal])
          else optApp ``SetLens.unfocus1_set #[ι, σ, dec, sl, sRest, tHit, hMemSl, vVal]
        let (res, eqU) ← if s' == sRaw then pure (← mkResPred sRaw, eqU0) else
          let (r0, r1) := (← mkResPred sRaw, ← mkResPred s')
          pure (r1, ← mkEqTrans eqU0 (← mkHintEq r0 r1))
        return some (res, ← mkImp (some eqOut) restOutEq? eqU, #[])
      if !sameRest && (← withNewMCtxDepth (withReducible (isDefEq atomOut cleanA))) then
        let stRest ← optApp ``StateLens.atom #[ι, σ, L, tHit, sRest]
        if ← withNewMCtxDepth (withDefault (isDefEq cleanA stRest)) then
          let eqL ← mkHintEq atomOut stRest
          let hAgr ← optApp ``Ws.AgreeOutside.refl #[ι, σ, dec, L, newH, sRest]
          let eqU ← if isRest then
              optApp ``Ws.unfocusRest1
                #[ι, σ, dec, L, sRest, sRest, hidE, tHit, hMem, hNin?.get!, hAgr]
            else optApp ``Ws.unfocus1 #[ι, σ, dec, L, sRest, sRest, tHit, hMem, hAgr]
          return some (← mkResPred sRest, ← mkImp (some eqL) restOutEq? eqU, #[])
      return none
public def wsRestProcImpl : FC.FrameProc := carveWsSlice true
public def wsAtFrameProcImpl : FC.FrameProc := carveWsSlice false
private def proveSetLensAtEq? (ι σ L sSrc sTgt : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if ← withNewMCtxDepth (withDefault (isDefEq sSrc sTgt)) then
    let lhs ← optApp ``Ws.At #[ι, σ, L, sSrc]
    let rhs ← optApp ``Ws.At #[ι, σ, L, sTgt]
    return some (← mkHintEq lhs rhs)
  unless L.isAppOfArity ``SetLens.toStateLens 3 do return none
  let sl := L.getArg! 2
  let tagsE ← optApp ``SetLens.tags #[ι, σ, sl]
  let some allTags ← evalListExpr? tagsE 64 | return none
  let mut tagEqs : Array Lean.Expr := #[]
  for t in allTags do
    let gSrc ← optApp ``SetLens.get #[ι, σ, sl, sSrc, t]
    let gTgt ← optApp ``SetLens.get #[ι, σ, sl, sTgt, t]
    let (vSrc, hSrc?) ← simpSetGetLoop gSrc
    let (vTgt, hTgt?) ← simpSetGetLoop gTgt
    unless ← withNewMCtxDepth (withDefault (isDefEq vSrc vTgt)) do return none
    let hMid? ← if vSrc == vTgt then pure none else pure (some (← mkHintEq vSrc vTgt))
    let hFull ← FC.pGet (← FC.pTrans (← FC.pTrans hSrc? hMid?) (← FC.pSymm hTgt?)) gSrc
    tagEqs := tagEqs.push (← mkExpectedTypeHint hFull (← mkEq gSrc gTgt))
  let .succ u ← getLevel ι | return none
  let predLam ← withLocalDeclD `k ι fun k => do
    let lhsK ← optApp ``SetLens.get #[ι, σ, sl, sSrc, k]
    let rhsK ← optApp ``SetLens.get #[ι, σ, sl, sTgt, k]
    mkLambdaFVars #[k] (← mkEq lhsK rhsK)
  let nilE := mkApp (mkConst ``List.nil [u]) ι
  let mut curList := nilE
  let mut curPf ← withLocalDeclD `k ι fun k => do
    let hm ← mkAppM ``Membership.mem #[nilE, k]
    withLocalDeclD `hk hm fun hk => do
      let bodyTy := (predLam.bindingBody!).instantiate1 k
      mkLambdaFVars #[k, hk] (← mkAppOptM ``False.elim #[some bodyTy,
        some (← mkAppM ``List.not_mem_nil #[hk])])
  for revI in [:allTags.size] do
    let i := allTags.size - 1 - revI
    let t := allTags[i]!
    let pairPf ← mkAppM ``And.intro #[tagEqs[i]!, curPf]
    curPf ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.forall_mem_cons
      #[some ι, some predLam, some t, some curList], pairPf]
    curList ← mkAppM ``List.cons #[t, curList]
  let allTy ← withLocalDeclD `k ι fun k => do
    let hm ← mkAppM ``Membership.mem #[tagsE, k]
    mkForallFVars #[k] (← mkArrow hm ((predLam.bindingBody!).instantiate1 k))
  let hAll ← mkExpectedTypeHint curPf allTy
  return some (← optApp ``SetLens.At_congr_get #[ι, σ, sl, sTgt, sSrc, hAll])

public def wsAtTProcImpl : FC.TargetProc := fun inp => do
  let tgt ← instantiateMVars inp.tgt
  let some wsTgt ← FC.withCtx (matchWsExpr? ``Ws.At 4 tgt) | return .noProgress
  let (ι, σ, dec, L, sTgt) ← FC.withCtx (wsAtArgs wsTgt)
  let tagsE ← FC.withCtx (optApp ``StateLens.tags #[ι, σ, L])
  for src0 in inp.srcs do
    let src ← instantiateMVars src0
    if let some wsSrc ← FC.withCtx (matchWsExpr? ``Ws.At 4 src) then
      let L' := wsSrc.getArg! 2; let sSrc := wsSrc.getArg! 3
      if ← FC.withCtx (withNewMCtxDepth (isDefEq L L')) then
        let eqAt? ← FC.withCtx (proveSetLensAtEq? ι σ L sSrc sTgt)
        if let some eqAt := eqAt? then
          let imp ← FC.withCtx do
            let eqS? ← if src == wsSrc then pure none else pure (some (← mkHintEq src wsSrc))
            let eqT? ← if wsTgt == tgt then pure none else pure (some (← mkHintEq wsTgt tgt))
            let eqAll ← FC.pGet (← FC.pTrans (← FC.pTrans eqS? (some eqAt)) eqT?) src
            mkWsCastLam src eqAll
          return .split src imp m!"StateLens At congr"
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
/-! ### 4.6 Call-Boundary `slice_congr` / `ws_congr` & `fcall!` Pure-Goal Closer -/

private def sliceLenNames : Array Name := #[
  ``List.length_set, ``List.length_take, ``List.length_drop,
  ``List.length_append, ``List.length_replicate,
  ``Array.size_set, ``Array.size_setIfInBounds
]

private def slicePass1Names : Array Name := #[
  ``LeanQbe.T.FC.Ext.take_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_lt,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_lt
]

private def slicePass2Names : Array Name := #[
  ``List.take_set_of_le, ``List.drop_set_of_lt, ``List.take_append_of_le_length,
  ``LeanQbe.T.FC.Ext.take_set_of_le, ``LeanQbe.T.FC.Ext.drop_set_of_lt,
  ``LeanQbe.T.FC.Ext.take_append_of_le, ``LeanQbe.T.FC.Ext.drop_append_of_le,
  ``LeanQbe.T.FC.Ext.take_slice_replace_of_le, ``LeanQbe.T.FC.Ext.drop_slice_replace_of_le,
  ``List.length_set, ``List.length_take, ``List.length_drop, ``List.length_append,
  ``List.length_replicate, ``List.length_cons, ``List.length_nil,
  ``List.set_set, ``List.take_take, ``List.drop_drop,
  ``Nat.min_eq_left, ``Nat.min_eq_right,
  ``Array.toList_set, ``Array.toList_setIfInBounds, ``Array.toList_extract,
  ``List.extract_eq_take_drop, ``Array.size_set, ``Array.size_setIfInBounds,
  ``LeanQbe.T.FC.Ext.array_toList_set, ``LeanQbe.T.FC.Ext.array_toList_setIfInBounds,
  ``LeanQbe.T.FC.Ext.array_toList_extract,
  ``LeanQbe.T.FC.Ext.array_size_set_eq, ``LeanQbe.T.FC.Ext.array_size_setIfInBounds_eq,
  ``LeanQbe.T.FC.Ext.array_extract_set_of_le, ``LeanQbe.T.FC.Ext.array_extract_set_of_lt,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_le,
  ``LeanQbe.T.FC.Ext.array_extract_setIfInBounds_of_lt
]

private def setLensSimpNames : Array Name := #[
  ``SetLens.get_set_self, ``SetLens.get_set_ne,
  ``Ws.Store.get_set_self, ``Ws.Store.get_set_ne
]

private def setLensUnfolds : Array Name := #[``SetLens.toStateLens]

private def mkSimpCtxNames (names : Array Name) (unfolds : Array Name := #[]) :
    MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for nm in names do thms ← thms.addConst nm
  for nm in unfolds do thms ← thms.addDeclToUnfold nm
  Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← Meta.getSimpCongrTheorems)

private def proveLocalEqChain? (eqTy lhs rhs : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if ← withNewMCtxDepth (withDefault (isDefEq lhs rhs)) then
    return some (← mkHintEq lhs rhs)
  let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in (← lctxDecls) do
    let ty ← instantiateMVars d.type
    if let some (t, a, b) := ty.consumeMData.eq? then
      if ← withNewMCtxDepth (isDefEq t eqTy) then
        edges := edges.push (a, b, d.toExpr)
        edges := edges.push (b, a, ← mkEqSymm d.toExpr)
  if edges.isEmpty then return none
  let mut visited : Array Lean.Expr := #[lhs]
  let mut queue : Array (Lean.Expr × Option Lean.Expr × Nat) := #[(lhs, none, 0)]
  let mut head : Nat := 0
  while head < queue.size && visited.size < 32 do
    let (cur, pfCur?, depth) := queue[head]!
    head := head + 1
    if depth ≥ 6 then continue
    for (u, v, pfUV) in edges do
      if ← withNewMCtxDepth (withDefault (isDefEq cur u)) then
        let pfStep ← match pfCur? with
          | none => pure pfUV
          | some p => mkEqTrans p pfUV
        if ← withNewMCtxDepth (withDefault (isDefEq v rhs)) then
          return some (← mkExpectedTypeHint pfStep (← mkEq lhs rhs))
        let seen ← visited.anyM fun w => withNewMCtxDepth (withDefault (isDefEq w v))
        if !seen then
          visited := visited.push v
          queue := queue.push (v, some pfStep, depth + 1)
  return none

private def tryOmegaClose (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let some g' ← g.falseOrByContra | return true
    g'.withContext do
      Elab.Tactic.Omega.omega (← getLocalHyps).toList g'
    return true
  catch _ =>
    restoreState saved; return false

private def tryCloseTriv (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try g.refl; return true catch _ => restoreState saved
  try g.assumption; return true catch _ => restoreState saved
  let ok ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if let some (eqTy, l, r) := ty.consumeMData.eq? then
      if let some pf ← proveLocalEqChain? eqTy l r then
        g.assign pf; return true
    return false
  if ok then return true
  restoreState saved; return false

private def tryDischargeSliceProp (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if let some pf ← proveLocalOrDecide? prop then return some pf
  let saved ← saveState
  try
    let m ← mkFreshExprMVar prop
    if ← tryOmegaClose m.mvarId! then
      let pf ← instantiateMVars m
      if !pf.hasExprMVar then return some pf
    let ctx ← mkSimpCtxNames sliceLenNames
    let (res?, _) ← Meta.simpGoal m.mvarId! ctx (simprocs := #[])
    match res? with
    | none =>
      let pf ← instantiateMVars m
      if !pf.hasExprMVar then return some pf
    | some (_, g1) =>
      if ← tryOmegaClose g1 then
        let pf ← instantiateMVars m
        if !pf.hasExprMVar then return some pf
  catch _ => pure ()
  restoreState saved
  return none

private def simpGoalNames (g : MVarId) (names : Array Name) (unfolds : Array Name := #[]) :
    MetaM (Option MVarId) := do
  let ctx ← mkSimpCtxNames names unfolds
  let (res?, _) ← Meta.simpGoal g ctx (simprocs := #[])
    (discharge? := some fun e => tryDischargeSliceProp e)
  return res?.map (·.2)

private def trySliceListSimp (g : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let some g1 ← simpGoalNames g slicePass1Names | return true
    let some g2 ← simpGoalNames g1 slicePass2Names | return true
    if ← tryCloseTriv g2 then return true
    restoreState saved; return false
  catch _ =>
    restoreState saved; return false

private def tryListTakeDropReassemble (g : MVarId) (eqTy xs ys : Lean.Expr) : MetaM Bool := do
  let cands ← g.withContext do
    let mut ks : Array (Lean.Expr × Lean.Expr) := #[]
    for d in (← lctxDecls) do
      let ty ← instantiateMVars d.type
      if let some (_, l, r) := ty.consumeMData.eq? then
        let (lC, rC) := (l.consumeMData, r.consumeMData)
        if lC.isAppOfArity ``List.take 3 && rC.isAppOfArity ``List.take 3 then
          let (kL, aL, kR, aR) := (lC.getArg! 1, lC.getArg! 2, rC.getArg! 1, rC.getArg! 2)
          if ← withNewMCtxDepth (isDefEq kL kR) then
            if (← withNewMCtxDepth (withDefault (isDefEq aL xs))) &&
               (← withNewMCtxDepth (withDefault (isDefEq aR ys))) then
              ks := ks.push (kL, d.toExpr)
            else if (← withNewMCtxDepth (withDefault (isDefEq aL ys))) &&
                    (← withNewMCtxDepth (withDefault (isDefEq aR xs))) then
              ks := ks.push (kL, ← mkEqSymm d.toExpr)
    return ks
  let _ := eqTy
  for (k, hTake) in cands do
    let saved ← saveState
    try
      let mDropId ← g.withContext do
        let mDrop ← mkFreshExprMVar (← mkEq (← mkAppM ``List.drop #[k, xs])
          (← mkAppM ``List.drop #[k, ys]))
        let pf ← mkAppM ``LeanQbe.T.FC.Ext.list_eq_of_take_drop #[k, hTake, mDrop]
        g.assign pf
        return mDrop.mvarId!
      if ← trySliceListSimp mDropId then return true
    catch _ => pure ()
    restoreState saved
    let midCands ← g.withContext do
      let mut ms : Array (Lean.Expr × Lean.Expr) := #[]
      for d in (← lctxDecls) do
        let ty ← instantiateMVars d.type
        if let some (_, l, r) := ty.consumeMData.eq? then
          let (lC, rC) := (l.consumeMData, r.consumeMData)
          if lC.isAppOfArity ``List.take 3 && rC.isAppOfArity ``List.take 3 then
            let (lenL, dL, lenR, dR) := (lC.getArg! 1, (lC.getArg! 2).consumeMData,
              rC.getArg! 1, (rC.getArg! 2).consumeMData)
            if dL.isAppOfArity ``List.drop 3 && dR.isAppOfArity ``List.drop 3 then
              if (← withNewMCtxDepth (isDefEq lenL lenR)) &&
                  (← withNewMCtxDepth (isDefEq (dL.getArg! 1) k)) &&
                  (← withNewMCtxDepth (isDefEq (dR.getArg! 1) k)) then
                let (aL, aR) := (dL.getArg! 2, dR.getArg! 2)
                if (← withNewMCtxDepth (withDefault (isDefEq aL xs))) &&
                   (← withNewMCtxDepth (withDefault (isDefEq aR ys))) then
                  ms := ms.push (lenL, d.toExpr)
                else if (← withNewMCtxDepth (withDefault (isDefEq aL ys))) &&
                        (← withNewMCtxDepth (withDefault (isDefEq aR xs))) then
                  ms := ms.push (lenL, ← mkEqSymm d.toExpr)
      return ms
    for (len, hMid) in midCands do
      let saved3 ← saveState
      try
        let mSufId ← g.withContext do
          let idx ← mkAppM ``HAdd.hAdd #[k, len]
          let mSuf ← mkFreshExprMVar (← mkEq (← mkAppM ``List.drop #[idx, xs])
            (← mkAppM ``List.drop #[idx, ys]))
          let pf ← mkAppM ``LeanQbe.T.FC.Ext.list_eq_of_slice_agree #[k, len, hTake, hMid, mSuf]
          g.assign pf
          return mSuf.mvarId!
        if ← trySliceListSimp mSufId then return true
      catch _ => pure ()
      restoreState saved3
  return false

private def tryCloseAtomEqByAgree (g : MVarId) (lhs rhs : Lean.Expr) : MetaM Bool :=
  g.withContext do
    let lC := lhs.consumeMData; let rC := rhs.consumeMData
    unless lC.isAppOfArity ``StateLens.atom 5 && rC.isAppOfArity ``StateLens.atom 5 do
      return false
    let (ι, σ, L, t, s1) := (lC.getArg! 0, lC.getArg! 1, lC.getArg! 2, lC.getArg! 3, lC.getArg! 4)
    let (L', t', s0) := (rC.getArg! 2, rC.getArg! 3, rC.getArg! 4)
    unless (← withNewMCtxDepth (isDefEq L L')) && (← withNewMCtxDepth (isDefEq t t')) do
      return false
    let some dec ← try pure (some (← synthInstance (← mkAppM ``DecidableEq #[ι])))
      catch _ => pure none | return false
    let tagsE ← optApp ``StateLens.tags #[ι, σ, L]
    let some hk ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[tagsE, t]) | return false
    for d in (← lctxDecls) do
      let dty ← withReducible (whnf (← instantiateMVars d.type))
      if dty.isAppOfArity ``Ws.AgreeOutside 7 then
        let (dL, sub, a, b) := (dty.getArg! 3, dty.getArg! 4, dty.getArg! 5, dty.getArg! 6)
        if ← withNewMCtxDepth (isDefEq L dL) then
          if let some hnin ← proveLocalOrDecide?
              (← mkAppM ``Not #[← mkAppM ``Membership.mem #[sub, t]]) then
            if (← withNewMCtxDepth (withDefault (isDefEq a s0))) &&
               (← withNewMCtxDepth (withDefault (isDefEq b s1))) then
              let pf ← optApp ``Ws.AgreeOutside.congr_atom
                #[ι, σ, dec, L, sub, s0, s1, d.toExpr, t, hk, hnin]
              g.assign (← mkExpectedTypeHint pf (← g.getType)); return true
            if (← withNewMCtxDepth (withDefault (isDefEq a s1))) &&
               (← withNewMCtxDepth (withDefault (isDefEq b s0))) then
              let hSym ← optApp ``Ws.AgreeOutside.symm #[ι, σ, dec, L, sub, s1, s0, d.toExpr]
              let pf ← optApp ``Ws.AgreeOutside.congr_atom
                #[ι, σ, dec, L, sub, s0, s1, hSym, t, hk, hnin]
              g.assign (← mkExpectedTypeHint pf (← g.getType)); return true
    return false

private def tryCloseSetLensGoal (g : MVarId) : MetaM (Option MVarId) := do
  let some g1 ← simpGoalNames g setLensSimpNames setLensUnfolds | return none
  if ← tryCloseTriv g1 then return none
  if ← tryOmegaClose g1 then return none
  let ok ← g1.withContext do
    if let some pf ← proveLocalOrDecide? (← instantiateMVars (← g1.getType)) then
      g1.assign pf; return true
    return false
  if ok then return none
  return some g1

private def closeByCasesOnFVar (g : MVarId) (fv : FVarId) : MetaM (List MVarId) := do
  let some g1 ← tryCloseSetLensGoal g | return []
  let saved ← saveState
  try
    let subs ← g1.cases fv
    let mut rem : List MVarId := []
    for sub in subs do
      if let some g' ← tryCloseSetLensGoal sub.mvarId then
        let ctx ← mkSimpCtxNames setLensSimpNames setLensUnfolds
        let fvs ← g'.getNondepPropHyps
        let (res?, _) ← Meta.simpGoal g' ctx (simprocs := #[]) (fvarIdsToSimp := fvs)
          (discharge? := some fun e => tryDischargeSliceProp e)
        if let some (_, g'') := res? then
          unless (← tryCloseTriv g'') || (← tryOmegaClose g'') do
            rem := rem ++ [g'']
    return rem
  catch _ =>
    restoreState saved
    return [g1]

private def tryCloseIntroRefl (g : MVarId) (n : Nat) : MetaM Bool := do
  let saved ← saveState
  try
    let (_, g1) ← g.introN n
    g1.refl
    return true
  catch _ =>
    restoreState saved; return false

private def tryCloseAddrEq (g : MVarId) : MetaM Bool := do
  if ← tryCloseTriv g then return true
  if ← tryOmegaClose g then return true
  let saved ← saveState
  let ok ← g.withContext do
    if let some pf ← proveLocalOrDecide? (← instantiateMVars (← g.getType)) then
      g.assign pf; return true
    return false
  if ok then return true
  restoreState saved; return false

private partial def evalSliceCongrMeta (g : MVarId) : MetaM (List MVarId) := do
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let tyW ← g.withContext do withReducible (whnf ty)
  -- 1. `Ws.AgreeOutside L hid s₀ s₁`
  if tyW.isAppOfArity ``Ws.AgreeOutside 7 then
    let (ι, σ, dec, L, hid) := wsArgs5 tyW
    let (s0, s1) := (tyW.getArg! 5, tyW.getArg! 6)
    let ok ← g.withContext do
      if let some pf ← proveAgreeOutsideMeta? ι σ dec L hid s0 s1 then
        g.assign (← mkExpectedTypeHint pf ty); return true
      return false
    if ok then return []
    let (fvs, g1) ← g.introN 3
    return ← closeByCasesOnFVar g1 fvs[0]!
  -- 2. Equalities (`Ws.Rest`, `Ws.Sub`, `Ws.At`, `array`/`array64`/`bytes`, `List`, `Array`, lens)
  if let some (eqTy, lhs, rhs) := tyW.consumeMData.eq? then
    if ← tryCloseTriv g then return []
    -- 2a. `Ws.Rest` equality
    if let (some lR, some rR) ← g.withContext do
        pure (← matchWsExpr? ``Ws.Rest 6 lhs, ← matchWsExpr? ``Ws.Rest 6 rhs) then
      let (ι, σ, dec, L, s0) := wsArgs5 lR; let hid := lR.getArg! 5
      let (_, _, _, L', s1) := wsArgs5 rR; let hid' := rR.getArg! 5
      let ok ← g.withContext do
        if (← withNewMCtxDepth (isDefEq L L')) &&
            (← withNewMCtxDepth (withReducible (isDefEq hid hid'))) then
          if let some hAgr ← proveAgreeOutsideMeta? ι σ dec L hid s0 s1 then
            let pf ← optApp ``Ws.rest_congr #[ι, σ, dec, L, hid, s0, s1, hAgr]
            g.assign (← mkExpectedTypeHint pf ty); return true
        return false
      if ok then return []
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Ws.rest_congr)
      match gs with
      | [gAgr] => return ← evalSliceCongrMeta gAgr
      | _ => return gs
    -- 2b. `Ws.Sub` equality
    if let (some lS, some rS) ← g.withContext do
        pure (← matchWsExpr? ``Ws.Sub 5 lhs, ← matchWsExpr? ``Ws.Sub 5 rhs) then
      let (ι, σ, L, s1, sub) :=
        (lS.getArg! 0, lS.getArg! 1, lS.getArg! 2, lS.getArg! 3, lS.getArg! 4)
      let (_, _, L', s0, sub') :=
        (rS.getArg! 0, rS.getArg! 1, rS.getArg! 2, rS.getArg! 3, rS.getArg! 4)
      let ok ← g.withContext do
        if (← withNewMCtxDepth (isDefEq L L')) &&
            (← withNewMCtxDepth (withReducible (isDefEq sub sub'))) then
          let some dec ← try pure (some (← synthInstance (← mkAppM ``DecidableEq #[ι])))
            catch _ => pure none | return false
          let tagsE ← optApp ``StateLens.tags #[ι, σ, L]
          if let some hSub ← proveSubset? ι sub tagsE then
            for d in (← lctxDecls) do
              let dty ← withReducible (whnf (← instantiateMVars d.type))
              if dty.isAppOfArity ``Ws.AgreeOutside 7 then
                let (dL, sub2, a, b) := (dty.getArg! 3, dty.getArg! 4, dty.getArg! 5, dty.getArg! 6)
                if ← withNewMCtxDepth (isDefEq L dL) then
                  let ha? ← if (← withNewMCtxDepth (withDefault (isDefEq a s0))) &&
                      (← withNewMCtxDepth (withDefault (isDefEq b s1))) then pure (some d.toExpr)
                    else if (← withNewMCtxDepth (withDefault (isDefEq a s1))) &&
                        (← withNewMCtxDepth (withDefault (isDefEq b s0))) then
                      pure (some (← optApp ``Ws.AgreeOutside.symm
                        #[ι, σ, dec, L, sub2, s1, s0, d.toExpr]))
                    else pure none
                  if let some ha := ha? then
                    let disjTy ← withLocalDeclD `k ι fun k => do
                      let hm ← mkAppM ``Membership.mem #[sub, k]
                      let hnm ← mkAppM ``Not #[← mkAppM ``Membership.mem #[sub2, k]]
                      mkForallFVars #[k] (← mkArrow hm hnm)
                    if let some hDisj ← proveLocalOrDecide? disjTy then
                      let pf ← optApp ``Ws.Sub_congr_of_agreeOutside
                        #[ι, σ, dec, L, sub, sub2, s0, s1, hSub, hDisj, ha]
                      g.assign (← mkExpectedTypeHint pf ty); return true
        return false
      if ok then return []
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Ws.Sub_congr)
      match gs with
      | [gSub] => return ← evalSliceCongrMeta gSub
      | _ => return gs
    -- 2c. `Ws.At` equality
    if let (some _, some _) ← g.withContext do
        pure (← matchWsExpr? ``Ws.At 4 lhs, ← matchWsExpr? ``Ws.At 4 rhs) then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Ws.At_congr)
      match gs with
      | [gAt] => return ← evalSliceCongrMeta gAt
      | _ => return gs
    -- 2d. `StateLens.atom` equality via local `AgreeOutside`
    if ← tryCloseAtomEqByAgree g lhs rhs then return []
    -- 2e. Spatial `array` / `array64` / `bytes` congruence
    let (lC, rC) := (lhs.consumeMData, rhs.consumeMData)
    let spatialThm? : Option Name :=
      if lC.isAppOfArity ``LeanQbe.T.array 3 && rC.isAppOfArity ``LeanQbe.T.array 3 then
        some ``LeanQbe.T.FC.Ext.array_congr_eq
      else if lC.isAppOfArity ``LeanQbe.T.array64 2 && rC.isAppOfArity ``LeanQbe.T.array64 2 then
        some ``LeanQbe.T.FC.Ext.array64_congr_eq
      else if lC.isAppOfArity ``LeanQbe.T.bytes 2 && rC.isAppOfArity ``LeanQbe.T.bytes 2 then
        some ``LeanQbe.T.FC.Ext.bytes_congr_eq
      else none
    if let some thm := spatialThm? then
      let gs ← g.apply (mkConst thm)
      match gs with
      | [gA, gV] =>
        let remA := if ← tryCloseAddrEq gA then [] else [gA]
        return remA ++ (← evalSliceCongrMeta gV)
      | _ => return gs
    -- 2f. `List` / `Array` slice preservation & reassembly
    if ← trySliceListSimp g then return []
    let eqTyC := eqTy.consumeMData
    if eqTyC.isAppOfArity ``Array 1 then
      let sArr ← saveState
      try
        let [gL] ← g.apply (← mkConstWithFreshMVarLevels ``Array.ext') | restoreState sArr
        let rem ← evalSliceCongrMeta gL
        if rem.isEmpty then return []
      catch _ => pure ()
      restoreState sArr
    if eqTyC.isAppOfArity ``List 1 then
      if ← tryListTakeDropReassemble g eqTy lhs rhs then return []
    -- 2g. General `SetLens` / `Store` equality simplification
    match ← tryCloseSetLensGoal g with
    | none => return []
    | some g' => return [g']
  -- 3. Universal `∀ k ∈ sub, ...` / pointwise lens congruence
  if ← tryCloseIntroRefl g 2 then return []
  if ← tryCloseIntroRefl g 3 then return []
  if let .forallE _ _ (.forallE _ memP _ _) _ := tyW then
    if memP.consumeMData.isAppOfArity ``Membership.mem 5 then
      let subE := memP.consumeMData.getArg! 3
      let elems? ← g.withContext (evalListExpr? subE 64)
      if elems?.isSome then
        let sUnroll ← saveState
        try
          let mut todo := g
          let mut leafGoals : Array MVarId := #[]
          for _ in [:64] do
            let t ← todo.withContext do withReducible (whnf (← instantiateMVars (← todo.getType)))
            let .forallE nm α (.forallE _ mp body bi) _ := t | break
            let xs := (← todo.withContext (withDefault (whnf (mp.consumeMData.getArg! 3))))
            if xs.isAppOfArity ``List.nil 1 then
              let (_, g1) ← todo.intro1P
              let (hF, g2) ← g1.intro1P
              let subs ← g2.cases hF
              if subs.isEmpty then todo := ⟨`_none⟩; break
              else leafGoals := leafGoals ++ subs.map (·.mvarId); break
            if xs.isAppOfArity ``List.cons 3 then
              let (a, l) := (xs.getArg! 1, xs.getArg! 2)
              let (gHd, gTl) ← todo.withContext do
                let pLam := Lean.Expr.lam nm α body bi
                let mHd ← mkFreshExprMVar (body.instantiate1 a)
                let tlTy ← withLocalDecl nm bi α fun x => do
                  let memTl ← mkAppM ``Membership.mem #[l, x]
                  mkForallFVars #[x] (← mkArrow memTl (body.instantiate1 x))
                let mTl ← mkFreshExprMVar tlTy
                let hIff ← mkAppOptM ``List.forall_mem_cons #[some α, some pLam, some a, some l]
                let pf ← mkAppM ``Iff.mpr #[hIff, ← mkAppM ``And.intro #[mHd, mTl]]
                todo.assign (← mkExpectedTypeHint pf t)
                return (mHd.mvarId!, mTl.mvarId!)
              leafGoals := leafGoals.push gHd; todo := gTl
            else break
          if todo.name == `_none then
            let mut rem : List MVarId := []
            for lg in leafGoals do
              rem := rem ++ (← evalSliceCongrMeta lg)
            return rem
          restoreState sUnroll
        catch _ => restoreState sUnroll
  let (fvs, g1) ← g.introN 2
  closeByCasesOnFVar g1 fvs[0]!

public def evalSliceCongrImpl : TacticM Unit := focus do
  replaceMainGoal (← evalSliceCongrMeta (← getMainGoal))

public def evalGrindSliceCongrImpl : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let gs ← evalSliceCongrMeta g.mvarId
  Elab.Tactic.Grind.replaceMainGoal (← FC.C0Stepper.childGoals g (← g.mvarId.getDecl).lctx gs)

private def isSliceCongrHead (n : Name) : Bool :=
  n == ``Ws.At || n == ``Ws.Rest || n == ``Ws.Sub || n == ``StateLens.atom ||
  n == ``SetLens.get || n == ``Ws.Store.get ||
  n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 || n == ``LeanQbe.T.bytes ||
  n == ``List.take || n == ``List.drop || n == ``List.set ||
  n == ``Array.extract || n == ``Array.toList ||
  n == ``Array.set || n == ``Array.setIfInBounds

private def isEligibleStateLensGoal (prop : Lean.Expr) : MetaM Bool := do
  let p ← withReducible (whnf prop)
  if p.isAppOfArity ``Ws.AgreeOutside 7 then return true
  if let some (ty, lhs, rhs) := p.consumeMData.eq? then
    let lFn := lhs.consumeMData.getAppFn.constName?
    let rFn := rhs.consumeMData.getAppFn.constName?
    if (lFn.map isSliceCongrHead).getD false || (rFn.map isSliceCongrHead).getD false then
      return true
    if (lFn.map (·.toString.endsWith ".get")).getD false &&
        (rFn.map (·.toString.endsWith ".get")).getD false then
      return true
    let tyC := ty.consumeMData
    if tyC.isAppOfArity ``List 1 || tyC.isAppOfArity ``Array 1 then
      for d in (← lctxDecls) do
        let dty ← instantiateMVars d.type
        if let some (_, dl, _) := dty.consumeMData.eq? then
          let df := dl.consumeMData.getAppFn.constName?
          if df == some ``List.take || df == some ``List.drop || df == some ``Array.extract then
            return true
    return false
  if let .forallE _ _ (.forallE _ memP body _) _ := p then
    if memP.consumeMData.isAppOfArity ``Membership.mem 5 then
      let bodyEq := match body with
        | .forallE _ _ b _ => b
        | b => b
      if let some (_, l, r) := bodyEq.consumeMData.eq? then
        let lFn := l.consumeMData.getAppFn.constName?
        let rFn := r.consumeMData.getAppFn.constName?
        if (lFn.map isSliceCongrHead).getD false || (rFn.map isSliceCongrHead).getD false then
          return true
        if (lFn.map (·.toString.endsWith ".get")).getD false &&
            (rFn.map (·.toString.endsWith ".get")).getD false then
          return true
  return false

private def closeStateLensPureGoalMeta (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprMVar prop
    let gs ← evalSliceCongrMeta m.mvarId!
    if gs.isEmpty then
      let pf ← instantiateMVars m
      unless pf.hasExprMVar do return some pf
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

/-- Call-boundary pure-goal closer registered with `FC.registerFcallPureCloser`.
Discharges `Ws.AgreeOutside`, `Ws.At`/`Ws.Rest`/`Ws.Sub`, pointwise lens congruence,
and `List`/`Array` slice-preservation side-goals automatically inside `fcall!`. -/
public def closeStateLensPureGoalImpl (prop : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  let prop ← FC.withCtx (instantiateMVars prop)
  if prop.hasExprMVar then return none
  unless ← FC.withCtx (isEligibleStateLensGoal prop) do return none
  FC.withCtx (closeStateLensPureGoalMeta prop)

/-! ### 4.7 Pre-Call Auto-Focus & Post-Call Auto-Unfocus Hooks for `fcall` / `fcall!` -/

private def peelSpecOuter (ty0 : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := (← instantiateMVars ty0).cleanupAnnotations.headBeta
  for _ in [:8] do
    let fn := cur.getAppFn
    if cur.isForall || fn.isConstOf ``Exists || fn.isConstOf ``And ||
        fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``LeanQbe.T.wp ||
        fn.isConstOf ``LeanQbe.T.wpRo || fn.isConstOf ``LeanQbe.T.wpRoInd then
      return cur
    if (← FC.spatialView? cur).isSome then
      return cur
    let next := (← withDefault (whnf cur)).cleanupAnnotations.headBeta
    if next == cur then break
    cur := next
  return cur

private partial def collectSpecSpatialAtoms (ty0 : Lean.Expr) (dummyIds : Array FVarId)
    (acc : Array (Lean.Expr × Array Lean.Expr)) :
    MetaM (Array (Lean.Expr × Array Lean.Expr)) := do
  let tyW ← peelSpecOuter ty0
  match_expr tyW with
  | Exists α p =>
    let n := match p with | .lam nm .. => nm | _ => `w
    withLocalDeclD n α fun x =>
      collectSpecSpatialAtoms (mkApp p x).headBeta (dummyIds.push x.fvarId!) acc
  | And a b =>
    let acc1 ← collectSpecSpatialAtoms a dummyIds acc
    collectSpecSpatialAtoms b dummyIds acc1
  | _ =>
    if tyW.isForall then return acc
    let fn := tyW.getAppFn
    if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
        fn.isConstOf ``LeanQbe.T.wpRoInd then
      return acc
    if let some (pred, mem) ← FC.spatialView? tyW then
      if !dummyIds.any (mem.containsFVar ·) then
        return acc.push (mem, splitSepTreeAtoms pred)
    return acc

private def sliceAtomMatchesTarget (dummyIds : Array FVarId) (cleanA tgt0 : Lean.Expr) :
    MetaM Bool := do
  let tgt := (← instantiateMVars tgt0).cleanupAnnotations.headBeta
  if tgt.getAppFn.isMVar || tgt.getAppFn.isFVar then return false
  if let (some sAddr, some tAddr) := (extractTargetAddr? cleanA, extractTargetAddr? tgt) then
    if dummyIds.any (tAddr.containsFVar ·) then return false
    let sameTy ← withNewMCtxDepth (isDefEq (← inferType sAddr) (← inferType tAddr))
    unless sameTy do return false
    if sAddr == tAddr || (← withNewMCtxDepth (isDefEq sAddr tAddr)) then
      return true
    return false
  let some cHead := cleanA.getAppFn.constName? | return false
  if isPrimitiveHeadName cHead || isWsProtectedName cHead then return false
  unless tgt.getAppFn.constName? == some cHead &&
      cleanA.getAppNumArgs == tgt.getAppNumArgs &&
      cleanA.getAppNumArgs ≥ 2 do
    return false
  let ca := cleanA.getAppArgs
  let ta := tgt.getAppArgs
  for k in [:ca.size - 1] do
    if dummyIds.any (ta[k]!.containsFVar ·) then return false
    unless ← withNewMCtxDepth (isDefEq ca[k]! ta[k]!) do return false
  return true

private partial def matchTagsForCallee (tySpec : Lean.Expr) (ι σ L s : Lean.Expr)
    (allTags siblingAtoms : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  let rec walk (ty : Lean.Expr) (dummies : Array FVarId) (picked : Array Lean.Expr) :
      MetaM (Array Lean.Expr) := do
    let tyW ← peelSpecOuter ty
    match_expr tyW with
    | Exists α p =>
      let n := match p with | .lam nm .. => nm | _ => `w
      withLocalDeclD n α fun x => walk (mkApp p x).headBeta (dummies.push x.fvarId!) picked
    | And a b =>
      let p1 ← walk a dummies picked
      walk b dummies p1
    | _ =>
      if tyW.isForall then return picked
      let fn := tyW.getAppFn
      if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
          fn.isConstOf ``LeanQbe.T.wpRoInd then
        return picked
      let some (pred, _) ← FC.spatialView? tyW | return picked
      let tgtAtoms := splitSepTreeAtoms pred
      -- If the callee itself demands `Ws.At L ...`, never pre-focus `Ws.At L`!
      for t in tgtAtoms do
        if let some wsT ← matchWsExpr? ``Ws.At 4 t then
          if ← withNewMCtxDepth (isDefEq L (wsT.getArg! 2)) then
            return #[]
      let mut out := picked
      for tgt in tgtAtoms do
        if tgt.getAppFn.isMVar then continue
        let matchedSib ← siblingAtoms.anyM (sliceAtomMatchesTarget dummies · tgt)
        if matchedSib then continue
        for tag in allTags do
          if out.any (· == tag) then continue
          let stA ← optApp ``StateLens.atom #[ι, σ, L, tag, s]
          let (cleanA, _) ← normFocusedAtomExpr stA
          if ← sliceAtomMatchesTarget dummies cleanA tgt then
            out := out.push tag
            break
      return out
  let raw ← walk tySpec #[] #[]
  if raw.isEmpty then return #[]
  return allTags.filter fun t => raw.any (· == t)

/-- Pre-call hook: automatically focuses `Ws.At` slices demanded by a callee's precondition. -/
public def autoFocusPreCallImpl (gSpec : MVarId) :
    MetaM (MVarId × Array FC.PreFocusToken) := withConfig (fun _ => {}) <| gSpec.withContext do
  let saved ← saveState
  try
    let specTy ← instantiateMVars (← gSpec.getType)
    let prelim ← collectSpecSpatialAtoms specTy #[] #[]
    if prelim.isEmpty then return (gSpec, #[])
    let specMems := prelim.map (·.1)
    let decls ← lctxDecls
    let mut curG := gSpec
    let mut tokens : Array FC.PreFocusToken := #[]
    for d in decls do
      let dTy ← curG.withContext do instantiateMVars d.type
      let some (dPred, dMem) ← curG.withContext (FC.spatialView? dTy) | continue
      let sameMem ← curG.withContext <|
        specMems.anyM fun sm => pure (sm == dMem) <||> withNewMCtxDepth (isDefEq sm dMem)
      unless sameMem do continue
      let dAtoms ← curG.withContext (splitSepTreeAtomsM dPred)
      let mut wsAt? : Option Lean.Expr := none
      let mut siblings : Array Lean.Expr := #[]
      for a in dAtoms do
        if wsAt?.isNone then
          if let some ws ← curG.withContext (matchWsExpr? ``Ws.At 4 a) then
            wsAt? := some ws
            continue
        siblings := siblings.push a
      let some wsAt := wsAt? | continue
      let res? ← curG.withContext do
        let (ι, σ, dec, L, s) ← wsAtArgs wsAt
        let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
        let tagsList ← match sl? with
          | some sl => optApp ``SetLens.tags #[ι, σ, sl]
          | none => optApp ``StateLens.tags #[ι, σ, L]
        let some allTags ← evalListExpr? tagsList 64 | return none
        let tags ← matchTagsForCallee specTy ι σ L s allTags siblings
        if tags.isEmpty then return none
        let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
        let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsList tags memPfs nePfs
        let (newRhs, curPf) ← normFocusPrefix eqFocus tags.size
        let isThisWs := fun e => do
          let some w ← matchWsExpr? ``Ws.At 4 e | return false
          withNewMCtxDepth (isDefEq L (w.getArg! 2))
        let buildRepl := fun atomExpr => do
          let (_, wsEq?) ← alignWsExpr ``Ws.At 4 atomExpr
          return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
        let some (pred', eqPred) ← replaceInSepTree dPred isThisWs buildRepl | return none
        let some curDecl := (← getLCtx).find? d.fvarId | return none
        let pf ← mkEqMP (← mkCongrFun eqPred dMem) curDecl.toExpr
        return some (L, tags, mkApp pred' dMem, pf)
      if let some (L, tags, newTy, newPf) := res? then
        let (nextG, newFv) ← replaceHypHideOld curG d.fvarId d.userName newTy newPf
        curG := nextG
        tokens := tokens.push {
          oldFVarId := d.fvarId, newFVarId := newFv,
          hypName := d.userName, wsLens := L, tags
        }
    return (curG, tokens)
  catch _ =>
    restoreState saved
    return (gSpec, #[])

/-- Post-call hook: automatically folds focused `Ws.Rest` slices back into `Ws.At` on return. -/
public def autoUnfocusPostCallImpl (mvarId : MVarId) (parent : LocalContext)
    (tokens : Array FC.PreFocusToken) : MetaM MVarId := do
  if tokens.isEmpty then return mvarId
  let mut cur := mvarId
  -- 1) First unfocus any post-call `Ws.Rest` spatial hypothesis on the active goal memory
  let tgt ← cur.withContext (instantiateMVars (← cur.getType))
  for d in (← cur.withContext lctxDecls) do
    if parent.contains d.fvarId then continue
    let activeRest ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type) | return false
      let m0 := mem.consumeMData
      if m0.isFVar && !tgt.containsFVar m0.fvarId! then return false
      treeContainsWs true pred
    unless activeRest do continue
    let saved ← saveState
    try
      let gs ← Term.TermElabM.run' <| Tactic.run cur do
        replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) none none (some d)]
      if let [nextMVar] := gs then
        cur := nextMVar
    catch _ =>
      restoreState saved
  -- 2) Hide any leftover pre-call `Ws.Rest` hypotheses on stale memories (without `clear`, so
  --    subsequent `FVarId`s and parent `extends_` are never disturbed)
  let tgt2 ← cur.withContext (instantiateMVars (← cur.getType))
  let mut staleIds : Array FVarId := #[]
  for d in (← cur.withContext lctxDecls) do
    if parent.contains d.fvarId then continue
    let isStaleRest ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type) | return false
      let m0 := mem.consumeMData
      if !(m0.isFVar && !tgt2.containsFVar m0.fvarId!) then return false
      treeContainsWs true pred
    if isStaleRest then
      staleIds := staleIds.push d.fvarId
  if !staleIds.isEmpty then
    cur ← cur.withContext do
      let dCur ← cur.getDecl
      let lctx' := staleIds.foldl (fun lc fid =>
        if lc.contains fid then lc.setKind fid .implDetail else lc) dCur.lctx
      let mClean ← mkFreshExprMVarAt lctx' dCur.localInstances dCur.type
        .syntheticOpaque dCur.userName
      cur.assign mClean
      return mClean.mvarId!
  return cur

/-! ### 4.8 On-Demand `fsteps` Workspace Focus/Unfocus & `floop_inv` Pre-Focus Hooks -/

private def hasOpenedLens (openedWs : Array FC.StepWsFocusToken) (L : Lean.Expr) :
    MetaM Bool :=
  openedWs.anyM fun tok => pure (tok.wsLens == L) <||> withNewMCtxDepth (isDefEq tok.wsLens L)

private def resolveScanArg (bvarEnv : Array (Option Lean.Expr)) (a0 : Lean.Expr) :
    Option Lean.Expr :=
  let a := a0.consumeMData
  let v :=
    if a.isAppOfArity ``LeanQbe.T.Arg.var 3 || a.isAppOfArity ``LeanQbe.T.Arg.imm 3 then
      a.appArg!.consumeMData
    else a
  let lookupBVar (idx : Nat) : Option Lean.Expr :=
    if idx < bvarEnv.size then bvarEnv[bvarEnv.size - 1 - idx]! else none
  match v with
  | .bvar idx => lookupBVar idx
  | .proj ``Prod 0 (.bvar idx) => lookupBVar idx
  | _ =>
    if v.isAppOfArity ``Prod.fst 3 then
      match v.appArg!.consumeMData with
      | .bvar idx => lookupBVar idx
      | _ => if !v.hasLooseBVars then some v else none
    else if !v.hasLooseBVars then some v else none

private def scanLetAddrBase (bvarEnv : Array (Option Lean.Expr)) (op0 : Lean.Expr) :
    Option Lean.Expr :=
  let op := op0.consumeMData
  let pair? : Option (Lean.Expr × Lean.Expr) :=
    if op.isAppOfArity ``LeanQbe.T.Op.mk 5 then
      let code := (op.getArg! 3).consumeMData
      let args := (op.getArg! 4).consumeMData
      if code.isAppOfArity ``LeanQbe.T.OpCode.add 1 then
        if args.isAppOfArity ``Prod.mk 4 then
          let a1 := args.getArg! 2
          let rest := (args.getArg! 3).consumeMData
          if rest.isAppOfArity ``Prod.mk 4 then some (a1, rest.getArg! 2) else none
        else none
      else none
    else if op.isAppOfArity ``LeanQbe.T.op2 7 then
      let code := (op.getArg! 4).consumeMData
      if code.isAppOfArity ``LeanQbe.T.OpCode.add 1 then
        some (op.getArg! 5, op.getArg! 6)
      else none
    else none
  match pair? with
  | some (a1, a2) =>
    match resolveScanArg bvarEnv a1 with
    | some e1 => some e1
    | none => resolveScanArg bvarEnv a2
  | none => none

/-- Scan ahead along the straight-line continuation of a C0 `Expr` (stopping at branches, calls,
jumps, returns, or groups) to collect upcoming memory access base addresses `(addr, isStore)`
so `preStepWsFocusImpl` can focus 2–3 tags of `Ws.At` in a single `SetLens.focus2`/`focus3` step
with zero intermediate `Ws.Rest` chains. -/
private partial def scanStraightLineMemAddrs (e0 : Lean.Expr) (maxOps : Nat := 24) :
    Array (Lean.Expr × Bool) :=
  go e0 #[] #[] maxOps
where
  go (cur : Lean.Expr) (env : Array (Option Lean.Expr)) (acc : Array (Lean.Expr × Bool))
      (fuel : Nat) : Array (Lean.Expr × Bool) :=
    if fuel == 0 || acc.size ≥ 6 then acc else
    let e := cur.consumeMData
    if e.isAppOfArity ``LeanQbe.T.Expr.load 6 then
      let acc' := match resolveScanArg env (e.getArg! 4) with
        | some a => acc.push (a, false)
        | none => acc
      match (e.getArg! 5).consumeMData with
      | .lam _ _ body _ => go body (env.push none) acc' (fuel - 1)
      | _ => acc'
    else if e.isAppOfArity ``LeanQbe.T.Expr.store 7 then
      let acc' := match resolveScanArg env (e.getArg! 5) with
        | some a => acc.push (a, true)
        | none => acc
      go (e.getArg! 6) env acc' (fuel - 1)
    else if e.isAppOfArity ``LeanQbe.T.Expr.let_ 6 then
      let base? := scanLetAddrBase env (e.getArg! 4)
      match (e.getArg! 5).consumeMData with
      | .lam _ _ body _ => go body (env.push base?) acc (fuel - 1)
      | _ => acc
    else if e.isAppOfArity ``LeanQbe.T.Expr.roAddr 5 ||
        e.isAppOfArity ``LeanQbe.T.Expr.fnAddr 5 then
      match (e.getArg! 4).consumeMData with
      | .lam _ _ body _ => go body (env.push none) acc (fuel - 1)
      | _ => acc
    else acc

private def isPureArithGoal (tgt0 : Lean.Expr) : Bool :=
  let tgt := tgt0.consumeMData
  let fn := tgt.getAppFn
  match fn with
  | .const nm _ =>
    nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
    nm == ``Nat.lt || nm == ``Nat.le
  | _ => false

/-- Pre-step hook for `fsteps` (`.load`/`.store`): if `addr` is not already owned by a top-level
exposed atom in the active spatial hyp on `mem`, and uniquely targets a slot inside a `Ws.At`
(or a `Ws.Rest` previously opened by `fsteps`), focuses that slot — plus up to 2 additional
straight-line tags of the same `Ws.At` in a single batch `focus2`/`focus3` step — in-place
(hiding the old hyp via `.implDetail` to keep the Grind E-graph intact!). -/
public def preStepWsFocusImpl (g : Meta.Grind.Goal) (mem addr0 : Lean.Expr) (isStore : Bool)
    (openedWs : Array FC.StepWsFocusToken) :
    MetaM (Option (MVarId × Array FC.StepWsFocusToken)) := g.mvarId.withContext do
  let saved ← saveState
  try
    let decls ← lctxDecls
    let mut activeHyp? : Option (LocalDecl × Lean.Expr × Lean.Expr) := none
    for d in decls do
      let dTy ← instantiateMVars d.type
      if dTy.isAppOf ``LeanQbe.T.FC.contains then continue
      let some (dPred, dMem) ← FC.spatialView? dTy | continue
      unless dMem == mem || (← withNewMCtxDepth (isDefEq dMem mem)) do continue
      let atoms ← splitSepTreeAtomsM dPred
      let hasWs ← atoms.anyM fun a => do
        if (← matchWsExpr? ``Ws.At 4 a).isSome then return true
        if let some wr ← matchWsExpr? ``Ws.Rest 6 a then
          return ← hasOpenedLens openedWs (wr.getArg! 3)
        return false
      if hasWs then
        activeHyp? := some (d, dPred, dMem)
        break
    let some (d, dPred, dMem) := activeHyp? | return none
    let addr ← expandLocalAddrOnce (← instantiateMVars addr0)
    let tgtPrefixes := peelAddrAddPrefixes addr
    let tgtConst? := addrConstOff? addr
    let eqCheck (a b : Lean.Expr) : MetaM Bool := do
      if a == b then return true
      withNewMCtxDepth (withReducible (isDefEq a b))
    let atoms ← splitSepTreeAtomsM dPred
    -- Score exposed non-Ws atoms first so we never focus when the target slice is already exposed.
    let mut exposedAddrs : Array Lean.Expr := #[]
    let mut bestExposed? : Option (Nat × Nat) := none
    for a in atoms do
      if (← matchWsExpr? ``Ws.At 4 a).isSome || (← matchWsExpr? ``Ws.Rest 6 a).isSome then continue
      let some sAddr0 := extractTargetAddr? a | continue
      let sAddr ← expandLocalAddrOnce sAddr0
      exposedAddrs := exposedAddrs.push sAddr
      if let some sc ← scoreAddrMatch eqCheck sAddr addr tgtPrefixes tgtConst? then
        bestExposed? := match bestExposed? with
          | none => some sc
          | some bs => some (if scoreGt sc bs then sc else bs)
    -- Now score every eligible hidden tag in `Ws.At` or already-opened `Ws.Rest`.
    let mut bestWsScore? : Option (Nat × Nat) := none
    let mut wsCands : Array (Bool × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr × Array (Lean.Expr × Lean.Expr)) := #[]
    for a in atoms do
      let wsInfo? ←
        if let some wAt ← matchWsExpr? ``Ws.At 4 a then
          let (ι, σ, dec, L, s) ← wsAtArgs wAt
          let hidE := mkApp (mkConst ``List.nil [.zero]) ι
          pure (some (false, ι, σ, dec, L, s, #[], hidE))
        else if let some wRest ← matchWsExpr? ``Ws.Rest 6 a then
          let (ι, σ, dec, L, s) := wsArgs5 wRest
          if ← hasOpenedLens openedWs L then
            let hidE := wRest.getArg! 5
            match ← evalListExpr? hidE 64 with
            | some hid => pure (some (true, ι, σ, dec, L, s, hid, hidE))
            | none => pure none
          else pure none
        else pure none
      let some (isRest, ι, σ, dec, L, s, hid, hidE) := wsInfo? | continue
      if isStore && !L.isAppOfArity ``SetLens.toStateLens 3 then continue
      let tagsE ← optApp ``StateLens.tags #[ι, σ, L]
      let some allTags ← evalListExpr? tagsE 64 | continue
      let mut tagAddrs : Array (Lean.Expr × Lean.Expr) := #[]
      for t in allTags do
        if isRest && (← hid.anyM (withNewMCtxDepth <| isDefEq · t)) then continue
        let stA ← optApp ``StateLens.atom #[ι, σ, L, t, s]
        let (cleanA, _) ← normFocusedAtomExpr stA
        let some sAddr0 := extractTargetAddr? cleanA | continue
        let sAddr ← expandLocalAddrOnce sAddr0
        tagAddrs := tagAddrs.push (t, sAddr)
      for (t, sAddr) in tagAddrs do
        let sameTy ← withNewMCtxDepth (isDefEq (← inferType sAddr) (← inferType addr))
        unless sameTy do continue
        if let some sc ← scoreAddrMatch eqCheck sAddr addr tgtPrefixes tgtConst? then
          match bestWsScore? with
          | none =>
            bestWsScore? := some sc
            wsCands := #[(isRest, ι, σ, dec, L, s, hidE, tagsE, t, tagAddrs)]
          | some bs =>
            if scoreGt sc bs then
              bestWsScore? := some sc
              wsCands := #[(isRest, ι, σ, dec, L, s, hidE, tagsE, t, tagAddrs)]
            else if sc == bs then
              wsCands := wsCands.push (isRest, ι, σ, dec, L, s, hidE, tagsE, t, tagAddrs)
    let some wsSc := bestWsScore? | return none
    if let some expSc := bestExposed? then
      unless scoreGt wsSc expSc do return none
    let #[(isRest, ι, σ, dec, L, s, hidE, tagsE, tHit, tagAddrs)] := wsCands | return none
    let (newRhs, curPf) ←
      if isRest then
        let some hMem ← proveLocalOrDecide? (← mkAppM ``Membership.mem #[tagsE, tHit]) | return none
        let some hNin ← proveLocalOrDecide?
            (← mkAppM ``Not #[← mkAppM ``Membership.mem #[hidE, tHit]]) | return none
        normFocusPrefix (← optApp ``Ws.focusRest1 #[ι, σ, dec, L, s, hidE, tHit, hMem, hNin]) 1
      else
        -- Batch-focus up to 3 tags accessed in the current straight-line C0 basic block
        -- so we emit one `SetLens.focus2`/`focus3` instead of sequential `focus1` + `focusRest1`.
        let mut batchTags : Array Lean.Expr := #[tHit]
        let isSetLens := L.isAppOfArity ``SetLens.toStateLens 3
        let headExpr? ← do
          if let some (_, e) ← FC.C0Stepper.wpHead? g.mvarId then pure (some e)
          else pure none
        if let some headE := headExpr? then
          let lookahead := scanStraightLineMemAddrs headE
          for (laAddr0, laIsStore) in lookahead do
            if batchTags.size ≥ 3 then break
            if laIsStore && !isSetLens then continue
            let laAddr ← expandLocalAddrOnce (← instantiateMVars laAddr0)
            let laPrefixes := peelAddrAddPrefixes laAddr
            let laConst? := addrConstOff? laAddr
            let mut laBestExp? : Option (Nat × Nat) := none
            for ea in exposedAddrs do
              if let some sc ← scoreAddrMatch eqCheck ea laAddr laPrefixes laConst? then
                laBestExp? := match laBestExp? with
                  | none => some sc
                  | some bs => some (if scoreGt sc bs then sc else bs)
            let mut laBestWs? : Option (Nat × Nat) := none
            let mut laHits : Array Lean.Expr := #[]
            for (t, sAddr) in tagAddrs do
              let sameTy ← withNewMCtxDepth (isDefEq (← inferType sAddr) (← inferType laAddr))
              unless sameTy do continue
              if let some sc ← scoreAddrMatch eqCheck sAddr laAddr laPrefixes laConst? then
                match laBestWs? with
                | none => laBestWs? := some sc; laHits := #[t]
                | some bs =>
                  if scoreGt sc bs then laBestWs? := some sc; laHits := #[t]
                  else if sc == bs then laHits := laHits.push t
            if let (some wsc, #[tExtra]) := (laBestWs?, laHits) then
              let beatsExp := match laBestExp? with
                | none => true
                | some esc => scoreGt wsc esc
              if beatsExp && !batchTags.any (· == tExtra) then
                batchTags := batchTags.push tExtra
        let (memPfs, nePfs) ← tagMemNeProofs tagsE batchTags
        let sl? := if isSetLens then some (L.getArg! 2) else none
        let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsE batchTags memPfs nePfs
        normFocusPrefix eqFocus batchTags.size
    let isThisWs (e : Lean.Expr) : MetaM Bool := do
      let some w ← matchWsExpr? (if isRest then ``Ws.Rest else ``Ws.At) (if isRest then 6 else 4) e
        | return false
      let wL := if isRest then w.getArg! 3 else w.getArg! 2
      withNewMCtxDepth (isDefEq L wL)
    let buildRepl (atomExpr : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
      let (_, wsEq?) ← alignWsExpr (if isRest then ``Ws.Rest else ``Ws.At)
        (if isRest then 6 else 4) atomExpr
      return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
    let some (pred', eqPred) ← replaceInSepTree dPred isThisWs buildRepl | return none
    let pf ← mkEqMP (← mkCongrFun eqPred dMem) d.toExpr
    let (mNew, _) ← replaceHypHideOld g.mvarId d.fvarId d.userName (mkApp pred' dMem) pf
    let openedWs' ← if ← hasOpenedLens openedWs L then pure openedWs
      else pure (openedWs.push { wsLens := L })
    return some (mNew, openedWs')
  catch _ =>
    restoreState saved
    return none

/-- Post-step hook for `fsteps`: folds every active `Ws.Rest` whose lens is in `openedWs` back
into `Ws.At` (hiding the old hyp via `.implDetail` to keep the Grind E-graph intact!). -/
public def postStepWsUnfocusImpl (mvarId : MVarId) (openedWs : Array FC.StepWsFocusToken) :
    MetaM MVarId := do
  if openedWs.isEmpty then return mvarId
  let mut cur := mvarId
  let tgt ← cur.withContext (instantiateMVars (← cur.getType))
  let tgtMem? ← cur.withContext do
    if let some (args, _) ← FC.C0Stepper.wpHead? cur then return some args[5]!
    if let some (_, m) ← FC.spatialView? tgt then return some m
    return none
  -- Never emit dead `Ws.At` unfocus proofs on pure arithmetic side goals (e.g. loop measure goals).
  if tgtMem?.isNone && isPureArithGoal tgt then
    return mvarId
  for d in (← cur.withContext lctxDecls) do
    let matchingRest ← cur.withContext do
      let some (pred, mem) ← FC.spatialView? (← instantiateMVars d.type) | return false
      if let some tm := tgtMem? then
        unless mem == tm || (← withNewMCtxDepth (isDefEq mem tm)) do return false
      else
        let m0 := mem.consumeMData
        if m0.isFVar && tgt.containsFVar m0.fvarId! then pure ()
        else
          -- Pure side goal (no memory in target): only unfocus if `mem` is the newest memory
          -- (skip stale pre-store memories if a newer `Ws.Rest` exists).
          let hasNewer ← (← lctxDecls).anyM fun d2 => do
            if d2.index ≤ d.index then return false
            let some (p2, m2) ← FC.spatialView? (← instantiateMVars d2.type) | return false
            if m2 == mem then return false
            let a2 ← splitSepTreeAtomsM p2
            a2.anyM fun a => do
              if let some wr ← matchWsExpr? ``Ws.Rest 6 a then
                hasOpenedLens openedWs (wr.getArg! 3)
              else return false
          if hasNewer then return false
      let atoms ← splitSepTreeAtomsM pred
      atoms.anyM fun a => do
        if let some wr ← matchWsExpr? ``Ws.Rest 6 a then
          hasOpenedLens openedWs (wr.getArg! 3)
        else return false
    unless matchingRest do continue
    let saved ← saveState
    try
      let gs ← Term.TermElabM.run' <| Tactic.run cur do
        replaceMainGoal [← runUnfocusSliceCore (← getMainGoal) none none (some d) (hideOld := true)]
      if let [nextMVar] := gs then
        cur := nextMVar
    catch e =>
      trace[fstep] "postStepWsUnfocus failed on `{d.userName}`: {e.toMessageData}"
      restoreState saved
  return cur

/-- Pre-focus hook for `floop_inv` / `fjoin` auto-framing: when a loop invariant mentions specific
slices that live inside a `Ws.At` of `hypFid`, focuses exactly those slices so `floop_inv` can
automatically frame `Ws.Rest ⋆ otherAtoms` across the loop! -/
public def focusWsForInvImpl (mvarId : MVarId) (hypFid : FVarId) (invAtoms : Array Lean.Expr)
    (boundFVars : Array FVarId) : MetaM (Option (MVarId × FVarId)) := mvarId.withContext do
  let saved ← saveState
  try
    let some d := (← getLCtx).find? hypFid | return none
    let some (dPred, dMem) ← FC.spatialView? (← instantiateMVars d.type) | return none
    let dAtoms ← splitSepTreeAtomsM dPred
    let mut wsAt? : Option Lean.Expr := none
    let mut siblings : Array Lean.Expr := #[]
    for a in dAtoms do
      if wsAt?.isNone then
        if let some ws ← matchWsExpr? ``Ws.At 4 a then
          wsAt? := some ws
          continue
      siblings := siblings.push a
    let some wsAt := wsAt? | return none
    let (ι, σ, dec, L, s) ← wsAtArgs wsAt
    let sl? := if L.isAppOfArity ``SetLens.toStateLens 3 then some (L.getArg! 2) else none
    let tagsList ← match sl? with
      | some sl => optApp ``SetLens.tags #[ι, σ, sl]
      | none => optApp ``StateLens.tags #[ι, σ, L]
    let some allTags ← evalListExpr? tagsList 64 | return none
    -- If `invAtoms` already mentions `Ws.At L ...`, do not focus `Ws.At L`!
    for ia in invAtoms do
      if let some w ← matchWsExpr? ``Ws.At 4 ia then
        if ← withNewMCtxDepth (isDefEq L (w.getArg! 2)) then
          return none
    let mut picked : Array Lean.Expr := #[]
    for ia in invAtoms do
      let matchedSib ← siblings.anyM (sliceAtomMatchesTarget boundFVars · ia)
      if matchedSib then continue
      let mut hits : Array Lean.Expr := #[]
      for tag in allTags do
        let stA ← optApp ``StateLens.atom #[ι, σ, L, tag, s]
        let (cleanA, _) ← normFocusedAtomExpr stA
        if ← sliceAtomMatchesTarget boundFVars cleanA ia then
          hits := hits.push tag
      let #[winTag] := hits | return none
      unless picked.any (· == winTag) do
        picked := picked.push winTag
    if picked.isEmpty then return none
    let tags := allTags.filter fun t => picked.any (· == t)
    let (memPfs, nePfs) ← tagMemNeProofs tagsList tags
    let eqFocus ← mkFocusEqAny ι σ dec L s sl? tagsList tags memPfs nePfs
    let (newRhs, curPf) ← normFocusPrefix eqFocus tags.size
    let isThisWs (e : Lean.Expr) : MetaM Bool := do
      let some w ← matchWsExpr? ``Ws.At 4 e | return false
      withNewMCtxDepth (isDefEq L (w.getArg! 2))
    let buildRepl (atomExpr : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
      let (_, wsEq?) ← alignWsExpr ``Ws.At 4 atomExpr
      return (newRhs, ← FC.pGet (← FC.pTrans wsEq? (some curPf)) atomExpr)
    let some (pred', eqPred) ← replaceInSepTree dPred isThisWs buildRepl | return none
    let pf ← mkEqMP (← mkCongrFun eqPred dMem) d.toExpr
    let (mNew, newFv) ← replaceHypHideOld mvarId d.fvarId d.userName (mkApp pred' dMem) pf
    return some (mNew, newFv)
  catch _ =>
    restoreState saved
    return none

initialize FC.registerPreHeapFocus autoFocusPreCallImpl
initialize FC.registerPostHeapUnfocus autoUnfocusPostCallImpl
initialize FC.registerPreStepWsFocus preStepWsFocusImpl
initialize FC.registerPostStepWsUnfocus postStepWsUnfocusImpl
initialize FC.registerFocusWsForInv focusWsForInvImpl

end
end LeanQbe.T.FC.Ext
