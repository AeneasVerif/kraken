/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.C0StepperLemmas
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Meta.Sym.Simp
public meta import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperRoTactics
public meta import LeanQbe.T.Logic.FrameCalc.C0StepperTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTacticsCore

/-!
# `framecalc` Callee Auto-Framing & `fcall` Tactics (`C0StepperFcallTactics`)

Leaf helper module factored out of `C0StepperTactics` to keep both files well under the 2,500-LOC
ceiling.
-/

set_option autoImplicit false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)

/-! ## Callee auto-framing (`fcall`) -/

private def resolveCalleeHyp (Γ f : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in lctxDecls (← getLCtx) do
    let ty ← instantiateMVars d.type
    let ok ← forallTelescopeReducing ty fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) f))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall: no callee hypothesis for {f} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError "fcall: multiple callee hypotheses for {f} ({names}); pass one with `fcall h`"

/-- Expand temporary `let _fcQ := contLam` inside a continuation goal and clear `_fcQ` so users
see the original `wp` continuation without duplicating `contLam` across `Exists`/`And` intros. -/
private def unfoldFcallQ (cg : MVarId) (qFv : FVarId) (contLam : Expr) : MetaM MVarId := do
  let qVar := Expr.fvar qFv
  let cg1 ← cg.withContext do
    let ty0 ← instantiateMVars (← cg.getType)
    let ty1 := (ty0.replace fun e => if e == qVar then some contLam else none).headBeta
    let ty2 ← Meta.transform ty1 (pre := fun e => do
      if e.isApp && e.getAppFn.isLambda then
        return .visit e.headBeta
      return .continue)
    if ty2 != ty0 then cg.replaceTargetDefEq ty2 else pure cg
  cg1.tryClear qFv

private def stepCallSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    Sym.SymM (MVarId × List MVarId × Expr × FVarId × Expr) := do
  let (Γ, rs, Q, X, m) := match roPsi? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let f := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let cargs := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let hint := callExpr.getArg! 8
  let (vs, hvs, contLam, contTy) ← g.withContext do
    let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
    let vs ← normC0Term valsRaw
    let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
    let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
      let mTy ← inferType m
      withLocalDeclD `m' mTy fun m' => do
        let body := match roPsi? with
          | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m'
          | some (ro, none) =>
            mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, (mkApp k r).headBeta, m']
          | some (ro, some Ψ) =>
            mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, (mkApp k r).headBeta, m']
        mkLambdaFVars #[r, m'] body
    pure (vs, hvs, contLam, ← inferType contLam)
  let gDef ← g.define `_fcQ contTy contLam
  let (qFv, g1) ← gDef.intro1P
  let qVar := Expr.fvar qFv
  g1.withContext do
    let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, qVar, X])
    let pf ← match roPsi? with
      | none =>
        mkAppOptM ``FC.Head.head_wp_call
          #[some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
            some cargs, some vs, some k, some hvs, some mv]
      | some (ro, none) =>
        mkAppOptM `FC.Head.head_wpRo_call
          #[some ro, some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
            some cargs, some vs, some k, some hvs, some mv]
      | some (ro, some Ψ) =>
        mkAppOptM `FC.Head.head_wpRoInd_call
          #[some ro, some Γ, some Ψ, some rs, some Q, some X, some m, some as, some bs, some hint,
            some f, some cargs, some vs, some k, some hvs, some mv]
    g1.assign pf
    let gCall := mv.mvarId!
    let subgoals ← gCall.apply hSpec
    let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
    let some gSpec := subgoals.head? | throwError "fcall: spec lemma left no spec goal"
    return (gSpec, subgoals.tail, qVar, qFv, contLam)

private def resolveTableHyp (Γ tbl : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in lctxDecls (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ok ← withoutModifyingState do
      let (_, _, concl) ← withReducible (forallMetaTelescopeReducing ty)
      let concl ← whnfR concl.consumeMData
      unless concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq (concl.getArg! 0) Γ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 1) tbl))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall_tbl: no table hypothesis for {tbl} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError
      "fcall_tbl: multiple table hypotheses for {tbl} ({names}); pass one with `fcall_tbl h`"

private def stepCallTableSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hTbl : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
  let (Γ, rs, Q, X, m) := match roPsi? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let tbl := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let idx := callExpr.getArg! 6
  let cargs := callExpr.getArg! 7
  let k := callExpr.getArg! 8
  let idxRaw := mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i32) idx
  let vidx ← normC0Term idxRaw
  let hidx ← mkExpectedTypeHint (← mkEqRefl vidx) (← mkEq idxRaw vidx)
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
  let vs ← normC0Term valsRaw
  let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
  let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalDeclD `m' mTy fun m' => do
      let body := match roPsi? with
        | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m'
        | some (ro, none) =>
          mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, (mkApp k r).headBeta, m']
        | some (ro, some Ψ) =>
          mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, (mkApp k r).headBeta, m']
      mkLambdaFVars #[r, m'] body
  let hTblTy ← inferType hTbl
  let (mvars, _, concl) ← withReducible (forallMetaTelescopeReducing hTblTy)
  let concl ← whnfR concl.consumeMData
  unless concl.isAppOfArity ``LeanQbe.T.Env.HasTable 5 do
    throwError "fcall_tbl: hypothesis does not conclude `Env.HasTable`:{indentExpr concl}"
  unless ← isDefEq (concl.getArg! 0) Γ do
    throwError "fcall_tbl: table hypothesis environment does not match goal"
  unless ← isDefEq (concl.getArg! 1) tbl do
    throwError "fcall_tbl: table hypothesis `CallTable` does not match goal"
  unless ← isDefEq (concl.getArg! 2) as do
    throwError "fcall_tbl: table hypothesis argument signature does not match goal"
  unless ← isDefEq (concl.getArg! 3) bs do
    throwError "fcall_tbl: table hypothesis return signature does not match goal"
  let specs ← instantiateMVars (concl.getArg! 4)
  let hTblApp := mkAppN hTbl mvars
  let idxNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) vidx
  let targetsLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``LeanQbe.T.Sym)
    (mkApp (mkConst ``LeanQbe.T.CallTable.targets) tbl)
  let ltTy ← mkAppM ``LT.lt #[idxNat, targetsLen]
  let mvLt ← mkFreshExprSyntheticOpaqueMVar ltTy
  let specTy := (mkAppN specs #[idxNat, vs, m, contLam, X]).headBeta
  let mvSpec ← mkFreshExprSyntheticOpaqueMVar specTy
  let (pf, headC) ← match roPsi? with
    | none =>
      pure (← mkAppOptM ``FC.Head.head_wp_callTable_hasTable
        #[some Γ, some rs, some Q, some X, some m, some as, some bs, some tbl, some specs,
          some idx, some vidx, some cargs, some vs, some k, some hidx, some hvs,
          some hTblApp, some mvLt, some mvSpec],
        mkConst ``LeanQbe.T.wp)
    | some (ro, none) =>
      pure (← mkAppOptM `FC.Head.head_wpRo_callTable_hasTable
        #[some ro, some Γ, some rs, some Q, some X, some m, some as, some bs, some tbl, some specs,
          some idx, some vidx, some cargs, some vs, some k, some hidx, some hvs,
          some hTblApp, some mvLt, some mvSpec],
        mkConst ``LeanQbe.T.wpRo)
    | some (ro, some Ψ) =>
      pure (← mkAppOptM `FC.Head.head_wpRoInd_callTable_hasTable
        #[some ro, some Γ, some Ψ, some rs, some Q, some X, some m, some as, some bs, some tbl,
          some specs, some idx, some vidx, some cargs, some vs, some k, some hidx, some hvs,
          some hTblApp, some mvLt, some mvSpec],
        mkConst ``LeanQbe.T.wpRoInd)
  g.assign pf
  let extraBinders ← mvars.toList.filterMapM fun mv => do
    let id := mv.mvarId!
    return if ← id.isAssigned then none else some id
  return (mvSpec.mvarId!, mvLt.mvarId! :: extraBinders, headC)

private partial def unfoldSpecHead (ty : Expr) : MetaM Expr :=
  withTransparency .default do
    let mut cur := ty.cleanupAnnotations.headBeta
    for _ in [:16] do
      Core.checkSystem "fcall"
      let fn := cur.getAppFn
      if cur.isForall || fn.isConstOf ``Exists || fn.isConstOf ``And ||
          fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``LeanQbe.T.wp ||
          fn.isConstOf ``LeanQbe.T.wpRo || fn.isConstOf ``LeanQbe.T.wpRoInd ||
          fn.isConstOf ``Std.ExtHashMap.sep || fn.isConstOf ``Eq ||
          fn.isConstOf ``LeanQbe.T.bytes || fn.isConstOf ``LeanQbe.T.region ||
          fn.isConstOf ``LeanQbe.T.cell || fn.isConstOf ``LeanQbe.T.cell64 ||
          fn.isConstOf ``LeanQbe.T.array || fn.isConstOf ``LeanQbe.T.array64 then
        break
      if ← FC.isSpatialHyp cur then break
      let curW ← whnfR cur
      if curW != cur then
        cur := curW.cleanupAnnotations.headBeta
        continue
      match ← unfoldDefinition? cur with
      | some next => cur := next.cleanupAnnotations.headBeta
      | none => break
    return cur

private def protectedSpatialHead (env : Environment) (n : Name) : IO Bool := do
  if n == ``Std.ExtHashMap.emp || n == ``Std.ExtHashMap.sep || n == ``Eq ||
      n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
      n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
      n == `LeanQbe.T.array || n == `LeanQbe.T.array64 ||
      n == ``LeanQbe.T.FC.contains ||
      !(FC.frameProcExt.getEntries env n).isEmpty ||
      !(FC.targetProcExt.getEntries env n).isEmpty then
    return true
  return (← FC.protectedSpatialHeadHookRef.get) n

private def etaReduceMemLam (e : Expr) : Expr :=
  match e with
  | .lam _ _ (.app f (.bvar 0)) _ => if !f.hasLooseBVar 0 then f else e
  | _ => e

private partial def isCleanSpatialTree (e : Expr) : MetaM Bool := do
  let e := etaReduceMemLam e.cleanupAnnotations.headBeta
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    return (← isCleanSpatialTree e.appFn!.appArg!) && (← isCleanSpatialTree e.appArg!)
  let fn := e.getAppFn
  if fn.isFVar || fn.isMVar then return true
  let some n := fn.constName? | return false
  if n == ``Std.ExtHashMap.emp || n == ``Eq ||
      n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
      n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
      n == `LeanQbe.T.array || n == `LeanQbe.T.array64 ||
      (← FC.protectedSpatialHeadHookRef.get) n then
    return true
  if e.isLambda || e.isForall then return false
  FC.isHeapPredTy (← inferType e)

private def mkSepEmpSimp? (fn lhs rhs : Expr) : MetaM (Option (Expr × Expr)) := do
  if lhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkAppM ``Std.ExtHashMap.emp_sep #[rhs]
    let pf ← mkExpectedTypeHint pf (← mkEq (mkApp2 fn lhs rhs) rhs)
    return some (rhs, pf)
  if rhs.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    let pf ← mkAppM ``Std.ExtHashMap.sep_emp #[lhs]
    let pf ← mkExpectedTypeHint pf (← mkEq (mkApp2 fn lhs rhs) lhs)
    return some (lhs, pf)
  return none

private partial def normSpatialPred (depth : Nat) (p0 : Expr) : MetaM (Expr × Option Expr) := do
  Core.checkSystem "fcall"
  let p := etaReduceMemLam p0.cleanupAnnotations.headBeta
  if p.getAppFn.isConstOf ``Std.ExtHashMap.sep && p.getAppNumArgs ≥ 2 then
    let fn := p.appFn!.appFn!
    let l := p.appFn!.appArg!
    let r := p.appArg!
    let (l', hl?) ← normSpatialPred depth l
    let (r', hr?) ← normSpatialPred depth r
    let pfLR? ← match hl?, hr? with
      | none, none => pure none
      | some hl, none => pure (some (← mkCongrFun (← mkCongrArg fn hl) r))
      | none, some hr => pure (some (← mkCongrArg (mkApp fn l) hr))
      | some hl, some hr => pure (some (← mkCongr (← mkCongrArg fn hl) hr))
    let pMid := if hl?.isNone && hr?.isNone then p else mkApp2 fn l' r'
    if let some (pSimp, hEmp) ← mkSepEmpSimp? fn l' r' then
      let pf ← FC.pGet (← FC.pTrans pfLR? (some hEmp)) p0
      return (pSimp, some (← mkExpectedTypeHint pf (← mkEq p0 pSimp)))
    match pfLR? with
    | none =>
      if p == p0 then return (p0, none)
      return (p, some (← mkExpectedTypeHint (← mkEqRefl p) (← mkEq p0 p)))
    | some pf =>
      return (pMid, some (← mkExpectedTypeHint pf (← mkEq p0 pMid)))
  if depth == 0 then return (p0, none)
  let env ← getEnv
  let some fnName := p.getAppFn.constName? | return (p0, none)
  if ← protectedSpatialHead env fnName then return (p0, none)
  let rules := (FC.registryExt.getState env).rules
  for rule in rules do
    if rule.kind != .eqn || rule.lhsHead != fnName then continue
    let res? ← withNewMCtxDepth do
      let (pf0, xs, body) ← FC.instRuleMeta rule.declName
      let some (_, lhs, rhs) := body.eq? | return none
      unless ← withReducible (isDefEq lhs p) do return none
      unless ← xs.allM (·.mvarId!.isAssigned) do return none
      let rhs' := etaReduceMemLam (← instantiateMVars rhs).headBeta
      unless ← isCleanSpatialTree rhs' do return none
      return some (rhs', ← instantiateMVars pf0)
    if let some (rhs', eq1) := res? then
      let (rhs'', eq2?) ← normSpatialPred (depth - 1) rhs'
      let pf ← FC.pGet (← FC.pTrans (some eq1) eq2?) p0
      return (rhs'', some (← mkExpectedTypeHint pf (← mkEq p0 rhs'')))
  let some (.defnInfo di) := env.find? fnName | return (p0, none)
  if di.all.length != 1 || (di.value.find? (·.isConstOf fnName)).isSome then return (p0, none)
  unless ← FC.isHeapPredTy (← inferType p) do return (p0, none)
  let some unf ← withDefault (unfoldDefinition? p) | return (p0, none)
  let rhs' := etaReduceMemLam unf.cleanupAnnotations.headBeta
  if rhs' == p then return (p0, none)
  unless ← isCleanSpatialTree rhs' do return (p0, none)
  let eq1 ← mkExpectedTypeHint (← mkEqRefl rhs') (← mkEq p0 rhs')
  let (rhs'', eq2?) ← normSpatialPred (depth - 1) rhs'
  let pf ← FC.pGet (← FC.pTrans (some eq1) eq2?) p0
  return (rhs'', some (← mkExpectedTypeHint pf (← mkEq p0 rhs'')))

private partial def normCallSpecProp (e0 : Expr) : MetaM (Expr × Option Expr) := do
  let e := e0.cleanupAnnotations.headBeta
  let wrap (e' : Expr) (pf : Expr) : MetaM (Expr × Option Expr) := do
    return (e', some (← mkExpectedTypeHint pf (← mkEq e0 e')))
  match_expr e with
  | Exists α p =>
    let pLam ← match p with
      | .lam .. => pure p
      | _ => withLocalDeclD `w α fun x => mkLambdaFVars #[x] (mkApp p x).headBeta
    let .lam n d b bi := pLam | return (e0, none)
    withLocalDecl n bi d fun x => do
      let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
      let some hb := hb? | return (e0, none)
      let p' ← mkLambdaFVars #[x] b'
      let u ← getLevel α
      let e' := mkApp2 (mkConst ``Exists [u]) α p'
      let hAll ← mkLambdaFVars #[x] hb
      let pf ← mkAppOptM ``fc_exists_eq #[some α, some p, some p', some hAll]
      wrap e' pf
  | And a b =>
    let (a', ha?) ← normCallSpecProp a
    let (b', hb?) ← normCallSpecProp b
    if ha?.isNone && hb?.isNone then return (e0, none)
    let e' := mkApp2 (mkConst ``And) a' b'
    let pf ← match ha?, hb? with
      | some ha, none => mkCongrFun (← mkCongrArg (mkConst ``And) ha) b
      | none, some hb => mkCongrArg (mkApp (mkConst ``And) a) hb
      | some ha, some hb => mkCongr (← mkCongrArg (mkConst ``And) ha) hb
      | none, none => unreachable!
    wrap e' pf
  | _ =>
    if e.isAppOfArity ``ite 5 && (e.getArg! 0).isProp then
      let α := e.getArg! 0; let c := e.getArg! 1; let dec := e.getArg! 2
      let t := e.getArg! 3; let f := e.getArg! 4
      let (t', ht?) ← normCallSpecProp t
      let (f', hf?) ← normCallSpecProp f
      if ht?.isNone && hf?.isNone then return (e0, none)
      let e' := mkApp5 e.getAppFn α c dec t' f'
      let ht ← match ht? with | some h => pure h | none => mkEqRefl t
      let hf ← match hf? with | some h => pure h | none => mkEqRefl f
      let pf ← mkAppOptM ``fc_ite_eq #[some α, some c, some dec, some t, some t', some f,
        some f', some ht, some hf]
      return ← wrap e' pf
    if e.isAppOfArity ``dite 5 && (e.getArg! 0).isProp then
      let α := e.getArg! 0; let c := e.getArg! 1; let dec := e.getArg! 2
      let tLam := e.getArg! 3; let fLam := e.getArg! 4
      let (t', ht?) ← withLocalDeclD `hc c fun hc => do
        let (tb', hb?) ← normCallSpecProp (mkApp tLam hc).headBeta
        match hb? with
        | some hb => pure (← mkLambdaFVars #[hc] tb', some (← mkLambdaFVars #[hc] hb))
        | none => pure (tLam, none)
      let (f', hf?) ← withLocalDeclD `hnc (mkNot c) fun hnc => do
        let (fb', hb?) ← normCallSpecProp (mkApp fLam hnc).headBeta
        match hb? with
        | some hb => pure (← mkLambdaFVars #[hnc] fb', some (← mkLambdaFVars #[hnc] hb))
        | none => pure (fLam, none)
      if ht?.isNone && hf?.isNone then return (e0, none)
      let e' := mkApp5 e.getAppFn α c dec t' f'
      let ht ← match ht? with
        | some h => pure h
        | none => withLocalDeclD `hc c fun hc => do
          mkLambdaFVars #[hc] (← mkEqRefl (mkApp tLam hc))
      let hf ← match hf? with
        | some h => pure h
        | none => withLocalDeclD `hnc (mkNot c) fun hnc => do
          mkLambdaFVars #[hnc] (← mkEqRefl (mkApp fLam hnc))
      let pf ← mkAppOptM ``fc_dite_eq #[some α, some c, some dec, some tLam, some t', some fLam,
        some f', some ht, some hf]
      return ← wrap e' pf
    if let .letE n t v b nondep := e then
      return ← withLetDecl n t v (nondep := nondep) fun x => do
        let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
        let some hb := hb? | return (e0, none)
        let e' ← mkLetFVars #[x] b' (usedLetOnly := false)
        let pf ← mkLetFVars #[x] hb (usedLetOnly := false)
        wrap e' pf
    if let .forallE n d b bi := e then
      if e.getAppFn.isConstOf ``LeanQbe.T.wp || e.getAppFn.isConstOf ``LeanQbe.T.wpRo ||
          e.getAppFn.isConstOf ``LeanQbe.T.wpRoInd then
        return (e0, none)
      if b.hasLooseBVar 0 then
        return ← withLocalDecl n bi d fun x => do
          let (b', hb?) ← normCallSpecProp (b.instantiate1 x)
          let some hb := hb? | return (e0, none)
          let bLam0 ← mkLambdaFVars #[x] (b.instantiate1 x)
          let bLam' ← mkLambdaFVars #[x] b'
          let e' ← mkForallFVars #[x] b'
          let hAll ← mkLambdaFVars #[x] hb
          let pf ← mkAppOptM ``fc_forall_eq #[some d, some bLam0, some bLam', some hAll]
          wrap e' pf
      else
        let normDom := d.isAppOfArity ``And 2 || d.isAppOfArity ``Exists 2 ||
          (← FC.isSpatialHyp d)
        let (d', hd?) ← if normDom then normCallSpecProp d else pure (d, none)
        let (b', hb?) ← normCallSpecProp b
        if hd?.isNone && hb?.isNone then return (e0, none)
        let e' := Expr.forallE n d' b' bi
        let hd ← match hd? with | some h => pure h | none => mkEqRefl d
        let hb ← match hb? with | some h => pure h | none => mkEqRefl b
        let pf ← mkAppOptM ``fc_imp_eq #[some d, some d', some b, some b', some hd, some hb]
        return ← wrap e' pf
    if let some (pred, mem) ← FC.spatialView? e then
      let (pred', hP?) ← normSpatialPred 4 pred
      let some hP := hP? | return (e0, none)
      let e' := mkApp pred' mem
      let pf ← mkCongrFun hP mem
      return ← wrap e' pf
    return (e0, none)

private def normCallSpecGoal (gSpec : MVarId) (v2 : Bool := false) : Sym.SymM MVarId :=
    gSpec.withContext do
  let ty0 ← instantiateMVars (← gSpec.getType)
  let ty1 ← unfoldSpecHead ty0
  let dsimpMethods : Sym.DSimp.Methods := {
    pre := Sym.DSimp.zeta >> Sym.DSimp.beta
    post := Sym.DSimp.beta >> Sym.DSimp.zeta >>
      Sym.DSimp.dsimpProj >> Sym.DSimp.dsimpMatch >> normC0Step false
  }
  let shared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty1)
  let ty2 ← Sym.dsimp shared (methods := dsimpMethods)
  let ty3 ← unfoldSpecHead ty2
  let ty4 ← if ty3 != ty2 then
      Sym.dsimp (← Sym.shareCommonWithoutChecks (← Sym.foldProjs ty3)) (methods := dsimpMethods)
    else pure ty2
  let mut curG ← if ty4 != ty0 then gSpec.replaceTargetDefEq ty4 else pure gSpec
  if v2 then
    let tyCur ← curG.withContext do instantiateMVars (← curG.getType)
    let (ty5, pf?) ← curG.withContext (normCallSpecProp tyCur)
    if let some pf := pf? then
      if ty5 != tyCur then
        curG ← curG.withContext (curG.replaceTargetEq ty5 pf)
  return curG

private partial def isCallCont (postHead : Expr) (ty : Expr) : MetaM Bool := do
  let ty0 := ty.cleanupAnnotations.headBeta
  if ty0.getAppFn == postHead then return true
  let ty ← whnfR ty0
  if ty.isForall then
    forallTelescopeReducing ty fun _ body => isCallCont postHead body
  else if ty.isAppOfArity ``ite 5 || ty.isAppOfArity ``dite 5 then
    let t := ty.getArg! 3
    let e := ty.getArg! 4
    return (← isCallCont postHead t) || (← isCallCont postHead e)
  else if ty.isAppOfArity ``And 2 then
    return (← isCallCont postHead (ty.getArg! 0)) || (← isCallCont postHead (ty.getArg! 1))
  else
    let fn := ty.getAppFn
    if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
        fn.isConstOf ``LeanQbe.T.wpRoInd then return true
    return fn == postHead

private partial def peelCallSpec (postHead : Expr) (ty : Expr) :
    FC.GrindContextM Expr := FC.withCtx do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  if ty.headBeta.getAppFn == postHead then
    return ← FC.newCont ty.headBeta
  let ty' ← whnfR ty
  match_expr ty' with
  | Exists α p =>
    let n := match p with | .lam n .. => n | _ => `w
    let w ← FC.newUnknown α n
    let body ← peelCallSpec postHead (mkApp p w).headBeta
    let u ← getLevel α
    return mkApp4 (mkConst ``Exists.intro [u]) α p w body
  | And a b =>
    let pa ← peelCallSpec postHead a
    let pb ← peelCallSpec postHead b
    return mkApp4 (mkConst ``And.intro) a b pa pb
  | _ =>
    if ← isCallCont postHead ty' then
      return ← FC.newCont ty'
    if let some (_, m) ← FC.spatialView? ty' then
      discard <| FC.ensureSC (← inferType m)
      let g ← FC.newUnknown ty' (kind := .syntheticOpaque)
      modify fun s => { s with tasks := s.tasks.push g.mvarId! }
      return g
    FC.newPure ty'

private def tryResolveIteGoal (g : Meta.Grind.Goal) : GrindTacticM Meta.Grind.Goal := do
  let ty ← g.mvarId.withContext do
    return (← instantiateMVars (← g.mvarId.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return g
  let α := ty.getArg! 0
  let cond := ty.getArg! 1
  let dec := ty.getArg! 2
  let tBranch := ty.getArg! 3
  let eBranch := ty.getArg! 4
  let b ← saveState
  try
    let pickedRef ← IO.mkRef (none : Option (Expr × Expr))
    discard <| FC.runOn g {} do
      if let some hc ← FC.discharge? cond then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_pos
          #[some α, some cond, some dec, some tBranch, some eBranch, some hc]
        pickedRef.set (some (tBranch, eq))
      else if let some hnc ← FC.discharge? (mkNot cond) then
        let eq ← FC.withCtx <| mkAppOptM ``fc_ite_neg
          #[some α, some cond, some dec, some tBranch, some eBranch, some hnc]
        pickedRef.set (some (eBranch, eq))
      return #[]
    let some (tgt, eq) ← pickedRef.get | throwError "undecided"
    let m' ← g.mvarId.withContext (g.mvarId.replaceTargetEq tgt eq)
    return { g with mvarId := m' }
  catch _ =>
    restoreState b
    return g

private partial def splitSepAtomsStepper (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.getAppFn.isConstOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    splitSepAtomsStepper e.appArg! (splitSepAtomsStepper e.appFn!.appArg! acc)
  else if e.getAppFn.isConstOf ``Std.ExtHashMap.emp then
    acc
  else
    acc.push e

private def isPrimitiveSpatialAtom (e : Expr) : IO Bool := do
  let fn := e.getAppFn
  match fn.constName? with
  | some n =>
    if n == ``Eq || n == ``Std.ExtHashMap.emp ||
        n == `LeanQbe.T.bytes || n == `LeanQbe.T.region ||
        n == `LeanQbe.T.cell || n == `LeanQbe.T.cell64 ||
        n == `LeanQbe.T.array || n == `LeanQbe.T.array64 then
      return true
    return (← FC.protectedSpatialHeadHookRef.get) n
  | none => return false

private def mkEmpFrameForType? (fTy : Expr) (arity : Nat) : MetaM (Option Expr) := do
  forallBoundedTelescope fTy (some arity) fun xs retTy => do
    if xs.size != arity then return none
    let .forallE _ memTy body _ ← whnfR retTy | return none
    if body.hasLooseBVar 0 || !body.isProp then return none
    let p0 := Expr.lam `m memTy (mkConst ``True) .default
    let se ← mkAppM ``Std.ExtHashMap.sep_emp #[p0]
    let some (_, lhs, _) := (← inferType se).eq? | return none
    return some (← mkLambdaFVars xs lhs.appArg!)

private def resolveCallExtraFrames? (gt : MVarId) (using? : Option Expr) :
    FC.GrindContextM Unit := do
  let goalTy ← FC.withCtx do instantiateMVars (← gt.getType)
  let some (tgtPred, mem) ← FC.withCtx (FC.spatialView? goalTy) | return
  let tgtAtoms := splitSepAtomsStepper tgtPred
  let fAtoms ← tgtAtoms.filterM fun t => do
    if t.getAppFn.isMVar && t.getAppNumArgs ≥ 1 then
      return !(← t.getAppFn.mvarId!.isAssigned)
    return false
  if fAtoms.isEmpty then return
  let mut hyps ← FC.spatialHyps mem
  if let some u := using? then
    hyps := hyps.filter fun h => h.pf == u || Expr.fvar h.fvarId == u
  let some firstHyp := hyps[0]? | return
  let mut bestHyp := firstHyp
  if hyps.size > 1 then
    let mut bestScore := 0
    for hyp in hyps do
      let pred := if hyp.isContains then hyp.ty.appArg! else hyp.ty.appFn!
      let sAtoms := splitSepAtomsStepper pred
      let mut sc := 0
      for t in tgtAtoms do
        if t.getAppFn.isMVar then continue
        for s in sAtoms do
          sc := max sc (FC.affinity s t)
      if sc > bestScore then
        bestScore := sc
        bestHyp := hyp
  let hypPred := if bestHyp.isContains then bestHyp.ty.appArg! else bestHyp.ty.appFn!
  let srcAtoms ← (splitSepAtomsStepper hypPred).mapM (FC.withCtx <| instantiateMVars ·)
  let mut claimed := Array.replicate srcAtoms.size false
  let mut hdrHint? : Option Expr := none
  for t in tgtAtoms do
    if t.getAppFn.isMVar then continue
    for i in [:srcAtoms.size] do
      if claimed[i]! then continue
      if FC.headName? srcAtoms[i]! == FC.headName? t && FC.affinity srcAtoms[i]! t ≥ 8 then
        claimed := claimed.set! i true
        break
  for s in srcAtoms do
    if s.isAppOfArity ``Eq 3 then
      let lhs := s.getArg! 1
      if lhs.isApp && lhs.appFn!.isApp && (lhs.appFn!.appArg!).isApp then
        let arg := lhs.appFn!.appArg!
        if arg.getAppNumArgs ≥ 1 then
          hdrHint? := some arg.appArg!
          break
  for tF in fAtoms do
    let fMv := tF.getAppFn.mvarId!
    if ← fMv.isAssigned then continue
    let fTy ← FC.withCtx do instantiateMVars (← inferType tF.getAppFn)
    let tArgs := tF.getAppArgs
    let mut cands : Array (Expr × Nat) := #[]
    for i in [:srcAtoms.size] do
      if claimed[i]! then continue
      let s := srcAtoms[i]!
      if ← isPrimitiveSpatialAtom s then continue
      if s.isFVar || s.isMVar || s.getAppNumArgs < tArgs.size then continue
      let sArgs := s.getAppArgs
      let sPrefix := mkAppN s.getAppFn (sArgs[:sArgs.size - tArgs.size])
      let sTail := sArgs[sArgs.size - tArgs.size:]
      let compat? ← FC.withCtx <| withNewMCtxDepth do
        unless ← isDefEq (← inferType sPrefix) fTy do return none
        let mut sc := if sPrefix.isFVar then 2 else 1
        for k in [:tArgs.size] do
          let ta ← instantiateMVars tArgs[k]!
          let sa := sTail[k]!
          if !ta.hasExprMVar then
            if ← isDefEq sa ta then
              sc := sc + 10
            else if (← FC.egraphEq? sa ta).isSome then
              sc := sc + 8
            else
              return none
          else if let some hh := hdrHint? then
            if sa == hh then sc := sc + 4
        return some sc
      if let some sc := compat? then
        cands := cands.push (sPrefix, sc)
    if cands.isEmpty then
      let emp? ← FC.withCtx (mkEmpFrameForType? fTy tArgs.size)
      if let some empF := emp? then
        discard <| FC.withCtx (isDefEq (mkMVar fMv) empF)
    else
      let sorted := cands.qsort fun a b => a.2 > b.2
      let win := sorted[0]!
      let strictlyBest := cands.size == 1 || win.2 > sorted[1]!.2
      if strictlyBest then
        discard <| FC.withCtx (isDefEq (mkMVar fMv) win.1)

private partial def solvePureGoalStructural? (prop : Expr) : FC.GrindContextM (Option Expr) := do
  Core.checkSystem "fcall"
  let prop ← FC.withCtx do instantiateMVars prop
  if let some pf ← FC.discharge? prop then
    return some pf
  let propW := prop.cleanupAnnotations.headBeta
  if propW.isAppOfArity ``And 2 then
    let a := propW.getArg! 0
    let b := propW.getArg! 1
    if let some pa ← solvePureGoalStructural? a then
      if let some pb ← solvePureGoalStructural? b then
        return some (mkApp4 (mkConst ``And.intro) a b pa pb)
  if propW.isAppOfArity ``Exists 2 then
    let α := propW.getArg! 0
    let p := propW.getArg! 1
    let res? ← FC.commitWhenSomeF? do
      let w ← FC.withCtx (mkFreshExprMVar α)
      let body := (mkApp p w).headBeta
      let env ← getEnv
      let lctx ← FC.withCtx getLCtx
      let rec tryMatchHyp (ty pf : Expr) (depth : Nat) : FC.GrindContextM (Option Expr) := do
        if ← FC.withCtx (withReducible (isDefEq ty body)) then
          return some pf
        if depth > 0 then
          if let .const sName _ := ty.getAppFn then
            if isStructure env sName && !isClass env sName then
              let ctor := getStructureCtor env sName
              if ctor.numFields ≤ 16 && (ty.getAppArgs.any (·.isFVar)) then
                for j in [:ctor.numFields] do
                  let projPf := Expr.proj sName j pf
                  let projTy ← FC.withCtx do instantiateMVars (← inferType projPf)
                  if ← FC.withCtx (isProp projTy) then
                    if let some ans ← tryMatchHyp projTy projPf (depth - 1) then
                      return some ans
        return none
      for d in lctxDecls lctx do
        let dTy ← FC.withCtx do instantiateMVars d.type
        if dTy.hasExprMVar then continue
        if !(← FC.withCtx (isProp dTy)) || (← FC.withCtx (FC.isSpatialHyp dTy)) then continue
        if let some bPf ← tryMatchHyp dTy d.toExpr 1 then
          let w' ← FC.withCtx (instantiateMVars w)
          unless w'.hasExprMVar do
            let u ← FC.withCtx (getLevel α)
            return some (mkApp4 (mkConst ``Exists.intro [u]) α p w' bPf)
      return none
    if res?.isSome then return res?
  if !propW.hasExprMVar then
    let propU ← FC.withCtx do
      match ← withDefault (unfoldDefinition? propW) with
      | some u => pure u.headBeta
      | none => pure propW
    if let .forallE n d (.forallE n2 memHyp body bi2) bi := propU then
      if memHyp.isAppOfArity ``Membership.mem 5 && !body.hasLooseBVar 0 then
        let subListE := memHyp.getArg! 3
        let lctx ← FC.withCtx getLCtx
        for ld in lctxDecls lctx do
          let ldTy ← FC.withCtx do instantiateMVars ld.type
          if ldTy.hasExprMVar then continue
          let ldU ← FC.withCtx do
            match ← withDefault (unfoldDefinition? ldTy) with
            | some u => pure u.headBeta
            | none => pure ldTy
          let .forallE _ _ (.forallE _ memHyp2 body2 _) _ := ldU | continue
          unless memHyp2.isAppOfArity ``Membership.mem 5 && !body2.hasLooseBVar 0 do continue
          let supListE := memHyp2.getArg! 3
          let subPf? ← FC.withCtx do
            try
              let propSub ← mkAppM ``HasSubset.Subset #[subListE, supListE]
              return some (← mkDecideProof propSub)
            catch _ => return none
          let some hSub := subPf? | continue
          let pf? ← FC.withCtx do
            withLocalDecl n bi d fun a =>
              withLocalDecl n2 bi2 (memHyp.instantiate1 a) fun ha => do
                let b1 := body.instantiate1 a
                let b2 := body2.instantiate1 a
                if b2 == b1 || (← withNewMCtxDepth (withReducible (isDefEq b2 b1))) then
                  let hMemSup := mkApp2 hSub a ha
                  let pfBody := mkApp2 ld.toExpr a hMemSup
                  let lam ← mkLambdaFVars #[a, ha] pfBody
                  return some (← mkExpectedTypeHint lam propW)
                return none
          if let some pf := pf? then
            return some pf
  return ← (← FC.fcallPureCloserHookRef.get) propW

private def solveCallPureGoals (preTask : Bool) (taskMVars : Std.HashSet MVarId) :
    FC.GrindContextM Unit := do
  for _ in [:2] do
    let mut progress := false
    let pures := (← get).pures
    for p in pures do
      if ← p.isAssigned then continue
      let ty ← FC.withCtx do instantiateMVars (← p.getType)
      if preTask then
        let mvs ← FC.withCtx (getMVarsNoDelayed ty)
        if mvs.any taskMVars.contains then continue
        if ty.hasExprMVar then
          -- Only resolve non-spatial pure existentials from lctx before spatial matching
          if let some pf ← solvePureGoalStructural? ty then
            p.assign pf
            progress := true
          continue
      if let some pf ← solvePureGoalStructural? ty then
        p.assign pf
        progress := true
    unless progress do break

private def repackPostHeap (g : Meta.Grind.Goal) (parent : LocalContext)
    (savedSteps : Array (Array FC.Step)) (v2 : Bool := false)
    (carves : Array (Expr × Expr × Expr) := #[]) : GrindTacticM Meta.Grind.Goal := do
  if savedSteps.all (·.isEmpty) && (!v2 || carves.isEmpty) then return g
  let opts ← getOptions
  let cfg : FC.Config := {
    check := framecalc.check.get opts
    fastProp := framecalc.fastProp.get opts
  }
  let mut cur := g
  let decls := (← cur.mvarId.getDecl).lctx
  let mut spatialFVars : Array FVarId := #[]
  for d in lctxDecls decls do
    if parent.contains d.fvarId then continue
    if ← cur.mvarId.withContext (FC.isSpatialHyp (← instantiateMVars d.type)) then
      spatialFVars := spatialFVars.push d.fvarId
  for fid in spatialFVars do
    let d ← cur.mvarId.withContext (fid.getDecl)
    let dTy ← cur.mvarId.withContext do return (← instantiateMVars d.type).headBeta
    let some (_, mem) ← cur.mvarId.withContext (FC.spatialView? dTy) | continue
    let mut repacked? : Option (Expr × Expr) := none
    for steps in savedSteps do
      if steps.isEmpty then continue
      let b ← saveState
      try
        let decl ← cur.mvarId.getDecl
        let st : FC.FrameState := {
          lctx := decl.lctx
          insts := decl.localInstances
          egoal := cur
          cfg
        }
        let (out?, _) ← cur.mvarId.withContext do
          (do
            discard <| FC.ensureSC (← FC.withCtx (inferType mem))
            let pf' ← FC.withCtx (instantiateMVars (← FC.repackIn steps d.toExpr))
            let ty' ← FC.withCtx do return (← instantiateMVars (← inferType pf')).headBeta
            let residuals ← FC.closePures
            if !residuals.isEmpty || ty' == dTy then return none
            return some (pf', ty')).run st
        if let some pair := out? then
          repacked? := some pair
          break
        else
          restoreState b
      catch e =>
        trace[framecalc.repack] "repackPostHeap failed: {e.toMessageData}"
        restoreState b
    if v2 && !carves.isEmpty then
      let baseProof := match repacked? with
        | some (pf', _) => pf'
        | none => d.toExpr
      let b ← saveState
      try
        let decl ← cur.mvarId.getDecl
        let st : FC.FrameState := {
          lctx := decl.lctx
          insts := decl.localInstances
          egoal := cur
          cfg
        }
        let (fb?, _) ← cur.mvarId.withContext do
          ((← FC.postHeapMergeFallbackHookRef.get) baseProof carves).run st
        if let some (pf2, ty2) := fb? then
          let pf2 ← cur.mvarId.withContext (instantiateMVars pf2)
          let ty2 ← cur.mvarId.withContext (instantiateMVars ty2)
          if ty2 != dTy then
            repacked? := some (pf2, ty2)
        else
          restoreState b
      catch e =>
        trace[framecalc.repack] "repackPostHeap ArrSet fallback failed: {e.toMessageData}"
        restoreState b
    if let some (pf', ty') := repacked? then
      let preRepackLCtx := (← cur.mvarId.getDecl).lctx
      let (mNext, extractedLetFVs) ← cur.mvarId.withContext do
        let mut mCur := cur.mvarId
        let mut tyCur := ty'
        let mut extractedLetFVs : Array FVarId := #[]
        if v2 then
          let letTargets := (← FC.postHeapLetExtractHookRef.get) tyCur
          for (lName, lVal) in letTargets do
            let lTy ← inferType lVal
            let lName' ← MonadQuotation.addMacroScope lName
            let mDef ← mCur.define lName' lTy lVal
            let (lFv, mIntroLet) ← mDef.intro1P
            tyCur := tyCur.replace fun sub => if sub == lVal then some (.fvar lFv) else none
            mCur := mIntroLet
            extractedLetFVs := extractedLetFVs.push lFv
        let mAssert ← mCur.assert `hm tyCur pf'
        let (_, mIntro) ← mAssert.intro1P
        let dIntro ← mIntro.getDecl
        let lctx' := dIntro.lctx.setKind fid .implDetail
        let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
          .syntheticOpaque dIntro.userName
        mIntro.assign mClean
        return (mClean.mvarId!, extractedLetFVs)
      cur := { cur with mvarId := mNext }
      if !extractedLetFVs.isEmpty then
        let dNext ← mNext.getDecl
        cur ← Elab.Tactic.Grind.liftGrindM <| Meta.Grind.GoalM.run' cur <|
          withLCtx dNext.lctx dNext.localInstances (FC.internaliseDecls dNext.lctx preRepackLCtx)
        -- Hide extracted `let` binders after internalising so `grind` learns them without
        -- shifting `rename_i` binder counts across call sites.
        let mHidden ← cur.mvarId.withContext do
          if ← cur.mvarId.isAssigned then
            return cur.mvarId
          let dNow ← cur.mvarId.getDecl
          let lctx' := extractedLetFVs.foldl
            (fun lc fv => if lc.contains fv then lc.setKind fv .implDetail else lc) dNow.lctx
          let mClean ← mkFreshExprMVarAt lctx' dNow.localInstances dNow.type
            .syntheticOpaque dNow.userName
          cur.mvarId.assign mClean
          return mClean.mvarId!
        cur := { cur with mvarId := mHidden }
  return cur

private def finishFcallGoalPass (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext))
    (v2 : Bool) (normSpecV2 : Bool)
    (qInfo? : Option (FVarId × Expr) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let gSpec ← Elab.Tactic.Grind.liftGrindM (normCallSpecGoal gSpec normSpecV2)
  let (gSpec, focusTokens) ← (← FC.preHeapFocusHookRef.get) gSpec
  let using? := match using? with
    | some (.fvar uid) =>
      match focusTokens.find? (·.oldFVarId == uid) with
      | some tok => some (.fvar tok.newFVarId)
      | none => using?
    | _ => using?
  let pendingDecls? ← match pendingDecls? with
    | some (_, _, known) =>
      if focusTokens.isEmpty then pure pendingDecls?
      else
        let d ← gSpec.getDecl
        pure (some (d.lctx, d.localInstances, known))
    | none => pure none
  let contCountRef ← IO.mkRef (0 : Nat)
  let savedStepsRef ← IO.mkRef (#[] : Array (Array FC.Step))
  let carvesRef ← IO.mkRef (#[] : Array (Expr × Expr × Expr))
  let cfg : FC.Config := { using? }
  let prevCarves ← FC.recordedArrSetCarvesRef.get
  if v2 then
    FC.recordedArrSetCarvesRef.set (some #[])
  let gs ← try
    FC.runOn { g with mvarId := gSpec } cfg (pendingDecls? := pendingDecls?) do
      let ty ← FC.withCtx do instantiateMVars (← gSpec.getType)
      let sk ← peelCallSpec postHead ty
      let s ← get
      contCountRef.set s.conts.size
      for ge in s.predEqs do FC.solvePredEq ge
      let mut taskMVars : Std.HashSet MVarId := {}
      if v2 then
        for gt in s.tasks do
          let gtTy ← FC.withCtx do instantiateMVars (← gt.getType)
          for mv in ← FC.withCtx (getMVarsNoDelayed gtTy) do
            taskMVars := taskMVars.insert mv
        solveCallPureGoals true taskMVars
      let mut stepTraces : Array (Array FC.Step) := #[]
      for gt in s.tasks do
        if v2 then
          resolveCallExtraFrames? gt using?
        let (_, steps) ← FC.solveTask gt (forceRank := v2)
        stepTraces := stepTraces.push steps
      if v2 then
        solveCallPureGoals false taskMVars
      savedStepsRef.set stepTraces
      return #[(gSpec, sk)]
  finally
    if v2 then
      if let some recorded ← FC.recordedArrSetCarvesRef.get then
        carvesRef.set recorded
    FC.recordedArrSetCarvesRef.set prevCarves
  let nConts ← contCountRef.get
  let savedSteps ← savedStepsRef.get
  let carves ← carvesRef.get
  let contGoals := gs.take nConts
  let pureGoals := gs.drop nConts
  let finalConts ← contGoals.mapM fun cg => do
    let mUnfQ ← match qInfo? with
      | some (qFv, contLam) => unfoldFcallQ cg.mvarId qFv contLam
      | none => pure cg.mvarId
    let cg ← tryResolveIteGoal { cg with mvarId := mUnfQ }
    let (_, m1) ← cg.mvarId.intros
    let cg1 ← childGoal g parent m1
    let cg2 ← repackPostHeap cg1 parent savedSteps v2 carves
    if focusTokens.isEmpty then
      return cg2
    let mUnf ← (← FC.postHeapUnfocusHookRef.get) cg2.mvarId parent focusTokens
    return { cg2 with mvarId := mUnf }
  let pureGoals ← match qInfo? with
    | some (qFv, contLam) =>
      pureGoals.mapM fun pg =>
        return { pg with mvarId := ← unfoldFcallQ pg.mvarId qFv contLam }
    | none => pure pureGoals
  let extraGoals ← match qInfo? with
    | some (qFv, contLam) => extraGoals.mapM (unfoldFcallQ · qFv contLam)
    | none => pure extraGoals
  let extraGrindGoals ← extraGoals.mapM (childGoal g parent)
  return finalConts ++ pureGoals ++ extraGrindGoals

/-- Two-pass `v2` finishing: try folded spec matching FIRST (`normSpecV2 := false`) so folded
`@ [framecalc]` predicates (`bvHdrMem`, `HeapMem`, `QqbarCtxPtrs`) are preserved in both pre and
post when already matching; only run `normCallSpecProp` (`*Mem` unfolding) if Pass 1 fails. -/
private def finishFcallGoal (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext)) (v2 : Bool)
    (qInfo? : Option (FVarId × Expr) := none) :
    GrindTacticM (List Meta.Grind.Goal) := do
  if !v2 then
    return ← finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      false false qInfo?
  let saved ← saveState
  try
    finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      true false qInfo?
  catch e =>
    if e.isInterrupt then throw e
    restoreState saved
    finishFcallGoalPass g parent gSpec extraGoals postHead using? pendingDecls?
      true true qInfo?

public def runFcallGoalImpl (g : Meta.Grind.Goal) (spec? : Option Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let (args, callExpr, roPsi?) ← g.mvarId.withContext do
    if let some (ra, ce) ← wpRoIndHead? g.mvarId then pure (ra, ce, some (ra[0]!, some ra[2]!))
    else if let some (ra, ce) ← wpRoHead? g.mvarId then pure (ra, ce, some (ra[0]!, none))
    else if let some (wa, ce) ← wpHead? g.mvarId then pure (wa, ce, none)
    else throwError "fcall: goal is not a `wp`/`wpRo`/`wpRoInd` `(.call …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do
    throwError "fcall: head expression is not a function call"
  let parent := (← g.mvarId.getDecl).lctx
  let Γ := if roPsi?.isSome then args[1]! else args[0]!
  let hSpec ← g.mvarId.withContext do
    match spec? with | some h => pure h | none => resolveCalleeHyp Γ (callExpr.getArg! 3)
  let (gSpec, extraGoals, postHead, qFv, contLam) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallSite g.mvarId args callExpr hSpec roPsi?
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2
    (qInfo? := some (qFv, contLam))

public def runFcallTblGoalImpl (g : Meta.Grind.Goal) (tblSpec? : Option Expr)
    (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let (args, callExpr, roPsi?) ← g.mvarId.withContext do
    if let some (ra, ce) ← wpRoIndHead? g.mvarId then pure (ra, ce, some (ra[0]!, some ra[2]!))
    else if let some (ra, ce) ← wpRoHead? g.mvarId then pure (ra, ce, some (ra[0]!, none))
    else if let some (wa, ce) ← wpHead? g.mvarId then pure (wa, ce, none)
    else throwError "fcall_tbl: goal is not a `wp`/`wpRo`/`wpRoInd` `(.callTable …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.callTable 9 do
    throwError "fcall_tbl: head expression is not an indirect table call"
  let parent := (← g.mvarId.getDecl).lctx
  let Γ := if roPsi?.isSome then args[1]! else args[0]!
  let hTbl ← g.mvarId.withContext do
    match tblSpec? with | some h => pure h | none => resolveTableHyp Γ (callExpr.getArg! 3)
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallTableSite g.mvarId args callExpr hTbl roPsi?
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

public def runFcallIndGoalImpl (g : Meta.Grind.Goal) (spec? : Option Expr)
    (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext) := none)
    (v2 : Bool := false) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let (args, callExpr) ← g.mvarId.withContext do
    if let some (ra, ce) ← wpRoIndHead? g.mvarId then pure (ra, ce)
    else throwError "fcall_ind: goal is not a `wpRoInd` `(.callInd …)` call site"
  unless callExpr.isAppOfArity ``LeanQbe.T.Expr.callInd 8 do
    throwError "fcall_ind: head expression is not an indirect code-pointer call"
  let parent := (← g.mvarId.getDecl).lctx
  let Ψ := args[2]!
  let hSpec ← g.mvarId.withContext do
    match spec? with
    | some h => pure h
    | none =>
      let fnPtr := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.i64) (callExpr.getArg! 3)
      resolveIndHyp Ψ fnPtr
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallIndSite g.mvarId args callExpr hSpec (fun e => normC0Term e)
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

/-! ## Pure-`MetaM` `O(N)` `SepCtx` Fast Path & Integrated `OomFrame` `{0, 1}` Handling -/

/-- Optional hook invoked on each `{0, 1}` OOM continuation branch after dead-branch pruning
(e.g. `OomFrame.upgradeAllMonoHyps`). -/
public initialize fcallOomPostHookRef : IO.Ref (MVarId → MetaM MVarId) ←
  IO.mkRef pure

private def withBoundedFcallHeartbeats {α : Type} (budget : Nat) (x : MetaM α) :
    MetaM (Option α) := do
  let saved ← saveState
  let cur ← IO.getNumHeartbeats
  let c ← readThe Core.Context
  let budgetRaw := budget * 1000
  let rem := if c.maxHeartbeats == 0 then budgetRaw
    else c.maxHeartbeats - min c.maxHeartbeats (cur - c.initHeartbeats)
  let cap := min rem budgetRaw
  if cap == 0 then return none
  try
    some <$> withTheReader Core.Context
      (fun ctx => { ctx with initHeartbeats := cur, maxHeartbeats := cap }) x
  catch e =>
    restoreState saved
    if e.isInterrupt then throw e
    return none

/-- Pure-`MetaM` step of `wp`/`wpRo`/`wpRoInd` `.call` via `head_wp*_call` (ZERO `SymM`),
sharing the continuation behind `let _fcQ := contLam` so `Exists`/`And` peeling never duplicates
the remaining `wp` AST. -/
private def stepCallSitePure (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    MetaM (MVarId × List MVarId × Expr × FVarId × Expr) := do
  let (Γ, rs, Q, X, m) := match roPsi? with
    | none => (args[0]!, args[1]!, args[2]!, args[3]!, args[5]!)
    | some (_, none) => (args[1]!, args[2]!, args[3]!, args[4]!, args[6]!)
    | some (_, some _) => (args[1]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let f := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let cargs := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let hint := callExpr.getArg! 8
  let (vs, hvs, contLam, contTy) ← g.withContext do
    let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
    let vs := FC.Head.reduceSmall valsRaw
    let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
    let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
        (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
      let mTy ← inferType m
      withLocalDeclD `m' mTy fun m' => do
        let body := match roPsi? with
          | none => mkApp6 (mkConst ``LeanQbe.T.wp) Γ rs Q X (mkApp k r).headBeta m'
          | some (ro, none) =>
            mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, (mkApp k r).headBeta, m']
          | some (ro, some Ψ) =>
            mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, (mkApp k r).headBeta, m']
        mkLambdaFVars #[r, m'] body
    pure (vs, hvs, contLam, ← inferType contLam)
  let gDef ← g.define `_fcQ contTy contLam
  let (qFv, g1) ← gDef.intro1P
  let qVar := Expr.fvar qFv
  g1.withContext do
    let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, qVar, X])
    let pf ← match roPsi? with
      | none =>
        mkAppOptM ``FC.Head.head_wp_call
          #[some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
            some cargs, some vs, some k, some hvs, some mv]
      | some (ro, none) =>
        mkAppOptM `FC.Head.head_wpRo_call
          #[some ro, some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
            some cargs, some vs, some k, some hvs, some mv]
      | some (ro, some Ψ) =>
        mkAppOptM `FC.Head.head_wpRoInd_call
          #[some ro, some Γ, some Ψ, some rs, some Q, some X, some m, some as, some bs, some hint,
            some f, some cargs, some vs, some k, some hvs, some mv]
    g1.assign pf
    let gCall := mv.mvarId!
    let subgoals ← gCall.apply hSpec
    let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
    let some gSpec := subgoals.head? | throwError "fcall: spec lemma left no spec goal"
    return (gSpec, subgoals.tail, qVar, qFv, contLam)

private partial def peelCallSpecPure (postHead : Expr) (ty : Expr)
    (contsRef spatialRef pureRef : IO.Ref (Array MVarId)) : MetaM Expr := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  if ty.headBeta.getAppFn == postHead then
    let m ← mkFreshExprSyntheticOpaqueMVar ty.headBeta
    contsRef.modify (·.push m.mvarId!)
    return m
  let ty' ← whnfR ty
  match_expr ty' with
  | Exists α p =>
    let n := match p with | .lam n .. => n | _ => `w
    let w ← mkFreshExprMVar α .natural n
    let body ← peelCallSpecPure postHead (mkApp p w).headBeta contsRef spatialRef pureRef
    let u ← getLevel α
    return mkApp4 (mkConst ``Exists.intro [u]) α p w body
  | And a b =>
    let pa ← peelCallSpecPure postHead a contsRef spatialRef pureRef
    let pb ← peelCallSpecPure postHead b contsRef spatialRef pureRef
    return mkApp4 (mkConst ``And.intro) a b pa pb
  | _ =>
    if ← isCallCont postHead ty' then
      let m ← mkFreshExprSyntheticOpaqueMVar ty'
      contsRef.modify (·.push m.mvarId!)
      return m
    if (← FC.spatialView? ty').isSome then
      let m ← mkFreshExprSyntheticOpaqueMVar ty'
      spatialRef.modify (·.push m.mvarId!)
      return m
    let m ← mkFreshExprSyntheticOpaqueMVar ty'
    pureRef.modify (·.push m.mvarId!)
    return m

private def checkSepFastKernelIfEnabled (g : MVarId) (pf tgt : Expr) : MetaM Unit := do
  unless FC.framecalc.check.get (← getOptions) do return
  g.withContext do
    let pf ← instantiateMVars pf
    let tgt ← instantiateMVars tgt
    if !pf.hasMVar && !tgt.hasMVar then
      let env ← getEnv
      let lctx ← instantiateLCtxMVars (← getLCtx)
      match Lean.Kernel.check env lctx pf with
      | .error e =>
        throwError "fcall (SepCtx fast path) G1: kernel rejected proof\n\
          {e.toMessageData (← getOptions)}"
      | .ok ty =>
        unless Lean.Kernel.isDefEqGuarded env lctx ty tgt do
          throwError "fcall (SepCtx fast path) G1: type mismatch"

/-- Try solving a spatial call precondition `gt` purely via `O(N)` `AC.lean` `SepCtx` permutation
(ZERO `Meta.Grind` spinup). Returns `(solved, unfoldedTarget, didPerm)`. -/
private def solveSpatialTaskViaSepCtx? (gt : MVarId) (using? : Option Expr) (v2 : Bool) :
    MetaM (Bool × Bool × Bool) := gt.withContext do
  let tgt0 ← instantiateMVars (← gt.getType)
  let some (tgtPred0, mem) ← FC.spatialView? tgt0.cleanupAnnotations | return (false, false, false)
  let memTy ← inferType mem
  let sc ← FC.mkSepCtx memTy
  -- Collect candidate spatial hypotheses on `mem`
  let mut cands : Array (Expr × Expr × Expr) := #[]
  if let some u := using? then
    let uTy := (← instantiateMVars (← inferType u)).cleanupAnnotations
    if let some (uPred, uMem) ← FC.spatialView? uTy then
      if uMem == mem || (← withNewMCtxDepth (withReducible (isDefEq uMem mem))) then
        cands := cands.push (u, uPred, uMem)
  else
    for d? in (← getLCtx).decls.toArray.reverse do
      let some d := d? | continue
      if d.isImplementationDetail || d.isAuxDecl then continue
      let dTy := (← instantiateMVars d.type).cleanupAnnotations
      if let some (dPred, dMem) ← FC.spatialView? dTy then
        if dMem == mem || (← withNewMCtxDepth (withReducible (isDefEq dMem mem))) then
          cands := cands.push (d.toExpr, dPred, dMem)
  if cands.isEmpty then return (false, false, false)
  let tryMatch (hPf srcPred tgtPred : Expr) (hSrcEq? hTgtEq? : Option Expr) :
      MetaM (Option Bool) := do
    let saved ← saveState
    try
      match ← sc.provePermEq? srcPred tgtPred (allowReducible := true) (allowFrameMVar := true) with
      | none => restoreState saved; return none
      | some permEq? =>
        let eqAll? ← FC.pTrans hSrcEq? (← FC.pTrans permEq? (← FC.pSymm hTgtEq?))
        let pf0 ← FC.castHeap hPf eqAll? mem
        let tgtInst ← instantiateMVars tgt0
        let pf ← mkExpectedTypeHint pf0 tgtInst
        checkSepFastKernelIfEnabled gt pf tgtInst
        gt.assign pf
        return some eqAll?.isSome
    catch _ =>
      restoreState saved
      return none
  -- Pass 1: raw `SepCtx` match (preserves folded structs like `QqbarCtxPtrs`, `cpcBufs`)
  for (hPf, srcPred, _) in cands do
    if let some didPerm ← tryMatch hPf srcPred tgtPred0 none none then
      return (true, false, didPerm)
  if !v2 then return (false, false, false)
  -- Pass 2: unfold non-protected wrapper(s) in `tgtPred0` (e.g. `FlintPolyCtxPtrs`, `OuterPairMem`)
  let (tgtPred1, hTgt1?) ← normSpatialPred 4 tgtPred0
  if hTgt1?.isSome then
    for (hPf, srcPred, _) in cands do
      if let some didPerm ← tryMatch hPf srcPred tgtPred1 none hTgt1? then
        return (true, true, didPerm)
  -- Pass 3: unfold non-protected wrapper(s) in `srcPred` (e.g. `bnScrMem`, `bnGcdScrMem`)
  for (hPf, srcPred, _) in cands do
    let (srcPred1, hSrc1?) ← normSpatialPred 2 srcPred
    if hSrc1?.isSome then
      if let some didPerm ← tryMatch hPf srcPred1 tgtPred1 hSrc1? hTgt1? then
        return (true, hTgt1?.isSome, didPerm)
      if hTgt1?.isSome then
        if let some didPerm ← tryMatch hPf srcPred1 tgtPred0 hSrc1? none then
          return (true, false, didPerm)
  return (false, false, false)

private partial def tryClosePureTaskFast (m : MVarId) (fuel : Nat := 8) : MetaM Bool := do
  if ← m.isAssigned then return true
  let saved ← saveState
  let ok ← m.withContext do
    let ty0 ← instantiateMVars (← m.getType)
    let ty := ty0.cleanupAnnotations.headBeta
    if ty.hasExprMVar then
      -- Match unique non-spatial Prop hypothesis in `lctx` (resolves existential witnesses!)
      let mut cand? : Option LocalDecl := none
      let mut ambig := false
      for d in lctxDecls (← getLCtx) do
        if d.isAuxDecl then continue
        let dTy ← instantiateMVars d.type
        if dTy.hasExprMVar || !(← isProp dTy) || (← FC.isSpatialHyp dTy) then continue
        let sProbe ← saveState
        let hit ← withReducible (isDefEq dTy ty)
        restoreState sProbe
        if hit then
          if cand?.isSome then ambig := true; break
          cand? := some d
      if !ambig then
        if let some d := cand? then
          if ← withReducible (isDefEq (← instantiateMVars d.type) ty) then
            m.assign d.toExpr; return true
      return false
    -- Ground pure goal closers (all pure MetaM, ZERO Meta.Grind!)
    if ← withReducibleAndInstances m.assumptionCore then return true
    if (← observing? (withReducibleAndInstances m.refl)).isSome then return true
    if ty.isConstOf ``True then
      m.assign (mkConst ``True.intro); return true
    if fuel > 0 && ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0; let b := ty.getArg! 1
      let m1 ← mkFreshExprSyntheticOpaqueMVar a
      let m2 ← mkFreshExprSyntheticOpaqueMVar b
      if (← tryClosePureTaskFast m1.mvarId! (fuel - 1)) &&
         (← tryClosePureTaskFast m2.mvarId! (fuel - 1)) then
        m.assign (mkApp4 (mkConst ``And.intro) a b m1 m2); return true
    if let some pf ← proveClosedDecideKernel? ty then
      m.assign pf; return true
    if ← FC.Wnf.tryCloseGoalTier1 m then return true
    -- Bounded pure `Wnf.runOmegaWithBounds` (15k heartbeats, ZERO Meta.Grind)
    let isArith := ty.eq?.isSome || ty.isAppOfArity ``Ne 3 ||
      ty.isAppOfArity ``LT.lt 4 || ty.isAppOfArity ``LE.le 4 ||
      ty.isAppOfArity ``GT.gt 4 || ty.isAppOfArity ``GE.ge 4
    if isArith then
      let okOm ← withBoundedFcallHeartbeats 15000 do
        FC.Wnf.runOmegaWithBounds m
        return true
      if okOm.isSome && (← m.isAssigned) then return true
    return false
  unless ok do restoreState saved
  return ok

/-- Pure-`MetaM` normalization of `Val (.bits n) → BitVec n` + `FC.Head.reduceSmall` on newly
introduced local declarations (no `SymM` / `Meta.Grind` spinup). -/
private def normNewDeclsPure (m0 : MVarId) (parent : LocalContext) : MetaM MVarId := do
  let mut m := m0
  for d in lctxDecls (← m.getDecl).lctx do
    if parent.contains d.fvarId then continue
    let ty ← m.withContext do instantiateMVars d.type
    let ty1 := FC.Head.reduceSmall ty
    let ty2 ← m.withContext do
      Meta.transform ty1 (pre := fun e => do
        if e.isAppOfArity ``LeanQbe.T.Val 1 && !e.appArg!.hasLooseBVars then
          let t ← withReducible (whnf e.appArg!)
          if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
            return .done (mkApp (mkConst ``BitVec) t.appArg!)
        return .continue)
    if ty2 != ty then
      if ← m.withContext (withNewMCtxDepth (withDefault (isDefEq ty2 ty))) then
        m ← m.replaceLocalDeclDefEq d.fvarId ty2
  return m

/-- Resolve a top-level `ite` continuation goal purely from `lctx` without `Meta.Grind`. -/
private def tryResolveItePure (m : MVarId) : MetaM MVarId := m.withContext do
  let ty := (← instantiateMVars (← m.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``ite 5 do return m
  let α := ty.getArg! 0; let cond := ty.getArg! 1; let dec := ty.getArg! 2
  let tBranch := ty.getArg! 3; let eBranch := ty.getArg! 4
  let mPos ← mkFreshExprSyntheticOpaqueMVar cond
  if ← tryClosePureTaskFast mPos.mvarId! then
    let eq ← mkAppOptM ``fc_ite_pos
      #[some α, some cond, some dec, some tBranch, some eBranch, some mPos]
    return ← m.replaceTargetEq tBranch eq
  let mNeg ← mkFreshExprSyntheticOpaqueMVar (mkNot cond)
  if ← tryClosePureTaskFast mNeg.mvarId! then
    let eq ← mkAppOptM ``fc_ite_neg
      #[some α, some cond, some dec, some tBranch, some eBranch, some mNeg]
    return ← m.replaceTargetEq eBranch eq
  return m

/-- Pure-`MetaM` `O(N)` `SepCtx` fast path for `fcall` / `fcall!` BEFORE spinning up `Meta.Grind`.
Returns `some goals` if all spatial preconditions matched via `AC.lean` `SepCtx` and all
existential metavariables were resolved; otherwise restores state and returns `none` for full
`Meta.Grind` fallback. -/
private def tryFcallSepCtxFastPath? (g0 : MVarId) (spec? : Option Expr) (using? : Option Expr)
    (v2 : Bool) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let (args, callExpr, roPsi?) ← g0.withContext do
      if let some (ra, ce) ← wpRoIndHead? g0 then pure (ra, ce, some (ra[0]!, some ra[2]!))
      else if let some (ra, ce) ← wpRoHead? g0 then pure (ra, ce, some (ra[0]!, none))
      else if let some (wa, ce) ← wpHead? g0 then pure (wa, ce, none)
      else throwError "not wp"
    unless callExpr.isAppOfArity ``LeanQbe.T.Expr.call 9 do
      restoreState saved; return none
    let parent := (← g0.getDecl).lctx
    let Γ := if roPsi?.isSome then args[1]! else args[0]!
    let hSpec ← g0.withContext do
      match spec? with | some h => pure h | none => resolveCalleeHyp Γ (callExpr.getArg! 3)
    let (gSpec0, extraGoals, postHead, qFv, contLam) ←
      stepCallSitePure g0 args callExpr hSpec roPsi?
    let gSpec ← gSpec0.withContext do
      let ty0 ← instantiateMVars (← gSpec0.getType)
      let ty1 := FC.Head.reduceSmall (← unfoldSpecHead ty0)
      let ty2 := FC.Head.reduceSmall (← unfoldSpecHead ty1)
      if ty2 != ty0 then gSpec0.replaceTargetDefEq ty2 else pure gSpec0
    let contsRef ← IO.mkRef (#[] : Array MVarId)
    let spatialRef ← IO.mkRef (#[] : Array MVarId)
    let pureRef ← IO.mkRef (#[] : Array MVarId)
    let sk ← gSpec.withContext do
      peelCallSpecPure postHead (← instantiateMVars (← gSpec.getType)) contsRef spatialRef pureRef
    gSpec.assign sk
    let conts ← contsRef.get
    let spatials ← spatialRef.get
    let pures ← pureRef.get
    if conts.isEmpty then
      restoreState saved; return none
    -- Solve non-spatial mvar-resolving pure tasks first if any
    for p in pures do
      let pTy ← p.withContext do instantiateMVars (← p.getType)
      if pTy.hasExprMVar then
        let mut overlapsSpatial := false
        let pMVs ← p.withContext (getMVarsNoDelayed pTy)
        for gt in spatials do
          let gtMVs ← gt.withContext (getMVarsNoDelayed (← instantiateMVars (← gt.getType)))
          if pMVs.any gtMVs.contains then overlapsSpatial := true; break
        if !overlapsSpatial then
          discard <| tryClosePureTaskFast p
    -- Solve EVERY spatial precondition via `O(N)` `SepCtx` (ZERO `Meta.Grind`!)
    let mut didUnfoldTgt := false
    let mut didPerm := false
    for gt in spatials do
      let (ok, unf, perm) ← solveSpatialTaskViaSepCtx? gt using? v2
      unless ok do
        restoreState saved; return none
      didUnfoldTgt := didUnfoldTgt || unf
      didPerm := didPerm || perm
    -- Close pure preconditions (2 passes in case one resolves a remaining mvar)
    for _ in [:2] do
      let mut progressed := false
      for p in pures do
        if ← p.isAssigned then continue
        if ← tryClosePureTaskFast p then progressed := true
      unless progressed do break
    -- Collect remaining pure goals; if ANY pure precondition was not closed purely, fall back
    -- to `Meta.Grind` so arithmetic/congruence pure preconditions are discharged identically.
    for p in pures do
      if ← p.isAssigned then continue
      restoreState saved; return none
    -- Also check continuations don't contain unresolved non-Prop mvars from failed peeling
    for cg in conts do
      let cTy ← cg.withContext do instantiateMVars (← cg.getType)
      if cTy.hasExprMVar then
        restoreState saved; return none
    -- Intro and normalize continuations purely in `MetaM`
    let mut finalConts : List MVarId := []
    for cg in conts do
      let cg0 ← unfoldFcallQ cg qFv contLam
      let cg1 ← tryResolveItePure cg0
      -- Fall back to full `normCallSpecGoal` + `Meta.Grind` if continuation is an unresolved
      -- `ite`/`dite` or starts with a `let` binder (which `Sym.dsimp` zeta-reduces).
      let needFallback ← cg1.withContext do
        let t := (← instantiateMVars (← cg1.getType)).cleanupAnnotations
        return t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 || t.isLet
      if needFallback then
        restoreState saved; return none
      let (_, cg2) ← cg1.intros
      let cg3 ← normNewDeclsPure cg2 parent
      let cg4 ← splitNew cg3 parent
      let mut cg5 := cg4
      if didUnfoldTgt || didPerm then
        for d in lctxDecls (← cg5.getDecl).lctx do
          if parent.contains d.fvarId || d.isLet then continue
          let isSp ← cg5.withContext do
            return (← FC.spatialView? (← instantiateMVars d.type).cleanupAnnotations).isSome
          unless isSp do continue
          let mut unfolded := false
          if didUnfoldTgt then
            let unfRes? ← cg5.withContext do
              let dTy := (← instantiateMVars d.type).cleanupAnnotations
              let some (pPred, dMem) ← FC.spatialView? dTy | return none
              let (pPred', hP?) ← normSpatialPred 4 pPred
              let some hP := hP? | return none
              let newTy := mkApp pPred' dMem
              let newPf ← FC.castHeap d.toExpr (some hP) dMem
              return some (newTy, newPf)
            if let some (newTy, newPf) := unfRes? then
              let gAss ← cg5.assert `hm newTy newPf
              let (_, gInt) ← gAss.intro1P
              cg5 ← gInt.tryClear d.fvarId
              unfolded := true
          if !unfolded && didPerm && d.userName.hasMacroScopes then
            -- Match `repackPostHeap`'s accessible `hm` naming when `SepCtx` permuted/reassociated
            -- the heap (preserves `rename_i` counts & `framecalc using hm` in `fcall!` callers).
            cg5 ← cg5.rename d.fvarId `hm
      let cg6 ← FC.Head.normStoppedGoal cg5
      finalConts := finalConts ++ [cg6]
    let extraGoals ← extraGoals.mapM (unfoldFcallQ · qFv contLam)
    return some (finalConts ++ extraGoals)
  catch e =>
    restoreState saved
    if e.isInterrupt then throw e
    return none

/-! ### Integrated `{0, 1}` OOM Call Postprocessing (`OomFrame` Style A & Style B) -/

private def isBv64LitFcall (e : Expr) (n : Nat) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      if let some v ← Meta.getNatValue? (e.getArg! 1) then return v == n
  return false

private def matchRcEq01Fcall? (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let some (_, lhs, rhs) := e.cleanupAnnotations.eq? | return none
  if ← isBv64LitFcall rhs 0 then return some (true, lhs)
  if ← isBv64LitFcall lhs 0 then return some (true, rhs)
  if ← isBv64LitFcall rhs 1 then return some (false, lhs)
  if ← isBv64LitFcall lhs 1 then return some (false, rhs)
  return none

private def isRc01DisjFcall (e : Expr) : MetaM Bool := do
  let e := e.cleanupAnnotations
  if !e.isAppOfArity ``Or 2 then return false
  let some (b1, r1) ← matchRcEq01Fcall? (e.getArg! 0) | return false
  let some (b2, r2) ← matchRcEq01Fcall? (e.getArg! 1) | return false
  if b1 == b2 then return false
  withNewMCtxDepth (isDefEq r1 r2)

private def specializeOomPostHypsFcall (g0 : MVarId) (preFVars : FVarIdSet) : MetaM MVarId := do
  let mut g := g0
  let candFVs : Array FVarId ← g.withContext do
    let mut arr : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      arr := arr.push d.fvarId
    pure arr
  for fv in candFVs do
    let act? ← g.withContext do
      let some d := (← getLCtx).find? fv | return none
      let tyW := (← instantiateMVars d.type).cleanupAnnotations
      if tyW.isAppOfArity ``And 2 then
        let t1 := (tyW.getArg! 0).cleanupAnnotations
        let t2 := (tyW.getArg! 1).cleanupAnnotations
        if let .forallE _ dom1 _ _ := t1 then
          if let some (_, l, r) := dom1.cleanupAnnotations.eq? then
            if ← withNewMCtxDepth (isDefEq l r) then
              let lhsPf := mkApp3 (mkConst ``And.left) (tyW.getArg! 0) (tyW.getArg! 1) (.fvar fv)
              let pf := mkApp lhsPf (← mkEqRefl l)
              return some (d.userName, ← inferType pf, pf)
        if let .forallE _ dom2 _ _ := t2 then
          if let some (_, l, r) := dom2.cleanupAnnotations.eq? then
            if ← withNewMCtxDepth (isDefEq l r) then
              let rhsPf := mkApp3 (mkConst ``And.right) (tyW.getArg! 0) (tyW.getArg! 1) (.fvar fv)
              let pf := mkApp rhsPf (← mkEqRefl l)
              return some (d.userName, ← inferType pf, pf)
      if let .forallE _ dom _ _ := tyW then
        if let some (_, l, r) := dom.cleanupAnnotations.eq? then
          if ← withNewMCtxDepth (isDefEq l r) then
            let pf := mkApp (.fvar fv) (← mkEqRefl l)
            return some (d.userName, ← inferType pf, pf)
      return none
    if let some (nm, pfTy, pf) := act? then
      let gAss ← g.assert nm pfTy pf
      let (newFv, gInt) ← gAss.intro1P
      g ← try gInt.clear fv catch _ => pure gInt
      let tyW ← g.withContext do instantiateMVars (← newFv.getDecl).type
      if tyW.isAppOfArity ``And 2 then
        let gs ← g.cases newFv
        if let some sg := gs[0]? then g := sg.mvarId
  return g

private def substEqFVarSafe (g : MVarId) (eqFv : FVarId) : TacticM MVarId := do
  try
    return (← substCore g eqFv (symm := false) (tryToSkip := false)).2
  catch _ =>
    try
      return (← substCore g eqFv (symm := true) (tryToSkip := false)).2
    catch _ =>
      return g

/-- Integrated `OomFrame` `{0, 1}` fallible-call postprocessor for `fcall!`:
- **Style A** (e.g. FLINT): continuation target is `(rc = 1#64 → … → wp …) ∧ (rc = 0#64 → … → wp …)`
  (or `(scnt = 0#64 → …) ∧ (scnt ≠ 0#64 → …)`): splits `And`, intros & substitutes `rc`, prunes
  dead `jnz` arms in `O(1)` via `stepOomGuardPrune?`, runs `fcallOomPostHookRef`, and discharges
  the failure branch with `onFail?` if provided.
- **Style B** (e.g. `OomFrame` / `Cpc`): newly introduced `rc = 0#64 ∨ rc = 1#64` hyp when
  `onFail?` is provided: splits the disjunction, substitutes `rc`, prunes dead `jnz` arms,
  specializes `{0, 1}` implications, runs `fcallOomPostHookRef`, and discharges the `0#64` branch
  with `onFail?`. -/
private def applyFcallOomPost (gCont : MVarId) (preFVars : FVarIdSet)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq)) : TacticM (List MVarId) := do
  let postHook ← fcallOomPostHookRef.get
  let tgtW ← gCont.withContext do return (← instantiateMVars (← gCont.getType)).cleanupAnnotations
  -- Style A: continuation target is `And a b`
  if tgtW.isAppOfArity ``And 2 then
    let a := tgtW.getArg! 0; let b := tgtW.getArg! 1
    let isContPair ← gCont.withContext do
      return (← isCallCont (mkConst ``LeanQbe.T.wp) a) &&
        (← isCallCont (mkConst ``LeanQbe.T.wp) b)
    if isContPair then
      let [g1, g2] ← gCont.apply (mkConst ``And.intro) | return [gCont]
      let processStyleABranch (gB0 : MVarId) : TacticM (MVarId × Option Bool) := do
        let parentB := (← gB0.getDecl).lctx
        let (newIds, gB1) ← gB0.intros
        let mut gB := gB1
        let mut isZero? : Option Bool := none
        for fid in newIds do
          let eqInfo? ← gB.withContext do
            let some d := (← getLCtx).find? fid | return none
            let dTy ← instantiateMVars d.type
            match ← matchRcEq01Fcall? dTy with
            | some (z, rcE) => return some (z, rcE.isFVar)
            | none =>
              if let some (_, la, ra) := unwrapNe? dTy then
                if (← isBv64LitFcall ra 0) || (← isBv64LitFcall la 0) then
                  return some (false, false)
              return none
          if let some (z, canSubst) := eqInfo? then
            if isZero?.isNone then isZero? := some z
            if canSubst then
              gB ← substEqFVarSafe gB fid
        if let some gPruned ← stepOomGuardPrune? gB then
          gB := gPruned
        gB ← splitNew gB parentB
        gB ← postHook gB
        gB ← FC.Head.normStoppedGoal gB
        return (gB, isZero?)
      let (b1, z1?) ← processStyleABranch g1
      let (b2, z2?) ← processStyleABranch g2
      match onFail? with
      | none => return [b1, b2]
      | some failTac =>
        let (gFail, gOk) := match z1?, z2? with
          | some true, _ => (b1, b2)
          | _, some true => (b2, b1)
          | some false, _ => (b2, b1)
          | _, some false => (b1, b2)
          | _, _ => (b2, b1)
        setGoals [gFail]
        evalTactic failTac
        let failRem ← getUnsolvedGoals
        return failRem ++ [gOk]
  -- Style B: `on_fail` supplied with a newly introduced `rc = 0#64 ∨ rc = 1#64` hypothesis
  let some failTac := onFail? | return [gCont]
  let h01Fv? : Option FVarId ← gCont.withContext do
    for d in (← getLCtx).decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      if ← isRc01DisjFcall (← instantiateMVars d.type) then
        return some d.fvarId
    return none
  let some h01Fv := h01Fv?
    | throwError
        "fcall! (on_fail): could not find `\{0, 1}` return disjunction or Style-A branch pair"
  let subgoals ← gCont.cases h01Fv
  if subgoals.size != 2 then
    throwError "fcall! (on_fail): splitting `rc = 0#64 ∨ rc = 1#64` did not produce 2 goals"
  let mut gZero? : Option MVarId := none
  let mut gOne? : Option MVarId := none
  for sg in subgoals do
    let mut gB := sg.mvarId
    let eqFv := sg.fields[0]!.fvarId!
    let isZero ← gB.withContext do
      match ← matchRcEq01Fcall? (← instantiateMVars (← eqFv.getDecl).type) with
      | some (z, _) => pure z
      | none => throwError "fcall! (on_fail): unexpected branch hypothesis"
    gB ← substEqFVarSafe gB eqFv
    if let some gPruned ← stepOomGuardPrune? gB then
      gB := gPruned
    gB ← specializeOomPostHypsFcall gB preFVars
    gB ← postHook gB
    gB ← FC.Head.normStoppedGoal gB
    if isZero then gZero? := some gB else gOne? := some gB
  let some gZero := gZero? | throwError "fcall! (on_fail): missing `rc = 0#64` branch"
  let some gOne := gOne? | throwError "fcall! (on_fail): missing `rc = 1#64` branch"
  setGoals [gZero]
  evalTactic failTac
  let failRem ← getUnsolvedGoals
  return failRem ++ [gOne]

public def runGrindFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq) := none)
    (explicitV2 : Bool := false) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let preFVars : FVarIdSet := parent.foldl (fun s d => s.insert d.fvarId) {}
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  let res ← if ind then runFcallIndGoalImpl g spec? using? (v2 := v2)
            else if tbl then runFcallTblGoalImpl g spec? using? (v2 := v2)
            else runFcallGoalImpl g spec? using? (v2 := v2)
  if onFail?.isSome || explicitV2 then
    if let some firstG := res.head? then
      let rest := res.tail
      let postMs ← Tactic.run firstG.mvarId do
        setGoals (← applyFcallOomPost (← getMainGoal) preFVars onFail?)
      let postGs ← postMs.mapM (childGoal g parent)
      Elab.Tactic.Grind.replaceMainGoal (postGs ++ rest)
      return
  Elab.Tactic.Grind.replaceMainGoal res

public def runTacFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false)
    (onFail? : Option (TSyntax ``Parser.Tactic.tacticSeq) := none)
    (explicitV2 : Bool := false) :
    TacticM Unit := do
  let gs0 ← getUnsolvedGoals
  let some g := gs0.head? | throwNoGoalsToBeSolved
  let restGoals := gs0.tail
  let decl ← g.getDecl
  let preFVars : FVarIdSet := decl.lctx.foldl (fun s d => s.insert d.fvarId) {}
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  -- Tier-0 pure-`MetaM` `O(N)` `SepCtx` fast path for `fcall!` BEFORE spinning up `Meta.Grind`!
  let residual ←
    if explicitV2 && !tbl && !ind then
      match ← tryFcallSepCtxFastPath? g spec? using? v2 with
      | some gs => pure gs
      | none =>
        let p := some (decl.lctx, decl.localInstances, {})
        FC.runIsolated g fun eg => do
          let gs ← runFcallGoalImpl { eg with mvarId := g } spec? using? p v2
          return gs.map (·.mvarId)
    else
      let p := some (decl.lctx, decl.localInstances, {})
      FC.runIsolated g fun eg => do
        let gs ← if ind then runFcallIndGoalImpl { eg with mvarId := g } spec? using? p v2
                 else if tbl then runFcallTblGoalImpl { eg with mvarId := g } spec? using? p v2
                 else runFcallGoalImpl { eg with mvarId := g } spec? using? p v2
        return gs.map (·.mvarId)
  if onFail?.isSome || explicitV2 then
    if let some firstM := residual.head? then
      let rest := residual.tail
      let postMs ← applyFcallOomPost firstM preFVars onFail?
      setGoals (postMs ++ rest ++ restGoals)
      return
  setGoals (residual ++ restGoals)

end FC.C0Stepper

end
