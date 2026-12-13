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

private def stepCallSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (roPsi? : Option (Expr × Option Expr) := none) :
    Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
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
  let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Γ #[f, as, bs, vs, m, contLam, X])
  let (pf, headC) ← match roPsi? with
    | none =>
      pure (← mkAppOptM ``FC.Head.head_wp_call
        #[some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
          some cargs, some vs, some k, some hvs, some mv],
        mkConst ``LeanQbe.T.wp)
    | some (ro, none) =>
      pure (← mkAppOptM `FC.Head.head_wpRo_call
        #[some ro, some Γ, some rs, some Q, some X, some m, some as, some bs, some hint, some f,
          some cargs, some vs, some k, some hvs, some mv],
        mkConst ``LeanQbe.T.wpRo)
    | some (ro, some Ψ) =>
      pure (← mkAppOptM `FC.Head.head_wpRoInd_call
        #[some ro, some Γ, some Ψ, some rs, some Q, some X, some m, some as, some bs, some hint,
          some f, some cargs, some vs, some k, some hvs, some mv],
        mkConst ``LeanQbe.T.wpRoInd)
  g.assign pf
  let gCall := mv.mvarId!
  let subgoals ← gCall.apply hSpec
  let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
  let some gSpec := subgoals.head? | throwError "fcall: spec lemma left no spec goal"
  return (gSpec, subgoals.tail, headC)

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
  let ty ← whnfR (ty.cleanupAnnotations.headBeta)
  if ty.isForall then
    forallTelescopeReducing ty fun _ body => isCallCont postHead body
  else if ty.isAppOfArity ``ite 5 || ty.isAppOfArity ``dite 5 then
    let t := ty.getArg! 3
    let e := ty.getArg! 4
    return (← isCallCont postHead t) || (← isCallCont postHead e)
  else
    let fn := ty.getAppFn
    if fn.isConstOf ``LeanQbe.T.wp || fn.isConstOf ``LeanQbe.T.wpRo ||
        fn.isConstOf ``LeanQbe.T.wpRoInd then return true
    return fn == postHead

private partial def peelCallSpec (postHead : Expr) (ty : Expr) :
    FC.GrindContextM Expr := FC.withCtx do
  let ty := (← instantiateMVars ty).cleanupAnnotations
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

private def finishFcallGoal (g : Meta.Grind.Goal) (parent : LocalContext)
    (gSpec : MVarId) (extraGoals : List MVarId) (postHead : Expr) (using? : Option Expr)
    (pendingDecls? : Option (LocalContext × LocalInstances × LocalContext)) (v2 : Bool) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let gSpec ← Elab.Tactic.Grind.liftGrindM (normCallSpecGoal gSpec v2)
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
    let cg ← tryResolveIteGoal cg
    let (_, m1) ← cg.mvarId.intros
    let cg1 ← childGoal g parent m1
    let cg2 ← repackPostHeap cg1 parent savedSteps v2 carves
    if focusTokens.isEmpty then
      return cg2
    let mUnf ← (← FC.postHeapUnfocusHookRef.get) cg2.mvarId parent focusTokens
    return { cg2 with mvarId := mUnf }
  let extraGrindGoals ← extraGoals.mapM (childGoal g parent)
  return finalConts ++ pureGoals ++ extraGrindGoals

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
  let (gSpec, extraGoals, postHead) ← Elab.Tactic.Grind.liftGrindM <|
    stepCallSite g.mvarId args callExpr hSpec roPsi?
  finishFcallGoal g parent gSpec extraGoals postHead using? pendingDecls? v2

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

public def runGrindFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let spec? ← g.mvarId.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.mvarId.withContext do u.mapM (FC.elabUsing ·)
  let res ← if ind then runFcallIndGoalImpl g spec? using? (v2 := v2)
            else if tbl then runFcallTblGoalImpl g spec? using? (v2 := v2)
            else runFcallGoalImpl g spec? using? (v2 := v2)
  Elab.Tactic.Grind.replaceMainGoal res

public def runTacFcallImpl (h u : Option Term) (v2 : Bool)
    (tbl : Bool := false) (ind : Bool := false) :
    TacticM Unit := do
  let g ← getMainGoal
  let decl ← g.getDecl
  let spec? ← g.withContext do h.mapM (FC.elabUsing ·)
  let using? ← g.withContext do u.mapM (FC.elabUsing ·)
  let p := some (decl.lctx, decl.localInstances, {})
  let residual ← FC.runIsolated g fun eg => do
    let gs ← if ind then runFcallIndGoalImpl { eg with mvarId := g } spec? using? p v2
             else if tbl then runFcallTblGoalImpl { eg with mvarId := g } spec? using? p v2
             else runFcallGoalImpl { eg with mvarId := g } spec? using? p v2
    return gs.map (·.mvarId)
  replaceMainGoal residual

end FC.C0Stepper

end
