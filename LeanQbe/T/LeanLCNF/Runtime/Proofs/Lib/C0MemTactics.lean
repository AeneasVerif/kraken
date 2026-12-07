/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import LeanQbe.T.Logic.C0StepAttr

/-!
# Shared LeanLCNF C0 Mem-Stepper (`Runtime.Proofs.Lib.C0MemTactics`)

Self-contained head-stepper (`lc_hstep`, `lc_hcstep`, `lc_hsteps`, `lc_hsteps!`,
`lc_hsteps_nogrp`, `lc_hstraight`) combining `FC.HeadCore` pure stepping with
`@[c0_load]` / `@[c0_store]` discharging via abstracted `ac_rfl` and `FC.Head.runHeadBound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public meta section

private partial def lcSepLeaves (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    let n := e.getAppNumArgs
    lcSepLeaves (e.getArg! (n - 2)) ++ lcSepLeaves (e.getArg! (n - 1))
  else [e]

private def mkLcSepTree (sepFn : Lean.Expr) : List Lean.Expr → Option Lean.Expr
  | [] => none
  | [x] => some x
  | x :: xs => (mkLcSepTree sepFn xs).map (Lean.mkApp2 sepFn x ·)

private partial def abstractLcSep (e : Lean.Expr) (xs : Array Lean.Expr) (i : Nat) :
    Lean.Expr × Nat :=
  let e' := e.consumeMData
  if e'.isAppOf ``Std.ExtHashMap.sep && e'.getAppNumArgs ≥ 2 then
    let n := e'.getAppNumArgs
    let fn := e'.appFn!.appFn!
    let (l, i1) := abstractLcSep (e'.getArg! (n - 2)) xs i
    let (r, i2) := abstractLcSep (e'.getArg! (n - 1)) xs i1
    (Lean.mkApp2 fn l r, i2)
  else
    (xs[i]!, i + 1)

private def lcFootprints : Lean.Elab.Tactic.TacticM (Array Lean.Name) :=
    Lean.Elab.Tactic.withMainContext do
  let mut keys : Array Lean.Name := #[]
  for d in (← Lean.getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t := (← Lean.instantiateMVars d.type).consumeMData
    if t.isAppOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 3 then
      let p := t.appFn!.consumeMData
      for c in lcSepLeaves p do
        if let some k := c.getAppFn.consumeMData.constName? then
          unless keys.contains k do keys := keys.push k
  return keys

private def lcCloseSepHyp (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM Bool :=
  g.withContext do
    if ← g.isAssigned then return true
    let s0 ← Lean.Elab.Tactic.saveState
    try Lean.Meta.withReducible g.assumption; return true catch _ => s0.restore
    let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData
    unless ty.isAppOf ``Std.ExtHashMap.sep && ty.getAppNumArgs ≥ 3 do return false
    let n := ty.getAppNumArgs
    let P := ty.getArg! (n - 3)
    let R := ty.getArg! (n - 2)
    let m := ty.getArg! (n - 1)
    let pFn := P.getAppFn.consumeMData
    for d in (← Lean.getLCtx).decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let dt := (← Lean.instantiateMVars d.type).consumeMData
      unless dt.isAppOf ``Std.ExtHashMap.sep && dt.getAppNumArgs ≥ 3 do continue
      let dn := dt.getAppNumArgs
      unless ← Lean.Meta.withReducible (Lean.Meta.isDefEq (dt.getArg! (dn - 1)) m) do continue
      let dtPred := dt.appFn!
      let sepFn := dtPred.appFn!.appFn!
      let leaves := lcSepLeaves dtPred
      for idx in [:leaves.length] do
        let lFn := leaves[idx]!.getAppFn.consumeMData
        if lFn.isConst && pFn.isConst && lFn.constName! != pFn.constName! then continue
        let s ← Lean.Elab.Tactic.saveState
        try
          if ← Lean.Meta.withReducible (Lean.Meta.isDefEq leaves[idx]! P) then
            if let some R' := mkLcSepTree sepFn (leaves.eraseIdx idx) then
              if ← Lean.Meta.withReducible (Lean.Meta.isDefEq R R') then
                let leavesArr := leaves.toArray
                let leafTys ← leavesArr.mapM fun e => (Lean.Meta.inferType e : Lean.Meta.MetaM _)
                let decls := leafTys.mapIdx fun i t =>
                  (Lean.Name.mkSimple s!"_rsep{i}", fun _ => pure t)
                let eqProof? ← Lean.Meta.withLocalDeclsD decls fun xs => do
                  let (absDt, _) := abstractLcSep dtPred xs 0
                  let some absR := mkLcSepTree sepFn (xs.toList.eraseIdx idx) | return none
                  let absTarget := Lean.mkApp2 sepFn xs[idx]! absR
                  let eqGoal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq absDt absTarget)
                  Lean.Elab.Tactic.setGoals [eqGoal.mvarId!]
                  Lean.Elab.Tactic.evalTactic (← `(tactic| ac_rfl))
                  if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then
                    let lam ← Lean.Meta.mkLambdaFVars xs (← Lean.instantiateMVars eqGoal)
                    return some (Lean.mkAppN lam leavesArr)
                  return none
                if let some eqProof := eqProof? then
                  let prf ← Lean.Meta.mkAppM ``LeanQbe.T.sep_cast #[Lean.mkFVar d.fvarId, eqProof]
                  if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) (← g.getType) then
                    g.assign prf
                    return true
        catch _ => pure ()
        s.restore
    return false

private def lcCloseBoundFast (g : Lean.MVarId) (useBound : Bool) :
    Lean.Elab.Tactic.TacticM Bool := do
  if ← g.isAssigned then return true
  let s ← Lean.Elab.Tactic.saveState
  try g.assumption; return true catch _ => s.restore
  let s2 ← Lean.Elab.Tactic.saveState
  try g.refl; return true catch _ => s2.restore
  if useBound then
    let s3 ← Lean.Elab.Tactic.saveState
    try
      Lean.Elab.Tactic.setGoals [g]
      FC.Head.runHeadBound
      if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then return true
      s3.restore; return false
    catch _ => s3.restore; return false
  else return false

private def lcTryMemLemma (g : Lean.MVarId) (nm : Lean.Name) (useBound : Bool) :
    Lean.Elab.Tactic.TacticM Bool := do
  let s ← Lean.Elab.Tactic.saveState
  let gs ← try Lean.Meta.withReducible <| g.apply (← Lean.Meta.mkConstWithFreshMVarLevels nm)
    catch _ => s.restore; return false
  for g' in gs do
    let rawTy ← Lean.instantiateMVars (← g'.getType)
    let ty := rawTy.consumeMData
    if ty.isAppOf ``Std.ExtHashMap.sep then
      let g'' ← if rawTy.isMData then g'.change ty (checkDefEq := false) else pure g'
      unless ← lcCloseSepHyp g'' do s.restore; return false
  for g' in gs do
    if ← g'.isAssigned then continue
    let rawTy ← Lean.instantiateMVars (← g'.getType)
    let g'' ← if rawTy.isMData then g'.change rawTy.consumeMData (checkDefEq := false) else pure g'
    if ← Lean.Meta.isProp (← g''.getType) then
      unless ← lcCloseBoundFast g'' useBound do s.restore; return false
  for g' in gs do
    unless ← g'.isAssigned do s.restore; return false
  return true

private def lcMemSolve (isLoad : Bool) (g : Lean.MVarId) (addr : Lean.Expr)
    (useBound : Bool) : Lean.Elab.Tactic.TacticM (Except String Unit) := do
  Lean.Elab.Tactic.setGoals [g]
  let keys ← lcFootprints
  let env ← Lean.getEnv
  let mut tried : Lean.NameSet := {}
  let tryBatch (lems : Array Lean.Name) (tr : Lean.NameSet) :
      Lean.Elab.Tactic.TacticM (Bool × Lean.NameSet) := do
    let mut t := tr
    for nm in lems do
      if t.contains nm then continue
      t := t.insert nm
      if ← lcTryMemLemma g nm useBound then return (true, t)
    return (false, t)
  for k in keys do
    let (ok, tr) ← tryBatch (LeanQbe.T.C0Step.c0MemLemmasForAddr env isLoad k addr) tried
    tried := tr
    if ok then return .ok ()
  for k in keys do
    let (ok, tr) ← tryBatch (LeanQbe.T.C0Step.c0MemLemmas env isLoad k) tried
    tried := tr
    if ok then return .ok ()
  return .error s!"lc_hstep: no @[{if isLoad then "c0_load" else "c0_store"}] lemma closed mem goal"

private def lcClearStaleMem (m0 : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit :=
    Lean.Elab.Tactic.withMainContext do
  let .fvar mId := m0 | return
  for d in (← Lean.getLCtx).decls.toArray.reverse do
    let some d := d | continue
    let t ← Lean.instantiateMVars d.type
    if t.isAppOf ``Std.ExtHashMap.sep && t.appArg! == m0 then
      try Lean.Elab.Tactic.liftMetaTactic1 fun g => some <$> g.clear d.fvarId catch _ => pure ()
  try Lean.Elab.Tactic.liftMetaTactic1 fun g => some <$> g.clear mId catch _ => pure ()

private def lcSolveMemHead (g : Lean.MVarId) (useBound : Bool) :
    Lean.Elab.Tactic.TacticM (Except String Unit) := g.withContext do
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return .error "lc_hstep: not a wp goal"
  let wpArgs := ty.getAppArgs
  let Γ := wpArgs[0]!; let rs := wpArgs[1]!; let Q := wpArgs[2]!
  let X := wpArgs[3]!; let m := wpArgs[5]!
  let e ← FC.Head.whnfHeadExpr wpArgs[4]!
  let s ← Lean.Elab.Tactic.saveState
  match e.getAppFn.constName? with
  | some ``LeanQbe.T.Expr.load =>
    if e.getAppNumArgs != 6 then return .error "lc_hstep: bad load arity"
    let t := e.getArg! 3; let a := e.getArg! 4; let k := e.getArg! 5
    let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
    let vMVar ← Lean.Meta.mkFreshExprMVar (some (FC.Head.mkValTy t))
    let (hl, hk) ← FC.Head.assignHead2 g ``FC.Head.head_wp_load
      #[Γ, rs, Q, X, m, t, a, addr, k, vMVar,
        FC.Head.mkRefl0 (FC.Head.mkBvTy (Lean.mkNatLit 64)) addr]
    match ← lcMemSolve true hl addr useBound with
    | .ok () => Lean.Elab.Tactic.setGoals [hk]; return .ok ()
    | .error msg => s.restore; return .error msg
  | some ``LeanQbe.T.Expr.store =>
    if e.getAppNumArgs != 7 then return .error "lc_hstep: bad store arity"
    let t := e.getArg! 3; let v := e.getArg! 4; let a := e.getArg! 5; let k := e.getArg! 6
    let val := FC.Head.reduceArgVal t v
    let addr := FC.Head.reduceArgVal (Lean.mkConst ``LeanQbe.T.i64) a
    let memTy ← Lean.Meta.inferType m
    let memPredTy := Lean.Expr.forallE `m memTy (.sort Lean.Level.zero) .default
    let pMVar ← Lean.Meta.mkFreshExprMVar (some memPredTy)
    let rMVar ← Lean.Meta.mkFreshExprMVar (some memPredTy)
    let (hs, hk) ← FC.Head.assignHead2 g ``FC.Head.head_wp_store
      #[Γ, rs, Q, X, m, t, v, a, val, addr, k, pMVar, rMVar,
        FC.Head.mkRefl0 (FC.Head.mkValTy t) val,
        FC.Head.mkRefl0 (FC.Head.mkBvTy (Lean.mkNatLit 64)) addr]
    match ← lcMemSolve false hs addr useBound with
    | .ok () =>
      let (_, hk') ← hk.intro `m
      let (hMemId, hk'') ← hk'.intro `hm
      Lean.Elab.Tactic.setGoals [hk'']
      let hasEmp ← hk''.withContext do
        let hmTy ← Lean.instantiateMVars (← hMemId.getType)
        return hmTy.isAppOf ``Std.ExtHashMap.sep &&
          (lcSepLeaves hmTy.appFn!).any (·.consumeMData.isConstOf ``Std.ExtHashMap.emp)
      if hasEmp then
        let hIdent := Lean.mkIdent `hm
        Lean.Elab.Tactic.evalTactic
          (← `(tactic| try simp only [Std.ExtHashMap.sep_emp] at $hIdent:ident))
      lcClearStaleMem m
      return .ok ()
    | .error msg => s.restore; return .error msg
  | _ => return .error "lc_hstep: not a load/store"

private def lcNormGoal (g : Lean.MVarId) : Lean.Elab.Tactic.TacticM Lean.MVarId := do
  let g ← FC.Head.normStoppedGoal g
  let s ← Lean.Elab.Tactic.saveState
  try
    Lean.Elab.Tactic.setGoals [g]
    Lean.Elab.Tactic.evalTactic (← `(tactic| try simp (config := {
      proj := false, zeta := false, zetaDelta := false, beta := false, iota := false }) only
      [LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.lift3,
       LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm]))
    match (← Lean.Elab.Tactic.getUnsolvedGoals) with
    | [g'] => return g'
    | _ => s.restore; return g
  catch _ => s.restore; return g

private def lcStepOnce (cfg : FC.HeadCore.HeadStepConfig := {}) :
    Lean.Elab.Tactic.TacticM Bool := do
  let g ← Lean.Elab.Tactic.getMainGoal
  Lean.Elab.Tactic.setGoals [g]
  match ← FC.HeadCore.headStepOnceRes cfg with
  | .progressed =>
    Lean.Elab.Tactic.setGoals
      (← (← Lean.Elab.Tactic.getUnsolvedGoals).mapM lcNormGoal)
    return true
  | .stuck => return false
  | .memFailed _ =>
    let g ← FC.Head.normStoppedGoal g
    Lean.Elab.Tactic.setGoals [g]
    match ← lcSolveMemHead g cfg.useBound with
    | .ok () =>
      Lean.Elab.Tactic.setGoals
        (← (← Lean.Elab.Tactic.getUnsolvedGoals).mapM lcNormGoal)
      return true
    | .error msg => Lean.throwError msg

private partial def lcStepsLoop (solveMem : Bool) (cfg : FC.HeadCore.HeadStepConfig)
    (fuel : Nat) : Lean.Elab.Tactic.TacticM (Bool × Option String) := do
  if fuel == 0 then return (false, none)
  let mut out : Array Lean.MVarId := #[]
  let mut anyProgressed := false
  let mut firstErr : Option String := none
  for g in ← Lean.Elab.Tactic.getUnsolvedGoals do
    if ← g.isAssigned then continue
    Lean.Elab.Tactic.setGoals [g]
    match ← FC.HeadCore.headStepOnceRes cfg with
    | .progressed =>
      anyProgressed := true
      let (_, subErr) ← lcStepsLoop solveMem cfg (fuel - 1)
      if firstErr.isNone then firstErr := subErr
      out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
    | .stuck => out := out.push (← lcNormGoal g)
    | .memFailed _ =>
      if !solveMem then
        out := out.push (← lcNormGoal g)
      else
        let g ← FC.Head.normStoppedGoal g
        Lean.Elab.Tactic.setGoals [g]
        match ← lcSolveMemHead g cfg.useBound with
        | .ok () =>
          anyProgressed := true
          let (_, subErr) ← lcStepsLoop solveMem cfg (fuel - 1)
          if firstErr.isNone then firstErr := subErr
          out := out ++ (← Lean.Elab.Tactic.getUnsolvedGoals)
        | .error msg =>
          if cfg.strictMem then Lean.throwError msg
          if firstErr.isNone then firstErr := some msg
          out := out.push (← lcNormGoal g)
  Lean.Elab.Tactic.setGoals out.toList
  return (anyProgressed, firstErr)

private def lcSteps (solveMem : Bool := true) (cfg : FC.HeadCore.HeadStepConfig := {})
    (fuel : Nat := 10000) : Lean.Elab.Tactic.TacticM Unit := do
  let (progressed, err?) ← lcStepsLoop solveMem cfg fuel
  if cfg.strictMem && !progressed then
    if let some msg := err? then Lean.throwError msg

private def lcCStep : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty := (← Lean.instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
  if ty.isAppOfArity ``LeanQbe.T.wp 6 then
    let e ← FC.Head.whnfHeadExpr (ty.getArg! 4)
    let fn := e.getAppFn.constName?
    if fn == some ``LeanQbe.T.Expr.jnz || fn == some ``LeanQbe.T.Expr.load ||
        fn == some ``LeanQbe.T.Expr.store || fn == some ``LeanQbe.T.Expr.group then
      unless ← lcStepOnce {} do Lean.throwError "lc_hcstep: no step applies"
      let _ ← lcStepsLoop false { unrollGroup := false, splitJnz := false } 10000
      return
  let (progressed, _) ← lcStepsLoop false { unrollGroup := false, splitJnz := false } 10000
  if !progressed then
    unless ← lcStepOnce {} do Lean.throwError "lc_hcstep: no step applies"
    let _ ← lcStepsLoop false { unrollGroup := false, splitJnz := false } 10000

elab "lc_hstep" : tactic => do
  unless ← lcStepOnce {} do Lean.throwError "lc_hstep: no step applies"
elab "lc_hcstep" : tactic => lcCStep
elab "lc_hsteps" : tactic => lcSteps true {} 10000
elab "lc_hsteps!" : tactic => lcSteps true { strictMem := true } 10000
elab "lc_hsteps_nogrp" : tactic => lcSteps true { unrollGroup := false } 10000
elab "lc_hstraight" : tactic => lcSteps false { unrollGroup := false, splitJnz := false } 10000

end

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
