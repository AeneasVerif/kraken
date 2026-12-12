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

/-!
# `framecalc` SLRO & Indirect-Call Stepper Helpers (`C0StepperRoTactics`)

Leaf helper module factored out of `C0StepperTactics` to keep both files well under the 2,500-LOC
ceiling. Provides `wpRoHead?`, `wpRoIndHead?`, `findRoAddrHyp`, `findCodeAddrHyp`, `findRoDisjHyp`,
`stepWpRoNonMem` (uniformly handling `wpRo` and `wpRoInd`), `resolveIndHyp`, and `stepCallIndSite`.
-/

set_option autoImplicit false

meta section

namespace FC.C0Stepper

open Lean Meta Elab Tactic

@[noinline] private def roLctxDecls (lctx : LocalContext) : Array LocalDecl :=
  lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d

/-- Is `e` already headed by an `Expr` constructor? -/
public def isExprHeadRo (e : Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some ``LeanQbe.T.Expr.let_ | some ``LeanQbe.T.Expr.roAddr | some ``LeanQbe.T.Expr.fnAddr
  | some ``LeanQbe.T.Expr.load | some ``LeanQbe.T.Expr.store | some ``LeanQbe.T.Expr.jnz
  | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.ret | some ``LeanQbe.T.Expr.exit
  | some ``LeanQbe.T.Expr.group | some ``LeanQbe.T.Expr.call | some ``LeanQbe.T.Expr.callTable
  | some ``LeanQbe.T.Expr.callInd | some ``LeanQbe.T.Expr.stackalloc
  | some ``LeanQbe.T.Expr.hlt => true
  | _ => false

/-- The `wpRo` goal's 7 arguments `(ro, Γ, rs, Q, X, e, m)` and its program head, if any. -/
public def wpRoHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wpRo 7 do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[5]!
  if isExprHeadRo e then return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHeadRo e' then pure e' else whnfR e'
  return some (args, e'')

/-- The `wpRoInd` goal's 8 arguments `(ro, Γ, Ψ, rs, Q, X, e, m)` and its program head, if any. -/
public def wpRoIndHead? (g : MVarId) : MetaM (Option (Array Expr × Expr)) := do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``LeanQbe.T.wpRoInd 8 do return none
  let args := ty.getAppArgs
  let e := FC.HeadCore.peelBlocksGet args[6]!
  if isExprHeadRo e then return some (args, e)
  let e' := FC.HeadCore.peelBlocksGet (← whnfR e)
  let e'' ← if isExprHeadRo e' then pure e' else whnfR e'
  return some (args, e'')

private def findOptEqHyp (lhsTarget : Expr) : MetaM (Option (Expr × Expr)) := do
  for d in roLctxDecls (← getLCtx) do
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.consumeMData.eq? | continue
    let rhs := rhs.consumeMData
    if rhs.isAppOfArity ``Option.some 2 then
      if ← withNewMCtxDepth (withDefault (isDefEq lhs lhsTarget)) then
        return some (rhs.getArg! 1, d.toExpr)
  return none

public def findRoAddrHyp (ro sym : Expr) : MetaM (Option (Expr × Expr)) :=
  findOptEqHyp (mkApp2 (mkConst ``LeanQbe.T.RoState.addr) ro sym)

public def findCodeAddrHyp (ro sym : Expr) : MetaM (Option (Expr × Expr)) :=
  findOptEqHyp (mkApp2 (mkConst ``LeanQbe.T.RoState.codeAddr) ro sym)

public def findRoDisjHyp (m roMem : Expr) : MetaM (Option (Bool × Expr)) := do
  let memTy ← inferType m
  let emptyMem ← mkAppOptM ``EmptyCollection.emptyCollection #[some memTy, none]
  let interLR ← mkAppM ``Std.ExtHashMap.inter #[m, roMem]
  let interRL ← mkAppM ``Std.ExtHashMap.inter #[roMem, m]
  for d in roLctxDecls (← getLCtx) do
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.consumeMData.eq? | continue
    if ← withNewMCtxDepth (withReducible (isDefEq rhs emptyMem)) then
      if ← withNewMCtxDepth (withDefault (isDefEq lhs interLR)) then
        return some (false, d.toExpr)
      if ← withNewMCtxDepth (withDefault (isDefEq lhs interRL)) then
        return some (true, d.toExpr)
  return none

/-- Uniform non-memory stepper for `wpRo` (`isInd = false`) and `wpRoInd` (`isInd = true`). -/
public def stepWpRoNonMem (g : MVarId) (roArgs : Array Expr) (e : Expr)
    (unrollGroup : Bool) (isInd : Bool := false) : TacticM Bool := g.withContext do
  let (ro, Γ, psi?, rs, Q, X, m) :=
    if isInd then
      (roArgs[0]!, roArgs[1]!, some roArgs[2]!, roArgs[3]!, roArgs[4]!, roArgs[5]!, roArgs[7]!)
    else
      (roArgs[0]!, roArgs[1]!, none, roArgs[2]!, roArgs[3]!, roArgs[4]!, roArgs[6]!)
  let mkWp (e' m' : Expr) : Expr := match psi? with
    | none => mkAppN (mkConst ``LeanQbe.T.wpRo) #[ro, Γ, rs, Q, X, e', m']
    | some Ψ => mkAppN (mkConst ``LeanQbe.T.wpRoInd) #[ro, Γ, Ψ, rs, Q, X, e', m']
  let pfx : Array Expr := match psi? with
    | none => #[ro, Γ, rs, Q, X, m]
    | some Ψ => #[ro, Γ, Ψ, rs, Q, X, m]
  let lem (roNm indNm : Name) : Name := if isInd then indNm else roNm
  match e.getAppFn.constName? with
  | some ``LeanQbe.T.Expr.roAddr =>
    if e.getAppNumArgs != 5 then return false
    let sym := e.getArg! 3; let k := e.getArg! 4
    let some (p, hp) ← findRoAddrHyp ro sym | return false
    let hk ← mkFreshExprSyntheticOpaqueMVar (mkWp (mkApp k p).headBeta m)
    g.assign (mkAppN (mkConst (lem `FC.Head.head_wpRo_roAddr `FC.Head.head_wpRoInd_roAddr))
      (pfx ++ #[sym, p, k, hp, hk]))
    setGoals [hk.mvarId!]; return true
  | some ``LeanQbe.T.Expr.fnAddr =>
    if !isInd || e.getAppNumArgs != 5 then return false
    let sym := e.getArg! 3; let k := e.getArg! 4
    let some (p, hp) ← findCodeAddrHyp ro sym | return false
    let hk ← mkFreshExprSyntheticOpaqueMVar (mkWp (mkApp k p).headBeta m)
    g.assign (mkAppN (mkConst `FC.Head.head_wpRoInd_fnAddr) (pfx ++ #[sym, p, k, hp, hk]))
    setGoals [hk.mvarId!]; return true
  | some ``LeanQbe.T.Expr.let_ =>
    if e.getAppNumArgs != 6 then return false
    let ts := e.getArg! 3; let op := e.getArg! 4; let k := e.getArg! 5
    let tupTy := mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty)
      (mkConst ``LeanQbe.T.Val) ts
    let postTy ← mkArrow tupTy (mkSort .zero)
    let normArg (x : Expr) : MetaM Expr := do
      let mut simpThms : SimpTheorems := {}
      for nm in #[``LeanQbe.T.vals, ``LeanQbe.T.Arg.val,
          ``LeanQbe.T.lift1, ``LeanQbe.T.lift2, ``LeanQbe.T.lift3, ``LeanQbe.T.liftCmp,
          ``LeanQbe.T.CmpOp.evalBits, ``LeanQbe.T.CmpOp.evalBool] do
        simpThms ← simpThms.addDeclToUnfold nm
      return (← Meta.dsimp x (← Simp.mkContext (simpTheorems := #[simpThms]))).1
    let stepSpec? ← withLocalDeclD `P postTy fun P => do
      let res ← whnf (mkApp3 (mkConst ``LeanQbe.T.Op.wp) ts op P)
      if res.getAppFn == P && res.getAppNumArgs == 1 then
        let rVal ← normArg (res.getArg! 0)
        if rVal.containsFVar P.fvarId! then return none
        return some (none, rVal)
      else if res.isAppOfArity ``And 2 && (res.getArg! 1).getAppFn == P &&
          (res.getArg! 1).getAppNumArgs == 1 then
        let side ← normArg (res.getArg! 0)
        let rVal ← normArg ((res.getArg! 1).getArg! 0)
        if side.containsFVar P.fvarId! || rVal.containsFVar P.fvarId! then return none
        return some (some side, rVal)
      else return none
    let some (side?, rVal) := stepSpec? | return false
    let mvCont ← mkFreshExprSyntheticOpaqueMVar (mkWp (mkApp k rVal).headBeta m)
    match side? with
    | none =>
      let hop := Expr.lam `P postTy
        (Expr.lam `h (mkApp (Expr.bvar 0) rVal) (Expr.bvar 0) .default) .default
      g.assign (mkAppN (mkConst (lem `FC.Head.head_wpRo_let_of `FC.Head.head_wpRoInd_let_of))
        (pfx ++ #[ts, op, k, rVal, hop, mvCont]))
      setGoals [mvCont.mvarId!]; return true
    | some sideTy =>
      let mvSide ← mkFreshExprSyntheticOpaqueMVar sideTy
      let hop := Expr.lam `P postTy
        (Expr.lam `hc sideTy
          (Expr.lam `h (mkApp (Expr.bvar 1) rVal)
            (mkApp4 (mkConst ``And.intro) sideTy (mkApp (Expr.bvar 2) rVal)
              (Expr.bvar 1) (Expr.bvar 0)) .default) .default) .default
      g.assign (mkAppN
        (mkConst (lem `FC.Head.head_wpRo_let_cond_of `FC.Head.head_wpRoInd_let_cond_of))
        (pfx ++ #[ts, op, k, sideTy, rVal, hop, mvSide, mvCont]))
      let s ← saveState
      try
        setGoals [mvSide.mvarId!]; FC.Head.runHeadBound
        if (← getUnsolvedGoals).isEmpty then setGoals [mvCont.mvarId!]; return true
        s.restore; setGoals [mvSide.mvarId!, mvCont.mvarId!]; return true
      catch _ => s.restore; setGoals [mvSide.mvarId!, mvCont.mvarId!]; return true
  | some ``LeanQbe.T.Expr.jnz =>
    if e.getAppNumArgs != 6 then return false
    let c := e.getArg! 3; let e1 := e.getArg! 4; let e2 := e.getArg! 5
    let vc := FC.Head.reduceArgVal (mkConst ``LeanQbe.T.Ty.bool) c
    let (h1, h2) ← FC.Head.assignHead2 g (lem `FC.Head.head_wpRo_jnz `FC.Head.head_wpRoInd_jnz)
      (pfx ++ #[c, vc, e1, e2, FC.Head.mkRefl0 (mkConst ``Bool) vc])
    let processArm (arm : MVarId) : TacticM (Option MVarId) := do
      let (_, arm') ← arm.intro `hc
      setGoals [arm']
      let hc := mkIdent `hc
      evalTactic (← `(tactic| (try simp only [bv_c0, decide_eq_true_eq,
        decide_eq_false_iff_not, Bool.not_eq_true, Bool.not_eq_false, beq_iff_eq,
        bne_iff_ne, ne_eq] at $hc:ident)))
      evalTactic (← `(tactic| try (first
        | exact ($hc).elim | exact absurd rfl $hc | exact $hc rfl
        | exact absurd trivial $hc)))
      if !(← getUnsolvedGoals).isEmpty then
        let sPrune ← saveState
        try evalTactic (← `(tactic| exfalso)); FC.Head.runHeadBound catch _ => sPrune.restore
      return (← getUnsolvedGoals).head?
    let mut out : Array MVarId := #[]
    if let some a1 ← processArm h1 then out := out.push a1
    if let some a2 ← processArm h2 then out := out.push a2
    setGoals out.toList; return true
  | some ``LeanQbe.T.Expr.jump =>
    if e.getAppNumArgs != 6 then return false
    let ts := e.getArg! 3; let L := e.getArg! 4; let args := e.getArg! 5
    let L' := FC.Head.reduceSmall L
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) ts args)
    let contTy := mkApp (mkConst ``LeanQbe.T.Cont) ts
    let tupTy := mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty)
      (mkConst ``LeanQbe.T.Val) ts
    let hk ← FC.Head.assignHead1 g (lem `FC.Head.head_wpRo_jump `FC.Head.head_wpRoInd_jump)
      (pfx ++ #[ts, L, L', args, vs, FC.Head.mkRefl0 contTy L', FC.Head.mkRefl0 tupTy vs])
    setGoals [hk]; return true
  | some ``LeanQbe.T.Expr.ret =>
    if e.getAppNumArgs != 4 then return false
    let args := e.getArg! 3
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) rs args)
    let tupTy := mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty)
      (mkConst ``LeanQbe.T.Val) rs
    let hk ← FC.Head.assignHead1 g (lem `FC.Head.head_wpRo_ret `FC.Head.head_wpRoInd_ret)
      (pfx ++ #[args, vs, FC.Head.mkRefl0 tupTy vs])
    setGoals [hk]; return true
  | some ``LeanQbe.T.Expr.exit =>
    if e.getAppNumArgs != 6 then return false
    let f := e.getArg! 3; let as := e.getArg! 4; let args := e.getArg! 5
    let vs := FC.Head.reduceSmall (mkApp2 (mkConst ``LeanQbe.T.vals) as args)
    let tupTy := mkApp3 (mkConst ``LeanQbe.T.Tup) (mkConst ``LeanQbe.T.Ty)
      (mkConst ``LeanQbe.T.Val) as
    let hk ← FC.Head.assignHead1 g (lem `FC.Head.head_wpRo_exit `FC.Head.head_wpRoInd_exit)
      (pfx ++ #[as, f, args, vs, FC.Head.mkRefl0 tupTy vs])
    setGoals [hk]; return true
  | some ``LeanQbe.T.Expr.stackalloc =>
    if e.getAppNumArgs != 8 then return false
    let size := e.getArg! 3; let align := e.getArg! 4; let ts := e.getArg! 5
    let body := e.getArg! 6; let k := e.getArg! 7
    let (hOk, hBody) ← FC.Head.assignHead2 g
      (lem `FC.Head.head_wpRo_stackalloc_direct `FC.Head.head_wpRoInd_stackalloc_direct)
      (pfx ++ #[ts, size, align, body, k])
    let introBody (hb : MVarId) : MetaM MVarId := do
      let (fvs, gBody) ← hb.intros
      gBody.withContext do
        let roMem := mkApp (mkConst ``LeanQbe.T.RoState.mem) ro
        if hsz : fvs.size ≥ 7 then
          if let some (isSymm, hdisjRaw) ← findRoDisjHyp m roMem then
            let hdisjM ← if isSymm then mkAppM `FC.Head.head_wpRo_disj_symm #[hdisjRaw]
                         else pure hdisjRaw
            let pf ← mkAppM `LeanQbe.T.inter_ro_empty_of_sep_bytes
              #[hdisjM, mkFVar fvs[6], mkFVar fvs[4]]
            return (← gBody.note `hdisjRoAll pf).2
        return gBody
    let s ← saveState
    try
      setGoals [hOk]
      evalTactic (← `(tactic| refine ⟨by decide, by decide, by decide⟩))
      if (← getUnsolvedGoals).isEmpty then setGoals [← introBody hBody]; return true
      s.restore; setGoals [hOk, ← introBody hBody]; return true
    catch _ => s.restore; setGoals [hOk, ← introBody hBody]; return true
  | some ``LeanQbe.T.Expr.group =>
    if unrollGroup && e.getAppNumArgs == 6 then
      if let .lam _ _ b _ := (e.getArg! 4).consumeMData then
        if !b.hasLooseBVars then
          let s1 ← whnfR (e.getArg! 3)
          let isSingle := s1.isAppOfArity ``List.cons 3 &&
            (← whnfR (s1.getArg! 2)).isAppOfArity ``List.nil 1
          if isSingle then
            let grpLem := lem `FC.Head.wpRo_unroll_group `FC.Head.wpRoInd_unroll_group
            let [g'] ← g.apply (mkConst grpLem) | return false
            let (_, g1) ← g'.intro `J
            let (_, g2) ← g1.intro `hJ
            setGoals [g2]; return true
    return false
  | _ => return false

/-- Resolve a unique indirect-call contract hypothesis `Ψ fnPtr as bs …` in context. -/
public def resolveIndHyp (Ψ fnPtr : Expr) : MetaM Expr := do
  let mut cands : Array (Name × Expr) := #[]
  for d in roLctxDecls (← getLCtx) do
    let ty ← instantiateMVars d.type
    let ok ← forallTelescopeReducing ty fun _ concl => do
      let concl := concl.consumeMData
      unless concl.getAppNumArgs == 7 do return false
      unless ← withNewMCtxDepth (withReducible (isDefEq concl.getAppFn Ψ)) do return false
      withNewMCtxDepth (withDefault (isDefEq (concl.getArg! 0) fnPtr))
    if ok then cands := cands.push (d.userName, d.toExpr)
  match cands with
  | #[(_, e)] => return e
  | #[] => throwError "fcall_ind: no indirect-call contract hypothesis for {fnPtr} in context"
  | _ =>
    let names := MessageData.joinSep (cands.toList.map (m!"{·.1}")) ", "
    throwError "fcall_ind: multiple hypotheses for {fnPtr} ({names}); pass one with `fcall_ind h`"

/-- Step a `wpRoInd … (.callInd fn args k)` site against `hSpec : Ψ fn.val as bs …`. -/
public def stepCallIndSite (g : MVarId) (args : Array Expr) (callExpr : Expr)
    (hSpec : Expr) (normTerm : Expr → Sym.SymM Expr) :
    Sym.SymM (MVarId × List MVarId × Expr) := g.withContext do
  let (ro, Γ, Ψ, rs, Q, X, m) :=
    (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[7]!)
  let fn := callExpr.getArg! 3
  let as := callExpr.getArg! 4
  let bs := callExpr.getArg! 5
  let cargs := callExpr.getArg! 6
  let k := callExpr.getArg! 7
  let fnRaw := mkApp2 (mkConst ``LeanQbe.T.Arg.val) (mkConst ``LeanQbe.T.i64) fn
  let vfn ← normTerm fnRaw
  let hfn ← mkExpectedTypeHint (← mkEqRefl vfn) (← mkEq fnRaw vfn)
  let valsRaw := mkApp2 (mkConst ``LeanQbe.T.vals) as cargs
  let vs ← normTerm valsRaw
  let hvs ← mkExpectedTypeHint (← mkEqRefl vs) (← mkEq valsRaw vs)
  let contLam ← withLocalDeclD `r (mkApp3 (mkConst ``LeanQbe.T.Tup)
      (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) bs) fun r => do
    let mTy ← inferType m
    withLocalDeclD `m' mTy fun m' => do
      let body := mkAppN (mkConst ``LeanQbe.T.wpRoInd)
        #[ro, Γ, Ψ, rs, Q, X, (mkApp k r).headBeta, m']
      mkLambdaFVars #[r, m'] body
  let mv ← mkFreshExprSyntheticOpaqueMVar (mkAppN Ψ #[vfn, as, bs, vs, m, contLam, X])
  let pf ← mkAppOptM `FC.Head.head_wpRoInd_callInd
    #[some ro, some Γ, some Ψ, some rs, some Q, some X, some m, some as, some bs,
      some fn, some vfn, some cargs, some vs, some k, some hfn, some hvs, some mv]
  g.assign pf
  let gCall := mv.mvarId!
  let subgoals ← gCall.apply hSpec
  let subgoals ← subgoals.filterM fun sg => return !(← sg.isAssigned)
  let some gSpec := subgoals.head? | throwError "fcall_ind: spec lemma left no spec goal"
  return (gSpec, subgoals.tail, mkConst ``LeanQbe.T.wpRoInd)

end FC.C0Stepper

end
