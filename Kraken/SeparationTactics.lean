module

import Kraken.Separation
public meta import Lean.Elab.Tactic

public meta section

open Lean Elab Tactic Meta

namespace Kraken.Tactic

private partial def denoteClauses (predType : Expr) : List Expr → MetaM Expr
  | [] => withLocalDeclD `m predType.bindingDomain! fun m => do
      let body ← mkAppM ``Std.ExtHashMap.emp #[m]
      mkLambdaFVars #[m] body (etaReduce := true)
  | [p] => return p
  | p :: ps => do
    let rest ← denoteClauses predType ps
    mkAppM ``Std.ExtHashMap.sep #[p, rest]

private def splitSepOrEmpPure? (e : Expr) : Option (Option (Expr × Expr × Expr)) :=
  let e := e.consumeMData.eta
  if e.getAppFn.constName? == some ``Std.ExtHashMap.emp then
    some none
  else if e.getAppFn.constName? == some ``Std.ExtHashMap.sep && e.getAppNumArgs == 8 then
    match e with
    | .app (.app pref p) q => some (some (pref, p, q))
    | _ => none
  else
    none

private def splitSepOrEmpSyntactic? (e : Expr) : MetaM (Option (Option (Expr × Expr × Expr))) := do
  return splitSepOrEmpPure? (← instantiateMVars e)

private def splitSepOrEmp? (e : Expr) : MetaM (Option (Option (Expr × Expr × Expr))) := do
  let e ← instantiateMVars e
  if let some res := splitSepOrEmpPure? e then
    return some res
  return splitSepOrEmpPure? (← whnfR e)

private partial def reifyClausesWith
    (split : Expr → MetaM (Option (Option (Expr × Expr × Expr))))
    (e : Expr) : MetaM (List Expr) := do
  match ← split e with
  | some none => return []
  | some (some (_, p, q)) =>
    let ps ← reifyClausesWith split p
    let qs ← reifyClausesWith split q
    return ps ++ qs
  | none => return [← instantiateMVars e]

private def assignNaked (predType : Expr) (lhs rhs : List Expr) : MetaM Bool := do
  let [.mvar mvarId] := lhs | return false
  isDefEq (.mvar mvarId) (← denoteClauses predType rhs)

private def reduceProjectionApp (e : Expr) : MetaM Expr := do
  let some declName := e.getAppFn.constName? | return e
  let some info ← getProjectionFnInfo? declName | return e
  if info.fromClass then return e
  let some unfolded ← unfoldDefinition? e | return e
  let some fn ← reduceProj? unfolded.getAppFn | return e
  return mkAppN fn unfolded.getAppArgs

-- fuel: bound definitional unfolding to avoid expensive general reduction
-- (e.g. unfolding `BitVec.add` / `2^64` at default transparency).
private partial def matchExpr (lhs rhs : Expr) (fuel : Nat := 2) : MetaM Bool :=
  commitWhen do
    let lhs ← reduceProjectionApp (← instantiateMVars lhs).consumeMData
    let rhs ← reduceProjectionApp (← instantiateMVars rhs).consumeMData
    if lhs == rhs then return true
    if lhs.isMVar || rhs.isMVar then
      return ← withTransparency .reducible <| isDefEq lhs rhs
    if ← withTransparency .reducible <| isDefEq lhs rhs then return true
    if lhs.getAppFn == rhs.getAppFn then
      let lhsArgs := lhs.getAppArgs
      let rhsArgs := rhs.getAppArgs
      unless lhsArgs.size == rhsArgs.size do return false
      for lhsArg in lhsArgs, rhsArg in rhsArgs do
        unless ← matchExpr lhsArg rhsArg fuel do return false
      return true
    if fuel == 0 then return false
    if let some lhs ← unfoldDefinition? lhs then
      if ← matchExpr lhs rhs (fuel - 1) then return true
    if let some rhs ← unfoldDefinition? rhs then
      if ← matchExpr lhs rhs (fuel - 1) then return true
    return false

private def matchAtom (lhs rhs : Expr) : MetaM Bool :=
  matchExpr lhs rhs 2

private def isNakedMVar : Expr → Bool
  | .mvar _ => true
  | _ => false

private def findMatchingIdxWhere (ls : List Expr) (r : Expr) (p : Expr → Bool) : MetaM (Option Nat) := do
  if let some j := ls.findIdx? (fun l => p l && l == r) then
    return some j
  if let some j ← ls.toArray.findIdxM? (fun l => do
      if !p l then return false
      withTransparency .reducible <| isDefEq l r) then
    return some j
  ls.toArray.findIdxM? (fun l => do
    if !p l then return false
    matchAtom l r)

-- Closed clauses can be cancelled greedily: unlike clauses containing
-- metavariables, matching them cannot constrain a later cancellation choice.
private partial def cancelClosedClauses : List Expr → List Expr → MetaM (List Expr × List Expr)
  | [], rhs => return ([], rhs)
  | l :: ls, rhs => do
    if l.hasExprMVar then
      let (ls, rhs) ← cancelClosedClauses ls rhs
      return (l :: ls, rhs)
    let some j ← findMatchingIdxWhere rhs l (fun r => !r.hasExprMVar) | do
      let (ls, rhs) ← cancelClosedClauses ls rhs
      return (l :: ls, rhs)
    cancelClosedClauses ls (rhs.eraseIdx j)

private partial def cancelClauses (predType : Expr) (lhs rhs : List Expr) : MetaM Bool := do
  let (lhs, rhs) ← cancelClosedClauses lhs rhs
  if lhs.isEmpty && rhs.isEmpty then return true
  for i in List.range lhs.length do
    for j in List.range rhs.length do
      let l := lhs[i]!
      let r := rhs[j]!
      -- Closed matches have already been removed. A naked metavariable is
      -- reserved for assignment to the conjunction of all remaining clauses
      -- below.
      if (l.hasExprMVar || r.hasExprMVar) && !isNakedMVar l && !isNakedMVar r then
        let matched ← commitWhen do
          unless ← matchAtom l r do return false
          -- Matching may instantiate metavariables in the remaining clauses.
          let lhs ← (lhs.eraseIdx i).mapM instantiateMVars
          let rhs ← (rhs.eraseIdx j).mapM instantiateMVars
          cancelClauses predType lhs rhs
        if matched then return true
  assignNaked predType lhs rhs <||> assignNaked predType rhs lhs

/-- Pre-built lemma prefixes for a single `ExtHashMap key value` separation-logic algebra,
avoiding repeated `mkAppM` / `inferType` calls during `normSep`, `pullFront`, and `permProof`. -/
private structure SepOps where
  predType : Expr
  sepPref : Expr
  empExpr : Expr
  assocPref : Expr
  commPref : Expr
  commLPref : Expr
  empSepPref : Expr
  sepEmpPref : Expr
  reflPref : Expr
  transPref : Expr
  symmPref : Expr
  congrArgPref : Expr

private def SepOps.mkRefl (ops : SepOps) (e : Expr) : Expr :=
  mkApp ops.reflPref e

private def SepOps.mkTrans (ops : SepOps) (a b c h1 h2 : Expr) : Expr :=
  mkApp5 ops.transPref a b c h1 h2

private def SepOps.mkSymm (ops : SepOps) (a b h : Expr) : Expr :=
  mkApp3 ops.symmPref a b h

private def SepOps.mkCongrArgSep (ops : SepOps) (a b1 b2 h : Expr) : Expr :=
  mkApp4 ops.congrArgPref b1 b2 (mkApp ops.sepPref a) h

private def SepOps.denoteRight (ops : SepOps) : List Expr → Expr
  | [] => ops.empExpr
  | [x] => x
  | x :: xs => mkApp2 ops.sepPref x (ops.denoteRight xs)

private def mkSepOps (predType : Expr) (sepPref : Expr) : MetaM SepOps := do
  let a ← mkFreshExprMVar predType
  let b ← mkFreshExprMVar predType
  let c ← mkFreshExprMVar predType
  let assocApp ← mkAppM ``Std.ExtHashMap.sep_assoc #[a, b, c]
  let commApp ← mkAppM ``Std.ExtHashMap.sep_comm #[a, b]
  let commLApp ← mkAppM ``Std.ExtHashMap.sep_comm_l #[a, b, c]
  let empSepApp ← mkAppM ``Std.ExtHashMap.emp_sep #[a]
  let sepEmpApp ← mkAppM ``Std.ExtHashMap.sep_emp #[a]
  let empExpr ← denoteClauses predType []
  let u ← getLevel predType
  let reflPref := mkApp (mkConst ``Eq.refl [u]) predType
  let transPref := mkApp (mkConst ``Eq.trans [u]) predType
  let symmPref := mkApp (mkConst ``Eq.symm [u]) predType
  let congrArgPref := mkApp2 (mkConst ``congrArg [u, u]) predType predType
  return {
    predType, sepPref, empExpr
    assocPref := assocApp.appFn!.appFn!.appFn!
    commPref := commApp.appFn!.appFn!
    commLPref := commLApp.appFn!.appFn!.appFn!
    empSepPref := empSepApp.appFn!
    sepEmpPref := sepEmpApp.appFn!
    reflPref, transPref, symmPref, congrArgPref
  }

/-- Normalize `e` into a right-associated list of non-`emp` atoms together with `(normExpr, proof : e = normExpr)`. -/
private partial def normSep (split : Expr → MetaM (Option (Option (Expr × Expr × Expr))))
    (ops : SepOps) (e : Expr) : MetaM (List Expr × Expr × Expr) := do
  let e ← instantiateMVars e
  match ← split e with
  | some none =>
    return ([], ops.empExpr, ops.mkRefl ops.empExpr)
  | some (some (pref, l, r)) =>
    let (ls, l', hl) ← normSep split ops l
    let (rs, r', hr) ← normSep split ops r
    let mid := mkApp2 pref l' r'
    let hlr ← mkCongr (← mkCongrArg pref hl) hr
    match ls, rs with
    | [], [] =>
      let hemp := mkApp ops.empSepPref r'
      return ([], ops.empExpr, ops.mkTrans e mid ops.empExpr hlr hemp)
    | [], _ =>
      let hemp := mkApp ops.empSepPref r'
      return (rs, r', ops.mkTrans e mid r' hlr hemp)
    | _, [] =>
      let hemp := mkApp ops.sepEmpPref l'
      return (ls, l', ops.mkTrans e mid l' hlr hemp)
    | _, _ =>
      let (atoms, resExpr, hassoc) := appendRightAssoc ops ls rs r'
      return (atoms, resExpr, ops.mkTrans e mid resExpr hlr hassoc)
  | none =>
    return ([e], e, ops.mkRefl e)
where
  appendRightAssoc (ops : SepOps) : List Expr → List Expr → Expr → (List Expr × Expr × Expr)
    | [x], rs, rsExpr =>
      let res := mkApp2 ops.sepPref x rsExpr
      (x :: rs, res, ops.mkRefl res)
    | x :: xs, rs, rsExpr =>
      let xsExpr := ops.denoteRight xs
      let lhs := mkApp2 ops.sepPref (mkApp2 ops.sepPref x xsExpr) rsExpr
      let mid := mkApp2 ops.sepPref x (mkApp2 ops.sepPref xsExpr rsExpr)
      let (tail, tailExpr, htail) := appendRightAssoc ops xs rs rsExpr
      let res := mkApp2 ops.sepPref x tailExpr
      let h1 := mkApp3 ops.assocPref x xsExpr rsExpr
      let h2 := ops.mkCongrArgSep x (mkApp2 ops.sepPref xsExpr rsExpr) tailExpr htail
      (x :: tail, res, ops.mkTrans lhs mid res h1 h2)
    | [], rs, rsExpr =>
      (rs, rsExpr, ops.mkRefl rsExpr)

private def pullFront (ops : SepOps) : List Expr → Nat → (List Expr × Expr × Expr)
  | xs, 0 =>
    let e := ops.denoteRight xs
    (xs, e, ops.mkRefl e)
  | [a, b], 1 =>
    ([b, a], mkApp2 ops.sepPref b a, mkApp2 ops.commPref a b)
  | a :: b :: rest, 1 =>
    let r := ops.denoteRight rest
    let res := mkApp2 ops.sepPref b (mkApp2 ops.sepPref a r)
    (b :: a :: rest, res, mkApp3 ops.commLPref a b r)
  | a :: rest, idx + 1 =>
    let restExpr := ops.denoteRight rest
    let lhs := mkApp2 ops.sepPref a restExpr
    let (rest', rest'Expr, h1) := pullFront ops rest idx
    match rest' with
    | b :: tail =>
      let tailExpr := ops.denoteRight tail
      let mid := mkApp2 ops.sepPref a rest'Expr
      let res := mkApp2 ops.sepPref b (mkApp2 ops.sepPref a tailExpr)
      let hc := ops.mkCongrArgSep a restExpr rest'Expr h1
      let hs := mkApp3 ops.commLPref a b tailExpr
      (b :: a :: tail, res, ops.mkTrans lhs mid res hc hs)
    | [] => unreachable!
  | xs, _ =>
    let e := ops.denoteRight xs
    (xs, e, ops.mkRefl e)

private partial def permProof (ops : SepOps) (ls rs : List Expr) : MetaM (Option (Expr × Expr)) := do
  match ls, rs with
  | [], [] => return some (ops.empExpr, ops.mkRefl ops.empExpr)
  | [l], [r] =>
    if l == r then
      return some (l, ops.mkRefl l)
    if ← matchAtom l r then
      return some (r, ops.mkRefl l)
    else
      return none
  | _, r :: rtail =>
    let some idx ← findMatchingIdxWhere ls r (fun _ => true) | return none
    let lhsExpr := ops.denoteRight ls
    let (ls', midExpr, hpull) := pullFront ops ls idx
    match ls' with
    | lhead :: ltail =>
      let some (rtailExpr, htail) ← permProof ops ltail rtail | return none
      let ltailExpr := ops.denoteRight ltail
      let resExpr := mkApp2 ops.sepPref lhead rtailExpr
      let hcong := ops.mkCongrArgSep lhead ltailExpr rtailExpr htail
      return some (resExpr, ops.mkTrans lhsExpr midExpr resExpr hpull hcong)
    | [] => return none
  | _, _ => return none

private def findSepPrefix? (e : Expr) : MetaM (Option Expr) := do
  match ← splitSepOrEmp? e with
  | some (some (pref, _, _)) => return some pref
  | _ => return none

private def proveSeqEqWith (split : Expr → MetaM (Option (Option (Expr × Expr × Expr))))
    (ops : SepOps) (lhs rhs : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let (ls, lhsNorm, hlhs) ← normSep split ops lhs
    let (rs, rhsNorm, hrhs) ← normSep split ops rhs
    unless ls.length == rs.length do return none
    if ls.isEmpty then
      return some (ops.mkTrans lhs ops.empExpr rhs hlhs (ops.mkSymm rhs ops.empExpr hrhs))
    if ls.length == 1 then
      if ls[0]! != rs[0]! then
        unless ← matchAtom ls[0]! rs[0]! do return none
      return some (ops.mkTrans lhs lhsNorm rhs hlhs (ops.mkSymm rhs rhsNorm hrhs))
    let some (_, hperm) ← permProof ops ls rs | return none
    return some (ops.mkTrans lhs rhsNorm rhs (ops.mkTrans lhs lhsNorm rhsNorm hlhs hperm) (ops.mkSymm rhs rhsNorm hrhs))

private def proveSeqEq (lhs rhs : Expr) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let lhs ← instantiateMVars lhs
    let rhs ← instantiateMVars rhs
    if lhs == rhs then return some (← mkEqRefl lhs)
    let predType ← inferType lhs
    let sepPref ← match ← (← findSepPrefix? lhs).elim (findSepPrefix? rhs) (pure ∘ some) with
      | some pref => pure pref
      | none =>
        let a ← mkFreshExprMVar predType
        let b ← mkFreshExprMVar predType
        let sepExpr ← mkAppM ``Std.ExtHashMap.sep #[a, b]
        pure sepExpr.appFn!.appFn!
    let ops ← mkSepOps predType sepPref
    if let some proof ← proveSeqEqWith splitSepOrEmpSyntactic? ops lhs rhs then
      return some proof
    proveSeqEqWith splitSepOrEmp? ops lhs rhs

private def solveSepEq (lhs rhs : Expr) : MetaM (Option Expr) := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  if lhs == rhs then
    return some (← mkEqRefl lhs)
  if lhs.hasExprMVar || rhs.hasExprMVar then
    let predType ← inferType lhs
    let ok ← commitWhen do
      cancelClauses predType
        (← reifyClausesWith splitSepOrEmpSyntactic? lhs)
        (← reifyClausesWith splitSepOrEmpSyntactic? rhs)
    unless ok do
      let ok' ← cancelClauses predType
        (← reifyClausesWith splitSepOrEmp? lhs)
        (← reifyClausesWith splitSepOrEmp? rhs)
      unless ok' do return none
  proveSeqEq lhs rhs

private def solveFromHypothesis (target : Expr) (localDecl : LocalDecl) : MetaM (Option Expr) :=
  commitWhenSomeNoEx? do
    let target := (← instantiateMVars target).consumeMData
    let hypType := (← instantiateMVars localDecl.type).consumeMData
    unless target.isApp && hypType.isApp do return none
    let targetFn := target.appFn!
    let targetArg := target.appArg!
    let hypFn := hypType.appFn!
    let hypArg := hypType.appArg!
    unless ← withTransparency .reducible <| isDefEq (← inferType targetArg) (← inferType hypArg) do
      return none
    unless ← matchAtom (← reduceProjectionApp targetArg) (← reduceProjectionApp hypArg) do
      return none
    let some hSeps ← solveSepEq hypFn targetFn | return none
    let hFunEq ← mkAppM ``congrFun #[hSeps, hypArg]
    return some (← mkAppM ``Eq.mp #[hFunEq, localDecl.toExpr])

def trySolveSepGoal (mvarId : MVarId) (hypName? : Option Name := none) : MetaM Bool :=
  mvarId.withContext do
    let target := (← instantiateMVars (← mvarId.getType)).consumeMData
    withConfig (fun config => { config with assignSyntheticOpaque := true }) do
      if let some hName := hypName? then
        let some localDecl := (← getLCtx).findFromUserName? hName
          | throwError "ecancel: unknown hypothesis `{hName}`"
        if let some proof ← solveFromHypothesis target localDecl then
          mvarId.assign proof
          return true
        return false
      if target.isAppOfArity ``Eq 3 then
        let args := target.getAppArgs
        if let some proof ← solveSepEq args[1]! args[2]! then
          mvarId.assign proof
          return true
      for localDecl? in (← getLCtx).decls.toArray.reverse do
        if let some localDecl := localDecl? then
          if let some proof ← solveFromHypothesis target localDecl then
            mvarId.assign proof
            return true
      return false

syntax (name := ecancel) "ecancel" (" using " ident)? : tactic

@[tactic ecancel]
def evalEcancel : Tactic :=
  fun stx : Syntax => withMainContext do
  let goal ← getMainGoal
  let hypName? := if stx[1].isNone then none else some stx[1][1].getId
  let solved ← trySolveSepGoal goal hypName?
  unless solved do
    throwError "ecancel: could not automatically solve goal {← goal.getType}"
end Kraken.Tactic
