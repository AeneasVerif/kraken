/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.Mem
public meta import LeanQbe.T.Logic.Mem
public meta import LeanQbe.T.Logic.FrameCalc.AC
public meta import LeanQbe.T.Logic.FrameCalc.FastPropBv
public meta import LeanQbe.T.Logic.FrameCalc.Tactic
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Term
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Elab.Tactic.Grind.Basic

/-!
# FrameCalc V2.10b Lean In-Place Spatial Algebra (`HypFrameTactics`)

Pure `MetaM` `O(N)` spatial tactics built directly on `AC.lean`, `FastPropBv.lean`, and
`Tactic.lean` with **zero `Meta.Grind` E-graph spinup**:
1. `sep_perm!` / `fperm!` + term-mode `fperm%` / `fperm!%` (`FastPropBv` affine + `bytes`/`Eq`
   + `lctx` equality bridging).
2. `fsep_apply` / `fsep_apply!` — zero-ascription in-place spatial lemma application on any atoms
   buried inside `hm` (framed, unframed explicit & implicit-`{m}` via `sep_imp_l`, and pred eqs).
3. `ffocus` / `funfocus` — zero-declaration in-place focusing on raw `⋆`-trees.
-/

set_option autoImplicit false

meta section

namespace FC.HypFrame

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)
open FC

/-! ## 1. Shared Low-Level Helpers -/

@[noinline] private partial def stripLeadingLets (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isLet then stripLeadingLets (e.letBody!.instantiate1 e.letValue!) else e

@[noinline] private def spatialViewHF? (ty : Expr) (allowEqAt : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  let ty := stripLeadingLets ty
  unless ty.isApp do return none
  if ty.isAppOfArity ``Eq 3 then
    if !allowEqAt then return none
    let m := ty.appArg!
    unless ← isMemTy (← inferType m) do return none
    let lhsW := (← whnfRZeta (ty.getArg! 1)).cleanupAnnotations.headBeta
    if lhsW.isFVar || lhsW.isMVar then return none
    return some (ty.appFn!, m)
  let m := ty.appArg!
  if ← isMemTy (← inferType m) then return some (ty.appFn!, m) else return none

@[noinline] private def tryFastOmega? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  let saved ← saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar prop
    if let some gFalse ← mv.mvarId!.falseOrByContra then
      gFalse.withContext do
        let lctx ← getLCtx
        let lastId := lctx.lastDecl.map (·.fvarId)
        let mut facts : Array Expr := #[]
        for d in lctx do
          if d.isImplementationDetail || d.isLet || d.isAuxDecl then continue
          if lastId == some d.fvarId then facts := facts.push d.toExpr; continue
          let ty := (← instantiateMVars d.type).cleanupAnnotations
          if ty.isForall then continue
          if (← isProp ty) && (← spatialViewHF? ty).isNone && (← ty.numObjs) ≤ 192 then
            facts := facts.push d.toExpr
        Lean.Elab.Tactic.Omega.omega facts.toList gFalse
    if ← mv.mvarId!.isAssigned then
      return some (← ensureExpectedType (← instantiateMVars mv) prop)
    restoreState saved; return none
  catch _ => restoreState saved; return none

@[noinline] private def findLctxEq? (a b : Expr) : MetaM (Option Expr) := do
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    if let some (_, l, r) := (← instantiateMVars d.type).cleanupAnnotations.eq? then
      if l == a && r == b then return some d.toExpr
      if l == b && r == a then return some (← mkEqSymm d.toExpr)
  return none

@[noinline] private def proveNatEqFast? (a b : Expr) : MetaM (Option Pf) := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if a == b then return some none
  if ← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq a b)) then return some none
  if let some pf ← findLctxEq? a b then return some (some pf)
  if let some pf ← tryFastOmega? (← mkEq a b) then return some (some pf)
  return none

/-! ## 2. Pure `MetaM` `FastPropBv` Affine + `bytes`/`Eq` Congruence Atom Matching -/

@[noinline] private def proveBitVecEqFast? (w : Nat) (a b : Expr) : MetaM (Option Expr) := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if a == b then return some (← mkEqRefl a)
  if ← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq a b)) then
    return some (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b))
  match ← FastPropBv.fastBitVecEqMeta? w a b true with
  | some (true, pf) => return some (← ensureExpectedType pf (← mkEq a b))
  | _ => return none

@[noinline] private def viewBytesAtom? (e0 : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := (← whnfRZeta e0).cleanupAnnotations.headBeta
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then return some (e.getArg! 0, e.getArg! 1)
  if e.isAppOfArity ``Eq 2 then
    let arg := (← whnfRZeta (e.getArg! 1)).cleanupAnnotations.headBeta
    if arg.isAppOfArity ``List.At 3 then return some (arg.getArg! 2, arg.getArg! 1)
  return none

@[noinline] private def buildArgCongrChain? (fnA : Expr) (argsA argsB : Array Expr)
    (argEqs : Array Pf) : MetaM (Option Expr) := do
  let mut curL := fnA
  let mut pf? : Pf := none
  for k in [:argsA.size] do
    let hx? := argEqs[k]!
    if pf?.isSome || hx?.isSome then
      let fnTy ← whnf (← inferType curL)
      unless fnTy.isForall && !fnTy.bindingBody!.hasLooseBVars do return none
      pf? ← match pf?, hx? with
        | some hp, none => some <$> mkCongrFun hp argsB[k]!
        | none, some hx => some <$> mkCongrArg curL hx
        | some hp, some hx => some <$> mkCongr hp hx
        | none, none => pure none
    curL := mkApp curL argsA[k]!
  return pf?

mutual
@[noinline] private partial def matchExprFast? (a b : Expr) (useAffine : Bool)
    (depth : Nat := 4) : MetaM (Option Pf) := do
  let a ← instantiateMVars a; let b ← instantiateMVars b
  if a == b then return some none
  if b.hasExprMVar then
    let saved ← saveState
    for instMode in [false, true] do
      let ok ← if instMode then withReducibleInstancesZeta (isDefEq a b)
        else withReducibleZeta (isDefEq a b)
      if ok then
        let b' ← instantiateMVars b
        if a == b' then return some none
        return some (some (← mkExpectedTypeHint (← mkEqRefl b') (← mkEq a b')))
      restoreState saved
    if depth == 0 then return none
    return ← matchSameHeadFast? a b useAffine (depth - 1)
  if ← withNewMCtxDepth (withReducibleZeta (isDefEq a b)) then
    return some (some (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)))
  if ← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq a b)) then
    return some (some (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)))
  if !useAffine then return none
  let tyA ← whnfR (← inferType a)
  if let some w := FastPropBv.bitVecWidth? tyA then
    if let some pf ← proveBitVecEqFast? w a b then return some (some pf)
  else if tyA.isConstOf ``Nat then
    if let some pf? ← proveNatEqFast? a b then return some pf?
  if let some pf ← findLctxEq? a b then return some (some pf)
  if depth == 0 then return none
  matchSameHeadFast? a b useAffine (depth - 1)

@[noinline] private partial def matchSameHeadFast? (a b : Expr) (useAffine : Bool) (depth : Nat) :
    MetaM (Option Pf) := do
  if let (some (aAddr, aBs), some (bAddr, bBs)) := (← viewBytesAtom? a, ← viewBytesAtom? b) then
    let saved ← saveState
    let some hAddr? ← matchExprFast? aAddr bAddr useAffine depth
      | do restoreState saved; return none
    let some hBs? ← matchExprFast? aBs bBs useAffine depth
      | do restoreState saved; return none
    let b' ← instantiateMVars b
    let bytesFn := mkConst ``LeanQbe.T.bytes
    let pfCore? ← match hAddr?, hBs? with
      | none, none => pure none
      | some ha, none => some <$> mkCongrFun (← mkCongrArg bytesFn ha) (← instantiateMVars bBs)
      | none, some hbs => some <$> mkCongrArg (mkApp bytesFn aAddr) hbs
      | some ha, some hbs => some <$> mkCongr (← mkCongrArg bytesFn ha) hbs
    return some (some (← mkExpectedTypeHint (pfCore?.getD (← mkEqRefl b')) (← mkEq a b')))
  let aW := (← whnfRZeta a).cleanupAnnotations.headBeta
  let bW := (← whnfRZeta b).cleanupAnnotations.headBeta
  let fnA := aW.getAppFn; let fnB := bW.getAppFn
  unless (fnA.isConst && fnB.isConst && fnA.constName! == fnB.constName!) ||
      (fnA.isFVar && fnA == fnB) do return none
  let argsA := aW.getAppArgs; let argsB := bW.getAppArgs
  unless argsA.size == argsB.size && argsA.size > 0 do return none
  let saved ← saveState
  unless ← withNewMCtxDepth (withReducibleZeta (isDefEq fnA fnB)) do
    restoreState saved; return none
  let mut argEqs : Array Pf := Array.mkEmpty argsA.size
  for k in [:argsA.size] do
    match ← matchExprFast? argsA[k]! argsB[k]! useAffine depth with
    | some pf? => argEqs := argEqs.push pf?
    | none => restoreState saved; return none
  let argsB' ← argsB.mapM instantiateMVars
  let b' ← instantiateMVars b
  if argEqs.all Option.isNone then
    if a == b' then return some none
    return some (some (← mkExpectedTypeHint (← mkEqRefl b') (← mkEq a b')))
  let some p ← buildArgCongrChain? fnA argsA argsB' argEqs | do restoreState saved; return none
  return some (some (← ensureExpectedType p (← mkEq a b')))
end

@[noinline] private def extraAtomMatchAffine (li rj : Expr) : MetaM (Option Pf) :=
  matchSameHeadFast? li rj true 4

@[noinline] private def extraAtomMatchBytesOnly (li rj : Expr) : MetaM (Option Pf) := do
  if let (some (aAddr, aBs), some (bAddr, bBs)) := (← viewBytesAtom? li, ← viewBytesAtom? rj) then
    let saved ← saveState
    if (← matchExprFast? aAddr bAddr false 2).isSome &&
        (← matchExprFast? aBs bBs false 2).isSome then
      let rj' ← instantiateMVars rj
      return some (some (← mkExpectedTypeHint (← mkEqRefl rj') (← mkEq li rj')))
    restoreState saved
  return none

/-! ## 3. Primitive 2: `fsep_apply` / `fsep_apply!` (Pure `MetaM` Core) -/

@[noinline] private def tryDischargeSideCond (mv : MVarId) : MetaM Bool := mv.withContext do
  if ← mv.isAssigned then return true
  let ty := (← instantiateMVars (← mv.getType)).cleanupAnnotations
  if ty.isConstOf ``True then mv.assign (mkConst ``True.intro); return true
  if let some (_, l, r) := ty.eq? then
    if ← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq l r)) then
      mv.assign (← ensureExpectedType (← mkEqRefl r) ty); return true
    let tyL ← whnfR (← inferType l)
    if let some w := FastPropBv.bitVecWidth? tyL then
      if let some pf ← proveBitVecEqFast? w l r then
        mv.assign (← ensureExpectedType pf ty); return true
    if tyL.isConstOf ``Nat then
      if let some pf? ← proveNatEqFast? l r then
        mv.assign (← ensureExpectedType (pf?.getD (← mkEqRefl r)) ty); return true
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let dTy := (← instantiateMVars d.type).cleanupAnnotations
    if dTy == ty || (← withNewMCtxDepth (withReducibleInstancesZeta (isDefEq dTy ty))) then
      mv.assign (← ensureExpectedType d.toExpr ty); return true
    if let (some (_, l1, r1), some (_, l2, r2)) := (dTy.eq?, ty.eq?) then
      if l1 == r2 && r1 == l2 then
        mv.assign (← ensureExpectedType (← mkEqSymm d.toExpr) ty); return true
    if let (some (_, l1, r1), some (_, l2, r2)) := (dTy.ne?, ty.ne?) then
      if l1 == r2 && r1 == l2 then
        mv.assign (← ensureExpectedType (← mkAppM ``Ne.symm #[d.toExpr]) ty); return true
  if let some (eqTy, l, r) := ty.ne? then
    if let some w := FastPropBv.bitVecWidth? (← whnfR eqTy) then
      if let some (false, pf) ← FastPropBv.fastBitVecEqMeta? w l r true then
        mv.assign (← ensureExpectedType pf ty); return true
  if let some pf ← tryFastOmega? ty then mv.assign pf; return true
  return false

@[noinline] private def matchPatternInPool? (L pat : Array Expr) :
    MetaM (Option (Array Nat × Array Pf)) := do
  let saved ← saveState
  let mut used := Array.replicate L.size false
  let mut chosen : Array Nat := Array.mkEmpty pat.size
  let mut eqs : Array Pf := Array.mkEmpty pat.size
  for p0 in pat do
    let p ← instantiateMVars p0
    let mut found? : Option (Nat × Pf) := none
    for tier in [0, 1, 2] do
      if found?.isSome then break
      for i in [:L.size] do
        if used[i]! then continue
        if tier == 0 then
          if L[i]! == p then found? := some (i, none); break
        else
          let sP ← saveState
          let hit? ←
            if tier == 1 then
              if ← withReducibleZeta (isDefEq L[i]! p) then
                let p' ← instantiateMVars p
                let eqPf ← if L[i]! == p' then pure none
                  else pure (some (← mkExpectedTypeHint (← mkEqRefl p') (← mkEq L[i]! p')))
                pure (some eqPf)
              else pure none
            else matchSameHeadFast? L[i]! p true 4
          if let some eqPf := hit? then found? := some (i, eqPf); break
          restoreState sP
    let some (i, eqPf) := found? | do restoreState saved; return none
    used := used.set! i true; chosen := chosen.push i; eqs := eqs.push eqPf
  return some (chosen, eqs)

@[noinline] private def mkRuleMVars (outerLCtx : LocalContext) (outerInsts : LocalInstances)
    (xs : Array Expr) (skip1 skip2 : Option Nat) (baseMVs : Array Expr) :
    MetaM (Array Expr × Array Expr) := do
  let mut substXs : Array Expr := Array.mkEmpty xs.size
  let mut mvars : Array Expr := baseMVs
  for k in [:xs.size] do
    if skip1 == some k || skip2 == some k then substXs := substXs.push xs[k]!
    else
      let xd ← xs[k]!.fvarId!.getDecl
      let xTy := xd.type.replaceFVars (xs.extract 0 k) substXs
      let mv ← withLCtx outerLCtx outerInsts (mkFreshExprMVar xTy (userName := xd.userName))
      mvars := mvars.push mv; substXs := substXs.push mv
  return (substXs, mvars)

@[noinline] private def exprContainsMVar (e : Expr) (mid : MVarId) : MetaM Bool := do
  let e ← instantiateMVars e
  return e.hasMVar && (← getMVarsNoDelayed e).contains mid

@[noinline] private def finishRuleMVarsMeta (mvars : Array Expr) :
    MetaM (Option (Array MVarId)) := do
  let mut residuals : Array MVarId := #[]
  for mv in mvars do
    let mid := mv.mvarId!
    if ← mid.isAssigned then continue
    if ← isProp (← instantiateMVars (← mid.getType)) then
      unless ← tryDischargeSideCond mid do residuals := residuals.push mid
    else return none
  return some residuals

@[noinline] private def unselectedAtoms (L : Array Expr) (chosen : Array Nat) : Array Expr :=
  Id.run do
    let mut r : Array Expr := #[]
    for i in [:L.size] do if !chosen.contains i then r := r.push L[i]!
    return r

@[noinline] private def applyPredEqMeta (sc : SepCtx) (L : Array Expr) (curPred curPf mem : Expr)
    (lhsP rhsP eqPf : Expr) (mvars : Array Expr) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  let some (chosen, _) ← matchPatternInPool? L (← sc.flattenAtomsReducible lhsP) | return none
  let restL := unselectedAtoms L chosen
  let some res ← finishRuleMVarsMeta mvars | return none
  let lhsI ← instantiateMVars lhsP; let rhsI ← instantiateMVars rhsP
  let eqI ← instantiateMVars eqPf
  let tgtL := if restL.isEmpty then lhsI else sc.mkSep lhsI (sc.canon restL)
  let some eqP ← sc.provePermEq? curPred tgtL true (extraAtomMatch? := some extraAtomMatchAffine)
    | return none
  if restL.isEmpty then
    return some (rhsI, ← castHeap curPf (← pTrans eqP (some eqI)) mem, res)
  let restP := sc.canon restL
  let eqS ← mkCongrFun (← mkCongrArg sc.sepFn eqI) restP
  return some (sc.mkSep rhsI restP, ← castHeap curPf (← pTrans eqP (some eqS)) mem, res)

@[noinline] private def applySepRuleMeta (sc : SepCtx) (lemExpr curPred curPf mem : Expr)
    (rev : Bool) : MetaM (Option (Expr × Expr × Array MVarId)) := do
  let lemExpr ← instantiateMVars lemExpr
  let baseMVs : Array Expr := (← getMVarsNoDelayed lemExpr).map Expr.mvar
  let outerLCtx ← getLCtx; let outerInsts ← getLocalInstances
  let L ← sc.flattenAtomsReducible curPred
  let permOf (tgt : Expr) : MetaM (Option Pf) :=
    withLCtx outerLCtx outerInsts <|
      sc.provePermEq? curPred tgt true (extraAtomMatch? := some extraAtomMatchAffine)
  forallTelescopeReducing (← instantiateMVars (← inferType lemExpr)) fun xs body => do
    let bodyClean := (← instantiateMVars body).cleanupAnnotations
    if let some (eqTy, lhs0, rhs0) := bodyClean.eq? then
      let eqTyW ← whnfR eqTy
      if eqTyW.isForall && !eqTyW.bindingBody!.hasLooseBVars && eqTyW.bindingBody!.isProp &&
          (← sameMemSafe? eqTyW.bindingDomain! sc.memTy) then
        let (substXs, mvars) ← mkRuleMVars outerLCtx outerInsts xs none none baseMVs
        let rawEq := mkAppN lemExpr substXs
        let l1 := lhs0.replaceFVars xs substXs; let r1 := rhs0.replaceFVars xs substXs
        let (lhsP, rhsP, eqPf) ←
          if rev then pure (r1, l1, ← mkEqSymm rawEq) else pure (l1, r1, rawEq)
        return ← withLCtx outerLCtx outerInsts <|
          applyPredEqMeta sc L curPred curPf mem lhsP rhsP eqPf mvars
    if rev || xs.isEmpty then return none
    let lastIdx := xs.size - 1
    let hTy := (← instantiateMVars (← inferType xs[lastIdx]!)).cleanupAnnotations
    let some (srcP0, mH0) ← spatialViewHF? hTy true | return none
    let some (tgtP0, mB0) ← spatialViewHF? bodyClean true | return none
    let mH ← instantiateMVars mH0; let mB ← instantiateMVars mB0
    let mIdx? : Option Nat ←
      if mB.isFVar && mH == mB then
        match xs.findIdx? (· == mB) with
        | some i =>
          if i != lastIdx && (← sameMemSafe? (← inferType mB) sc.memTy) &&
              !srcP0.containsFVar mB.fvarId! && !tgtP0.containsFVar mB.fvarId! then pure (some i)
          else return none
        | none => return none
      else pure none
    let implMVar? : Option Expr ←
      if mIdx?.isNone && mH == mB && mH.cleanupAnnotations.isMVar then
        let mid := mH.cleanupAnnotations.mvarId!
        if (← mid.isAssignable) && (← sameMemSafe? (← inferType mH) sc.memTy) then pure (some mH)
        else pure none
      else pure none
    if mIdx?.isNone && implMVar?.isNone then
      unless (← sameMemSafe? mem mH true) && (← sameMemSafe? mem mB true) do return none
    let (substXs, mvarsAll) ← mkRuleMVars outerLCtx outerInsts xs mIdx? (some lastIdx) baseMVs
    let srcP ← instantiateMVars (srcP0.replaceFVars xs substXs)
    let tgtP ← instantiateMVars (tgtP0.replaceFVars xs substXs)
    let srcAtoms ← withLCtx outerLCtx outerInsts (sc.flattenAtomsReducible srcP)
    if let some (some fIdx) ← findUniqueFrameMVar? #[] srcAtoms then
      if let some mMV := implMVar? then
        unless ← withReducibleZeta (isDefEq mMV mem) do return none
      let some (chosen, _) ← withLCtx outerLCtx outerInsts
          (matchPatternInPool? L (srcAtoms.eraseIdx! fIdx)) | return none
      unless ← isDefEq srcAtoms[fIdx]! (sc.canon (unselectedAtoms L chosen)) do return none
      let some res ← withLCtx outerLCtx outerInsts (finishRuleMVarsMeta mvarsAll) | return none
      let some eqP ← permOf (← instantiateMVars srcP) | return none
      let hCast ← castHeap curPf eqP mem
      let args := match mIdx? with
        | some i => (substXs.set! i mem).set! lastIdx hCast
        | none => substXs.set! lastIdx hCast
      return some (← instantiateMVars tgtP, ← instantiateMVars (mkAppN lemExpr args), res)
    let impInfo? : Option (Expr × Array Expr) ←
      if let some mIdx := mIdx? then
        let fn ← withLCtx outerLCtx outerInsts <|
          withLocalDeclD `m' sc.memTy fun m' =>
            withLocalDeclD `h' (mkApp srcP m') fun h' =>
              mkLambdaFVars #[m', h'] (mkAppN lemExpr ((substXs.set! mIdx m').set! lastIdx h'))
        pure (some (fn, mvarsAll))
      else if let some mMV := implMVar? then
        let mid := mMV.cleanupAnnotations.mvarId!
        let mvars := mvarsAll.filter (· != mMV)
        let mut clean := !(← exprContainsMVar srcP mid) && !(← exprContainsMVar tgtP mid)
        if clean then
          for mv in mvars do
            if ← exprContainsMVar (← mv.mvarId!.getType) mid then clean := false; break
        if clean then
          let fn ← withLCtx outerLCtx outerInsts <|
            withLocalDeclD `m' sc.memTy fun m' =>
              withLocalDeclD `h' (mkApp srcP m') fun h' => do
                let sM (e : Expr) := e.replace fun s => if s == mMV then some m' else none
                let args' := (substXs.set! lastIdx h').map sM
                mkLambdaFVars #[m', h'] (mkAppN (sM lemExpr) args')
          pure (some (fn, mvars))
        else pure none
      else pure none
    if let some (impFn, mvars) := impInfo? then
      let some (chosen, _) ← withLCtx outerLCtx outerInsts
          (matchPatternInPool? L srcAtoms) | return none
      let restL := unselectedAtoms L chosen
      let some res ← withLCtx outerLCtx outerInsts (finishRuleMVarsMeta mvars) | return none
      let srcI ← instantiateMVars srcP; let tgtI ← instantiateMVars tgtP
      let impI ← instantiateMVars impFn
      let tgtL := if restL.isEmpty then srcI else sc.mkSep srcI (sc.canon restL)
      let some eqP ← permOf tgtL | return none
      let hCast ← castHeap curPf eqP mem
      if restL.isEmpty then return some (tgtI, mkApp2 impI mem hCast, res)
      let hNew ← withLCtx outerLCtx outerInsts
        (mkAppM ``LeanQbe.T.FC.sep_imp_l #[impI, hCast])
      return some (sc.mkSep tgtI (sc.canon restL), hNew, res)
    if let some mMV := implMVar? then
      unless ← withReducibleZeta (isDefEq mMV mem) do return none
    let some (chosen, _) ← withLCtx outerLCtx outerInsts
        (matchPatternInPool? L srcAtoms) | return none
    if chosen.size != L.size then return none
    let some res ← withLCtx outerLCtx outerInsts (finishRuleMVarsMeta mvarsAll) | return none
    let some eqP ← permOf (← instantiateMVars srcP) | return none
    let hCast ← castHeap curPf eqP mem
    let pfOut ← instantiateMVars (mkAppN lemExpr (substXs.set! lastIdx hCast))
    return some (← instantiateMVars tgtP, pfOut, res)

@[noinline] private def elabAndApplyRuleOnce (sc : SepCtx) (lemStx : Term) (rev : Bool)
    (curPred curPf mem : Expr) : TermElabM (Option (Expr × Expr × Array MVarId)) := do
  let saved ← saveState
  let lemExpr ← Term.withoutErrToSorry <| Term.elabTerm lemStx none
  try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
  let res? ← applySepRuleMeta sc (← instantiateMVars lemExpr) curPred curPf mem rev
  if res?.isNone then restoreState saved
  return res?

@[noinline] private def finishHypReplace (label : String) (g : MVarId) (hmDecl : LocalDecl)
    (curPred curPf mem : Expr) (residuals : Array MVarId) : MetaM (List MVarId) := do
  let finalTy := mkApp curPred mem
  checkKernelPfIfEnabled label curPf finalTy
  let (_, g2) ← (← g.assert hmDecl.userName finalTy curPf).intro1P
  return (← g2.tryClear hmDecl.fvarId) :: residuals.toList

@[noinline] private def runFsepApply (g : MVarId) (items : Array (Bool × Bool × Term))
    (hmId : Ident) (repeatDefault : Bool) : TermElabM (List MVarId) := g.withContext do
  let some hmDecl := (← getLCtx).findFromUserName? hmId.getId
    | throwError "fsep_apply: unknown hypothesis `{hmId}`"
  let hmTy := (← instantiateMVars hmDecl.type).cleanupAnnotations
  let some (p0, mem) ← spatialViewHF? hmTy
    | throwError "fsep_apply: hypothesis `{hmId}` is not a spatial fact:{indentExpr hmTy}"
  let sc ← mkSepCtx (← inferType mem)
  let mut curPred := p0; let mut curPf := hmDecl.toExpr
  let mut residuals : Array MVarId := #[]
  for (rev, repFlag, lemStx) in items do
    let some (nextP, nextPf, res0) ← elabAndApplyRuleOnce sc lemStx rev curPred curPf mem
      | throwError "fsep_apply: lemma `{lemStx}` did not match `{hmId}`:{indentExpr curPred}"
    curPred := nextP; curPf := nextPf; residuals := residuals ++ res0
    if repeatDefault || repFlag then
      let mut seen : Array Expr := #[p0, curPred]
      for _ in [:16] do
        let saved ← saveState
        match ← elabAndApplyRuleOnce sc lemStx rev curPred curPf mem with
        | some (nP, nPf, resN) =>
          if seen.contains nP then restoreState saved; break
          seen := seen.push nP; curPred := nP; curPf := nPf; residuals := residuals ++ resN
        | none => restoreState saved; break
  finishHypReplace "fsep_apply" g hmDecl curPred curPf mem residuals

/-! ## 4. Primitive 3: `ffocus` & `funfocus` (Pure `MetaM` Core) -/

@[noinline] private def mkSepLeft (sc : SepCtx) (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then sc.empE
  else (atoms.extract 1 atoms.size).foldl (fun acc a => sc.mkSep acc a) atoms[0]!

@[noinline] private def runFfocusMeta (g : MVarId) (hmDecl : LocalDecl) (sc : SepCtx)
    (p0 mem : Expr) (L patExprs : Array Expr) (fName hFName : Name) : MetaM MVarId := do
  let some (chosen, eqs) ← matchPatternInPool? L patExprs
    | throwError "ffocus: pattern(s) did not match `{hmDecl.userName}`:{indentExpr p0}"
  let mut focused : Array Expr := Array.mkEmpty chosen.size
  for k in [:chosen.size] do
    let patI ← instantiateMVars patExprs[k]!
    focused := focused.push (if eqs[k]!.isSome && !patI.hasExprMVar then patI else L[chosen[k]!]!)
  let restPred := mkSepLeft sc (unselectedAtoms L chosen)
  let fullPred := mkSepLeft sc (focused.push restPred)
  let some eqPerm ← sc.provePermEq? p0 fullPred true (extraAtomMatch? := some extraAtomMatchAffine)
    | throwError "ffocus: internal error building focus permutation for `{hmDecl.userName}`"
  let hmFocused ← castHeap hmDecl.toExpr eqPerm mem
  let tgt ← instantiateMVars (← g.getType)
  let (gNew, pfTerm) ←
    withLocalDeclD fName sc.predTy fun fVar => do
      withLocalDeclD hFName (← mkEq fVar restPred) fun hFVar => do
        let hmNewTy := mkApp (mkSepLeft sc (focused.push fVar)) mem
        withLocalDeclD hmDecl.userName hmNewTy fun hmNewVar => do
          let subMV ← mkFreshExprSyntheticOpaqueMVar tgt (tag := ← g.getTag)
          let lam ← mkLambdaFVars #[fVar, hFVar, hmNewVar] subMV
          return (subMV.mvarId!, mkApp3 lam restPred (← mkEqRefl restPred) hmFocused)
  checkKernelPfIfEnabled "ffocus" pfTerm tgt
  g.assign pfTerm
  gNew.tryClear hmDecl.fvarId

@[noinline] private def runFfocus (g : MVarId) (pats : Array Term) (hmId : Ident)
    (frameName? eqName? : Option Ident) : TermElabM MVarId := g.withContext do
  let lctx ← getLCtx
  let some hmDecl := lctx.findFromUserName? hmId.getId
    | throwError "ffocus: unknown hypothesis `{hmId}`"
  let hmTy := (← instantiateMVars hmDecl.type).cleanupAnnotations
  let some (p0, mem) ← spatialViewHF? hmTy
    | throwError "ffocus: hypothesis `{hmId}` is not a spatial fact:{indentExpr hmTy}"
  let sc ← mkSepCtx (← inferType mem)
  let L ← sc.flattenAtomsReducible p0
  let patExprs ← pats.mapM fun pStx =>
    Term.withoutErrToSorry <| Term.elabTerm pStx (some sc.predTy)
  try Term.synthesizeSyntheticMVarsUsingDefault catch _ => pure ()
  let fName := match frameName? with | some id => id.getId | none => lctx.getUnusedName `F
  let hFName := match eqName? with
    | some id => id.getId | none => lctx.getUnusedName (Name.mkSimple s!"h{fName}")
  runFfocusMeta g hmDecl sc p0 mem L patExprs fName hFName

@[noinline] private def findFocusEq? (lctx : LocalContext) (fName : Name) :
    MetaM (Option (LocalDecl × LocalDecl × Bool)) := do
  let some fDecl := lctx.findFromUserName? fName | return none
  let fId := fDecl.fvarId
  let check (d : LocalDecl) : MetaM (Option Bool) := do
    if d.isImplementationDetail || d.isLet then return none
    let some (_, l, r) := (← instantiateMVars d.type).cleanupAnnotations.eq? | return none
    if l.consumeMData == .fvar fId && !r.containsFVar fId then return some false
    if r.consumeMData == .fvar fId && !l.containsFVar fId then return some true
    return none
  if let some d := lctx.findFromUserName? (Name.mkSimple s!"h{fName}") then
    if let some symm ← check d then return some (fDecl, d, symm)
  for d? in lctx.decls.toList.reverse do
    if let some d := d? then
      if let some symm ← check d then return some (fDecl, d, symm)
  return none

@[noinline] private def rewriteAllHypsWith (m0 : MVarId) (fId hFId : FVarId) (hFPf : Expr) :
    MetaM MVarId := do
  let mut cur := m0
  let mut skipped : Array FVarId := #[]
  for _ in [:256] do
    let nextFid? ← cur.withContext do
      let mut found : Option FVarId := none
      for d? in (← getLCtx).decls.toList.reverse do
        let some d := d? | continue
        if d.isImplementationDetail || d.fvarId == hFId ||
            d.fvarId == fId || skipped.contains d.fvarId then continue
        if (← instantiateMVars d.type).containsFVar fId then found := some d.fvarId; break
      return found
    let some fid := nextFid? | break
    let prev := cur
    cur ← cur.withContext do
      let some d := (← getLCtx).find? fid | return cur
      let rr ← cur.rewrite (← instantiateMVars d.type) hFPf
      return (← cur.replaceLocalDecl fid rr.eNew rr.eqProof).mvarId
    if cur == prev then skipped := skipped.push fid
  return cur

@[noinline] private def runFunfocus (g : MVarId) (fId : Ident) (locTarget : Option (Option Ident)) :
    MetaM MVarId := do
  let (fDecl, hFDecl, symm) ← g.withContext do
    let some info ← findFocusEq? (← getLCtx) fId.getId
      | throwError "funfocus: could not find frame `{fId}` and its defining equality `h{fId}`"
    return info
  let hFPf ← g.withContext (if symm then mkEqSymm hFDecl.toExpr else pure hFDecl.toExpr)
  let rwTgt (m : MVarId) : MetaM MVarId := m.withContext do
    let ty ← instantiateMVars (← m.getType)
    unless ty.containsFVar fDecl.fvarId do return m
    let rr ← m.rewrite ty hFPf
    m.replaceTargetEq rr.eNew rr.eqProof
  let cur ← match locTarget with
    | some (some hmStx) =>
      g.withContext do
        let some d := (← getLCtx).findFromUserName? hmStx.getId
          | throwError "funfocus: unknown hypothesis `{hmStx}`"
        let ty ← instantiateMVars d.type
        unless ty.containsFVar fDecl.fvarId do return g
        let rr ← g.rewrite ty hFPf
        return (← g.replaceLocalDecl d.fvarId rr.eNew rr.eqProof).mvarId
    | some none => rwTgt (← rewriteAllHypsWith g fDecl.fvarId hFDecl.fvarId hFPf)
    | none =>
      if ← g.withContext do return (← instantiateMVars (← g.getType)).containsFVar fDecl.fvarId
      then rwTgt g
      else rewriteAllHypsWith g fDecl.fvarId hFDecl.fvarId hFPf
  (← cur.tryClear hFDecl.fvarId).tryClear fDecl.fvarId

/-! ## 5. Syntax Parsers & Public Entrypoints (`Tactic`, `TermElab`, `GrindTactic`) -/

private def parseOptUnfoldIds (opt : Syntax) : Array Ident :=
  if opt.isNone then #[] else opt[1].getSepArgs.map (⟨·⟩)

private def parseFsepItems (arr : Syntax) : Array (Bool × Bool × Term) :=
  arr.getSepArgs.map fun s => (!s[0].isNone, !s[1].isNone, ⟨s[2]⟩)

private def parseFocusAs (asOpt : Syntax) : Option Ident × Option Ident :=
  if asOpt.isNone then (none, none)
  else
    let inner := asOpt[1]
    if inner.getNumArgs == 1 then (some ⟨inner[0]⟩, none)
    else (some ⟨inner[1]⟩, some ⟨inner[3]⟩)

private def parseUnfocusLoc (locOpt : Syntax) : Option (Option Ident) :=
  if locOpt.isNone then none
  else
    let inner := locOpt[1]
    if inner[0].isIdent then some (some ⟨inner[0]⟩) else some none

@[noinline] private def runGrindMVar (f : MVarId → TermElabM (List MVarId)) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let sgs ← f g.mvarId
  if sgs == [g.mvarId] then return
  let gs' ← sgs.mapM fun m => Elab.Tactic.Grind.liftGrindM do
    let g0 ← Meta.Grind.mkGoal m
    let d ← m.getDecl
    Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
  Elab.Tactic.Grind.replaceMainGoal gs'

@[noinline] public def evalTacSepPermBangImpl (stx : Syntax) : TacticM Unit := do
  runSepPermGoalStx (← getMainGoal) (parseOptUnfoldIds stx[1])
    (some extraAtomMatchAffine) "sep_perm!"
  replaceMainGoal []

@[noinline] public def evalGrindSepPermBangImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do
    runSepPermGoalStx g (parseOptUnfoldIds stx[1]) (some extraAtomMatchAffine) "sep_perm!"
    return []

@[noinline] public def evalTacFpermBangImpl (stx : Syntax) : TacticM Unit := do
  let h? : Option Term := if stx[2].isNone then none else some ⟨stx[2][0]⟩
  runFpermGoal (← getMainGoal) h? (parseOptUnfoldIds stx[1]) (some extraAtomMatchAffine) "fperm!"
  replaceMainGoal []

@[noinline] public def evalGrindFpermBangImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do
    let h? : Option Term := if stx[2].isNone then none else some ⟨stx[2][0]⟩
    runFpermGoal g h? (parseOptUnfoldIds stx[1]) (some extraAtomMatchAffine) "fperm!"
    return []

@[noinline] public def elabTermFpermImpl (useAffine : Bool) (stx : Syntax)
    (expectedType? : Option Expr) : TermElabM Expr := do
  Term.tryPostponeIfNoneOrMVar expectedType?
  let label := if useAffine then "fperm!%" else "fperm%"
  let some expTy := expectedType? | throwError "{label}: expected spatial target type"
  let expTy ← instantiateMVars expTy
  if expTy.isMVar then Term.tryPostponeIfNoneOrMVar (some expTy)
  let (consts, lets) ← elabUnfoldTargets (parseOptUnfoldIds stx[1])
  let hStx : Term := ⟨stx[2]⟩
  let hPf ← instantiateMVars (← Term.withSynthesize (Term.elabTerm hStx none))
  let desc := (toString hStx.raw.prettyPrint).trimAscii.toString
  let extra := if useAffine then extraAtomMatchAffine else extraAtomMatchBytesOnly
  let pf ← solveFpermTargetExpr label expTy (some (hPf, desc)) consts lets (some extra)
  checkKernelPfIfEnabled label pf expTy
  return pf

@[noinline] public def evalTacFsepApplyImpl (repeatDefault : Bool) (stx : Syntax) :
    TacticM Unit := do
  replaceMainGoal (← runFsepApply (← getMainGoal) (parseFsepItems stx[2]) ⟨stx[5]⟩ repeatDefault)

@[noinline] public def evalGrindFsepApplyImpl (repeatDefault : Bool) (stx : Syntax) :
    GrindTacticM Unit :=
  runGrindMVar fun g => runFsepApply g (parseFsepItems stx[2]) ⟨stx[5]⟩ repeatDefault

@[noinline] public def evalTacFfocusImpl (stx : Syntax) : TacticM Unit := do
  let pats : Array Term := stx[2].getSepArgs.map (⟨·⟩)
  let (fn?, en?) := parseFocusAs stx[6]
  replaceMainGoal [← runFfocus (← getMainGoal) pats ⟨stx[5]⟩ fn? en?]

@[noinline] public def evalGrindFfocusImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do
    let pats : Array Term := stx[2].getSepArgs.map (⟨·⟩)
    let (fn?, en?) := parseFocusAs stx[6]
    return [← runFfocus g pats ⟨stx[5]⟩ fn? en?]

@[noinline] public def evalTacFunfocusImpl (stx : Syntax) : TacticM Unit := do
  replaceMainGoal [← runFunfocus (← getMainGoal) ⟨stx[1]⟩ (parseUnfocusLoc stx[2])]

@[noinline] public def evalGrindFunfocusImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do return [← runFunfocus g ⟨stx[1]⟩ (parseUnfocusLoc stx[2])]

end FC.HypFrame

end
