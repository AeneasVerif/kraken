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
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

meta section

namespace FC.HypFrame

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM)
open FC

/-! ## 0. Zero-Specialization Core/Meta Combinators -/

@[noinline] private def errMeta {α : Type} (msg : MessageData) : MetaM α := do
  throw (.error (← getRef) (← addMessageContext msg))

@[noinline] private def instExpr (e : Expr) : MetaM Expr := do
  if !e.hasMVar then return e
  let (e', mctx') := Lean.instantiateMVarsCore (← getMCtx) e
  modify fun s => { s with mctx := mctx' }
  return e'

@[noinline] private def assignMV (m : MVarId) (e : Expr) : MetaM Unit :=
  modify fun s => { s with mctx := Lean.assignExp s.mctx m e }

@[noinline] private def isAssignedMV (m : MVarId) : MetaM Bool := do
  return ((← getMCtx).getExprAssignmentCore? m).isSome

@[noinline, nospecialize] private def withMVarCtx {α : Type} (m : MVarId)
    (x : MetaM α) : MetaM α :=
  m.withContext x

@[noinline, nospecialize] private def withMVarCtxTerm {α : Type} (m : MVarId)
    (x : TermElabM α) : TermElabM α :=
  m.withContext x

@[noinline, nospecialize] private def withOuter {α : Type} (lctx : LocalContext)
    (insts : LocalInstances) (x : MetaM α) : MetaM α :=
  withLCtx lctx insts x

@[noinline, nospecialize] private def withLocalD {α : Type} (n : Name) (ty : Expr)
    (k : Expr → MetaM α) : MetaM α :=
  withLocalDeclD n ty k

@[noinline, nospecialize] private def withDepth {α : Type} (x : MetaM α) : MetaM α :=
  withNewMCtxDepth x

@[noinline, nospecialize] private def trySavedOpt {α : Type}
    (x : MetaM (Option α)) : MetaM (Option α) := do
  let saved ← Meta.saveState
  match ← x with
  | some v => return some v
  | none => saved.restore; return none

@[noinline] private def isDefEqRZ (a b : Expr) : MetaM Bool :=
  withDepth (withReducibleZeta (isDefEq a b))

@[noinline] private def isDefEqRIZ (a b : Expr) : MetaM Bool :=
  withDepth (withReducibleInstancesZeta (isDefEq a b))

@[noinline] private def mkReflHint (a b : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)

@[noinline] private def argAt (e : Expr) (i : Nat) : Expr :=
  e.getArg! i

@[noinline] private def appArgs (e : Expr) : Array Expr :=
  e.getAppArgs

@[noinline] private def optEqNat (o : Option Nat) (k : Nat) : Bool :=
  match o with | some j => j == k | none => false

@[noinline] private def optEqFVar (o : Option FVarId) (fv : FVarId) : Bool :=
  match o with | some j => j == fv | none => false

@[noinline] private def assignEnsured (mv : MVarId) (pf ty : Expr) : MetaM Bool := do
  assignMV mv (← ensureExpectedType pf ty)
  return true

private def arrFoldGo {α β : Type} (xs : Array α) (f : β → α → β) (i : Nat) (acc : β) :
    Nat → β
  | 0 => acc
  | rem + 1 =>
    if h : i < xs.size then arrFoldGo xs f (i + 1) (f acc xs[i]) rem else acc

@[noinline, nospecialize] private def arrFold {α β : Type} (xs : Array α) (init : β)
    (f : β → α → β) : β :=
  arrFoldGo xs f 0 init xs.size

private def arrAnyGo {α : Type} (xs : Array α) (p : α → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < xs.size then
      if p xs[i] then true else arrAnyGo xs p (i + 1) rem
    else false

@[noinline, nospecialize] private def arrAny {α : Type} (xs : Array α) (p : α → Bool) : Bool :=
  arrAnyGo xs p 0 xs.size

private def idxFindSomeMetaGo {β : Type} (n : Nat) (f : Nat → MetaM (Option β)) (i : Nat) :
    Nat → MetaM (Option β)
  | 0 => return none
  | rem + 1 =>
    if i < n then do
      match ← f i with
      | some v => return some v
      | none => idxFindSomeMetaGo n f (i + 1) rem
    else return none

@[noinline, nospecialize] private def idxFindSomeMeta {β : Type} (n : Nat)
    (f : Nat → MetaM (Option β)) : MetaM (Option β) :=
  idxFindSomeMetaGo n f 0 n

private def idxFoldMetaGo {β : Type} (n : Nat) (f : β → Nat → MetaM β) (i : Nat) (acc : β) :
    Nat → MetaM β
  | 0 => return acc
  | rem + 1 =>
    if i < n then do
      idxFoldMetaGo n f (i + 1) (← f acc i) rem
    else return acc

@[noinline, nospecialize] private def idxFoldMeta {β : Type} (n : Nat) (init : β)
    (f : β → Nat → MetaM β) : MetaM β :=
  idxFoldMetaGo n f 0 init n

@[noinline] private def collectLCtxDecls (lctx : LocalContext) : Array LocalDecl :=
  let ids := lctx.getFVarIds
  arrFold ids (Array.mkEmpty ids.size) fun acc fid =>
    match lctx.find? fid with
    | some d => acc.push d
    | none => acc

/-! ## 1. Shared Low-Level Helpers -/

private def stripLeadingLetsGo : Nat → Expr → Expr
  | 0, e => e.cleanupAnnotations
  | fuel + 1, e =>
    let e := e.cleanupAnnotations
    if e.isLet then stripLeadingLetsGo fuel (e.letBody!.instantiate1 e.letValue!) else e

@[noinline] private def stripLeadingLets (e : Expr) : Expr :=
  stripLeadingLetsGo 1024 e

@[noinline] private def spatialViewHF? (ty : Expr) (allowEqAt : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  let ty := stripLeadingLets ty
  unless ty.isApp do return none
  if ty.isAppOfArity ``Eq 3 then
    if !allowEqAt then return none
    let m := ty.appArg!
    unless ← isMemTy (← inferType m) do return none
    let lhsW := (← whnfRZeta (argAt ty 1)).cleanupAnnotations.headBeta
    if lhsW.isFVar || lhsW.isMVar then return none
    return some (ty.appFn!, m)
  let m := ty.appArg!
  if ← isMemTy (← inferType m) then return some (ty.appFn!, m) else return none

@[noinline] private def tryFastOmega? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instExpr prop
  let saved ← Meta.saveState
  try
    let mv ← mkFreshExprSyntheticOpaqueMVar prop
    if let some gFalse ← mv.mvarId!.falseOrByContra then
      withMVarCtx gFalse do
        let lctx ← getLCtx
        let lastId := lctx.lastDecl.map (·.fvarId)
        let decls := collectLCtxDecls lctx
        let facts ← idxFoldMeta decls.size #[] fun acc i => do
          let d := decls[i]!
          if d.isImplementationDetail || d.isLet || d.isAuxDecl then return acc
          if optEqFVar lastId d.fvarId then return acc.push d.toExpr
          let ty := (← instExpr d.type).cleanupAnnotations
          if ty.isForall then return acc
          if (← isProp ty) && (← spatialViewHF? ty).isNone && (← ty.numObjs) ≤ 192 then
            return acc.push d.toExpr
          return acc
        Lean.Elab.Tactic.Omega.omega facts.toList gFalse
    if ← isAssignedMV mv.mvarId! then
      return some (← ensureExpectedType (← instExpr mv) prop)
    saved.restore; return none
  catch _ => saved.restore; return none

@[noinline] private def findLctxEq? (a b : Expr) : MetaM (Option Expr) := do
  let decls := collectLCtxDecls (← getLCtx)
  idxFindSomeMeta decls.size fun i => do
    let d := decls[i]!
    if d.isImplementationDetail || d.isLet then return none
    if let some (_, l, r) := (← instExpr d.type).cleanupAnnotations.eq? then
      if l == a && r == b then return some d.toExpr
      if l == b && r == a then return some (← mkEqSymm d.toExpr)
    return none

@[noinline] private def proveNatEqFast? (a b : Expr) : MetaM (Option Pf) := do
  let a ← instExpr a; let b ← instExpr b
  if a == b then return some none
  if ← isDefEqRIZ a b then return some none
  if let some pf ← findLctxEq? a b then return some (some pf)
  if let some pf ← tryFastOmega? (← mkEq a b) then return some (some pf)
  return none

/-! ## 2. Pure `MetaM` `FastPropBv` Affine + `bytes`/`Eq` Congruence Atom Matching -/

@[noinline] private def proveBitVecEqFast? (w : Nat) (a b : Expr) : MetaM (Option Expr) := do
  let a ← instExpr a; let b ← instExpr b
  if a == b then return some (← mkEqRefl a)
  if ← isDefEqRIZ a b then
    return some (← mkReflHint a b)
  match ← FastPropBv.fastBitVecEqMeta? w a b true with
  | some (true, pf) => return some (← ensureExpectedType pf (← mkEq a b))
  | _ => return none

@[noinline] private def viewBytesAtom? (e0 : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := (← whnfRZeta e0).cleanupAnnotations.headBeta
  if e.isAppOfArity ``LeanQbe.T.bytes 2 then return some (argAt e 0, argAt e 1)
  if e.isAppOfArity ``Eq 2 then
    let arg := (← whnfRZeta (argAt e 1)).cleanupAnnotations.headBeta
    if arg.isAppOfArity ``List.At 3 then return some (argAt arg 2, argAt arg 1)
  return none

private def buildArgCongrChainGo (argsA argsB : Array Expr) (argEqs : Array Pf)
    (k : Nat) (curL : Expr) (pf? : Pf) : Nat → MetaM (Option Pf)
  | 0 => return some pf?
  | rem + 1 =>
    if h1 : k < argsA.size then
      if h2 : k < argsB.size then
        if h3 : k < argEqs.size then do
          let hx? := argEqs[k]
          let pf?' ←
            if pf?.isSome || hx?.isSome then
              let fnTy ← whnf (← inferType curL)
              unless fnTy.isForall && !fnTy.bindingBody!.hasLooseBVars do return none
              match pf?, hx? with
              | some hp, none => some <$> mkCongrFun hp argsB[k]
              | none, some hx => some <$> mkCongrArg curL hx
              | some hp, some hx => some <$> mkCongr hp hx
              | none, none => pure none
            else pure pf?
          buildArgCongrChainGo argsA argsB argEqs (k + 1) (mkApp curL argsA[k]) pf?' rem
        else return some pf?
      else return some pf?
    else return some pf?

@[noinline] private def buildArgCongrChain? (fnA : Expr) (argsA argsB : Array Expr)
    (argEqs : Array Pf) : MetaM (Option Expr) := do
  match ← buildArgCongrChainGo argsA argsB argEqs 0 fnA none argsA.size with
  | some p? => return p?
  | none => return none

private def matchArgsGo (recFn : Expr → Expr → MetaM (Option Pf))
    (argsA argsB : Array Expr) (k : Nat) (acc : Array Pf) :
    Nat → MetaM (Option (Array Pf))
  | 0 => return some acc
  | rem + 1 =>
    if h1 : k < argsA.size then
      if h2 : k < argsB.size then do
        match ← recFn argsA[k] argsB[k] with
        | some pf? => matchArgsGo recFn argsA argsB (k + 1) (acc.push pf?) rem
        | none => return none
      else return some acc
    else return some acc

@[noinline] private def mkBytesCongrPf (a b aAddr bBs : Expr) (hAddr? hBs? : Pf) :
    MetaM Expr := do
  let b' ← instExpr b
  let bytesFn := mkConst ``LeanQbe.T.bytes
  let pfCore? ← match hAddr?, hBs? with
    | none, none => pure none
    | some ha, none => some <$> mkCongrFun (← mkCongrArg bytesFn ha) (← instExpr bBs)
    | none, some hbs => some <$> mkCongrArg (mkApp bytesFn aAddr) hbs
    | some ha, some hbs => some <$> mkCongr (← mkCongrArg bytesFn ha) hbs
  mkExpectedTypeHint (pfCore?.getD (← mkEqRefl b')) (← mkEq a b')

@[noinline, nospecialize] private def matchBytesStep (recFn : Expr → Expr → MetaM (Option Pf))
    (a b aAddr aBs bAddr bBs : Expr) : MetaM (Option Pf) :=
  trySavedOpt do
    let some hAddr? ← recFn aAddr bAddr | return none
    let some hBs? ← recFn aBs bBs | return none
    return some (some (← mkBytesCongrPf a b aAddr bBs hAddr? hBs?))

@[noinline] private def sameHeadQuick (fnA fnB : Expr) : Bool :=
  (fnA.isConst && fnB.isConst && fnA.constName! == fnB.constName!) ||
    (fnA.isFVar && fnA == fnB)

@[noinline] private def finishHeadCongr (fnA a b : Expr) (argsA argsB : Array Expr)
    (argEqs : Array Pf) : MetaM (Option Pf) := do
  let argsB' ← idxFoldMeta argsB.size (Array.mkEmpty argsB.size) fun acc i =>
    return acc.push (← instExpr argsB[i]!)
  let b' ← instExpr b
  if !arrAny argEqs Option.isSome then
    if a == b' then return some none
    return some (some (← mkReflHint a b'))
  let some p ← buildArgCongrChain? fnA argsA argsB' argEqs | return none
  return some (some (← ensureExpectedType p (← mkEq a b')))

@[noinline, nospecialize] private def matchSameHeadStep (recFn : Expr → Expr → MetaM (Option Pf))
    (a b : Expr) : MetaM (Option Pf) := do
  if let some (aAddr, aBs) ← viewBytesAtom? a then
    if let some (bAddr, bBs) ← viewBytesAtom? b then
      return ← matchBytesStep recFn a b aAddr aBs bAddr bBs
  let aW := (← whnfRZeta a).cleanupAnnotations.headBeta
  let bW := (← whnfRZeta b).cleanupAnnotations.headBeta
  let fnA := aW.getAppFn; let fnB := bW.getAppFn
  unless sameHeadQuick fnA fnB do return none
  let argsA := appArgs aW; let argsB := appArgs bW
  unless argsA.size == argsB.size && argsA.size > 0 do return none
  trySavedOpt do
    unless ← isDefEqRZ fnA fnB do return none
    let some argEqs ← matchArgsGo recFn argsA argsB 0 (Array.mkEmpty argsA.size) argsA.size
      | return none
    finishHeadCongr fnA a b argsA argsB argEqs

@[noinline] private def tryUnifyMVarOne (instMode : Bool) (a b : Expr) : MetaM (Option Pf) :=
  trySavedOpt do
    let ok ← if instMode then withReducibleInstancesZeta (isDefEq a b)
      else withReducibleZeta (isDefEq a b)
    unless ok do return none
    let b' ← instExpr b
    if a == b' then return some none
    return some (some (← mkReflHint a b'))

private def matchExprFastAux (useAffine : Bool) : Nat → Expr → Expr → MetaM (Option Pf)
  | depth, a, b => do
    let a ← instExpr a; let b ← instExpr b
    if a == b then return some none
    if b.hasExprMVar then
      if let some r ← tryUnifyMVarOne false a b then return some r
      if let some r ← tryUnifyMVarOne true a b then return some r
      match depth with
      | 0 => return none
      | d + 1 => return ← matchSameHeadStep (matchExprFastAux useAffine d) a b
    if ← isDefEqRZ a b then return some (some (← mkReflHint a b))
    if ← isDefEqRIZ a b then return some (some (← mkReflHint a b))
    if !useAffine then return none
    let tyA ← whnfR (← inferType a)
    if let some w := FastPropBv.bitVecWidth? tyA then
      if let some pf ← proveBitVecEqFast? w a b then return some (some pf)
    else if tyA.isConstOf ``Nat then
      if let some pf? ← proveNatEqFast? a b then return some pf?
    if let some pf ← findLctxEq? a b then return some (some pf)
    match depth with
    | 0 => return none
    | d + 1 => matchSameHeadStep (matchExprFastAux useAffine d) a b

@[noinline] private def matchSameHeadFast? (a b : Expr) (useAffine : Bool) (depth : Nat) :
    MetaM (Option Pf) :=
  matchSameHeadStep (matchExprFastAux useAffine depth) a b

@[noinline] private def extraAtomMatchAffine (li rj : Expr) : MetaM (Option Pf) :=
  matchSameHeadFast? li rj true 4

@[noinline] private def extraAtomMatchBytesOnly (li rj : Expr) : MetaM (Option Pf) := do
  if let some (aAddr, aBs) ← viewBytesAtom? li then
    if let some (bAddr, bBs) ← viewBytesAtom? rj then
      return ← trySavedOpt do
        if (← matchExprFastAux false 2 aAddr bAddr).isSome &&
            (← matchExprFastAux false 2 aBs bBs).isSome then
          return some (some (← mkReflHint li (← instExpr rj)))
        return none
  return none

/-! ## 3. Primitive 2: `fsep_apply` / `fsep_apply!` (Pure `MetaM` Core) -/

@[noinline] private def matchSideCondDecl? (ty : Expr) (d : LocalDecl) : MetaM (Option Expr) := do
  if d.isImplementationDetail || d.isLet then return none
  let dTy := (← instExpr d.type).cleanupAnnotations
  if dTy == ty || (← isDefEqRIZ dTy ty) then
    return some (← ensureExpectedType d.toExpr ty)
  if let some (_, l2, r2) := ty.eq? then
    if let some (_, l1, r1) := dTy.eq? then
      if l1 == r2 && r1 == l2 then
        return some (← ensureExpectedType (← mkEqSymm d.toExpr) ty)
  else if let some (_, l2, r2) := ty.ne? then
    if let some (_, l1, r1) := dTy.ne? then
      if l1 == r2 && r1 == l2 then
        return some (← ensureExpectedType (← mkAppM ``Ne.symm #[d.toExpr]) ty)
  return none

@[noinline] private def tryDischargeEqSideCond (mv : MVarId) (ty l r : Expr) : MetaM Bool := do
  if ← isDefEqRIZ l r then return ← assignEnsured mv (← mkEqRefl r) ty
  let tyL ← whnfR (← inferType l)
  if let some w := FastPropBv.bitVecWidth? tyL then
    if let some pf ← proveBitVecEqFast? w l r then return ← assignEnsured mv pf ty
  else if tyL.isConstOf ``Nat then
    if let some pf? ← proveNatEqFast? l r then
      return ← assignEnsured mv (pf?.getD (← mkEqRefl r)) ty
  return false

@[noinline] private def tryDischargeSideCond (mv : MVarId) : MetaM Bool := withMVarCtx mv do
  if ← isAssignedMV mv then return true
  let ty := (← instExpr (← mv.getType)).cleanupAnnotations
  if ty.isConstOf ``True then assignMV mv (mkConst ``True.intro); return true
  if let some (_, l, r) := ty.eq? then
    if ← tryDischargeEqSideCond mv ty l r then return true
  let decls := collectLCtxDecls (← getLCtx)
  if let some pf ← idxFindSomeMeta decls.size (fun i => matchSideCondDecl? ty decls[i]!) then
    assignMV mv pf; return true
  if let some (eqTy, l, r) := ty.ne? then
    if let some w := FastPropBv.bitVecWidth? (← whnfR eqTy) then
      if let some (false, pf) ← FastPropBv.fastBitVecEqMeta? w l r true then
        return ← assignEnsured mv pf ty
  if let some pf ← tryFastOmega? ty then assignMV mv pf; return true
  return false

@[noinline] private def tryMatchAtomInTier? (li p : Expr) (tier : Nat) : MetaM (Option Pf) := do
  if tier == 0 then
    return if li == p then some none else none
  trySavedOpt do
    if tier == 1 then
      if ← withReducibleZeta (isDefEq li p) then
        let p' ← instExpr p
        let eqPf ← if li == p' then pure none else pure (some (← mkReflHint li p'))
        return some eqPf
      return none
    matchSameHeadFast? li p true 4

@[noinline] private def findMatchInPoolTier? (L : Array Expr) (used : Array Bool)
    (p : Expr) (tier : Nat) : MetaM (Option (Nat × Pf)) :=
  idxFindSomeMeta L.size fun i => do
    if used[i]! then return none
    match ← tryMatchAtomInTier? L[i]! p tier with
    | some eqPf => return some (i, eqPf)
    | none => return none

private def matchPatternInPoolGo (L pat : Array Expr) (k : Nat) (used : Array Bool)
    (chosen : Array Nat) (eqs : Array Pf) :
    Nat → MetaM (Option (Array Nat × Array Pf))
  | 0 => return some (chosen, eqs)
  | rem + 1 =>
    if h : k < pat.size then do
      let p ← instExpr pat[k]
      let found? ← do
        if let some r ← findMatchInPoolTier? L used p 0 then pure (some r)
        else if let some r ← findMatchInPoolTier? L used p 1 then pure (some r)
        else findMatchInPoolTier? L used p 2
      match found? with
      | some (i, eqPf) =>
        matchPatternInPoolGo L pat (k + 1) (used.set! i true) (chosen.push i) (eqs.push eqPf) rem
      | none => return none
    else return some (chosen, eqs)

@[noinline] private def matchPatternInPool? (L pat : Array Expr) :
    MetaM (Option (Array Nat × Array Pf)) :=
  trySavedOpt <|
    matchPatternInPoolGo L pat 0 (Array.replicate L.size false)
      (Array.mkEmpty pat.size) (Array.mkEmpty pat.size) pat.size

@[noinline] private def mkRuleMVars (outerLCtx : LocalContext) (outerInsts : LocalInstances)
    (xs : Array Expr) (skip1 skip2 : Option Nat) (baseMVs : Array Expr) :
    MetaM (Array Expr × Array Expr) :=
  idxFoldMeta xs.size (Array.mkEmpty xs.size, baseMVs) fun (substXs, mvars) k => do
    let xk := xs[k]!
    if optEqNat skip1 k || optEqNat skip2 k then return (substXs.push xk, mvars)
    let xd ← xk.fvarId!.getDecl
    let xTy := xd.type.replaceFVars (xs.extract 0 k) substXs
    let mv ← withOuter outerLCtx outerInsts (mkFreshExprMVar xTy (userName := xd.userName))
    return (substXs.push mv, mvars.push mv)

@[noinline] private def exprContainsMVar (e : Expr) (mid : MVarId) : MetaM Bool := do
  let e ← instExpr e
  return e.hasMVar && arrAny (← getMVarsNoDelayed e) (· == mid)

private def finishRuleMVarsGo (mvars : Array Expr) (i : Nat) (acc : Array MVarId) :
    Nat → MetaM (Option (Array MVarId))
  | 0 => return some acc
  | rem + 1 =>
    if h : i < mvars.size then do
      let mid := mvars[i].mvarId!
      if ← isAssignedMV mid then finishRuleMVarsGo mvars (i + 1) acc rem
      else if ← isProp (← instExpr (← mid.getType)) then
        let acc' ← if ← tryDischargeSideCond mid then pure acc else pure (acc.push mid)
        finishRuleMVarsGo mvars (i + 1) acc' rem
      else return none
    else return some acc

@[noinline] private def finishRuleMVarsMeta (mvars : Array Expr) :
    MetaM (Option (Array MVarId)) :=
  finishRuleMVarsGo mvars 0 #[] mvars.size

private def unselectedAtomsGo (L : Array Expr) (chosen : Array Nat) (i : Nat) (acc : Array Expr) :
    Nat → Array Expr
  | 0 => acc
  | rem + 1 =>
    if h : i < L.size then
      let acc' := if arrAny chosen (· == i) then acc else acc.push L[i]
      unselectedAtomsGo L chosen (i + 1) acc' rem
    else acc

@[noinline] private def unselectedAtoms (L : Array Expr) (chosen : Array Nat) : Array Expr :=
  unselectedAtomsGo L chosen 0 #[] L.size

@[noinline] private def provePermAff (sc : SepCtx) (curPred tgt : Expr) : MetaM (Option Pf) :=
  sc.provePermEq? curPred tgt true (extraAtomMatch? := some extraAtomMatchAffine)

@[noinline] private def permCastHeap? (sc : SepCtx) (curPred curPf mem tgt : Expr) :
    MetaM (Option Expr) := do
  let some eqP ← provePermAff sc curPred tgt | return none
  return some (← castHeap curPf eqP mem)

@[noinline] private def applyPredEqMeta (sc : SepCtx) (L : Array Expr) (curPred curPf mem : Expr)
    (lhsP rhsP eqPf : Expr) (mvars : Array Expr) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  let some (chosen, _) ← matchPatternInPool? L (← sc.flattenAtomsReducible lhsP) | return none
  let restL := unselectedAtoms L chosen
  let some res ← finishRuleMVarsMeta mvars | return none
  let lhsI ← instExpr lhsP; let rhsI ← instExpr rhsP; let eqI ← instExpr eqPf
  let tgtL := if restL.isEmpty then lhsI else sc.mkSep lhsI (sc.canon restL)
  let some eqP ← provePermAff sc curPred tgtL | return none
  if restL.isEmpty then
    return some (rhsI, ← castHeap curPf (← pTrans eqP (some eqI)) mem, res)
  let restP := sc.canon restL
  let eqS ← mkCongrFun (← mkCongrArg sc.sepFn eqI) restP
  return some (sc.mkSep rhsI restP, ← castHeap curPf (← pTrans eqP (some eqS)) mem, res)

@[noinline] private def applyFramedBranch (sc : SepCtx) (L srcAtoms : Array Expr) (fIdx : Nat)
    (lemExpr curPred curPf mem srcP tgtP : Expr) (substXs mvarsAll : Array Expr)
    (mIdx? : Option Nat) (implMVar? : Option Expr) (lastIdx : Nat) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  if let some mMV := implMVar? then
    unless ← withReducibleZeta (isDefEq mMV mem) do return none
  let some (chosen, _) ← matchPatternInPool? L (srcAtoms.eraseIdx! fIdx) | return none
  unless ← isDefEq srcAtoms[fIdx]! (sc.canon (unselectedAtoms L chosen)) do return none
  let some res ← finishRuleMVarsMeta mvarsAll | return none
  let some hCast ← permCastHeap? sc curPred curPf mem (← instExpr srcP) | return none
  let args := match mIdx? with
    | some i => (substXs.set! i mem).set! lastIdx hCast
    | none => substXs.set! lastIdx hCast
  return some (← instExpr tgtP, ← instExpr (mkAppN lemExpr args), res)

@[noinline] private def buildSepImpInfo? (sc : SepCtx) (lemExpr srcP tgtP : Expr)
    (substXs mvarsAll : Array Expr) (mIdx? : Option Nat) (implMVar? : Option Expr)
    (lastIdx : Nat) : MetaM (Option (Expr × Array Expr)) := do
  if let some mIdx := mIdx? then
    let fn ← withLocalD `m' sc.memTy fun m' =>
      withLocalD `h' (mkApp srcP m') fun h' =>
        mkLambdaFVars #[m', h'] (mkAppN lemExpr ((substXs.set! mIdx m').set! lastIdx h'))
    return some (fn, mvarsAll)
  if let some mMV := implMVar? then
    let mid := mMV.cleanupAnnotations.mvarId!
    let mvars := arrFold mvarsAll #[] fun acc mv => if mv != mMV then acc.push mv else acc
    let mut clean := !(← exprContainsMVar srcP mid) && !(← exprContainsMVar tgtP mid)
    if clean then
      let bad? ← idxFindSomeMeta mvars.size fun i => do
        if ← exprContainsMVar (← mvars[i]!.mvarId!.getType) mid then return some () else return none
      clean := bad?.isNone
    if clean then
      let fn ← withLocalD `m' sc.memTy fun m' =>
        withLocalD `h' (mkApp srcP m') fun h' => do
          let sM (e : Expr) := e.replace fun s => if s == mMV then some m' else none
          let args' := arrFold (substXs.set! lastIdx h') #[] (fun a e => a.push (sM e))
          mkLambdaFVars #[m', h'] (mkAppN (sM lemExpr) args')
      return some (fn, mvars)
  return none

@[noinline] private def applyImpBranch (sc : SepCtx) (L srcAtoms : Array Expr)
    (curPred curPf mem srcP tgtP impFn : Expr) (mvars : Array Expr) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  let some (chosen, _) ← matchPatternInPool? L srcAtoms | return none
  let restL := unselectedAtoms L chosen
  let some res ← finishRuleMVarsMeta mvars | return none
  let srcI ← instExpr srcP; let tgtI ← instExpr tgtP; let impI ← instExpr impFn
  let tgtL := if restL.isEmpty then srcI else sc.mkSep srcI (sc.canon restL)
  let some hCast ← permCastHeap? sc curPred curPf mem tgtL | return none
  if restL.isEmpty then return some (tgtI, mkApp2 impI mem hCast, res)
  let hNew ← mkAppM ``LeanQbe.T.FC.sep_imp_l #[impI, hCast]
  return some (sc.mkSep tgtI (sc.canon restL), hNew, res)

@[noinline] private def applyFullRuleBranch (sc : SepCtx) (L srcAtoms : Array Expr)
    (lemExpr curPred curPf mem srcP tgtP : Expr) (substXs mvarsAll : Array Expr)
    (implMVar? : Option Expr) (lastIdx : Nat) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  if let some mMV := implMVar? then
    unless ← withReducibleZeta (isDefEq mMV mem) do return none
  let some (chosen, _) ← matchPatternInPool? L srcAtoms | return none
  if chosen.size != L.size then return none
  let some res ← finishRuleMVarsMeta mvarsAll | return none
  let some hCast ← permCastHeap? sc curPred curPf mem (← instExpr srcP) | return none
  let pfOut ← instExpr (mkAppN lemExpr (substXs.set! lastIdx hCast))
  return some (← instExpr tgtP, pfOut, res)

private def findExprIdxGo (xs : Array Expr) (tgt : Expr) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < xs.size then
      if xs[i] == tgt then some i else findExprIdxGo xs tgt (i + 1) rem
    else none

@[noinline] private def resolveRuleMemBinders (sc : SepCtx) (xs : Array Expr) (lastIdx : Nat)
    (srcP0 tgtP0 mH mB mem : Expr) : MetaM (Option (Option Nat × Option Expr)) := do
  let mIdx? : Option Nat ←
    if mB.isFVar && mH == mB then
      match findExprIdxGo xs mB 0 xs.size with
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
  return some (mIdx?, implMVar?)

@[noinline] private def applySepRuleBody (sc : SepCtx) (L : Array Expr)
    (outerLCtx : LocalContext) (outerInsts : LocalInstances)
    (lemExpr curPred curPf mem : Expr) (baseMVs xs : Array Expr) (body : Expr) (rev : Bool) :
    MetaM (Option (Expr × Expr × Array MVarId)) := do
  let bodyClean := (← instExpr body).cleanupAnnotations
  if let some (eqTy, lhs0, rhs0) := bodyClean.eq? then
    let eqTyW ← whnfR eqTy
    if eqTyW.isForall && !eqTyW.bindingBody!.hasLooseBVars && eqTyW.bindingBody!.isProp &&
        (← sameMemSafe? eqTyW.bindingDomain! sc.memTy) then
      let (substXs, mvars) ← mkRuleMVars outerLCtx outerInsts xs none none baseMVs
      let rawEq := mkAppN lemExpr substXs
      let l1 := lhs0.replaceFVars xs substXs; let r1 := rhs0.replaceFVars xs substXs
      let (lhsP, rhsP, eqPf) ←
        if rev then pure (r1, l1, ← mkEqSymm rawEq) else pure (l1, r1, rawEq)
      return ← withOuter outerLCtx outerInsts <|
        applyPredEqMeta sc L curPred curPf mem lhsP rhsP eqPf mvars
  if rev || xs.isEmpty then return none
  let lastIdx := xs.size - 1
  let hTy := (← instExpr (← inferType xs[lastIdx]!)).cleanupAnnotations
  let some (srcP0, mH0) ← spatialViewHF? hTy true | return none
  let some (tgtP0, mB0) ← spatialViewHF? bodyClean true | return none
  let some (mIdx?, implMVar?) ←
    resolveRuleMemBinders sc xs lastIdx srcP0 tgtP0 (← instExpr mH0) (← instExpr mB0) mem
    | return none
  let (substXs, mvarsAll) ← mkRuleMVars outerLCtx outerInsts xs mIdx? (some lastIdx) baseMVs
  let srcP ← instExpr (srcP0.replaceFVars xs substXs)
  let tgtP ← instExpr (tgtP0.replaceFVars xs substXs)
  withOuter outerLCtx outerInsts do
    let srcAtoms ← sc.flattenAtomsReducible srcP
    if let some (some fIdx) ← findUniqueFrameMVar? #[] srcAtoms then
      return ← applyFramedBranch sc L srcAtoms fIdx lemExpr curPred curPf mem srcP tgtP
        substXs mvarsAll mIdx? implMVar? lastIdx
    if let some (impFn, mvars) ←
        buildSepImpInfo? sc lemExpr srcP tgtP substXs mvarsAll mIdx? implMVar? lastIdx then
      return ← applyImpBranch sc L srcAtoms curPred curPf mem srcP tgtP impFn mvars
    applyFullRuleBranch sc L srcAtoms lemExpr curPred curPf mem srcP tgtP substXs mvarsAll
      implMVar? lastIdx

@[noinline] private def applySepRuleMeta (sc : SepCtx) (lemExpr curPred curPf mem : Expr)
    (rev : Bool) : MetaM (Option (Expr × Expr × Array MVarId)) := do
  let lemExpr ← instExpr lemExpr
  let baseMVs := arrFold (← getMVarsNoDelayed lemExpr) #[] (fun a mv => a.push (.mvar mv))
  let outerLCtx ← getLCtx; let outerInsts ← getLocalInstances
  let L ← sc.flattenAtomsReducible curPred
  forallTelescopeReducing (← instExpr (← inferType lemExpr)) fun xs body =>
    applySepRuleBody sc L outerLCtx outerInsts lemExpr curPred curPf mem baseMVs xs body rev

@[noinline] private def elabAndApplyRuleOnce (sc : SepCtx) (lemStx : Term) (rev : Bool)
    (curPred curPf mem : Expr) : TermElabM (Option (Expr × Expr × Array MVarId)) := do
  let saved ← Term.saveState
  let lemExpr ← Term.withoutErrToSorry <| Term.elabTerm lemStx none
  try Term.synthesizeSyntheticMVars (postpone := .yes) catch _ => pure ()
  let res? ← applySepRuleMeta sc (← instExpr lemExpr) curPred curPf mem rev
  if res?.isNone then saved.restore
  return res?

@[noinline] private def finishHypReplace (label : String) (g : MVarId) (hmDecl : LocalDecl)
    (curPred curPf mem : Expr) (residuals : Array MVarId) : MetaM (List MVarId) := do
  let finalTy := mkApp curPred mem
  checkKernelPfIfEnabled label curPf finalTy
  let (_, g2) ← (← g.assert hmDecl.userName finalTy curPf).intro1P
  return (← g2.tryClear hmDecl.fvarId) :: residuals.toList

private def repeatRuleGo (sc : SepCtx) (lemStx : Term) (rev : Bool) (mem : Expr)
    (seen : Array Expr) (curPred curPf : Expr) (residuals : Array MVarId) :
    Nat → TermElabM (Expr × Expr × Array MVarId)
  | 0 => return (curPred, curPf, residuals)
  | fuel + 1 => do
    let saved ← Term.saveState
    match ← elabAndApplyRuleOnce sc lemStx rev curPred curPf mem with
    | some (nP, nPf, resN) =>
      if arrAny seen (· == nP) then saved.restore; return (curPred, curPf, residuals)
      repeatRuleGo sc lemStx rev mem (seen.push nP) nP nPf (residuals ++ resN) fuel
    | none => saved.restore; return (curPred, curPf, residuals)

private def runFsepItemsGo (sc : SepCtx) (items : Array (Bool × Bool × Term))
    (hmId : Ident) (repeatDefault : Bool) (p0 mem : Expr) (i : Nat)
    (curPred curPf : Expr) (residuals : Array MVarId) :
    Nat → TermElabM (Expr × Expr × Array MVarId)
  | 0 => return (curPred, curPf, residuals)
  | rem + 1 =>
    if h : i < items.size then do
      let (rev, repFlag, lemStx) := items[i]
      let some (nextP, nextPf, res0) ← elabAndApplyRuleOnce sc lemStx rev curPred curPf mem
        | errMeta m!"fsep_apply: lemma `{lemStx}` did not match `{hmId}`:{indentExpr curPred}"
      let (p1, pf1, r1) ←
        if repeatDefault || repFlag then
          repeatRuleGo sc lemStx rev mem #[p0, nextP] nextP nextPf (residuals ++ res0) 16
        else pure (nextP, nextPf, residuals ++ res0)
      runFsepItemsGo sc items hmId repeatDefault p0 mem (i + 1) p1 pf1 r1 rem
    else return (curPred, curPf, residuals)

@[noinline] private def runFsepApply (g : MVarId) (items : Array (Bool × Bool × Term))
    (hmId : Ident) (repeatDefault : Bool) : TermElabM (List MVarId) := withMVarCtxTerm g do
  let some hmDecl := (← getLCtx).findFromUserName? hmId.getId
    | errMeta m!"fsep_apply: unknown hypothesis `{hmId}`"
  let hmTy := (← instExpr hmDecl.type).cleanupAnnotations
  let some (p0, mem) ← spatialViewHF? hmTy
    | errMeta m!"fsep_apply: hypothesis `{hmId}` is not a spatial fact:{indentExpr hmTy}"
  let sc ← mkSepCtx (← inferType mem)
  let (curPred, curPf, residuals) ←
    runFsepItemsGo sc items hmId repeatDefault p0 mem 0 p0 hmDecl.toExpr #[] items.size
  finishHypReplace "fsep_apply" g hmDecl curPred curPf mem residuals

/-! ## 4. Primitive 3: `ffocus` & `funfocus` (Pure `MetaM` Core) -/

@[noinline] private def mkSepLeft (sc : SepCtx) (atoms : Array Expr) : Expr :=
  if h : 0 < atoms.size then
    arrFold (atoms.extract 1 atoms.size) atoms[0] (fun acc a => sc.mkSep acc a)
  else sc.empE

@[noinline] private def runFfocusMeta (g : MVarId) (hmDecl : LocalDecl) (sc : SepCtx)
    (p0 mem : Expr) (L patExprs : Array Expr) (fName hFName : Name) : MetaM MVarId := do
  let some (chosen, eqs) ← matchPatternInPool? L patExprs
    | errMeta m!"ffocus: pattern(s) did not match `{hmDecl.userName}`:{indentExpr p0}"
  let focused ← idxFoldMeta chosen.size (Array.mkEmpty chosen.size) fun acc k => do
    let patI ← instExpr patExprs[k]!
    return acc.push (if eqs[k]!.isSome && !patI.hasExprMVar then patI else L[chosen[k]!]!)
  let restPred := mkSepLeft sc (unselectedAtoms L chosen)
  let fullPred := mkSepLeft sc (focused.push restPred)
  let some eqPerm ← provePermAff sc p0 fullPred
    | errMeta m!"ffocus: internal error building focus permutation for `{hmDecl.userName}`"
  let hmFocused ← castHeap hmDecl.toExpr eqPerm mem
  let tgt ← instExpr (← g.getType)
  let (gNew, pfTerm) ←
    withLocalD fName sc.predTy fun fVar => do
      withLocalD hFName (← mkEq fVar restPred) fun hFVar => do
        let hmNewTy := mkApp (mkSepLeft sc (focused.push fVar)) mem
        withLocalD hmDecl.userName hmNewTy fun hmNewVar => do
          let subMV ← mkFreshExprSyntheticOpaqueMVar tgt (tag := ← g.getTag)
          let lam ← mkLambdaFVars #[fVar, hFVar, hmNewVar] subMV
          return (subMV.mvarId!, mkApp3 lam restPred (← mkEqRefl restPred) hmFocused)
  checkKernelPfIfEnabled "ffocus" pfTerm tgt
  assignMV g pfTerm
  gNew.tryClear hmDecl.fvarId

private def elabPatsGo (predTy : Expr) (pats : Array Term) (i : Nat) (acc : Array Expr) :
    Nat → TermElabM (Array Expr)
  | 0 => return acc
  | rem + 1 =>
    if h : i < pats.size then do
      let e ← Term.withoutErrToSorry <| Term.elabTerm pats[i] (some predTy)
      elabPatsGo predTy pats (i + 1) (acc.push e) rem
    else return acc

@[noinline] private def runFfocus (g : MVarId) (pats : Array Term) (hmId : Ident)
    (frameName? eqName? : Option Ident) : TermElabM MVarId := withMVarCtxTerm g do
  let lctx ← getLCtx
  let some hmDecl := lctx.findFromUserName? hmId.getId
    | errMeta m!"ffocus: unknown hypothesis `{hmId}`"
  let hmTy := (← instExpr hmDecl.type).cleanupAnnotations
  let some (p0, mem) ← spatialViewHF? hmTy
    | errMeta m!"ffocus: hypothesis `{hmId}` is not a spatial fact:{indentExpr hmTy}"
  let sc ← mkSepCtx (← inferType mem)
  let L ← sc.flattenAtomsReducible p0
  let patExprs ← elabPatsGo sc.predTy pats 0 (Array.mkEmpty pats.size) pats.size
  try Term.synthesizeSyntheticMVarsUsingDefault catch _ => pure ()
  let fName := match frameName? with | some id => id.getId | none => lctx.getUnusedName `F
  let hFName := match eqName? with
    | some id => id.getId | none => lctx.getUnusedName (Name.mkSimple s!"h{fName}")
  runFfocusMeta g hmDecl sc p0 mem L patExprs fName hFName

@[noinline] private def checkFocusDecl? (fId : FVarId) (d : LocalDecl) : MetaM (Option Bool) := do
  if d.isImplementationDetail || d.isLet then return none
  let some (_, l, r) := (← instExpr d.type).cleanupAnnotations.eq? | return none
  if l.consumeMData == .fvar fId && !r.containsFVar fId then return some false
  if r.consumeMData == .fvar fId && !l.containsFVar fId then return some true
  return none

@[noinline] private def findFocusEq? (lctx : LocalContext) (fName : Name) :
    MetaM (Option (LocalDecl × LocalDecl × Bool)) := do
  let some fDecl := lctx.findFromUserName? fName | return none
  let fId := fDecl.fvarId
  if let some d := lctx.findFromUserName? (Name.mkSimple s!"h{fName}") then
    if let some symm ← checkFocusDecl? fId d then return some (fDecl, d, symm)
  let decls := collectLCtxDecls lctx
  let n := decls.size
  idxFindSomeMeta n fun i => do
    let d := decls[n - 1 - i]!
    match ← checkFocusDecl? fId d with
    | some symm => return some (fDecl, d, symm)
    | none => return none

private def rewriteAllHypsGo (fId hFId : FVarId) (hFPf : Expr)
    (cur : MVarId) (skipped : Array FVarId) : Nat → MetaM MVarId
  | 0 => return cur
  | fuel + 1 => do
    let nextFid? ← withMVarCtx cur do
      let decls := collectLCtxDecls (← getLCtx)
      let n := decls.size
      idxFindSomeMeta n fun i => do
        let d := decls[n - 1 - i]!
        if d.isImplementationDetail || d.fvarId == hFId ||
            d.fvarId == fId || arrAny skipped (· == d.fvarId) then return none
        if (← instExpr d.type).containsFVar fId then return some d.fvarId
        return none
    let some fid := nextFid? | return cur
    let cur' ← withMVarCtx cur do
      let some d := (← getLCtx).find? fid | return cur
      let rr ← cur.rewrite (← instExpr d.type) hFPf
      return (← cur.replaceLocalDecl fid rr.eNew rr.eqProof).mvarId
    let skipped' := if cur' == cur then skipped.push fid else skipped
    rewriteAllHypsGo fId hFId hFPf cur' skipped' fuel

@[noinline] private def rewriteAllHypsWith (m0 : MVarId) (fId hFId : FVarId) (hFPf : Expr) :
    MetaM MVarId :=
  rewriteAllHypsGo fId hFId hFPf m0 #[] 256

@[noinline] private def rwTargetWith (fId : FVarId) (hFPf : Expr) (m : MVarId) : MetaM MVarId :=
  withMVarCtx m do
    let ty ← instExpr (← m.getType)
    unless ty.containsFVar fId do return m
    let rr ← m.rewrite ty hFPf
    m.replaceTargetEq rr.eNew rr.eqProof

@[noinline] private def runFunfocus (g : MVarId) (fId : Ident) (locTarget : Option (Option Ident)) :
    MetaM MVarId := do
  let (fDecl, hFDecl, symm) ← withMVarCtx g do
    let some info ← findFocusEq? (← getLCtx) fId.getId
      | errMeta m!"funfocus: could not find frame `{fId}` and its defining equality `h{fId}`"
    return info
  let hFPf ← withMVarCtx g (if symm then mkEqSymm hFDecl.toExpr else pure hFDecl.toExpr)
  let cur ← match locTarget with
    | some (some hmStx) =>
      withMVarCtx g do
        let some d := (← getLCtx).findFromUserName? hmStx.getId
          | errMeta m!"funfocus: unknown hypothesis `{hmStx}`"
        let ty ← instExpr d.type
        unless ty.containsFVar fDecl.fvarId do return g
        let rr ← g.rewrite ty hFPf
        return (← g.replaceLocalDecl d.fvarId rr.eNew rr.eqProof).mvarId
    | some none =>
      rwTargetWith fDecl.fvarId hFPf (← rewriteAllHypsWith g fDecl.fvarId hFDecl.fvarId hFPf)
    | none =>
      if ← withMVarCtx g do return (← instExpr (← g.getType)).containsFVar fDecl.fvarId
      then rwTargetWith fDecl.fvarId hFPf g
      else rewriteAllHypsWith g fDecl.fvarId hFDecl.fvarId hFPf
  (← cur.tryClear hFDecl.fvarId).tryClear fDecl.fvarId

/-! ## 5. Syntax Parsers & Public Entrypoints (`Tactic`, `TermElab`, `GrindTactic`) -/

private def parseOptUnfoldIds (opt : Syntax) : Array Ident :=
  if opt.isNone then #[] else arrFold opt[1].getSepArgs #[] (fun a s => a.push ⟨s⟩)

private def parseFsepItems (arr : Syntax) : Array (Bool × Bool × Term) :=
  arrFold arr.getSepArgs #[] fun a s => a.push (!s[0].isNone, !s[1].isNone, ⟨s[2]⟩)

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

private def liftGrindGoalsGo (acc : List Meta.Grind.Goal) :
    List MVarId → GrindTacticM (List Meta.Grind.Goal)
  | [] => return acc.reverse
  | m :: ms => do
    let g' ← Elab.Tactic.Grind.liftGrindM do
      let g0 ← Meta.Grind.mkGoal m
      let d ← m.getDecl
      Meta.Grind.GoalM.run' g0 <| withLCtx d.lctx d.localInstances (FC.internaliseDecls d.lctx {})
    liftGrindGoalsGo (g' :: acc) ms

@[noinline] private def runGrindMVar (f : MVarId → TermElabM (List MVarId)) :
    GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let sgs ← f g.mvarId
  match sgs with
  | [m] => if m == g.mvarId then return
  | _ => pure ()
  let gs' ← liftGrindGoalsGo [] sgs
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
  let some expTy := expectedType? | errMeta m!"{label}: expected spatial target type"
  let expTy ← instExpr expTy
  if expTy.isMVar then Term.tryPostponeIfNoneOrMVar (some expTy)
  let (consts, lets) ← elabUnfoldTargets (parseOptUnfoldIds stx[1])
  let hStx : Term := ⟨stx[2]⟩
  let hPf ← instExpr (← Term.withSynthesize (Term.elabTerm hStx none))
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
  let pats : Array Term := arrFold stx[2].getSepArgs #[] (fun a s => a.push ⟨s⟩)
  let (fn?, en?) := parseFocusAs stx[6]
  replaceMainGoal [← runFfocus (← getMainGoal) pats ⟨stx[5]⟩ fn? en?]

@[noinline] public def evalGrindFfocusImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do
    let pats : Array Term := arrFold stx[2].getSepArgs #[] (fun a s => a.push ⟨s⟩)
    let (fn?, en?) := parseFocusAs stx[6]
    return [← runFfocus g pats ⟨stx[5]⟩ fn? en?]

@[noinline] public def evalTacFunfocusImpl (stx : Syntax) : TacticM Unit := do
  replaceMainGoal [← runFunfocus (← getMainGoal) ⟨stx[1]⟩ (parseUnfocusLoc stx[2])]

@[noinline] public def evalGrindFunfocusImpl (stx : Syntax) : GrindTacticM Unit :=
  runGrindMVar fun g => do return [← runFunfocus g ⟨stx[1]⟩ (parseUnfocusLoc stx[2])]

end FC.HypFrame

end
