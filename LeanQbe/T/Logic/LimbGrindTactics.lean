/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.LimbGrind
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.Grind
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Generalize
public meta import Lean.Meta.Tactic.Refl
public meta import Lean.Meta.Tactic.Assumption
public import LeanQbe.T.Logic.FrameCalc.MetaUtil

/-!
# `LimbGrind V2` Auto-Wired Multi-Radix & Symbolic-Carry Tactic Engine (`Logic.LimbGrindTactics`)

Internal `meta` implementation of:
1. `@[fc_limb]` (`SimpleScopedEnvExtension` `fcLimbExt`): lets downstream suites (`FiatCrypto`,
   `BigNum`, `Flint`) register custom evaluators (`evalSat`, `eval56`, `natBitLen`, `limbLenNat`),
   unfold definitions, opaque radix/modulus bases, and `grind` rules with zero dependency inversion.
2. `c0_limb` tactic:
   - Fast structural `RadixBound` / `Limbs64` / `LimbsBound` list-bound closer (with product-bound
     projection for schoolbook/Solinas column bounds).
   - Spatial/AST context pruning (`Mem`, `⋆`, `SepTree`, `SlabChain`, `wp`, `Env`, `Expr`, C0 AST).
   - Targeted multi-radix normalization (`2^(w*(a+b)) → 2^(w*a)*2^(w*b)`, concrete radix-power
     splitting `2^(w*k) → radixPow (2^w) k` without kernel bignum reduction, `limbsVal`/`evalRadix`
     `take`/`drop`/`set` windows, and registered `@[fc_limb]` bridges).
   - Automatic generalization of large powers/moduli/opaque evaluators + irrelevant-hyp filtering,
     closing symbolic carry/borrow/MAC/Montgomery identities via bounded `grind (hom := true)`
     with `Nat`-subtraction / `Int` ring-lift fallback.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option compiler.reuse false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genCtorIdx false

namespace LeanQbe.T.LimbGrind

meta section

open Lean Meta Elab Tactic
open FC.MetaUtil (errCore errMeta instExpr withMVarCtx mvarType isAssignedMVar assignMVar
  arrFold arrFindSome arrAny pushUniqueName arrFoldCore arrFoldMeta)

/-! ## 0. Compact Monomorphic Helpers & Structural Loops -/

private abbrev isAssignedMV := @isAssignedMVar
private abbrev assignMV := @assignMVar
private abbrev arrFind? := @arrFindSome

@[noinline, nospecialize] private def withMetaRollback (k : MetaM Bool) : MetaM Bool := do
  let saved ← Meta.saveState
  try
    if ← k then return true
  catch _ => pure ()
  saved.restore
  return false

@[noinline, nospecialize] private def withTacticRollback (k : TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  try
    if ← k then return true
  catch _ => pure ()
  restoreState saved
  return false

@[noinline] private def mkSimpCtx (thms : Array SimpTheorems) (maxSteps : Nat)
    (zeta : Bool := false) (zetaDelta : Bool := false) (beta : Bool := true) :
    MetaM Simp.Context := do
  Simp.mkContext
    (config := { failIfUnchanged := false, decide := false, zeta, zetaDelta,
                 beta, eta := beta, maxSteps })
    (simpTheorems := thms)
    (congrTheorems := ← getSimpCongrTheorems)

@[noinline] private def fvarType (m : MVarId) (fv : FVarId) : MetaM Lean.Expr :=
  withMVarCtx m do instExpr (← fv.getType)

@[noinline, nospecialize] private def foldLCtxMeta {α : Type} (skipAux : Bool)
    (lctx : LocalContext) (init : α) (f : α → LocalDecl → MetaM α) : MetaM α :=
  FC.MetaUtil.foldLCtxMeta lctx init f true skipAux

/-! ## 1. `@[fc_limb]` `SimpleScopedEnvExtension` -/

public inductive FcLimbKind where
  | rw | unfold | base | grind

public instance instInhabitedFcLimbKind : Inhabited FcLimbKind := ⟨.rw⟩

public instance instBEqFcLimbKind : BEq FcLimbKind :=
  ⟨fun a b =>
    let idx (k : FcLimbKind) : Nat := k.casesOn 0 1 2 3
    idx a == idx b⟩

public instance instHashableFcLimbKind : Hashable FcLimbKind :=
  ⟨fun k => k.casesOn 0 1 2 3⟩

public instance instReprFcLimbKind : Repr FcLimbKind :=
  ⟨fun k _ => .text (k.casesOn
    "LeanQbe.T.LimbGrind.FcLimbKind.rw"
    "LeanQbe.T.LimbGrind.FcLimbKind.unfold"
    "LeanQbe.T.LimbGrind.FcLimbKind.base"
    "LeanQbe.T.LimbGrind.FcLimbKind.grind")⟩

public structure FcLimbEntry where
  declName : Name
  kind     : FcLimbKind

public instance instInhabitedFcLimbEntry : Inhabited FcLimbEntry :=
  ⟨{ declName := .anonymous, kind := .rw }⟩

public instance instBEqFcLimbEntry : BEq FcLimbEntry :=
  ⟨fun a b => a.declName == b.declName && a.kind == b.kind⟩

public instance instHashableFcLimbEntry : Hashable FcLimbEntry :=
  ⟨fun a => mixHash (hash a.declName) (hash a.kind)⟩

public instance instReprFcLimbEntry : Repr FcLimbEntry :=
  ⟨fun a _ => .text s!"FcLimbEntry({a.declName})"⟩

public structure FcLimbState where
  rwThms     : Array Name := #[]
  unfoldDefs : Array Name := #[]
  baseConsts : NameSet    := {}
  grindThms  : Array Name := #[]
  count      : Nat        := 0

public instance instInhabitedFcLimbState : Inhabited FcLimbState := ⟨{}⟩

public def FcLimbState.add (s : FcLimbState) (e : FcLimbEntry) : FcLimbState :=
  let s' := { s with count := s.count + 1 }
  match e.kind with
  | .rw => { s' with rwThms := pushUniqueName s'.rwThms e.declName }
  | .unfold => { s' with unfoldDefs := pushUniqueName s'.unfoldDefs e.declName }
  | .base => { s' with baseConsts := s'.baseConsts.insert e.declName }
  | .grind => { s' with grindThms := pushUniqueName s'.grindThms e.declName }

public initialize fcLimbExt : SimpleScopedEnvExtension FcLimbEntry FcLimbState ←
  registerSimpleScopedEnvExtension {
    initial  := {}
    addEntry := FcLimbState.add
  }

private def classifyAutoKind (declName : Name) : MetaM (Array FcLimbKind) := do
  let env ← getEnv
  let some info := env.find? declName
    | errMeta m!"@[fc_limb]: unknown declaration `{declName}`"
  match info with
  | .thmInfo _ =>
    let isEq ← forallTelescopeReducing info.type fun _ body =>
      return body.consumeMData.isEq
    if isEq then return #[.rw, .grind] else return #[.grind]
  | .defnInfo _ | .opaqueInfo _ =>
    let ty := info.type.consumeMData
    if ty.isConstOf ``Nat || ty.isConstOf ``Int then return #[.base] else return #[.unfold]
  | _ => return #[.grind]

private def firstAtomGo : Nat → Syntax → Option String
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | .atom _ val => some val
    | .ident _ _ val _ => some val.toString
    | .node _ _ args => arrFind? args (firstAtomGo fuel)
    | .missing => none

/-- Attribute handler for `@[fc_limb]`, `@[fc_limb rw]`, `@[fc_limb unfold]`, `@[fc_limb base]`,
and `@[fc_limb grind]` (supporting `local` and `scoped` modifiers). -/
public def addFcLimbAttrImpl (declName : Name) (stx : Syntax) (attrKind : AttributeKind) :
    AttrM Unit := do
  let kinds : Array FcLimbKind ←
    if stx.getNumArgs ≥ 2 && !stx[1].isNone then
      let tag := (firstAtomGo 64 stx[1]).getD ""
      if tag == "rw" then pure #[.rw]
      else if tag == "unfold" then pure #[.unfold]
      else if tag == "base" then pure #[.base]
      else if tag == "grind" then pure #[.grind]
      else errCore m!"@[fc_limb]: expected `rw`, `unfold`, `base`, or `grind`, got `{tag}`"
    else
      MetaM.run' (classifyAutoKind declName)
  arrFoldCore kinds () fun () k => fcLimbExt.add { declName, kind := k } attrKind

/-! ## 2. Spatial & AST Context Pruning -/

private def spatialOrAstConsts : Array Name := #[
  `Mem, `Std.ExtHashMap, `Std.ExtHashMap.sep, `Std.ExtHashMap.emp,
  `Std.ExtHashMap.union, `Std.ExtHashMap.inter, `List.At,
  `LeanQbe.T.cell, `LeanQbe.T.cell64, `LeanQbe.T.array, `LeanQbe.T.array64,
  `LeanQbe.T.bytes, `LeanQbe.T.region,
  `LeanQbe.T.loadVal, `LeanQbe.T.storeMem, `LeanQbe.T.storeOk,
  `LeanQbe.T.wp, `LeanQbe.T.Func.wp, `LeanQbe.T.Func.spec, `LeanQbe.T.Closed,
  `LeanQbe.T.Op.wp, `LeanQbe.T.Op, `LeanQbe.T.Expr, `LeanQbe.T.Blocks,
  `LeanQbe.T.Func, `LeanQbe.T.Fn, `LeanQbe.T.Module, `LeanQbe.T.Env,
  `LeanQbe.T.Env.ofTable, `LeanQbe.T.Env.Has, `LeanQbe.T.Env.Sat,
  `LeanQbe.T.SegCert, `LeanQbe.T.Spec, `LeanQbe.T.Post, `LeanQbe.T.XPost,
  `LeanQbe.T.Cont, `LeanQbe.T.TableImpl, `LeanQbe.T.SpecEntry,
  `LeanQbe.T.SpecEntry.Impl
]

private def isSpatialOrAstConst (nm : Name) : Bool :=
  arrAny spatialOrAstConsts (· == nm) ||
  (`LeanQbe.T.SepTree).isPrefixOf nm || (`LeanQbe.T.SlabChain).isPrefixOf nm ||
  (`LeanQbe.T.SlabSeg).isPrefixOf nm || (`LeanQbe.T.Frontend.C0).isPrefixOf nm

private def exprHasHeavy (heavy : FVarIdSet) (e : Lean.Expr) : Bool :=
  (e.find? fun
    | .const nm _ => isSpatialOrAstConst nm
    | .fvar fid => heavy.contains fid
    | _ => false).isSome

private def isPrimitiveHead (e : Lean.Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const nm _ =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``BitVec ||
    nm == ``Eq || nm == ``LE.le || nm == ``LT.lt || nm == ``Ne ||
    nm == ``And || nm == ``Or || nm == ``Not || nm == ``Iff
  | _ => false

private def isHeavyDecl (heavy : FVarIdSet) (decl : LocalDecl) : MetaM Bool := do
  let ty ← instExpr decl.type
  if exprHasHeavy heavy ty then return true
  if !isPrimitiveHead ty then
    if exprHasHeavy heavy (← whnfR ty) then return true
  if decl.isLet then return exprHasHeavy heavy (← instExpr decl.value)
  return false

private def collectFVars (e : Lean.Expr) (acc : FVarIdSet) : FVarIdSet :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => acc.insert fid
  | .app f a => collectFVars a (collectFVars f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFVars b (collectFVars t acc)
  | .letE _ t v b _ => collectFVars b (collectFVars v (collectFVars t acc))
  | .mdata _ b | .proj _ _ b => collectFVars b acc
  | _ => acc

private def collectFVarsQueue (e : Lean.Expr) (acc : FVarIdSet × Array FVarId) :
    FVarIdSet × Array FVarId :=
  if !e.hasFVar then acc else
  match e with
  | .fvar fid => if acc.1.contains fid then acc else (acc.1.insert fid, acc.2.push fid)
  | .app f a => collectFVarsQueue a (collectFVarsQueue f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFVarsQueue b (collectFVarsQueue t acc)
  | .letE _ t v b _ => collectFVarsQueue b (collectFVarsQueue v (collectFVarsQueue t acc))
  | .mdata _ b | .proj _ _ b => collectFVarsQueue b acc
  | _ => acc

private def collectSyntaxIdentsGo : Nat → Syntax → NameSet → NameSet
  | 0, _, acc => acc
  | fuel + 1, stx, acc =>
    match stx with
    | .ident _ _ val _ => acc.insert val
    | .node _ _ args => arrFold args acc fun s a => collectSyntaxIdentsGo fuel a s
    | _ => acc

private def collectSyntaxIdents (stx : Syntax) (acc : NameSet) : NameSet :=
  collectSyntaxIdentsGo 256 stx acc

private def depClosureGo (lctx : LocalContext) (idx : Nat) :
    Nat → FVarIdSet → Array FVarId → FVarIdSet
  | 0, closed, _ => closed
  | fuel + 1, closed, queue =>
    if h : idx < queue.size then
      let (closed', queue') :=
        match lctx.find? queue[idx] with
        | some d =>
          let acc1 := collectFVarsQueue d.type (closed, queue)
          if d.isLet then collectFVarsQueue d.value acc1 else acc1
        | none => (closed, queue)
      depClosureGo lctx (idx + 1) fuel closed' queue'
    else closed

private def depClosure (lctx : LocalContext) (seeds : FVarIdSet) (seedArr : Array FVarId) :
    FVarIdSet :=
  depClosureGo lctx 0 (lctx.size + seedArr.size + 16) seeds seedArr

private def pruneLimbGoal (mvar : MVarId) (paramStxs : Array Syntax) : MetaM MVarId :=
  withMVarCtx mvar do
    let lctx ← getLCtx
    let heavy ← foldLCtxMeta false lctx ({} : FVarIdSet) fun heavy d => do
      if ← isHeavyDecl heavy d then return heavy.insert d.fvarId else return heavy
    let pNames := arrFold paramStxs ({} : NameSet) fun s stx => collectSyntaxIdents stx s
    let tgt ← instExpr (← mvar.getType)
    let seeds0 := collectFVarsQueue tgt ({}, #[])
    let (seedSet, seedArr) ← foldLCtxMeta false lctx seeds0 fun (ss, sa) d => do
      if heavy.contains d.fvarId || ss.contains d.fvarId then return (ss, sa)
      if (← isProp d.type) || d.binderInfo == .instImplicit || pNames.contains d.userName then
        return (ss.insert d.fvarId, sa.push d.fvarId)
      return (ss, sa)
    let keep := depClosure lctx seedSet seedArr
    let toClear ← foldLCtxMeta false lctx (#[] : Array FVarId) fun acc d =>
      return if keep.contains d.fvarId then acc else acc.push d.fvarId
    if toClear.isEmpty then return mvar else mvar.tryClearMany toClear

/-! ## 3. Fast Product-Bound Projection & Structural `RadixBound` Closer -/

private def collectMulPairs (e : Lean.Expr)
    (acc : Array (Lean.Expr × Lean.Expr)) : Array (Lean.Expr × Lean.Expr) :=
  match e with
  | .mdata _ b => collectMulPairs b acc
  | .app f a =>
    let acc :=
      if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat then
        let lhs := (e.getArg! 4).consumeMData
        let rhs := (e.getArg! 5).consumeMData
        if lhs.isFVar && rhs.isFVar then
          if arrAny acc (fun p => p.1 == lhs && p.2 == rhs) then acc else acc.push (lhs, rhs)
        else acc
      else acc
    collectMulPairs a (collectMulPairs f acc)
  | _ => acc

private def evalSmallNat? (e : Lean.Expr) : Nat → MetaM (Option Nat)
  | 0 => pure none
  | fuel + 1 => do
    let e := e.consumeMData
    if let some n ← Meta.getNatValue? e then return some n
    if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
      let some b ← evalSmallNat? (e.getArg! 4) fuel | return none
      let some k ← evalSmallNat? (e.getArg! 5) fuel | return none
      if b ≤ 4 && k ≤ 128 then return some (b ^ k)
    return none

/-- For every `x * y` (`x, y : Nat` FVars) appearing in the target where `x < B1` and `y < B2`
are local hypotheses, assert `x * y ≤ M` (with `M = (B1 - 1) * (B2 - 1)` evaluated to a Nat literal
when `B1, B2` are closed) so `omega` closes linear combinations of bounded products. -/
private def projectMulBounds (g : MVarId) : MetaM MVarId := withMVarCtx g do
  let tgt ← instExpr (← g.getType)
  let pairs := collectMulPairs tgt #[]
  if pairs.isEmpty then return g
  let ltList ← foldLCtxMeta true (← getLCtx) (#[] : Array (FVarId × Lean.Expr × Lean.Expr))
    fun acc d => do
      let ty := (← instExpr d.type).consumeMData
      if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Nat then
        let lhs := (ty.getArg! 2).consumeMData
        if lhs.isFVar then return acc.push (lhs.fvarId!, ty.getArg! 3, d.toExpr)
      return acc
  let findLt (fid : FVarId) : Option (Lean.Expr × Lean.Expr) :=
    arrFold ltList none fun cur entry => if entry.1 == fid then some (entry.2.1, entry.2.2) else cur
  let (cur, _) ← arrFoldMeta pairs (g, 0) fun (cur, idx) (aE, bE) => do
    let some (b1, h1) := findLt aE.fvarId! | return (cur, idx)
    let some (b2, h2) := findLt bE.fvarId! | return (cur, idx)
    let prf ← withMVarCtx cur do
      match ← evalSmallNat? b1 8, ← evalSmallNat? b2 8 with
      | some v1, some v2 =>
        let mLit := mkNatLit ((v1 - 1) * (v2 - 1))
        let hEq ← mkEqRefl mLit
        pure (mkAppN (mkConst ``nat_mul_le_lit) #[aE, bE, b1, b2, mLit, h1, h2, hEq])
      | _, _ =>
        if ← isDefEq b1 b2 then
          pure (mkAppN (mkConst ``nat_mul_le_pred_sq) #[aE, bE, b1, h1, h2])
        else
          pure (mkAppN (mkConst ``nat_mul_le_pred) #[aE, bE, b1, b2, h1, h2])
    let prfTy ← withMVarCtx cur (inferType prf)
    let cur1 ← cur.assert (Name.mkSimple s!"_limb_pm_{idx}") prfTy prf
    let (_, cur2) ← cur1.intro1P
    return (cur2, idx + 1)
  return cur

private def tryCloseOmegaMeta (g : MVarId) : MetaM Bool :=
  withMetaRollback do
    let some g' ← g.falseOrByContra | return true
    withMVarCtx g' do
      let hyps ← foldLCtxMeta false (← getLCtx) (#[] : Array Lean.Expr) fun acc d =>
        pure (acc.push d.toExpr)
      Elab.Tactic.Omega.omega hyps.toList g'
    isAssignedMV g

private def tryCloseReflOrAssump (g : MVarId) : MetaM Bool := withMVarCtx g do
  let tgt ← instExpr (← g.getType)
  if let some (_, lhs, rhs) := tgt.consumeMData.eq? then
    if lhs == rhs then
      try g.refl; return true catch _ => pure ()
  withTransparency .reducible do
    try g.assumption; return true catch _ => return false

private def tryCloseDecideMeta (g : MVarId) : MetaM Bool :=
  withMetaRollback do
    withMVarCtx g do
      let tgt ← instExpr (← g.getType)
      if tgt.hasFVar || tgt.hasMVar then return false
      let d ← mkDecide tgt
      unless (← withDefault (whnf d)).isConstOf ``Bool.true do return false
      let pf ← mkDecideProof tgt
      assignMV g pf
      return true

private def tryCloseBoundLeaf (g : MVarId) : MetaM Bool := do
  if ← tryCloseReflOrAssump g then return true
  if ← tryCloseOmegaMeta g then return true
  if ← tryCloseDecideMeta g then return true
  withMetaRollback do
    let g1 ← projectMulBounds g
    let tgt1 ← mvarType g1
    let t1 := tgt1.consumeMData
    let g2 ←
      if t1.isAppOfArity ``LT.lt 4 && (t1.getArg! 0).isConstOf ``Nat then
        match ← withMVarCtx g1 (evalSmallNat? (t1.getArg! 3) 8) with
        | some rhsV =>
          let newTgt ← withMVarCtx g1 (mkAppM ``LT.lt #[t1.getArg! 2, mkNatLit rhsV])
          if ← withMVarCtx g1 (withDefault (isDefEq tgt1 newTgt)) then
            g1.replaceTargetDefEq newTgt
          else pure g1
        | none => pure g1
      else pure g1
    tryCloseOmegaMeta g2

private def matchRadixBoundGoal? (ty : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let e := ty.consumeMData
  if e.isAppOfArity ``RadixBound 3 then
    return some (e.getArg! 0, e.getArg! 1, e.getArg! 2)
  if isPrimitiveHead e && !e.isAppOfArity ``And 2 then return none
  let e' ← whnf e
  if e'.isAppOfArity ``And 2 then
    let lhs := (e'.getArg! 0).consumeMData
    let rhs := (e'.getArg! 1).consumeMData
    if let some (_, lenE, nE) := lhs.eq? then
      if lenE.consumeMData.isAppOfArity ``List.length 2 then
        let xsE := lenE.consumeMData.getArg! 1
        let bOpt ← forallTelescope rhs fun fvars body => do
          if fvars.size == 2 then
            let b := body.consumeMData
            if b.isAppOfArity ``LT.lt 4 && (b.getArg! 0).isConstOf ``Nat &&
                (b.getArg! 2).consumeMData == fvars[0]! then
              let bound := b.getArg! 3
              if !bound.hasFVar || (!bound.containsFVar fvars[0]!.fvarId! &&
                  !bound.containsFVar fvars[1]!.fvarId!) then
                return some bound
          return none
        if let some bE := bOpt then return some (nE, bE, xsE)
  return none

private def isConcreteNatList : Lean.Expr → Bool
  | .mdata _ b => isConcreteNatList b
  | .app fn rest =>
    if (Lean.Expr.app fn rest).isAppOfArity ``List.nil 1 then true
    else if (Lean.Expr.app fn rest).isAppOfArity ``List.cons 3 then isConcreteNatList rest
    else false
  | _ => false

private def solveRadixBoundListGo (cur : MVarId) : Lean.Expr → MetaM Bool
  | .mdata _ b => solveRadixBoundListGo cur b
  | .app fn rest => do
    let xs := Lean.Expr.app fn rest
    if xs.isAppOfArity ``List.nil 1 then
      try
        let [] ← cur.apply (mkConst ``radixBound_nil) | return false
        return true
      catch _ => return false
    else if xs.isAppOfArity ``List.cons 3 then
      let [gHead, gTail] ← cur.apply (mkConst ``radixBound_cons) | return false
      if !(← tryCloseBoundLeaf gHead) then return false
      solveRadixBoundListGo gTail rest
    else return false
  | _ => pure false

private def solveRadixBoundList (g : MVarId) : MetaM Bool := do
  let ty ← mvarType g
  let some (nE, bE, xsE) ← withMVarCtx g (matchRadixBoundGoal? ty) | return false
  let xsW ← withMVarCtx g (whnf xsE)
  if !isConcreteNatList xsW then return false
  let rbTy := mkApp3 (mkConst ``RadixBound) nE bE xsW
  unless ← withMVarCtx g (withDefault (isDefEq ty rbTy)) do return false
  let saved ← Meta.saveState
  let gRb ← g.replaceTargetDefEq rbTy
  if ← solveRadixBoundListGo gRb xsW then return true
  saved.restore
  return false

/-! ## 4. Multi-Radix Normalization & Concrete Radix-Power Decomposition -/

/-- Core rewrites that keep concrete list literals `[x0, ..., xk]` opaque so high-level carry
identities close without expanding 4-limb polynomials. -/
private def limbWindowThms : Array Name := #[
  ``two_pow_mul_add, ``two_pow_mul_succ,
  ``limbsVal_take_zero_eq, ``limbsVal_take_one_eq, ``limbsVal_take_succ, ``limbsVal_take_succ_set,
  ``evalRadix_take_zero, ``evalRadix_take_one, ``evalRadix_take_succ, ``evalRadix_take_succ_set,
  ``list_take_set_of_le, ``list_drop_set_of_lt,
  ``List.length_set, ``List.length_take_of_le,
  ``arg_val_var, ``arg_val_imm,
  ``Bool.toNat_false, ``Bool.toNat_true,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.add_zero, ``Nat.zero_add,
  ``Nat.mul_one, ``Nat.one_mul
]

private def limbNormCoreThms : Array Name := #[
  ``two_pow_mul_add, ``two_pow_mul_succ,
  ``radixPow_zero, ``radixPow_succ, ``radixPow_add, ``radixPow_two_pow,
  ``evalRadix_nil, ``evalRadix_cons, ``evalRadix_singleton, ``evalRadix_append,
  ``evalRadix_snoc, ``evalRadix_replicate_zero, ``evalRadix_take_zero, ``evalRadix_take_one,
  ``evalRadix_take_succ, ``evalRadix_take_succ_set, ``evalRadix_drop_cons,
  ``limbsVal_nil, ``limbsVal_cons, ``limbsVal_append, ``limbsVal_snoc,
  ``limbsVal_replicate_zero, ``limbsVal_take_zero_eq, ``limbsVal_take_one_eq,
  ``limbsVal_take_succ, ``limbsVal_take_succ_set, ``limbsVal_drop_cons,
  ``limbsArg_nil, ``limbsArg_cons, ``limbsArg_eq_limbsVal,
  ``list_take_set_of_le, ``list_drop_set_of_lt,
  ``List.length_set, ``List.length_take_of_le, ``List.length_cons, ``List.length_nil,
  ``List.length_append, ``List.getElem_set_self, ``List.getElem_set_ne,
  ``List.getD_cons_zero, ``List.getD_cons_succ,
  ``arg_val_var, ``arg_val_imm,
  ``uint8_ofBitVec_toNat, ``uint64_ofBitVec_toNat,
  ``Bool.toNat_false, ``Bool.toNat_true,
  ``Nat.mul_zero, ``Nat.zero_mul, ``Nat.add_zero, ``Nat.zero_add,
  ``Nat.mul_one, ``Nat.one_mul
]

private structure LimbKitKey where
  mainModule : Name
  numModules : Nat
  extCount   : Nat
  sigHash    : UInt64

private def LimbKitKey.eq (a b : LimbKitKey) : Bool :=
  a.sigHash == b.sigHash && a.extCount == b.extCount &&
  a.numModules == b.numModules && a.mainModule == b.mainModule

private structure LimbKitCache where
  key        : LimbKitKey
  thms       : SimpTheorems
  eqnParents : Array (Name × Array Name)

private initialize limbKitRef : IO.Ref (Array LimbKitCache) ← IO.mkRef #[]

private structure BvCmpCache where
  mainModule : Name
  numModules : Nat
  thms       : SimpTheorems
  eqnParents : Array (Name × Array Name)

private initialize bvCmpCacheRef : IO.Ref (Option BvCmpCache) ← IO.mkRef none

private def findLimbCacheGo (entries : Array LimbKitCache) (key : LimbKitKey) (i : Nat) :
    Nat → Option LimbKitCache
  | 0 => none
  | rem + 1 =>
    if h : i < entries.size then
      if LimbKitKey.eq entries[i].key key then some entries[i]
      else findLimbCacheGo entries key (i + 1) rem
    else none

private def hashNamesU64 (env : Environment) (ns : Array Name) (i : Nat) (h : UInt64) :
    Nat → UInt64
  | 0 => h
  | rem + 1 =>
    if hi : i < ns.size then
      let n := ns[i]
      let h1 := mixHash h (hash n)
      let h2 := match env.find? n with | some ci => mixHash h1 ci.type.hash | none => h1
      hashNamesU64 env ns (i + 1) h2 rem
    else h

private partial def isPermExpr : Lean.Expr → Lean.Expr → MetaM Bool
  | .app f₁ a₁, .app f₂ a₂ => isPermExpr f₁ f₂ <&&> isPermExpr a₁ a₂
  | .mdata _ s, t => isPermExpr s t
  | s, .mdata _ t => isPermExpr s t
  | s@(.mvar ..), t@(.mvar ..) => isDefEq s t
  | .forallE n₁ d₁ b₁ _, .forallE _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .lam n₁ d₁ b₁ _, .lam _ d₂ b₂ _ =>
    isPermExpr d₁ d₂ <&&> withLocalDeclD n₁ d₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .letE n₁ t₁ v₁ b₁ _, .letE _ t₂ v₂ b₂ _ =>
    isPermExpr t₁ t₂ <&&> isPermExpr v₁ v₂ <&&> withLetDecl n₁ t₁ v₁ fun x =>
      isPermExpr (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .proj _ i₁ b₁, .proj _ i₂ b₂ => pure (i₁ == i₂) <&&> isPermExpr b₁ b₂
  | s, t => return s == t

@[noinline] private def checkBadRewriteNoAux (lhs rhs : Lean.Expr) : MetaM Unit := do
  let lhs ← withSimpGlobalConfig <| DiscrTree.reduceDT lhs (root := true)
  if lhs == rhs && lhs.isFVar then
    errMeta m!"Invalid simp theorem: Equation is equivalent to{indentExpr (← mkEq lhs rhs)}"

@[noinline] private def mkSimpTheoremKeysNoAux (type : Lean.Expr) :
    MetaM (Array SimpTheoremKey × Bool) :=
  withNewMCtxDepth do
    let (_, _, type) ← forallMetaTelescopeReducing type
    let type ← whnfR type
    match type.eq? with
    | some (_, lhs, rhs) =>
      let keys ← DiscrTree.mkPath lhs (noIndexAtArgs := false)
      return (keys, ← isPermExpr lhs rhs)
    | none => errMeta m!"Unexpected kind of simp theorem{indentExpr type}"

private def abstractPairListMeta (xs : Array Lean.Expr) :
    List (Lean.Expr × Lean.Expr) → MetaM (List (Lean.Expr × Lean.Expr))
  | [] => return []
  | (e, ty) :: rest => do
    let e' ← mkLambdaFVars xs e
    let ty' ← mkForallFVars xs ty
    return (e', ty') :: (← abstractPairListMeta xs rest)

private partial def preprocessNoAuxGo (e type : Lean.Expr) :
    MetaM (List (Lean.Expr × Lean.Expr)) := do
  let type ← whnf type
  if type.isForall then
    forallTelescopeReducing type fun xs body => do
      let ps ← preprocessNoAuxGo (mkAppN e xs) body
      abstractPairListMeta xs ps
  else if let some (_, lhs, rhs) := type.eq? then
    checkBadRewriteNoAux lhs rhs
    return [(e, type)]
  else if let some (lhs, rhs) := type.iff? then
    checkBadRewriteNoAux lhs rhs
    return [(← mkPropExt e, ← mkEq lhs rhs)]
  else if let some (_, lhs, rhs) := type.ne? then
    if rhs.isConstOf ``Bool.true then
      return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
    else if rhs.isConstOf ``Bool.false then
      return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq (← mkEq lhs rhs) (mkConst ``False))]
  else if let some p := type.not? then
    if let some (_, lhs, rhs) := p.eq? then
      if rhs.isConstOf ``Bool.true then
        return [(← mkAppM ``Bool.of_not_eq_true #[e], ← mkEq lhs (mkConst ``Bool.false))]
      else if rhs.isConstOf ``Bool.false then
        return [(← mkAppM ``Bool.of_not_eq_false #[e], ← mkEq lhs (mkConst ``Bool.true))]
    return [(← mkEqFalse e, ← mkEq p (mkConst ``False))]
  else if let some (type₁, type₂) := type.and? then
    let ps₁ ← preprocessNoAuxGo (mkProj ``And 0 e) type₁
    let ps₂ ← preprocessNoAuxGo (mkProj ``And 1 e) type₂
    return ps₁ ++ ps₂
  else
    return [(← mkEqTrue e, ← mkEq type (mkConst ``True))]

private def buildPreprocessedThmsGo (origin : Origin) (levelParams : Array Name)
    (post : Bool) (prio : Nat) (acc : Array SimpTheorem) :
    List (Lean.Expr × Lean.Expr) → MetaM (Array SimpTheorem)
  | [] => return acc
  | (pVal, pType) :: rest => do
    let thm ← withoutExporting do
      let pVal ← instantiateMVars pVal
      let pType ← instantiateMVars pType
      let (keys, perm) ← mkSimpTheoremKeysNoAux pType
      let rfl ← isRflProof pVal
      let backwardRfl ← if rfl then pure true else isBackwardRflProof pVal
      return {
        origin, keys, perm, post, levelParams, proof := pVal, priority := prio, rfl, backwardRfl
      }
    buildPreprocessedThmsGo origin levelParams post prio (acc.push thm) rest

/-- Build `SimpTheorem` entries for global `declName` without calling `mkAuxLemma` (avoiding
cross-branch `<currDecl>._simp_1_N` leaks under `Elab.async` or `try` rollbacks). -/
@[noinline] private def mkSimpTheoremNoAux (declName : Name) (post := true)
    (prio : Nat := eval_prio default) : MetaM (Array SimpTheorem) := do
  let cinfo ← getConstVal declName
  let us := cinfo.levelParams.map mkLevelParam
  let origin := .decl declName post false
  let val := mkConst declName us
  withSimpGlobalConfig do
    let type ← inferType val
    unless ← isProp type do
      errMeta m!"Invalid simp theorem: Expected a proposition, but found{indentExpr type}"
    let directEq? ← forallTelescopeReducing type fun _ result =>
      match result.eq? with
      | some (_, lhs, rhs) => do checkBadRewriteNoAux lhs rhs; return some ()
      | none => return none
    if directEq?.isSome then
      withoutExporting do
        let (keys, perm) ← mkSimpTheoremKeysNoAux type
        let proof := mkConst declName
        let rfl ← isRflProof proof
        let backwardRfl ← if rfl then pure true else isBackwardRflProof proof
        return #[{
          origin, keys, perm, post, levelParams := #[], proof, priority := prio, rfl, backwardRfl
        }]
    else
      let pairs ← withoutExporting do preprocessNoAuxGo val type
      buildPreprocessedThmsGo origin cinfo.levelParams.toArray post prio #[] pairs

private def addEqnSimpEntriesGo (eqns : Array Name) (i : Nat) (acc : Array SimpEntry) :
    Nat → MetaM (Array SimpEntry)
  | 0 => return acc
  | rem + 1 =>
    if hi : i < eqns.size then do
      let prio :=
        if eqns.size > 100 then
          if i + 1 == eqns.size then 0 else 1
        else
          100 - i
      let thms ← mkSimpTheoremNoAux eqns[i] (prio := prio)
      let acc := arrFold thms acc (fun a t => a.push (.thm t))
      addEqnSimpEntriesGo eqns (i + 1) acc rem
    else return acc

@[noinline] private def mkSimpEntryOfDeclToUnfoldNoAux (declName : Name) :
    MetaM (Array SimpEntry × Array (Name × Array Name)) := do
  let env ← getEnv
  if !(← getConstInfo declName).isDefinition &&
      getOriginalConstKind? env declName == some .defn then
    errMeta m!"Invalid simp theorem `{.ofConstName declName}`: \
      Expected a definition with an exposed body"
  if ← Simp.ignoreEquations declName then
    return (#[.toUnfold declName], #[])
  else if let some eqns ← getEqnsFor? declName then
    let entries ← addEqnSimpEntriesGo eqns 0 #[] eqns.size
    let entries :=
      if ← Simp.unfoldEvenWithEqns declName then entries.push (.toUnfold declName)
      else entries
    let env' ← getEnv
    let unimported := arrFold eqns #[] fun acc eq =>
      if env'.isImportedConst eq then acc else acc.push eq
    let parents := if unimported.isEmpty then #[] else #[(declName, unimported)]
    return (entries, parents)
  else
    return (#[.toUnfold declName], #[])

@[noinline] private def appendUniqueEqnParents (acc src : Array (Name × Array Name)) :
    Array (Name × Array Name) :=
  arrFold src acc fun a p =>
    if arrAny a (fun x => x.1 == p.1) then a else a.push p

@[noinline] private def ensureEqnParentsOnBranch
    (eqnParents : Array (Name × Array Name)) : MetaM Unit :=
  arrFoldMeta eqnParents () fun () (parentDecl, eqns) => do
    let env ← getEnv
    if arrAny eqns (fun eq => !env.containsOnBranch eq) then
      let _ ← getEqnsFor? parentDecl
      pure ()

@[noinline] private def addConstsToSimp (thms : SimpTheorems) (nms : Array Name) :
    MetaM SimpTheorems :=
  arrFoldMeta nms thms fun t nm =>
    try
      let entries ← mkSimpTheoremNoAux nm
      return arrFold entries t (fun acc e => acc.addSimpEntry (.thm e))
    catch _ => pure t

@[noinline] private def addUnfoldsToSimp (thms : SimpTheorems)
    (parents : Array (Name × Array Name)) (nms : Array Name) :
    MetaM (SimpTheorems × Array (Name × Array Name)) :=
  arrFoldMeta nms (thms, parents) fun (t, ps) nm =>
    try
      let (entries, newParents) ← mkSimpEntryOfDeclToUnfoldNoAux nm
      return (arrFold entries t (fun acc e => acc.addSimpEntry e),
        appendUniqueEqnParents ps newParents)
    catch _ => pure (t, ps)

private def bvCmpCoreThms : Array Name := #[
  ``arg_val_var, ``arg_val_imm,
  ``BitVec.ult_eq_decide, ``BitVec.ule_eq_decide,
  ``decide_eq_true_eq, ``decide_eq_false_iff_not,
  ``BitVec.toNat_ofNat, ``BitVec.toNat_add, ``BitVec.toNat_mul,
  ``BitVec.toNat_sub, ``Nat.mod_eq_of_lt
]

private def getOrBuildBvCmpSimpTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let mainModule := env.header.mainModule
  let numModules := env.header.moduleNames.size
  if let some c ← bvCmpCacheRef.get then
    if c.mainModule == mainModule && c.numModules == numModules then
      ensureEqnParentsOnBranch c.eqnParents
      return c.thms
  let thms ← addConstsToSimp {} bvCmpCoreThms
  let (thms, eqnParents) ← addUnfoldsToSimp thms #[] #[``LeanQbe.T.Val]
  let entry : BvCmpCache := { mainModule, numModules, thms, eqnParents }
  let chosen ← bvCmpCacheRef.modifyGet fun
    | some c =>
      if c.mainModule == mainModule && c.numModules == numModules then (c, some c)
      else (entry, some entry)
    | none => (entry, some entry)
  ensureEqnParentsOnBranch chosen.eqnParents
  return chosen.thms

private def getOrBuildLimbSimpTheorems : MetaM SimpTheorems := do
  let env ← getEnv
  let st := fcLimbExt.getState env
  let h0 := hashNamesU64 env st.rwThms 0 14695981039346656037 st.rwThms.size
  let sigHash := hashNamesU64 env st.unfoldDefs 0 (mixHash h0 (hash st.unfoldDefs.size))
    st.unfoldDefs.size
  let key : LimbKitKey := {
    mainModule := env.header.mainModule
    numModules := env.header.moduleNames.size
    extCount   := st.count
    sigHash
  }
  let cache ← limbKitRef.get
  if let some c := findLimbCacheGo cache key 0 cache.size then
    ensureEqnParentsOnBranch c.eqnParents
    return c.thms
  let thms ← addConstsToSimp {} limbNormCoreThms
  let thms ← addConstsToSimp thms st.rwThms
  let (thms, eqnParents) ← addUnfoldsToSimp thms #[] st.unfoldDefs
  let entry : LimbKitCache := { key, thms, eqnParents }
  let chosen ← limbKitRef.modifyGet fun arr =>
    if let some cur := findLimbCacheGo arr key 0 arr.size then (cur, arr)
    else
      let arr' := if arr.size ≥ 32 then #[] else arr
      (entry, arr'.push entry)
  ensureEqnParentsOnBranch chosen.eqnParents
  return chosen.thms

private def pushWidth (out : Array Nat) (w : Nat) : Array Nat :=
  if (w == 64 || w == 56 || w == 32) && !arrAny out (· == w) then out.push w else out

private def collectBaseWidths (e : Lean.Expr) (acc : Array Nat) : MetaM (Array Nat) := do
  match e with
  | .mdata _ b => collectBaseWidths b acc
  | .app f a =>
    let out ←
      if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Nat then
        if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then
          match ← Meta.getNatValue? (e.getArg! 5) with
          | some w => pure (pushWidth acc w)
          | none => pure acc
        else pure acc
      else if e.isAppOfArity ``LeanQbe.T.limbsVal 2 then
        match ← Meta.getNatValue? (e.getArg! 0) with
        | some w => pure (pushWidth acc w)
        | none => pure acc
      else pure acc
    let out1 ← collectBaseWidths f out
    collectBaseWidths a out1
  | _ => return acc

/-- Pre-simproc folding concrete product exponents `2 ^ (w * k)` → `2 ^ (w * k : lit)` (e.g.
`2 ^ (64 * 4) → 2 ^ 256`) using O(1) exponent equality (zero `2^256` kernel reduction). -/
private def foldPowMulExpSimproc : Simp.Simproc := fun e => do
  if e.hasLooseBVars then return .continue
  let e0 := e.consumeMData
  unless e0.isAppOfArity ``HPow.hPow 6 && (e0.getArg! 0).isConstOf ``Nat do return .continue
  unless (← Meta.getNatValue? (e0.getArg! 4)) == some 2 do return .continue
  let expE := (e0.getArg! 5).consumeMData
  unless expE.isAppOfArity ``HMul.hMul 6 && (expE.getArg! 0).isConstOf ``Nat do return .continue
  let aE := expE.getArg! 4
  let bE := expE.getArg! 5
  let some a ← Meta.getNatValue? aE | return .continue
  let some b ← Meta.getNatValue? bE | return .continue
  let prodE := mkNatLit (a * b)
  let rhs ← mkAppM ``HPow.hPow #[e0.getArg! 4, prodE]
  let prf := mkApp4 (mkConst ``two_pow_mul_eval) aE bE prodE (← mkEqRefl prodE)
  return .done { expr := rhs, proof? := some prf }

/-- Pre-simproc decomposing concrete powers `2 ^ (w * k)` (`2 ≤ k ≤ 8`) into `radixPow (2 ^ w) k`
when base width `w` (`64`, `56`, or `32`) is active in the goal/hypotheses, using O(1) kernel
arithmetic on exponents (zero `2^256` reduction). -/
private def mkLimbPowSimproc (activeWidths : Array Nat) : Simp.Simproc := fun e => do
  if activeWidths.isEmpty || e.hasLooseBVars then return .continue
  let e0 := e.consumeMData
  unless e0.isAppOfArity ``HPow.hPow 6 && (e0.getArg! 0).isConstOf ``Nat do return .continue
  unless (← Meta.getNatValue? (e0.getArg! 4)) == some 2 do return .continue
  let expE := e0.getArg! 5
  let some expVal ← Meta.getNatValue? expE | return .continue
  let some (w, k) := arrFind? activeWidths fun w =>
    if expVal > w && expVal % w == 0 then
      let k := expVal / w
      if 2 ≤ k && k ≤ 8 then some (w, k) else none
    else none
    | return .continue
  let wE := mkNatLit w
  let kE := mkNatLit k
  let powW ← mkAppM ``HPow.hPow #[mkNatLit 2, wE]
  let rhs := mkApp2 (mkConst ``radixPow) powW kE
  let hEq ← mkExpectedTypeHint (← mkEqRefl expE)
    (← mkEq expE (← mkAppM ``HMul.hMul #[wE, kE]))
  let prf := mkApp4 (mkConst ``two_pow_mul_const) wE kE expE hEq
  return .visit { expr := rhs, proof? := some prf }

private def stripLetBodyGo : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ v b _ => stripLetBodyGo fuel (b.instantiate1 v)
    | e' => e'

private def stripLetBody (e : Lean.Expr) : Lean.Expr := stripLetBodyGo 1024 e

private def isPureArithHyp (ty : Lean.Expr) : Bool :=
  let ty := stripLetBody ty
  if let some (α, _, _) := ty.eq? then
    let α := α.consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``BitVec 1
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else false

private def isSmallLinearHyp (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  let bad := (e.find? fun
    | .const nm _ =>
      nm == ``LeanQbe.T.limbsVal || nm == ``evalRadix ||
      nm == ``HMul.hMul || nm == ``List.set
    | _ => false).isSome
  !bad

@[noinline] private def collectSmallLinearHyps : MetaM (List Lean.Expr) := do
  foldLCtxMeta true (← getLCtx) ([] : List Lean.Expr) fun hyps d => do
    if ← isProp d.type then
      let ty ← instExpr d.type
      if isSmallLinearHyp ty then return d.toExpr :: hyps
    return hyps

private def omegaDischarger : Simp.Discharge := fun e => do
  let mvar ← mkFreshExprSyntheticOpaqueMVar e
  let g := mvar.mvarId!
  if ← tryCloseReflOrAssump g then
    return some (← instExpr mvar)
  let saved ← Meta.saveState
  try
    let some g' ← g.falseOrByContra | return some (← instExpr mvar)
    withMVarCtx g' do
      Elab.Tactic.Omega.omega (← collectSmallLinearHyps) g'
    if ← isAssignedMV g then
      return some (← instExpr mvar)
  catch _ => pure ()
  saved.restore
  return none

private def unwrapLetArithHyps (g : MVarId) : MetaM MVarId := do
  let fvs ← withMVarCtx g do
    foldLCtxMeta true (← getLCtx) (#[] : Array FVarId) fun out d => do
      let ty ← instExpr d.type
      return if ty.consumeMData.isLet && isPureArithHyp ty then out.push d.fvarId else out
  arrFoldMeta fvs g fun cur fv => do
    let ty ← fvarType cur fv
    cur.replaceLocalDeclDefEq fv (stripLetBody ty)

@[noinline] private def collectPureArithHyps : MetaM (Array FVarId) := do
  foldLCtxMeta true (← getLCtx) (#[] : Array FVarId) fun out d => do
    return if isPureArithHyp (← instExpr d.type) then out.push d.fvarId else out

private def updateFVarSubstGo (subst : FVarSubst) (j : Nat) :
    Nat → Array FVarId → Array FVarId
  | 0, hyps => hyps
  | rem + 1, hyps =>
    if h : j < hyps.size then
      let hyps' :=
        match subst.get hyps[j] with
        | .fvar newId => hyps.set j newId
        | _ => hyps
      updateFVarSubstGo subst (j + 1) rem hyps'
    else hyps

private def runSimprocHypsGo (litCtx : Simp.Context) (methods : Simp.Methods) (i : Nat) :
    Nat → MVarId → Array FVarId → MetaM MVarId
  | 0, cur, _ => pure cur
  | rem + 1, cur, hyps => do
    if h : i < hyps.size then
      let fv := hyps[i]
      let ty ← fvarType cur fv
      let (r, _) ← withMVarCtx cur (Simp.main ty litCtx (methods := methods))
      let (cur', hyps') ←
        match r.proof? with
        | some pf =>
          let res ← cur.replaceLocalDecl fv r.expr pf
          let h' := updateFVarSubstGo res.subst (i + 1) (hyps.size - (i + 1)) hyps
          pure (res.mvarId, h')
        | none => pure (cur, hyps)
      runSimprocHypsGo litCtx methods (i + 1) rem cur' hyps'
    else pure cur

@[noinline] private def runSimprocOnGoal (g : MVarId) (methods : Simp.Methods)
    (hyps : Array FVarId) (maxSteps : Nat) : MetaM MVarId := do
  let litCtx ← withMVarCtx g (mkSimpCtx #[] maxSteps)
  let cur ← runSimprocHypsGo litCtx methods 0 hyps.size g hyps
  let tgt ← mvarType cur
  let (rt, _) ← withMVarCtx cur (Simp.main tgt litCtx (methods := methods))
  match rt.proof? with
  | some pf => cur.replaceTargetEq rt.expr pf
  | none => return cur

@[noinline] private def runSimpWithOmega (g : MVarId) (thms : SimpTheorems)
    (maxSteps : Nat) (hyps : Array FVarId) : MetaM (Option MVarId) :=
  withMVarCtx g do
    let ctx ← mkSimpCtx #[thms] maxSteps
    let (res?, _) ← simpGoal g ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true) (fvarIdsToSimp := hyps)
    return res?.map (·.2)

private def runWindowNormSimp (g : MVarId) : MetaM (Option MVarId) := do
  let (thms, arithHyps) ← withMVarCtx g do
    pure (← addConstsToSimp {} limbWindowThms, ← collectPureArithHyps)
  let some g1 ← runSimpWithOmega g thms 30000 arithHyps | return none
  let hyps ← withMVarCtx g1 collectPureArithHyps
  let cur ← runSimprocOnGoal g1 { pre := foldPowMulExpSimproc } hyps 10000
  return some cur

private def runLimbNormSimp (g : MVarId) : MetaM (Option MVarId) := do
  let (arithHyps0, widths) ← withMVarCtx g do
    let ws0 ← collectBaseWidths (← instExpr (← g.getType)) #[]
    foldLCtxMeta true (← getLCtx) ((#[] : Array FVarId), ws0) fun (hyps, ws) d => do
      let ty ← instExpr d.type
      if isPureArithHyp ty then
        return (hyps.push d.fvarId, ← collectBaseWidths ty ws)
      return (hyps, ws)
  let gPow ←
    if widths.isEmpty then pure g
    else runSimprocOnGoal g { pre := mkLimbPowSimproc widths } arithHyps0 20000
  let (thms, arithHyps) ← withMVarCtx gPow do
    pure (← getOrBuildLimbSimpTheorems, ← collectPureArithHyps)
  runSimpWithOmega gPow thms 60000 arithHyps

/-! ## 5. Auto-Generalization of Big Radices / Opaque Bases & Connected-Component Hyp Pruning -/

private def isOpaqueAtom (baseConsts : NameSet) (opaqueConsLists : Bool) (e : Lean.Expr) :
    MetaM Bool := do
  let e := e.consumeMData
  if e.hasLooseBVars then return false
  let fn := e.getAppFn
  if let .const nm _ := fn then
    if baseConsts.contains nm then return true
    if nm == ``HPow.hPow && e.getAppNumArgs == 6 && (e.getArg! 0).isConstOf ``Nat then
      if (← Meta.getNatValue? (e.getArg! 4)) == some 2 then
        match ← Meta.getNatValue? (e.getArg! 5) with
        | some k => return k > 512
        | none => return true
    if nm == ``radixPow && e.getAppNumArgs == 2 then
      return (← Meta.getNatValue? (e.getArg! 1)).isNone
    if nm == ``evalRadix && e.getAppNumArgs == 2 then
      if opaqueConsLists then return true
      let xs := (e.getArg! 1).consumeMData
      return !xs.isAppOfArity ``List.cons 3 && !xs.isAppOfArity ``List.nil 1
    if nm == ``LeanQbe.T.limbsVal && e.getAppNumArgs == 2 then
      if opaqueConsLists then return true
      let xs := (e.getArg! 1).consumeMData
      return !xs.isAppOfArity ``List.cons 3 && !xs.isAppOfArity ``List.nil 1
  return false

private def exprSize : Lean.Expr → Nat
  | .app f a => 1 + exprSize f + exprSize a
  | .mdata _ b => exprSize b
  | _ => 1

private def collectOpaqueNatAtoms (baseConsts : NameSet) (opaqueConsLists : Bool)
    (e : Lean.Expr) (acc : Array Lean.Expr) : MetaM (Array Lean.Expr) := do
  match e with
  | .mdata _ b => collectOpaqueNatAtoms baseConsts opaqueConsLists b acc
  | .app f a =>
    if ← isOpaqueAtom baseConsts opaqueConsLists e then
      let ty ← inferType e
      if ty.isConstOf ``Nat then
        return if arrAny acc (· == e) then acc else acc.push e
    let acc1 ← collectOpaqueNatAtoms baseConsts opaqueConsLists f acc
    collectOpaqueNatAtoms baseConsts opaqueConsLists a acc1
  | _ =>
    if ← isOpaqueAtom baseConsts opaqueConsLists e then
      let ty ← inferType e
      if ty.isConstOf ``Nat then
        return if arrAny acc (· == e) then acc else acc.push e
    return acc

private def isPureNatIntProp (ty : Lean.Expr) : Bool :=
  let ty := stripLetBody ty
  if let some (α, _, _) := ty.eq? then
    α.consumeMData.isConstOf ``Nat || α.consumeMData.isConstOf ``Int
  else if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then
    let α := (ty.getArg! 0).consumeMData
    α.isConstOf ``Nat || α.isConstOf ``Int
  else false

private def pruneDeadVarIter (lctx : LocalContext) (otherPropFVars : FVarIdSet)
    (eqHyps : Array (FVarId × Array FVarId)) : Nat → Array Bool → MetaM (Array Bool)
  | 0, alive => pure alive
  | fuel + 1, alive => do
    let (_, seen1, seen2) := arrFold eqHyps (0, ({} : FVarIdSet), ({} : FVarIdSet))
      fun (i, s1, s2) (_, fvs) =>
        if alive.getD i false then
          let (s1', s2') := arrFold fvs (s1, s2) fun (a1, a2) f =>
            if a1.contains f then (a1, a2.insert f) else (a1.insert f, a2)
          (i + 1, s1', s2')
        else (i + 1, s1, s2)
    let (_, alive', changed) ← arrFoldMeta eqHyps (0, alive, false)
      fun (i, alv, chg) (_, fvs) => do
        if !alv.getD i false then return (i + 1, alv, chg)
        let hasDead ← arrFoldMeta fvs false fun dead f => do
          if dead then return true
          if !otherPropFVars.contains f && seen1.contains f && !seen2.contains f then
            if let some fd := lctx.find? f then
              if !(← isProp fd.type) then return true
          return false
        if hasDead then return (i + 1, alv.set! i false, true)
        return (i + 1, alv, chg)
    if changed then pruneDeadVarIter lctx otherPropFVars eqHyps fuel alive' else pure alive'

/-- Iteratively drop equality hypotheses that contain a non-target FVar appearing in only that
one hypothesis (dead-variable cascade elimination for polynomial ring ideals). -/
private def pruneDeadVarEqHyps (g : MVarId) : MetaM MVarId := withMVarCtx g do
  let tgt ← instExpr (← g.getType)
  unless tgt.consumeMData.isEq do return g
  let tgtFVars := collectFVars tgt {}
  let lctx ← getLCtx
  let (eqHyps, otherPropFVars) ← foldLCtxMeta true lctx
    ((#[] : Array (FVarId × Array FVarId)), tgtFVars) fun (eqs, others) d => do
      if !(← isProp d.type) then return (eqs, others)
      let ty ← instExpr d.type
      if ty.consumeMData.isEq then
        let (_, fvArr) := collectFVarsQueue ty ({}, #[])
        return (eqs.push (d.fvarId, fvArr), others)
      return (eqs, collectFVars ty others)
  if eqHyps.isEmpty then return g
  let alive ← pruneDeadVarIter lctx otherPropFVars eqHyps (eqHyps.size + 1)
    (Array.replicate eqHyps.size true)
  let (_, toClear) := arrFold eqHyps (0, (#[] : Array FVarId)) fun (i, acc) (fid, _) =>
    (i + 1, if alive.getD i false then acc else acc.push fid)
  if toClear.isEmpty then return g else g.tryClearMany toClear

private def pruneToRelevantArithHyps (g : MVarId) (paramNames : NameSet) : MetaM MVarId :=
  withMVarCtx g do
    let lctx ← getLCtx
    let tgt ← instExpr (← g.getType)
    let seeds0 := collectFVarsQueue tgt ({}, #[])
    let (seedSet, seedArr) ← foldLCtxMeta true lctx seeds0 fun (ss, sa) d => do
      let keepD ←
        if paramNames.contains d.userName then pure true
        else if ← isProp d.type then pure (isPureNatIntProp (← instExpr d.type))
        else pure false
      if keepD && !ss.contains d.fvarId then
        return (ss.insert d.fvarId, sa.push d.fvarId)
      return (ss, sa)
    let keep := depClosure lctx seedSet seedArr
    let toClear ← foldLCtxMeta false lctx (#[] : Array FVarId) fun acc d =>
      return if keep.contains d.fvarId then acc else acc.push d.fvarId
    if toClear.isEmpty then pruneDeadVarEqHyps g else do
      let g' ← g.tryClearMany toClear
      pruneDeadVarEqHyps g'

private def insertBySizeDesc (xs : Array Lean.Expr) (x : Lean.Expr) (sx : Nat) :
    Array Lean.Expr :=
  let rec go (i : Nat) (acc : Array Lean.Expr) (inserted : Bool) : Nat → Array Lean.Expr
    | 0 => if inserted then acc else acc.push x
    | r + 1 =>
      if h : i < xs.size then
        let y := xs[i]
        if !inserted && sx > exprSize y then
          go (i + 1) ((acc.push x).push y) true r
        else go (i + 1) (acc.push y) inserted r
      else if inserted then acc else acc.push x
  go 0 #[] false xs.size

private def sortExprsBySizeDesc (xs : Array Lean.Expr) : Array Lean.Expr :=
  arrFold xs #[] fun acc x => insertBySizeDesc acc x (exprSize x)

private def zetaDeltaLocalLets (g : MVarId) : MetaM MVarId := withMVarCtx g do
  let (hasLet, fvs) ← foldLCtxMeta true (← getLCtx) (false, (#[] : Array FVarId))
    fun (hl, acc) d => do
      if d.isLet then return (true, acc)
      if ← isProp d.type then return (hl, acc.push d.fvarId)
      return (hl, acc)
  if !hasLet then return g
  let ctx ← mkSimpCtx #[] 10000 (zeta := true) (zetaDelta := true) (beta := false)
  match ← dsimpGoal g ctx (simplifyTarget := true) (fvarIdsToSimp := fvs) with
  | (none, _) => return g
  | (some g', _) => return g'

private def generalizeOpaqueAtoms (g : MVarId) (opaqueConsLists : Bool := false) :
    MetaM MVarId := do
  let g ← zetaDeltaLocalLets g
  withMVarCtx g do
    let st := fcLimbExt.getState (← getEnv)
    let tgt ← instExpr (← g.getType)
    let atoms0 ← collectOpaqueNatAtoms st.baseConsts opaqueConsLists tgt #[]
    let (atoms, hypsToRevert) ← foldLCtxMeta true (← getLCtx) (atoms0, (#[] : Array FVarId))
      fun (as, hyps) d => do
        let ty ← instExpr d.type
        if isPureNatIntProp ty then
          return (← collectOpaqueNatAtoms st.baseConsts opaqueConsLists ty as, hyps.push d.fvarId)
        return (as, hyps)
    if atoms.isEmpty then return g
    let sorted := sortExprsBySizeDesc atoms
    let (reverted, gRev) ← g.revert hypsToRevert (preserveOrder := true)
    let (cur, _) ← arrFoldMeta sorted (gRev, 0) fun (cur, genCount) atom => do
      let tyCur ← mvarType cur
      if (tyCur.find? (· == atom)).isSome then
        let nm := Name.mkSimple s!"_lb_{genCount}"
        let args : Array GeneralizeArg := #[{ expr := atom, xName? := some nm }]
        let (_, cur') ← try
          withTransparency .reducible do
            withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false }) do
              cur.generalize args
        catch _ =>
          pure (#[], cur)
        return (cur', genCount + 1)
      return (cur, genCount)
    let (_, gOut) ← cur.introN reverted.size
    pruneDeadVarEqHyps gOut

/-! ## 6. Bounded `grind (hom := true)` & `Int` Ring Lift Closers -/

private def runLimbGrindOnMain (ref : Syntax) (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ","))
    (ringFast : Bool := false) : TacticM Unit := do
  let config ← elabGrindConfig configStx
  let cfg :=
    if ringFast && params?.isNone then
      { config with
        hom := false, ematch := 0, splits := 0,
        linarith := false, lia := false, ac := false, order := false,
        mbtc := false, ext := false, funext := false, etaStruct := false,
        lookahead := false, matchEqs := false, splitMatch := false, splitIte := false,
        inj := false, ring := true, ringSteps := 2048, ringMaxDegree := 12 }
    else
      { config with hom := true, ringSteps := min config.ringSteps 8192, ringMaxDegree := 16 }
  evalGrindCore ref cfg none params? none (identity := `c0_limb)

private def tryCloseFast (g : MVarId) : MetaM Bool := do
  if ← tryCloseReflOrAssump g then return true
  tryCloseOmegaMeta g

@[noinline] private def tryCloseGrind (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ","))
    (ringFast : Bool := false) : TacticM Bool :=
  withTacticRollback do
    let oldGoals ← getGoals
    setGoals [g]
    runLimbGrindOnMain ref configStx params? (ringFast := ringFast)
    if (← getUnsolvedGoals).isEmpty then
      setGoals oldGoals
      return true
    return false

@[noinline] private def tryCloseFastOrGrind (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Bool := do
  if ← tryCloseFast g then return true
  if ← tryCloseGrind g ref configStx params? (ringFast := true) then return true
  tryCloseGrind g ref configStx params?

private def exprHasNatSub (e : Lean.Expr) : Bool :=
  (e.find? fun t => t.isAppOfArity ``HSub.hSub 6 && (t.getArg! 0).isConstOf ``Nat).isSome

private def intCastThms : Array Name := #[
  ``Int.ofNat_eq_natCast, ``Int.natCast_add, ``Int.natCast_mul, ``Int.natCast_sub
]

/-- Close `Nat` subtraction identities (`a - b = c` via `Nat.sub_eq_of_eq_add`, or general
expressions via `Int.ofNat.inj` + `Int.natCast_sub` + `Int` CommRing `grind`). -/
private def tryCloseNatSubLift (g : MVarId) (ref : Syntax)
    (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Bool := do
  let tgt ← mvarType g
  let some (α, lhs, rhs) := tgt.consumeMData.eq? | return false
  unless α.consumeMData.isConstOf ``Nat do return false
  unless exprHasNatSub lhs || exprHasNatSub rhs do return false
  if lhs.consumeMData.isAppOfArity ``HSub.hSub 6 then
    if ← withTacticRollback do
        let [gSub] ← g.apply (mkConst ``Nat.sub_eq_of_eq_add) | return false
        tryCloseFastOrGrind gSub ref configStx params? then
      return true
  if rhs.consumeMData.isAppOfArity ``HSub.hSub 6 then
    if ← withTacticRollback do
        let [gSym] ← g.apply (mkConst ``Eq.symm) | return false
        let [gSub] ← gSym.apply (mkConst ``Nat.sub_eq_of_eq_add) | return false
        tryCloseFastOrGrind gSub ref configStx params? then
      return true
  withTacticRollback do
    let [gInt] ← g.apply (mkConst ``Int.ofNat.inj) | return false
    let thms ← addConstsToSimp {} intCastThms
    let ctx ← mkSimpCtx #[thms] 40000 (zeta := true)
    let (res?, _) ← simpGoal gInt ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true)
    match res? with
    | none => return true
    | some (_, gInt') => tryCloseFastOrGrind gInt' ref configStx params?

private def tryCloseBitVecCmp (g : MVarId) : MetaM Bool := do
  let tgt ← mvarType g
  let hasLimbEval := (tgt.find? fun t =>
    t.isConstOf ``limbsVal || t.isConstOf ``evalRadix).isSome
  if hasLimbEval then return false
  let hasBv := (tgt.find? fun t =>
    t.isConstOf ``BitVec.ult || t.isConstOf ``BitVec.ule ||
    t.isConstOf ``BitVec.ofNat).isSome
  unless hasBv do return false
  withMetaRollback do
    let thms0 ← getOrBuildBvCmpSimpTheorems
    let bvEqHyps ← withMVarCtx g do
      foldLCtxMeta true (← getLCtx) (#[] : Array FVarId) fun out d => do
        let ty := (← instExpr d.type).consumeMData
        if let some (α, lhs, _) := ty.eq? then
          if α.consumeMData.isConstOf ``Nat && lhs.consumeMData.isAppOfArity ``BitVec.toNat 2 then
            return out.push d.fvarId
        return out
    let thms ← arrFoldMeta bvEqHyps thms0 fun t fid =>
      withMVarCtx g (t.add (.fvar fid) #[] (mkFVar fid))
    let tgtFVars := collectFVars tgt {}
    let (gWithLt, _) ← withMVarCtx g do
      foldLCtxMeta true (← getLCtx) (g, 0) fun (cur, idx) d => do
        if d.isLet || !tgtFVars.contains d.fvarId then return (cur, idx)
        let ty := (← instExpr d.type).consumeMData
        if ty.isAppOfArity ``BitVec 1 then
          let prf := mkApp2 (mkConst ``BitVec.isLt) ty.appArg! d.toExpr
          let prfTy ← withMVarCtx cur (inferType prf)
          let cur1 ← cur.assert (Name.mkSimple s!"_bv_lt_{idx}") prfTy prf
          let (_, cur2) ← cur1.intro1P
          return (cur2, idx + 1)
        return (cur, idx)
    let ctx ← withMVarCtx gWithLt (mkSimpCtx #[thms] 20000 (zeta := true) (zetaDelta := true))
    let (res?, _) ← simpGoal gWithLt ctx (discharge? := some omegaDischarger)
      (simplifyTarget := true)
    match res? with
    | none => return true
    | some (_, g') =>
      let g'' ← withMVarCtx g' do
        let tgt' ← instExpr (← g'.getType)
        let usedFVars ← foldLCtxMeta true (← getLCtx) (collectFVars tgt' {}) fun used d => do
          if ← isProp d.type then
            let ty ← instExpr d.type
            if isSmallLinearHyp ty then return collectFVars ty used
          return used
        let (cur, _) ← foldLCtxMeta true (← getLCtx) (g', 0) fun (cur, lidx) d => do
          if d.isLet && usedFVars.contains d.fvarId then
            if (← instExpr d.type).consumeMData.isConstOf ``Nat then
              let val ← instExpr d.value
              let eqTy ← withMVarCtx cur (mkEq d.toExpr val)
              let eqPf ← withMVarCtx cur (mkEqRefl val)
              let cur1 ← cur.assert (Name.mkSimple s!"_let_eq_{lidx}") eqTy eqPf
              let (_, cur2) ← cur1.intro1P
              return (cur2, lidx + 1)
          return (cur, lidx)
        let some gContra ← cur.falseOrByContra | return g'
        withMVarCtx gContra do
          Elab.Tactic.Omega.omega (← collectSmallLinearHyps) gContra
        return g'
      isAssignedMV g''

/-! ## 7. Main `c0_limb` Entrypoint -/

public def evalC0LimbImpl (configStx : TSyntax ``Parser.Tactic.optConfig)
    (params? : Option (Syntax.TSepArray ``Parser.Tactic.grindParam ",")) : TacticM Unit := do
  let ref ← getRef
  let paramRaw := params?.map (·.getElems.map (·.raw)) |>.getD #[]
  let paramNames := arrFold paramRaw ({} : NameSet) fun s stx => collectSyntaxIdents stx s
  let g0 ← getMainGoal
  if ← solveRadixBoundList g0 then replaceMainGoal []; return
  let g1 ← unwrapLetArithHyps (← pruneLimbGoal g0 paramRaw)
  if ← tryCloseReflOrAssump g1 then replaceMainGoal []; return
  if ← tryCloseBitVecCmp g1 then replaceMainGoal []; return
  let tgt1 ← mvarType g1
  let hasWindowAtom := (tgt1.find? fun t =>
    t.isConstOf ``limbsVal || t.isConstOf ``evalRadix ||
    t.isConstOf ``List.take || t.isConstOf ``List.drop || t.isConstOf ``List.set).isSome
  if hasWindowAtom && tgt1.consumeMData.isEq && isPureNatIntProp tgt1 then
    if ← withTacticRollback do
        let gRel0 ← pruneToRelevantArithHyps g1 paramNames
        match ← runWindowNormSimp gRel0 with
        | none => return true
        | some gWin =>
          if ← tryCloseFast gWin then return true
          let gGen ← generalizeOpaqueAtoms gWin (opaqueConsLists := true)
          if ← tryCloseFast gGen then return true
          tryCloseGrind gGen ref configStx params? (ringFast := true) then
      replaceMainGoal []; return
  let g1' ← if tgt1.consumeMData.isEq && isPureNatIntProp tgt1 then
    pruneDeadVarEqHyps g1 else pure g1
  let some g2 ← runLimbNormSimp g1' | replaceMainGoal []; return
  if ← solveRadixBoundList g2 then replaceMainGoal []; return
  let tgt2 ← mvarType g2
  if isPureNatIntProp tgt2 then
    if ← withTacticRollback do
        let gRel ← pruneToRelevantArithHyps g2 paramNames
        let gGen ← generalizeOpaqueAtoms gRel
        let isEq2 := tgt2.consumeMData.isEq
        if ← tryCloseFast gGen then return true
        if isEq2 && (← tryCloseGrind gGen ref configStx params? (ringFast := true)) then
          return true
        if isEq2 && (← tryCloseNatSubLift gGen ref configStx params?) then return true
        tryCloseGrind gGen ref configStx params? then
      replaceMainGoal []; return
  if ← tryCloseFast g2 then replaceMainGoal []; return
  if ← tryCloseBitVecCmp g2 then replaceMainGoal []; return
  if ← tryCloseNatSubLift g2 ref configStx params? then replaceMainGoal []; return
  if ← withTacticRollback do
      let gMul ← projectMulBounds g2
      return gMul != g2 && (← tryCloseFast gMul) then
    replaceMainGoal []; return
  replaceMainGoal [g2]
  runLimbGrindOnMain ref configStx params?

end

end LeanQbe.T.LimbGrind
