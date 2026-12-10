module

import LeanQbe.T.Logic.TailrecLoopLemmas
public meta import LeanQbe.T.Logic.TailrecLoopLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic

/-!
# Tail-Recursive Loop Tactic Engine (`Logic.TailrecLoopTactics`)

Internal `meta` implementation of `floop_tailrec` and `floop` (in both `sym =>` and `by` modes),
imported via `public meta import` by `TailrecLoopSyntax` so compiled IR stays out of non-`meta`
proof closures.
-/

set_option autoImplicit false

namespace FC.TailrecLoop

public meta section

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

private structure LoopSpec where
  tacName   : String
  requireTr : Bool
  params    : Array (Ident × Term)
  memVar?   : Option Ident
  ghosts    : Array (Ident × Term)
  invs      : Array (Ident × Term)
  memPred?  : Option Term
  exitPred? : Option Term
  brkPred?  : Option (Term × Term) -- (onBreak, BrkPost)
  measure   : Term
  wf?       : Option (Term × Term) -- (lt, Hwf)

private def parseBinders (bs : Array (TSyntax `fcLoopBinder)) :
    MacroM (Array (Ident × Term)) :=
  bs.mapM fun b =>
    match b with
    | `(fcLoopBinder| ($id:ident : $ty:term)) => pure (id, ty)
    | _ => Macro.throwUnsupported

private def parseInvs (is : Array (TSyntax `fcLoopInv)) :
    MacroM (Array (Ident × Term)) :=
  is.mapM fun i =>
    match i with
    | `(fcLoopInv| ($id:ident : $ty:term)) => pure (id, ty)
    | _ => Macro.throwUnsupported

/-- Extract a closed `List α` expression into its element expressions. -/
private partial def extractListElems? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnfR e
  if e.isAppOf ``List.nil then
    return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl := e.getArg! 2
    let some rest ← extractListElems? tl | return none
    return some (#[hd] ++ rest)
  return none

/-- Unwrap a singleton `sig = [ts]` list from `Expr.group`. -/
private def unwrapSingletonSig (tacName : String) (sig : Expr) : MetaM Expr := do
  let some elems ← extractListElems? sig
    | throwError
        "{tacName}: loop group signature is not a concrete list of block parameter lists\n  \
        sig: {sig}"
  if elems.size != 1 then
    throwError
      "{tacName}: expected a 1-block `Expr.group (sig := [ts])`, found {elems.size} block(s)\n  \
      sig: {sig}\n  hint: multi-block groups are not supported by `{tacName}`; use a raw rule."
  return elems[0]!

/-- Pack ghost types into a single `Ghost` type (`Prod` when all live in `Type 0`, else `PProd`),
returning `(ghostTy, projFn)` where `projFn gFVar` produces the `k` projected expressions for
`g₁, …, gₖ`. -/
private def packGhostTypes (tys : Array Expr) : MetaM (Expr × (Expr → MetaM (Array Expr))) := do
  if tys.isEmpty then
    return (mkConst ``PUnit [Level.succ Level.zero], fun _ => pure #[])
  if tys.size == 1 then
    return (tys[0]!, fun g => pure #[g])
  let allType0 ← tys.allM fun t => do
    let l ← getLevel t
    return (← isLevelDefEq l (Level.succ Level.zero))
  if allType0 then
    let mut packed := tys[tys.size - 1]!
    for idx in List.range (tys.size - 1) |>.reverse do
      packed ← mkAppM ``Prod #[tys[idx]!, packed]
    let proj := fun (g : Expr) => do
      let mut out : Array Expr := #[]
      let mut cur := g
      for idx in [:tys.size - 1] do
        let _ := idx
        out := out.push (← mkAppM ``Prod.fst #[cur])
        cur ← mkAppM ``Prod.snd #[cur]
      out := out.push cur
      return out
    return (packed, proj)
  else
    let mut packed := tys[tys.size - 1]!
    for idx in List.range (tys.size - 1) |>.reverse do
      packed ← mkAppM ``PProd #[tys[idx]!, packed]
    let proj := fun (g : Expr) => do
      let mut out : Array Expr := #[]
      let mut cur := g
      for idx in [:tys.size - 1] do
        let _ := idx
        out := out.push (← mkAppM ``PProd.fst #[cur])
        cur ← mkAppM ``PProd.snd #[cur]
      out := out.push cur
      return out
    return (packed, proj)

/-- Project the `k` elements out of `xs : Tup Val [t₁, …, tₖ]` via `Prod.fst` / `Prod.snd`. -/
private def projTupVals (xs : Expr) (k : Nat) : MetaM (Array Expr) := do
  let mut out : Array Expr := #[]
  let mut cur := xs
  for _ in [:k] do
    out := out.push (← mkAppM ``Prod.fst #[cur])
    cur ← mkAppM ``Prod.snd #[cur]
  return out

/-- Build right-nested conjunction of propositions (empty → `True`). -/
private def mkAndChain (props : Array Expr) : Expr :=
  if props.isEmpty then
    mkConst ``True
  else
    let last := props[props.size - 1]!
    (List.range (props.size - 1)).reverse.foldl
      (fun acc i => mkApp2 (mkConst ``And) props[i]! acc)
      last

/-- Reduce `Blocks.get (bodies …) .here xs` and tuple projections in the target of `m` via
definitional equality (`replaceTargetDefEq`). -/
private def reduceLoopBodyTarget (m : MVarId) : MetaM MVarId := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  unless ty.isAppOfArity ``LeanQbe.T.wp 6 do return m
  let args := ty.getAppArgs
  let e0 := args[4]!
  let e1 := FC.HeadCore.peelBlocksGet e0
  let e2 ← if e1 == e0 then
      pure (FC.HeadCore.peelBlocksGet (← whnfR e0))
    else pure e1
  if e2 == e0 then return m
  let ty' := mkApp6 (mkConst ``LeanQbe.T.wp) args[0]! args[1]! args[2]! args[3]! e2 args[5]!
  if ← isDefEq ty ty' then
    m.replaceTargetDefEq ty'
  else
    return m

/-- Update an `FVarId` through a `cases` substitution `FVarSubst`. -/
private def applySubstFVar (subst : FVarSubst) (fv : FVarId) : FVarId :=
  match subst.get fv with
  | .fvar fv' => fv'
  | _ => fv

/-- Reduce beta redexes and `Prod`/`PProd` projections of constructors (`(a, b).1`, `(a, b).2`,
`⟨a, b⟩.1`, `⟨a, b⟩.2`) across an expression without unfolding definitions. -/
private partial def normProjExpr (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e := e.headBeta
    if e.isAppOfArity ``Prod.fst 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then
        return .visit (st.getArg! 2)
    if e.isAppOfArity ``Prod.snd 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then
        return .visit (st.getArg! 3)
    if e.isAppOfArity ``PProd.fst 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then
        return .visit (st.getArg! 2)
    if e.isAppOfArity ``PProd.snd 3 then
      let st := e.appArg!.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then
        return .visit (st.getArg! 3)
    match e with
    | .proj ``Prod 0 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then return .visit (st.getArg! 2)
    | .proj ``Prod 1 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``Prod.mk 4 then return .visit (st.getArg! 3)
    | .proj ``PProd 0 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then return .visit (st.getArg! 2)
    | .proj ``PProd 1 st =>
      let st := st.consumeMData
      if st.isAppOfArity ``PProd.mk 4 then return .visit (st.getArg! 3)
    | _ => pure ()
    return .done e)

/-- Destructure a tuple `xs : Tup Val ts` in `m` into named binders `names`, clearing the
trailing `Unit` binder and threading `tracked` `FVarId`s through every `cases` substitution. -/
private partial def destructTupFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (tracked : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  match names with
  | [] =>
    let #[sg] ← m.cases fvar | return (m, tracked)
    return (sg.mvarId, tracked.map (applySubstFVar sg.subst))
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_xsRest] }] | return (m, tracked)
    let tracked' := tracked.map (applySubstFVar sg.subst)
    if sg.fields.size < 2 then return (sg.mvarId, tracked')
    let restFVar := sg.fields[1]!.fvarId!
    destructTupFVar sg.mvarId restFVar rest tracked'

/-- Destructure a right-nested `Prod`/`PProd` ghost variable into `names` (when `names.length ≥ 2`),
threading `tracked` `FVarId`s through `cases` substitutions. -/
private partial def destructGhostFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (tracked : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  match names with
  | [] => return (m, tracked)
  | [nm] => return (← m.rename fvar nm, tracked)
  | [nm1, nm2] =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm1, nm2] }] | return (m, tracked)
    return (sg.mvarId, tracked.map (applySubstFVar sg.subst))
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_gRest] }] | return (m, tracked)
    let tracked' := tracked.map (applySubstFVar sg.subst)
    if sg.fields.size < 2 then return (sg.mvarId, tracked')
    let restFVar := sg.fields[1]!.fvarId!
    destructGhostFVar sg.mvarId restFVar rest tracked'

/-- Destructure a right-nested `And` hypothesis into the exact given names. If the final conjunct
is a read-only equality `mL = m` (`substLastEq := true`), substitute it so `mL` disappears. -/
private partial def destructAndFVar (m : MVarId) (fvar : FVarId) (names : List Name)
    (substLastEq : Bool) : MetaM MVarId := do
  match names with
  | [] =>
    m.tryClear fvar
  | [nm] =>
    let m ← m.rename fvar nm
    if substLastEq then
      match ← observing? (Lean.Meta.subst m fvar) with
      | some m' => return m'
      | none => return m
    else
      return m
  | nm :: rest =>
    let #[sg] ← m.cases fvar #[{ varNames := [nm, `_andRest] }] | return m
    if sg.fields.size < 2 then return sg.mvarId
    let restFVar := sg.fields[1]!.fvarId!
    destructAndFVar sg.mvarId restFVar rest substLastEq

/-- Normalize `Val (.bits n)` to `BitVec n` and reduce beta/`Prod` projections in newly introduced
local declarations and the goal target so `omega` / `bv_omega` / `grind` see clean terms in both
`by` and `sym =>` modes. -/
private def normValDecls (m : MVarId) (parent : LocalContext) : MetaM MVarId := m.withContext do
  let mut m := m
  for d in (← m.getDecl).lctx do
    if d.isImplementationDetail || parent.contains d.fvarId || d.isLet then continue
    let ty ← instantiateMVars d.type
    let ty1 ← normProjExpr ty
    let ty2 ←
      if ty1.isAppOfArity ``LeanQbe.T.Val 1 then
        let t ← withReducible (whnf ty1.appArg!)
        if t.isAppOfArity ``LeanQbe.T.Ty.bits 1 then
          pure (mkApp (mkConst ``BitVec) t.appArg!)
        else pure ty1
      else pure ty1
    if ty2 != ty && (← isDefEq ty ty2) then
      m ← m.replaceLocalDeclDefEq d.fvarId ty2
  let tgt ← m.withContext do instantiateMVars (← m.getType)
  let tgt' ← m.withContext do normProjExpr tgt
  if tgt' != tgt && (← m.withContext do isDefEq tgt tgt') then
    m ← m.replaceTargetDefEq tgt'
  return m

/-- Core elaborator for `floop_tailrec` and `floop`: validates goal shape, binders, ghost/measure
types, applies the appropriate rule, destructures binders & invariants with user-chosen names,
and reduces `Blocks.get_here` definitionally. Returns the ordered list of residual `MVarId`s. -/
private def runFloopCore (g : MVarId) (spec : LoopSpec) : TermElabM (List MVarId) :=
  g.withContext do
  let tac := spec.tacName
  if spec.requireTr && spec.exitPred?.isNone && spec.brkPred?.isNone then
    throwError
      "{tac}: requires an `exit (<Post>)` and/or `break (<Cont>) after (<BrkPost>)` \
      relational postcondition\n  \
      hint: use `floop` for a standard fixed-postcondition invariant loop."

  -- 1. Validate `wp Γ Q X e m` head
  let some (wpArgs, headExpr) ← FC.C0Stepper.wpHead? g | do
    let ty ← instantiateMVars (← g.getType)
    throwError "{tac}: goal is not a `wp Γ Q X e m` goal\n  goal: {ty}"
  unless headExpr.isAppOfArity ``LeanQbe.T.Expr.group 6 do
    throwError
      "{tac}: head of `wp` goal is not an `Expr.group` loop\n  head: {headExpr.getAppFn}\n  \
      hint: run `fsteps_nogrp` first to step straight-line code up to the loop group."

  let Γ := wpArgs[0]!
  let rs := wpArgs[1]!
  let Q := wpArgs[2]!
  let X := wpArgs[3]!
  let m0 := wpArgs[5]!
  let memTy ← inferType m0
  let parentLCtx ← getLCtx

  -- 2. Inspect outer/inner group signatures
  let outerSig := headExpr.getArg! 3
  let outerBodies := headExpr.getArg! 4
  let outerEntry := headExpr.getArg! 5

  let isBreak := spec.brkPred?.isSome
  let (brkTs?, lpTs, innerBodies?, innerEntry?) ←
    if isBreak then
      let brkTs ← unwrapSingletonSig tac outerSig
      let entryWhnf ← whnfR outerEntry
      let .lam oName oDom oBody oBi := entryWhnf
        | throwError
            "{tac}: `break` clause requires a nested break-loop \
            `Expr.group … (fun oJs => .group …)`\n  outer entry: {outerEntry}"
      let innerHead := FC.HeadCore.peelBlocksGet oBody
      unless innerHead.isAppOfArity ``LeanQbe.T.Expr.group 6 do
        throwError
          "{tac}: `break` clause requires the outer group's entry to be an inner \
          `Expr.group` loop\n  found inner head: {innerHead.getAppFn}"
      let innerSig := innerHead.getArg! 3
      let lpTs ← unwrapSingletonSig tac innerSig
      let ib := Expr.lam oName oDom (innerHead.getArg! 4) oBi
      let ie := Expr.lam oName oDom (innerHead.getArg! 5) oBi
      pure (some brkTs, lpTs, some ib, some ie)
    else
      let lpTs ← unwrapSingletonSig tac outerSig
      pure (none, lpTs, none, none)

  -- 3. Validate loop parameter binders against `lpTs`
  let some irTys ← extractListElems? lpTs
    | throwError "{tac}: loop parameter signature `ts` is not a concrete list of `Ty`\n  ts: {lpTs}"
  if spec.params.size != irTys.size then
    let irStr := MessageData.joinSep (irTys.toList.map (m!"{·}")) ", "
    let givenStr :=
      if spec.params.isEmpty then m!"(none)"
      else MessageData.joinSep (spec.params.toList.map fun (id, ty) => m!"({id.getId} : {ty})") " "
    throwError
      "{tac}: binder mismatch at the loop head\n  \
      the loop block takes {irTys.size} parameter(s): ({irStr})\n  \
      {spec.params.size} binder(s) given:           {givenStr}\n  \
      hint: provide one `(x : T)` binder per loop-carried variable in order."

  let mut paramNames : Array Name := #[]
  let mut paramTys : Array Expr := #[]
  for i in [:spec.params.size] do
    let (id, tyStx) := spec.params[i]!
    let expectedTy := mkApp (mkConst ``LeanQbe.T.Val) irTys[i]!
    let givenTy ← Term.withSynthesize (Term.elabType tyStx)
    let givenTy ← instantiateMVars givenTy
    unless ← isDefEq givenTy expectedTy do
      throwError
        "{tac}: binder type mismatch for loop parameter #{i + 1} (`{id.getId}`)\n  \
        expected: {expectedTy} (from IR type {irTys[i]!})\n  given:    {givenTy}"
    paramNames := paramNames.push id.getId
    paramTys := paramTys.push givenTy

  -- 4. Elaborate ghost binder types & pack `Ghost`
  let mut ghostNames : Array Name := #[]
  let mut ghostTys : Array Expr := #[]
  for (id, tyStx) in spec.ghosts do
    let gTy ← Term.withSynthesize (Term.elabType tyStx)
    ghostNames := ghostNames.push id.getId
    ghostTys := ghostTys.push (← instantiateMVars gTy)
  let hasGhosts := !ghostTys.isEmpty
  let (ghostTy, projGhost) ← packGhostTypes ghostTys

  -- 5. Elaborate `BrkPost` (if break-loop) in outer context
  let brkPostExpr? ← match brkTs?, spec.brkPred? with
    | some brkTs, some (_, brkPostStx) =>
      let contTy := mkApp (mkConst ``LeanQbe.T.Cont) brkTs
      let e ← Term.withSynthesize (Term.elabTermEnsuringType brkPostStx (some contTy))
      pure (some (← instantiateMVars e))
    | _, _ => pure none

  -- 6. Elaborate invariant, memory predicate, exit/break postconditions, and measure under
  --    `(g₁ : U₁) … (x₁ : T₁) … (mL : Mem 64)`
  let tupValTy := mkApp3 (mkConst ``LeanQbe.T.Tup)
    (mkConst ``LeanQbe.T.Ty) (mkConst ``LeanQbe.T.Val) lpTs
  let mLName := spec.memVar?.map (·.getId) |>.getD `mL
  let addReadOnlyEq := spec.memPred?.isNone && spec.memVar?.isNone

  let mut invNames : Array Name := spec.invs.map (·.1.getId)
  if spec.memPred?.isSome then
    invNames := invNames.push `hm
  else if addReadOnlyEq then
    invNames := invNames.push `_hmEq

  -- Elaborate inside local declarations for ghosts, params, and mL
  let gDecls := (ghostNames.zip ghostTys).map fun (n, t) => (n, fun _ => pure t)
  let xDecls := (paramNames.zip paramTys).map fun (n, t) => (n, fun _ => pure t)
  let (onLoopLam, onExitLam?, onBreakLam?, measLam, alphaTy, ltExpr, hwfExpr) ←
    withLocalDeclsD gDecls fun gFVars =>
    withLocalDeclsD xDecls fun xFVars =>
    withLocalDeclD mLName memTy fun mLFVar => do
      -- Invariant conjuncts
      let mut conjProps : Array Expr := #[]
      for (id, propStx) in spec.invs do
        let p ← Term.withSynthesize (Term.elabTermEnsuringType propStx (some (mkSort Level.zero)))
        let p ← instantiateMVars p
        unless ← isProp p do
          throwError "{tac}: invariant `{id.getId}` must be a `Prop`, got type {← inferType p}"
        conjProps := conjProps.push p

      -- Memory clause
      if let some memStx := spec.memPred? then
        let hRaw ← Term.withSynthesize (Term.elabTerm memStx none)
        let hRaw ← instantiateMVars hRaw
        let hTy ← inferType hRaw
        let memPredTy ← mkArrow memTy (mkSort Level.zero)
        if ← isDefEq hTy memPredTy then
          conjProps := conjProps.push (mkApp hRaw mLFVar)
        else if ← isProp hRaw then
          conjProps := conjProps.push hRaw
        else
          throwError "{tac}: `mem` clause must have type `Mem 64 → Prop` or `Prop`, got {hTy}"
      else if addReadOnlyEq then
        conjProps := conjProps.push (← mkEq mLFVar m0)

      let bodyInv := mkAndChain conjProps

      -- Measure & well-founded order
      let (measBody, alphaTy, ltExpr, hwfExpr) ←
        match spec.wf? with
        | none =>
          let natTy := mkConst ``Nat
          let mRaw ← Term.withSynthesize (Term.elabTerm spec.measure (some natTy))
          let mRaw ← instantiateMVars mRaw
          let mTy ← inferType mRaw
          unless ← isDefEq mTy natTy do
            throwError
              "{tac}: measure has type {mTy}, expected `Nat`\n  \
              hint: for a custom well-founded relation (e.g. `Prod.Lex`), pass `wf <lt> <Hwf>`."
          let ltNat ← mkAppOptM ``LT.lt #[some natTy, some (mkConst ``instLTNat)]
          let wfNat ← mkAppOptM ``WellFoundedRelation.wf
            #[some natTy, some (mkConst ``Nat.lt_wfRel)]
          pure (mRaw, natTy, ltNat, wfNat)
        | some (ltStx, wfStx) =>
          let mRaw ← Term.withSynthesize (Term.elabTerm spec.measure none)
          let mRaw ← instantiateMVars mRaw
          let α ← instantiateMVars (← inferType mRaw)
          let relTy ← mkArrow α (← mkArrow α (mkSort Level.zero))
          let ltE ← Term.withSynthesize (Term.elabTermEnsuringType ltStx (some relTy))
          let ltE ← instantiateMVars ltE
          let wfTy ← mkAppM ``WellFounded #[ltE]
          let wfE ← Term.withSynthesize (Term.elabTermEnsuringType wfStx (some wfTy))
          let wfE ← instantiateMVars wfE
          pure (mRaw, α, ltE, wfE)

      -- Optional `exit` (relational Post rs)
      let exitBody? ← match spec.exitPred? with
        | none => pure none
        | some exitStx =>
          let postTy := mkApp (mkConst ``LeanQbe.T.Post) rs
          let e ← Term.withSynthesize (Term.elabTermEnsuringType exitStx (some postTy))
          pure (some (← instantiateMVars e))

      -- Optional `break` (relational Cont brkTs)
      let brkBody? ← match brkTs?, spec.brkPred? with
        | some brkTs, some (brkStx, _) =>
          let contTy := mkApp (mkConst ``LeanQbe.T.Cont) brkTs
          let e ← Term.withSynthesize (Term.elabTermEnsuringType brkStx (some contTy))
          pure (some (← instantiateMVars e))
        | _, _ => pure none

      -- Abstract into packed lambdas over `(g : Ghost) (xs : Tup Val lpTs) (mL : Mem 64)`
      -- (or without `g` when `¬hasGhosts`)
      let replaceFVars (body : Expr) (gProjs xProjs : Array Expr) (mVar : Expr) : Expr :=
        let fvs := gFVars ++ xFVars ++ #[mLFVar]
        let reps := gProjs ++ xProjs ++ #[mVar]
        body.replaceFVars fvs reps

      let replaceFVarsNoMem (body : Expr) (gProjs xProjs : Array Expr) : Expr :=
        let fvs := gFVars ++ xFVars
        let reps := gProjs ++ xProjs
        body.replaceFVars fvs reps

      if hasGhosts then
        withLocalDeclD `g ghostTy fun gVar =>
        withLocalDeclD `xs tupValTy fun xsVar =>
        withLocalDeclD mLName memTy fun mVar => do
          let gProjs ← projGhost gVar
          let xProjs ← projTupVals xsVar irTys.size
          let onLoop ← mkLambdaFVars #[gVar, xsVar, mVar] (replaceFVars bodyInv gProjs xProjs mVar)
          let meas ← mkLambdaFVars #[gVar, xsVar, mVar] (replaceFVars measBody gProjs xProjs mVar)
          let onExit? ← exitBody?.mapM fun eb =>
            mkLambdaFVars #[gVar, xsVar] (replaceFVarsNoMem eb gProjs xProjs)
          let onBreak? ← brkBody?.mapM fun bb =>
            mkLambdaFVars #[gVar, xsVar] (replaceFVarsNoMem bb gProjs xProjs)
          pure (onLoop, onExit?, onBreak?, meas, alphaTy, ltExpr, hwfExpr)
      else
        withLocalDeclD `xs tupValTy fun xsVar =>
        withLocalDeclD mLName memTy fun mVar => do
          let xProjs ← projTupVals xsVar irTys.size
          let onLoop ← mkLambdaFVars #[xsVar, mVar] (replaceFVars bodyInv #[] xProjs mVar)
          let meas ← mkLambdaFVars #[xsVar, mVar] (replaceFVars measBody #[] xProjs mVar)
          let onExit? ← exitBody?.mapM fun eb =>
            mkLambdaFVars #[xsVar] (replaceFVarsNoMem eb #[] xProjs)
          let onBreak? ← brkBody?.mapM fun bb =>
            mkLambdaFVars #[xsVar] (replaceFVarsNoMem bb #[] xProjs)
          pure (onLoop, onExit?, onBreak?, meas, alphaTy, ltExpr, hwfExpr)

  -- 7. Construct and apply the matching loop theorem
  let (gEntry, gBody, gAfter?) ←
    if isBreak then
      let brkTs := brkTs?.get!
      let brkPost := brkPostExpr?.get!
      let onBreak := onBreakLam?.get!
      let ib := innerBodies?.get!
      let ie := innerEntry?.get!
      let useNat := spec.wf?.isNone
      if hasGhosts then
        let onRet ← match onExitLam? with
          | some oe => pure oe
          | none =>
            withLocalDeclD `_g ghostTy fun gv =>
            withLocalDeclD `_xs tupValTy fun xv =>
              mkLambdaFVars #[gv, xv] Q
        let onExitX ←
          withLocalDeclD `_g ghostTy fun gv =>
          withLocalDeclD `_xs tupValTy fun xv =>
            mkLambdaFVars #[gv, xv] X
        let pf ←
          if useNat && onExitLam?.isNone then
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy,
                some brkPost, some onLoopLam, some onBreak, some measLam]
          else if useNat && onExitLam?.isSome then
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_ret_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy,
                some brkPost, some onLoopLam, some onBreak, some onRet, some measLam]
          else
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_wf
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some ghostTy, some alphaTy,
                some brkPost, some onLoopLam, some onBreak, some onRet, some onExitX,
                some measLam, some ltExpr, some hwfExpr]
        let gs ← g.apply pf
        let gs ← gs.filterM fun m => return !(← m.isAssigned)
        let [ge, gb, ga] := gs
          | throwError "{tac}: unexpected subgoal count ({gs.length}) applying break-loop rule"
        pure (ge, gb, some ga)
      else
        let pf ←
          if useNat && onExitLam?.isNone then
            mkAppOptM ``LeanQbe.T.wp_while_break_tailrec_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie,
                some brkPost, some onLoopLam, some onBreak, some measLam]
          else if useNat && onExitLam?.isSome then
            mkAppOptM ``LeanQbe.T.wp_while_break_tailrec_ret_nat
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie,
                some brkPost, some onLoopLam, some onBreak, some onExitLam?.get!, some measLam]
          else
            -- General well-founded without ghosts: lift over `Unit`
            let punitTy := mkConst ``Unit
            let onLoopG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onLoopLam
            let onBreakG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onBreak
            let measG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] measLam
            let onRetG ← match onExitLam? with
              | some oe => withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] oe
              | none =>
                withLocalDeclD `_u punitTy fun u =>
                withLocalDeclD `_xs tupValTy fun xv =>
                  mkLambdaFVars #[u, xv] Q
            let onExitXG ←
              withLocalDeclD `_u punitTy fun u =>
              withLocalDeclD `_xs tupValTy fun xv =>
                mkLambdaFVars #[u, xv] X
            mkAppOptM ``LeanQbe.T.wp_loop_break_tailrec_wf
              #[some Γ, some rs, some brkTs, some lpTs, some Q, some X, some m0,
                some outerBodies, some ib, some ie, some punitTy, some alphaTy,
                some brkPost, some onLoopG, some onBreakG, some onRetG, some onExitXG,
                some measG, some ltExpr, some hwfExpr]
        let gs ← g.apply pf
        let gs ← gs.filterM fun m => return !(← m.isAssigned)
        let [ge, gb, ga] := gs
          | throwError "{tac}: unexpected subgoal count ({gs.length}) applying break-loop rule"
        pure (ge, gb, some ga)
    else
      let useNat := spec.wf?.isNone
      match onExitLam? with
      | some onExit =>
        if hasGhosts then
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_tailrec_nat
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy,
                  some onLoopLam, some onExit, some measLam]
            else
              let onExitX ←
                withLocalDeclD `_g ghostTy fun gv =>
                withLocalDeclD `_xs tupValTy fun xv =>
                  mkLambdaFVars #[gv, xv] X
              mkAppOptM ``LeanQbe.T.wp_loop_tailrec_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy, some alphaTy,
                  some onLoopLam, some onExit, some onExitX,
                  some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying tailrec loop rule"
          pure (ge, gb, none)
        else
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_while_tailrec_nat
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry,
                  some onLoopLam, some onExit, some measLam]
            else
              mkAppOptM ``LeanQbe.T.wp_while_tailrec_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some alphaTy,
                  some onLoopLam, some onExit, some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying tailrec while rule"
          pure (ge, gb, none)
      | none =>
        -- Fixed-postcondition ghost-indexed loop (`floop` without `exit`/`break`)
        if hasGhosts then
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_ghost
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy,
                  some onLoopLam, some measLam]
            else
              mkAppOptM ``LeanQbe.T.wp_loop_ghost_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some ghostTy, some alphaTy,
                  some onLoopLam, some measLam, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying ghost loop rule"
          pure (ge, gb, none)
        else
          let punitTy := mkConst ``Unit
          let onLoopG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] onLoopLam
          let measG ← withLocalDeclD `_u punitTy fun u => mkLambdaFVars #[u] measLam
          let pf ←
            if useNat then
              mkAppOptM ``LeanQbe.T.wp_loop_ghost
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some punitTy,
                  some onLoopG, some measG]
            else
              mkAppOptM ``LeanQbe.T.wp_loop_ghost_wf
                #[some Γ, some rs, some lpTs, some Q, some X, some m0,
                  some outerBodies, some outerEntry, some punitTy, some alphaTy,
                  some onLoopG, some measG, some ltExpr, some hwfExpr]
          let gs ← g.apply pf
          let gs ← gs.filterM fun m => return !(← m.isAssigned)
          let [ge, gb] := gs
            | throwError "{tac}: unexpected subgoal count ({gs.length}) applying loop rule"
          pure (ge, gb, none)

  -- 8. Clean up entry, body, and (optional) after-break subgoals with named binders + `Blocks.get`
  let usedGhostBinder :=
    hasGhosts || (!isBreak && onExitLam?.isNone) || (isBreak && !spec.wf?.isNone)
  let gEntry' ←
    if isBreak then
      let (_, m1) ← gEntry.introN 4 [`B, `L, `hB, `hL]
      normValDecls m1 parentLCtx
    else
      let (_, m1) ← gEntry.introN 2 [`J, `hJ]
      normValDecls m1 parentLCtx

  let gBody' ← do
    let (m1, gFVar?, xsFVar, invFVar) ←
      if isBreak then
        if usedGhostBinder then
          let (fvs, m1) ← gBody.introN 8 [`B, `L, `_g, `_xs, mLName, `_hon, `hB, `hL]
          pure (m1, some fvs[2]!, fvs[3]!, fvs[5]!)
        else
          let (fvs, m1) ← gBody.introN 7 [`B, `L, `_xs, mLName, `_hon, `hB, `hL]
          pure (m1, none, fvs[2]!, fvs[4]!)
      else
        if usedGhostBinder then
          let (fvs, m1) ← gBody.introN 6 [`J, `_g, `_xs, mLName, `_hon, `hL]
          pure (m1, some fvs[1]!, fvs[2]!, fvs[4]!)
        else
          let (fvs, m1) ← gBody.introN 5 [`J, `_xs, mLName, `_hon, `hL]
          pure (m1, none, fvs[1]!, fvs[3]!)
    let (m2, tracked1) ←
      match gFVar? with
      | some gfv => destructTupFVar m1 xsFVar paramNames.toList #[gfv, invFVar]
      | none => destructTupFVar m1 xsFVar paramNames.toList #[invFVar]
    let (m3, invFVar') ←
      if gFVar?.isSome then
        let gfv' := tracked1[0]!
        let inv1 := tracked1[1]!
        if hasGhosts then
          let (m3, tracked2) ← destructGhostFVar m2 gfv' ghostNames.toList #[inv1]
          pure (m3, tracked2[0]!)
        else
          pure (← m2.tryClear gfv', inv1)
      else
        pure (m2, tracked1[0]!)
    let m4 ← reduceLoopBodyTarget m3
    let m4 ← normValDecls m4 parentLCtx
    let m5 ← destructAndFVar m4 invFVar' invNames.toList addReadOnlyEq
    normValDecls m5 parentLCtx

  let gAfter'? ← gAfter?.mapM fun ga => do
    let (_, m1) ← ga.introN 4 [`B, `r, `mb, `hBrk]
    let m2 ← reduceLoopBodyTarget m1
    normValDecls m2 parentLCtx

  return match gAfter'? with
    | some ga => [gEntry', gBody', ga]
    | none => [gEntry', gBody']

private def elabLoopSpec (tacName : String) (requireTr : Bool)
    (paramsStx : Array (TSyntax `fcLoopBinder))
    (memVar? : Option Ident)
    (ghostsStx? : Option (Array (TSyntax `fcLoopBinder)))
    (invsStx? : Option (Array (TSyntax `fcLoopInv)))
    (memPred? : Option Term)
    (exitPred? : Option Term)
    (brkPred? : Option (Term × Term))
    (measStx : Term)
    (wf? : Option (Term × Term)) : MetaM LoopSpec := do
  let params ← liftMacroM (parseBinders paramsStx)
  let ghosts ← match ghostsStx? with
    | some gs => liftMacroM (parseBinders gs)
    | none => pure #[]
  let invs ← match invsStx? with
    | some is => liftMacroM (parseInvs is)
    | none => pure #[]
  return { tacName, requireTr, params, memVar?, ghosts, invs, memPred?, exitPred?, brkPred?,
           measure := measStx, wf? }

private def evalGrindFloopCommon (spec : LoopSpec) : GrindTacticM Unit := do
  let g ← Elab.Tactic.Grind.getMainGoal
  let parent := (← g.mvarId.getDecl).lctx
  let subgoals ← runFloopCore g.mvarId spec
  let grindGoals ← subgoals.mapM (FC.C0Stepper.childGoal g parent)
  Elab.Tactic.Grind.replaceMainGoal grindGoals

private def evalTacFloopCommon (spec : LoopSpec) : TacticM Unit := do
  let g ← getMainGoal
  let subgoals ← runFloopCore g spec
  replaceMainGoal subgoals


def evalGrindFloopImpl (tacName : String) (requireTr : Bool)
    (ps : Array (TSyntax `fcLoopBinder)) (mv : Option Ident)
    (gs : Option (Array (TSyntax `fcLoopBinder))) (is : Option (Array (TSyntax `fcLoopInv)))
    (mp ep bp ap : Option Term) (meas : Term) (lt wf : Option Term) : GrindTacticM Unit := do
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec tacName requireTr ps mv gs is mp ep brk? meas wf?
  evalGrindFloopCommon spec

def evalTacFloopImpl (tacName : String) (requireTr : Bool)
    (ps : Array (TSyntax `fcLoopBinder)) (mv : Option Ident)
    (gs : Option (Array (TSyntax `fcLoopBinder))) (is : Option (Array (TSyntax `fcLoopInv)))
    (mp ep bp ap : Option Term) (meas : Term) (lt wf : Option Term) : TacticM Unit := do
  let brk? := match bp, ap with | some b, some a => some (b, a) | _, _ => none
  let wf? := match lt, wf with | some l, some w => some (l, w) | _, _ => none
  let spec ← elabLoopSpec tacName requireTr ps mv gs is mp ep brk? meas wf?
  evalTacFloopCommon spec

end

end FC.TailrecLoop
