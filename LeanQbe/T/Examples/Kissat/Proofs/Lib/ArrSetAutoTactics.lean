/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Kissat `ArrSet` Auto-Carving & `fcarve` Meta Engine (`Proofs.Lib.ArrSetAutoTactics`)

Internal `meta` implementation of `arrSetCarveProc`, `fcarve`, `postHeapArrSetMergeFallback`,
`ArrVals` equality discharge, and `c0_arr_set_lens!`, imported via `public meta import` by
`ArrSetAutoSyntax` so compiled tactic IR stays out of non-meta proof closures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

meta section

open Lean Meta Elab Tactic
open LeanQbe.T.Examples.Kissat.Spec

/-- Comma-separated tag names in `ArrayFieldTag` constructor order, split once at init to
avoid 41 separate string literal IR closures. -/
private def tagNamesCsv : String :=
  "values,lit_mark,mark,flags,level,reason,trail,trail_pos,tmp_lits,min_clr," ++
  "frame_trail,frame_dec,watch_vec,repr,min_stk,arena,watch_stk,walk_vals," ++
  "phases,phases_target,phases_best,walk_best,heap,pos,shrink_stk,q_prev," ++
  "q_next,q_stamp,wsort,work_stk1,work_stk2,tarjan_mark,tarjan_reach,score," ++
  "sim_sig,glue_used,last_learned,delayed,red_refs,extend_stk,scratch_buf"

private def tagNamesArr : Array String :=
  (tagNamesCsv.splitOn ",").toArray

private def tagIdx : ArrayFieldTag → Nat
  | .values => 0 | .lit_mark => 1 | .mark => 2 | .flags => 3
  | .level => 4 | .reason => 5 | .trail => 6 | .trail_pos => 7
  | .tmp_lits => 8 | .min_clr => 9 | .frame_trail => 10 | .frame_dec => 11
  | .watch_vec => 12 | .repr => 13 | .min_stk => 14 | .arena => 15
  | .watch_stk => 16 | .walk_vals => 17 | .phases => 18 | .phases_target => 19
  | .phases_best => 20 | .walk_best => 21 | .heap => 22 | .pos => 23
  | .shrink_stk => 24 | .q_prev => 25 | .q_next => 26 | .q_stamp => 27
  | .wsort => 28 | .work_stk1 => 29 | .work_stk2 => 30 | .tarjan_mark => 31
  | .tarjan_reach => 32 | .score => 33 | .sim_sig => 34 | .glue_used => 35
  | .last_learned => 36 | .delayed => 37 | .red_refs => 38 | .extend_stk => 39
  | .scratch_buf => 40

private def tagOfIdx? : Nat → Option ArrayFieldTag
  | 0 => some .values | 1 => some .lit_mark | 2 => some .mark | 3 => some .flags
  | 4 => some .level | 5 => some .reason | 6 => some .trail | 7 => some .trail_pos
  | 8 => some .tmp_lits | 9 => some .min_clr | 10 => some .frame_trail | 11 => some .frame_dec
  | 12 => some .watch_vec | 13 => some .repr | 14 => some .min_stk | 15 => some .arena
  | 16 => some .watch_stk | 17 => some .walk_vals | 18 => some .phases | 19 => some .phases_target
  | 20 => some .phases_best | 21 => some .walk_best | 22 => some .heap | 23 => some .pos
  | 24 => some .shrink_stk | 25 => some .q_prev | 26 => some .q_next | 27 => some .q_stamp
  | 28 => some .wsort | 29 => some .work_stk1 | 30 => some .work_stk2 | 31 => some .tarjan_mark
  | 32 => some .tarjan_reach | 33 => some .score | 34 => some .sim_sig | 35 => some .glue_used
  | 36 => some .last_learned | 37 => some .delayed | 38 => some .red_refs | 39 => some .extend_stk
  | 40 => some .scratch_buf | _ => none

private def tagShortName (t : ArrayFieldTag) : String :=
  tagNamesArr.getD (tagIdx t) ""

private def tagCtorName (t : ArrayFieldTag) : Name :=
  ``ArrayFieldTag ++ Name.mkSimple (tagShortName t)

private def tagHdrProjName (t : ArrayFieldTag) : Name :=
  ``FullHdr ++ Name.mkSimple (tagShortName t)

private def tagValsProjName (t : ArrayFieldTag) : Name :=
  ``ArrVals ++ Name.mkSimple (tagShortName t)

private def tagEq (a b : ArrayFieldTag) : Bool :=
  tagIdx a == tagIdx b

private def tagListContains (xs : List ArrayFieldTag) (t : ArrayFieldTag) : Bool :=
  xs.any (tagEq · t)

private def tagElemTyExpr : ArrayFieldTag → Lean.Expr
  | .values | .lit_mark | .mark
  | .walk_vals | .phases | .phases_target | .phases_best | .walk_best =>
    mkConst ``LeanQbe.T.i8
  | .score | .sim_sig => mkConst ``LeanQbe.T.i64
  | _ => mkConst ``LeanQbe.T.i32

private def tagByShortName? (s : String) : Option ArrayFieldTag :=
  let rec go (i : Nat) : Option ArrayFieldTag :=
    if h : i < tagNamesArr.size then
      if tagNamesArr[i] == s then tagOfIdx? i else go (i + 1)
    else none
  go 0

private def tagOfPrefix? (pfx cn : Name) : Option ArrayFieldTag :=
  match cn with
  | .str pre s => if pre == pfx then tagByShortName? s else none
  | _ => none

private initialize tagListCacheRef : IO.Ref (Std.HashMap Lean.Expr (Option (List ArrayFieldTag))) ←
  IO.mkRef {}


public def clearTagListCache : IO Unit :=
  tagListCacheRef.set {}


private def evalTag? (e : Lean.Expr) : MetaM (Option ArrayFieldTag) := do
  let e ← whnf e
  let some cn := e.getAppFn.constName? | return none
  return tagOfPrefix? ``ArrayFieldTag cn

private partial def evalTagList? (e0 : Lean.Expr) : MetaM (Option (List ArrayFieldTag)) := do
  let e ← instantiateMVars e0
  if e.hasExprMVar then return none
  let cacheable := !e.hasFVar
  if cacheable then
    if let some res := (← tagListCacheRef.get)[e]? then
      return res
  let rec go (cur : Lean.Expr) (fuel : Nat) : MetaM (Option (List ArrayFieldTag)) := do
    if fuel == 0 then return none
    let cur ← whnf cur
    if cur.isAppOfArity ``List.nil 1 then
      return some []
    if cur.isAppOfArity ``List.cons 3 then
      let some tag ← evalTag? (cur.getArg! 1) | return none
      let some tl ← go (cur.getArg! 2) (fuel - 1) | return none
      return some (tag :: tl)
    return none
  let res ← go e 128
  if cacheable then
    tagListCacheRef.modify fun m =>
      let m := if m.size > 512 then {} else m
      m.insert e res
  return res

private def mkTagListExpr (ts : List ArrayFieldTag) : Lean.Expr :=
  let tagTy := mkConst ``ArrayFieldTag
  let nilE := mkApp (mkConst ``List.nil [.zero]) tagTy
  ts.foldr (fun t acc =>
    mkApp3 (mkConst ``List.cons [.zero]) tagTy (mkConst (tagCtorName t)) acc) nilE

private def tryMkDecideProof (prop : Lean.Expr) : MetaM (Option Lean.Expr) := do
  try
    return some (← mkDecideProof prop)
  catch _ =>
    return none

private def mkSubsetProp (sub sup : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``HasSubset.Subset #[sub, sup]

private def mkNodupProp (xs : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``List.Nodup #[xs]

private def mkMemProp (a xs : Lean.Expr) : MetaM Lean.Expr :=
  mkAppM ``Membership.mem #[xs, a]

@[noinline] private def mkLam1 (n : Name) (ty : Lean.Expr) (body : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr :=
  withLocalDeclD n ty fun x => do
    mkLambdaFVars #[x] (← body x)

private def mkTagFilterExpr (as : Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
    MetaM Lean.Expr := do
  let pred ← mkLam1 `x (mkConst ``ArrayFieldTag) fun x => do
    let predBody ← mkProp x
    let decInst ← synthInstance (← mkAppM ``Decidable #[predBody])
    mkAppOptM ``decide #[predBody, some decInst]
  mkAppM ``List.filter #[pred, as]

private def mkFilterNotMem (as sub : Lean.Expr) : MetaM Lean.Expr :=
  mkTagFilterExpr as fun x => do mkAppM ``Not #[← mkMemProp x sub]

private def mkFilterNe (as a : Lean.Expr) : MetaM Lean.Expr :=
  mkTagFilterExpr as fun x => mkAppM ``Ne #[x, a]

/-! ## 3. Header & `ArrVals` Congruence Proofs -/

private def dischargeCfgEq? (h h' : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  if h == h' then
    return some (← FC.withCtx (mkAppM ``FullHdr.CfgEq.refl #[h]))
  FC.discharge? (mkApp2 (mkConst ``FullHdr.CfgEq) h h')

private def reduceMatchersLoop (e : Lean.Expr) (fuel : Nat := 8) : MetaM Lean.Expr := do
  match fuel with
  | 0 => return e
  | n + 1 =>
    match ← reduceMatcher? e with
    | .reduced e' => reduceMatchersLoop e'.headBeta n
    | _ => return e

/-- Reduce `ArrVals.get v tag` (for concrete `tag`) to a field projection or update-normalized
list expression, returning `(val, eq : ArrVals.get v tag = val)`. -/
private partial def reduceArrValsSetToCtor (v0 : Lean.Expr) (fuel : Nat := 16) :
    MetaM Lean.Expr := do
  if fuel == 0 then return v0
  let vNorm ← if v0.isFVar then
      match ← v0.fvarId!.getValue? with
      | some val => pure val
      | none => pure v0
    else pure v0
  if vNorm.isAppOfArity ``ArrVals.set 3 then
    let inner ← reduceArrValsSetToCtor (vNorm.getArg! 0) (fuel - 1)
    let app := mkApp3 (mkConst ``ArrVals.set) inner (vNorm.getArg! 1) (vNorm.getArg! 2)
    let some unf0 ← withDefault (unfoldDefinition? app) | return app
    return ← reduceMatchersLoop unf0.headBeta
  if vNorm.getAppFn.constName? == some `LeanQbe.T.Examples.Kissat.Spec.Lib.ArrVals.patch then
    if let some unf0 ← withDefault (unfoldDefinition? vNorm) then
      return ← reduceArrValsSetToCtor (← reduceMatchersLoop unf0.headBeta) (fuel - 1)
  return vNorm

private def reduceArrValsGet? (v tagE : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := mkApp2 (mkConst ``ArrVals.get) v tagE
  let vNorm ← reduceArrValsSetToCtor v
  let eNorm := mkApp2 (mkConst ``ArrVals.get) vNorm tagE
  let some eUnf0 ← withDefault (unfoldDefinition? eNorm) | return none
  let cur ← reduceMatchersLoop eUnf0.headBeta
  let (res, pf) ← match ← FC.reduceRecordProjChainProof? cur (unfoldLets := true) with
    | some (r, p) => pure (r, ← mkExpectedTypeHint p (← mkEq e r))
    | none => pure (cur, ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq e cur))
  return some (res, pf)

/-- Peel one `ArrVals.set inner tagE valE` whose tag is outside `keepTags`, returning
`(inner, hStep : ArrSet h listExpr setE = ArrSet h listExpr inner)`. -/
private def peelNonMemSet? (hExpr listExpr : Lean.Expr) (keepTags : List ArrayFieldTag)
    (setE : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  unless setE.isAppOfArity ``ArrVals.set 3 do return none
  let vsInner := setE.getArg! 0
  let tagE := setE.getArg! 1
  let valE := setE.getArg! 2
  let some tag ← evalTag? tagE | return none
  if tagListContains keepTags tag then return none
  let notMem ← mkAppM ``Not #[← mkMemProp tagE listExpr]
  let some hnin ← tryMkDecideProof notMem | return none
  let hStep := mkAppN (mkConst ``ArrSet.set_of_not_mem)
    #[hExpr, listExpr, vsInner, tagE, hnin, valE]
  return some (vsInner, hStep)

private def wrapSubExprCongr (hExpr subExpr litExpr vsSrc vsTgt hLit : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if subExpr == litExpr then
    return some hLit
  let some hSubEq ← tryMkDecideProof (← mkEq subExpr litExpr) | return none
  let subTy ← inferType subExpr
  let fnS ← mkLam1 `l subTy fun l => pure (mkApp3 (mkConst ``ArrSet) hExpr l vsSrc)
  let fnT ← mkLam1 `l subTy fun l => pure (mkApp3 (mkConst ``ArrSet) hExpr l vsTgt)
  let h1 ← mkCongrArg fnS hSubEq
  let h2 ← mkCongrArg fnT (← mkEqSymm hSubEq)
  return some (← mkEqTrans h1 (← mkEqTrans hLit h2))

/-- Prove `ArrSet h sub vsSrc = ArrSet h sub vsTgt` by peeling non-member `ArrVals.set` updates
and falling back to pointwise `ArrVals.get` + `FC.proveArgEq?` along `subList`. -/
private partial def proveArrSetValsEq? (hExpr subExpr : Lean.Expr) (subList : List ArrayFieldTag)
    (vsSrc vsTgt : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  if vsSrc == vsTgt then
    return some (← FC.withCtx (mkEqRefl (mkApp3 (mkConst ``ArrSet) hExpr subExpr vsSrc)))
  if let some (vsInner, hStep) ← FC.withCtx (peelNonMemSet? hExpr subExpr subList vsTgt) then
    if let some hRest ← proveArrSetValsEq? hExpr subExpr subList vsSrc vsInner then
      return some (← FC.withCtx (mkEqTrans hRest (← mkEqSymm hStep)))
  if let some (vsInner, hStep) ← FC.withCtx (peelNonMemSet? hExpr subExpr subList vsSrc) then
    if let some hRest ← proveArrSetValsEq? hExpr subExpr subList vsInner vsTgt then
      return some (← FC.withCtx (mkEqTrans hStep hRest))
  let litExpr := mkTagListExpr subList
  let rec goList : List ArrayFieldTag → FC.GrindContextM (Option Lean.Expr)
    | [] =>
      return some (mkApp3 (mkConst ``arrSet_congr_vals_nil) hExpr vsSrc vsTgt)
    | t :: ts => do
      let tE := mkConst (tagCtorName t)
      let some (valS, valT, hGetS, hGetT) ← FC.withCtx do
        let some (valS, hGetS) ← reduceArrValsGet? vsSrc tE | return none
        let some (valT, hGetT) ← reduceArrValsGet? vsTgt tE | return none
        return some (valS, valT, hGetS, hGetT) | return none
      let some hVal? ← FC.withCtx (FC.proveArgEq? valS valT) | return none
      let hSlot ← FC.withCtx do
        let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsSrc tE
        let hEq ← FC.pGet (← FC.pTrans (some hGetS) (← FC.pTrans hVal? (← FC.pSymm (some hGetT))))
          lhsGet
        mkExpectedTypeHint hEq (← mkEq lhsGet (mkApp2 (mkConst ``ArrVals.get) vsTgt tE))
      let some hTail ← goList ts | return none
      return some (mkAppN (mkConst ``arrSet_congr_vals_cons)
        #[hExpr, tE, mkTagListExpr ts, vsSrc, vsTgt, hSlot, hTail])
  let some hLit ← goList subList | return none
  FC.withCtx (wrapSubExprCongr hExpr subExpr litExpr vsSrc vsTgt hLit)

private def proveArrSetHdrValsEq? (hSrc subExpr vsSrc hTgt vsTgt : Lean.Expr)
    (subList : List ArrayFieldTag) : FC.GrindContextM (Option Lean.Expr) := do
  let checkHdr := !hTgt.hasExprMVar && hSrc != hTgt
  let checkVals := !vsTgt.hasExprMVar && vsSrc != vsTgt
  let hMid := if checkHdr then hTgt else hSrc
  let hHdr? ← if checkHdr then do
      let some hc ← dischargeCfgEq? hSrc hTgt | return none
      pure (some (mkApp5 (mkConst ``ArrSet.congr_hdr) hSrc hTgt hc subExpr vsSrc))
    else pure (some (← FC.withCtx (mkEqRefl (mkApp3 (mkConst ``ArrSet) hSrc subExpr vsSrc))))
  let some hHdr := hHdr? | return none
  if !checkVals then
    return some hHdr
  let some hVals ← proveArrSetValsEq? hMid subExpr subList vsSrc vsTgt | return none
  return some (← FC.withCtx (mkEqTrans hHdr hVals))

/-! ## 4. Lazy `@[frameproc]` for `Spec.ArrSet` -/

private def mkArrAtomToArrayPf (hExpr vsExpr : Lean.Expr) (tag : ArrayFieldTag)
    (isArray64 : Bool) : Lean.Expr × Lean.Expr :=
  let tagE := mkConst (tagCtorName tag)
  let hdrProj := mkConst (tagHdrProjName tag)
  let valsProj := mkConst (tagValsProjName tag)
  let hTy := mkConst ``FullHdr
  let vsTy := mkConst ``ArrVals
  let mem64 := mkApp (mkConst ``Mem) (mkNatLit 64)
  let predTy := Lean.Expr.forallE `m mem64 (Lean.Expr.sort .zero) .default
  let mkArr (h vs : Lean.Expr) := if isArray64 then
      mkApp2 (mkConst ``LeanQbe.T.array64) (mkApp hdrProj h) (mkApp valsProj vs)
    else
      mkApp3 (mkConst ``LeanQbe.T.array) (tagElemTyExpr tag) (mkApp hdrProj h) (mkApp valsProj vs)
  let lhsAbs := mkApp3 (mkConst ``arrAtom) (.bvar 1) tagE (.bvar 0)
  let rhsAbs := mkArr (.bvar 1) (.bvar 0)
  let stepTy :=
    Lean.Expr.forallE `hVar hTy
      (Lean.Expr.forallE `vsVar vsTy (mkApp3 (mkConst ``Eq [.one]) predTy lhsAbs rhsAbs) .default)
      .default
  let stepPf :=
    Lean.Expr.lam `hVar hTy
      (Lean.Expr.lam `vsVar vsTy (mkApp2 (mkConst ``Eq.refl [.one]) predTy rhsAbs) .default)
      .default
  let pf :=
    mkApp (Lean.Expr.lam `step stepTy (mkApp2 (.bvar 0) hExpr vsExpr) .default) stepPf
  (mkArr hExpr vsExpr, pf)

private def matchSingleArrayTarget? (asList : List ArrayFieldTag) (hSrc tgt : Lean.Expr) :
    FC.GrindContextM (Option (ArrayFieldTag × Lean.Expr × Bool × Option Lean.Expr)) := do
  let (elemTy?, addr, isArray64) :=
    if tgt.isAppOfArity ``LeanQbe.T.array64 2 then
      (some (mkConst ``LeanQbe.T.i64), tgt.getArg! 0, true)
    else if tgt.isAppOfArity ``LeanQbe.T.array 3 then
      (some (tgt.getArg! 0), tgt.getArg! 1, false)
    else (none, tgt, false)
  let some elemTy := elemTy? | return none
  if addr.hasExprMVar then return none
  let addrRed ← FC.withCtx do
    match ← FC.reduceRecordProjChainProof? addr (unfoldLets := true) with
    | some (a', _) => pure a'
    | none => pure addr
  if addrRed.isApp then
    if let some projName := addrRed.getAppFn.constName? then
      if let some tag := tagOfPrefix? ``FullHdr projName then
        if tagListContains asList tag && (← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy)) then
          return some (tag, addrRed.appArg!, isArray64, none)
  if addrRed.isAppOfArity ``ArrayFieldTag.ptr 2 then
    if let some tag ← FC.withCtx (evalTag? (addrRed.getArg! 1)) then
      if tagListContains asList tag && (← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy)) then
        return some (tag, addrRed.getArg! 0, isArray64, none)
  -- E-graph fallback for aliased array base pointers (`p = h.heap`)
  let rec goAlias : List ArrayFieldTag →
      FC.GrindContextM (Option (ArrayFieldTag × Lean.Expr × Bool × Option Lean.Expr))
    | [] => return none
    | tag :: rest => do
      if ← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy) then
        let srcPtr := mkApp (mkConst (tagHdrProjName tag)) hSrc
        if let some hEq ← FC.egraphEq? srcPtr addr then
          return some (tag, hSrc, isArray64, some hEq)
      goAlias rest
  goAlias asList

private def parseArrAtomOrArray (tag : ArrayFieldTag) (isArray64 : Bool) (atom : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if isArray64 then
    if atom.isAppOfArity ``LeanQbe.T.array64 2 then
      return some (atom.getArg! 0, atom.getArg! 1)
    return none
  if atom.isAppOfArity ``LeanQbe.T.array 3 then
    if ← isDefEq (atom.getArg! 0) (tagElemTyExpr tag) then
      return some (atom.getArg! 1, atom.getArg! 2)
  return none

private def mkMergedArrValsExpr (subList : List ArrayFieldTag) (vsSub vsRem : Lean.Expr) :
    Lean.Expr :=
  let rec go (i : Nat) (acc : Array Lean.Expr) : Array Lean.Expr :=
    if i < 41 then
      match tagOfIdx? i with
      | some t =>
        let proj := mkConst (tagValsProjName t)
        go (i + 1) (acc.push (mkApp proj (if tagListContains subList t then vsSub else vsRem)))
      | none => acc
    else acc
  mkAppN (mkConst ``ArrVals.mk) (go 0 #[])

private def isSynthesizedMergedArrVals (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``ArrVals.mk 41 &&
  let args := e.getAppArgs
  let rec go (i : Nat) (diff : Bool) : Bool :=
    if h : i < args.size then
      let a := args[i]
      if a.isApp then
        match a.getAppFn.constName? with
        | some cn =>
          if (tagOfPrefix? ``ArrVals cn).isSome then
            go (i + 1) (diff || a.appArg! != args[0]!.appArg!)
          else false
        | none => false
      else false
    else diff
  go 0 false

private partial def collectMergedArrValsAux (e : Lean.Expr)
    (acc : Array (Name × Lean.Expr)) : Array (Name × Lean.Expr) :=
  if isSynthesizedMergedArrVals e then
    if acc.any (·.2 == e) then acc else acc.push (`vs, e)
  else
    match e with
    | .app f a => collectMergedArrValsAux a (collectMergedArrValsAux f acc)
    | _ => acc

private def extractMergedArrValsTerms (ty : Lean.Expr) : Array (Name × Lean.Expr) :=
  collectMergedArrValsAux ty #[]

private def buildArrSetValsCongrList? (hExpr subExpr vsSrc vsTgt : Lean.Expr)
    (subList : List ArrayFieldTag)
    (mkSlotEq : ArrayFieldTag → Lean.Expr → MetaM (Option Lean.Expr)) :
    MetaM (Option Lean.Expr) := do
  let litExpr := mkTagListExpr subList
  let rec go : List ArrayFieldTag → MetaM (Option Lean.Expr)
    | [] => return some (mkApp3 (mkConst ``arrSet_congr_vals_nil) hExpr vsSrc vsTgt)
    | t :: ts => do
      let tE := mkConst (tagCtorName t)
      let some hSlot ← mkSlotEq t tE | return none
      let some hTail ← go ts | return none
      let tsE := mkTagListExpr ts
      return some
        (mkAppN (mkConst ``arrSet_congr_vals_cons) #[hExpr, tE, tsE, vsSrc, vsTgt, hSlot, hTail])
  let some hLit ← go subList | return none
  wrapSubExprCongr hExpr subExpr litExpr vsSrc vsTgt hLit

private def unwrapArrValsGet? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``ArrVals.get 2 then
    some (e.getArg! 0, e.getArg! 1)
  else if e.isAppOfArity ``CoeFun.coe 5 && (e.getArg! 0).consumeMData.isConstOf ``ArrVals then
    some (e.getArg! 3, e.getArg! 4)
  else
    none

private def lctxNonImplDecls (lctx : LocalContext) : Array LocalDecl :=
  let raw := lctx.decls.toArray
  let rec go (i : Nat) (acc : Array LocalDecl) : Array LocalDecl :=
    if h : i < raw.size then
      match raw[i] with
      | some d => go (i + 1) (if d.isImplementationDetail then acc else acc.push d)
      | none => go (i + 1) acc
    else acc
  go 0 #[]

private partial def collectLocalValsAndUnivEqs (vsSrc vsTgt : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array Lean.Expr) := do
  let env ← getEnv
  let decls := lctxNonImplDecls (← getLCtx)
  let rec scan (ty pf : Lean.Expr) (depth : Nat)
      (eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr)) (univs : Array Lean.Expr) :
      MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array Lean.Expr) := do
    if let some (_, l, r) := ty.eq? then
      return (eqs.push (l, r, pf), univs)
    let isUnivArrVals ← withNewMCtxDepth do
      forallTelescopeReducing ty fun xs body => do
        let some (_, l, r) := body.eq? | return false
        let (some (lv, lt), some (rv, rt)) := (unwrapArrValsGet? l, unwrapArrValsGet? r)
          | return false
        let okVs := (lv == vsSrc && rv == vsTgt) || (lv == vsTgt && rv == vsSrc)
        unless okVs && lt == rt do return false
        return xs.any (· == lt)
    if isUnivArrVals then
      return (eqs, univs.push pf)
    if depth > 0 then
      if let .const sName _ := ty.getAppFn then
        if isStructure env sName && !isClass env sName then
          let ctor := getStructureCtor env sName
          if ctor.numFields ≤ 24 && (ty.getAppArgs.any (·.isFVar)) then
            let rec scanFields (j : Nat)
                (accEqs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
                (accUnivs : Array Lean.Expr) :
                MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array Lean.Expr) := do
              if j >= ctor.numFields then return (accEqs, accUnivs)
              let projPf := Expr.proj sName j pf
              let projTy ← instantiateMVars (← inferType projPf)
              let (e', u') ← if ← isProp projTy then
                  scan projTy projPf (depth - 1) accEqs accUnivs
                else pure (accEqs, accUnivs)
              scanFields (j + 1) e' u'
            return ← scanFields 0 eqs univs
    return (eqs, univs)
  let rec goDecls (i : Nat) (eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
      (univs : Array Lean.Expr) :
      MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array Lean.Expr) := do
    if h : i < decls.size then
      let d := decls[i]
      let ty ← instantiateMVars d.type
      let (eqs', univs') ← if !ty.hasExprMVar && (← isProp ty) then
          scan ty d.toExpr 1 eqs univs
        else pure (eqs, univs)
      goDecls (i + 1) eqs' univs'
    else return (eqs, univs)
  goDecls 0 #[] #[]

private def assignPropMVars (xs : Array Lean.Expr) (i : Nat := 0) : MetaM Bool := do
  if h : i < xs.size then
    let id := xs[i].mvarId!
    if ← id.isAssigned then
      return ← assignPropMVars xs (i + 1)
    let xTy ← instantiateMVars (← id.getType)
    unless ← isProp xTy do return false
    if xTy.hasExprMVar then return false
    let some xPf ← tryMkDecideProof xTy | return false
    id.assign xPf
    assignPropMVars xs (i + 1)
  else return true

private def tryUnivPresForTag? (univs : Array Lean.Expr) (vsSrc vsTgt tE : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let rec go (i : Nat) : MetaM (Option Lean.Expr) := do
    if h : i < univs.size then
      let uPf := univs[i]
      let res? ← withNewMCtxDepth do
        let (pf0, xs, body) ← FC.instRuleExprMeta uPf
        let some (_, l, r) := body.eq? | return none
        let (some (lvE, tagVar), some (rvE, _)) := (unwrapArrValsGet? l, unwrapArrValsGet? r)
          | return none
        unless tagVar.isMVar do return none
        unless ← isDefEq tagVar tE do return none
        let lv ← instantiateMVars lvE
        let rv ← instantiateMVars rvE
        let sym ← if lv == vsSrc && rv == vsTgt then pure false
          else if lv == vsTgt && rv == vsSrc then pure true
          else return none
        unless ← assignPropMVars xs do return none
        let pf ← instantiateMVars pf0
        let pf ← if sym then mkEqSymm pf else pure pf
        let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsSrc tE
        let rhsGet := mkApp2 (mkConst ``ArrVals.get) vsTgt tE
        return some (← mkExpectedTypeHint pf (← mkEq lhsGet rhsGet))
      if res?.isSome then return res?
      go (i + 1)
    else return none
  go 0

private def findLocalEqPf? (eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr)) (a b : Lean.Expr)
    (i : Nat := 0) : MetaM (Option Lean.Expr) := do
  if i == 0 then
    if a == b || (← withNewMCtxDepth (withReducible (isDefEq a b))) then
      return some (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
  if h : i < eqs.size then
    let (l, r, pf) := eqs[i]
    if l == a && r == b then
      return some (← mkExpectedTypeHint pf (← mkEq a b))
    if r == a && l == b then
      return some (← mkExpectedTypeHint (← mkEqSymm pf) (← mkEq a b))
    findLocalEqPf? eqs a b (i + 1)
  else return none

private partial def proveRemValsPreservedMeta? (hMid remExpr : Lean.Expr)
    (remList : List ArrayFieldTag) (vsRem vsOut : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if vsRem == vsOut then
    return some (← mkEqRefl (mkApp3 (mkConst ``ArrSet) hMid remExpr vsRem))
  if let some (vsInner, hStep) ← peelNonMemSet? hMid remExpr remList vsOut then
    if let some hRest ← proveRemValsPreservedMeta? hMid remExpr remList vsRem vsInner then
      return some (← mkEqTrans hRest (← mkEqSymm hStep))
  let (eqs, univs) ← collectLocalValsAndUnivEqs vsRem vsOut
  buildArrSetValsCongrList? hMid remExpr vsRem vsOut remList fun _ tE => do
    if let some pf ← tryUnivPresForTag? univs vsRem vsOut tE then
      return some pf
    let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsRem tE
    let rhsGet := mkApp2 (mkConst ``ArrVals.get) vsOut tE
    if let some pf ← findLocalEqPf? eqs lhsGet rhsGet then
      return some pf
    let some (valR, hGetR) ← reduceArrValsGet? vsRem tE | return none
    let some (valO, hGetO) ← reduceArrValsGet? vsOut tE | return none
    let some hMidEq ← findLocalEqPf? eqs valR valO | return none
    let pf ← mkEqTrans hGetR (← mkEqTrans hMidEq (← mkEqSymm hGetO))
    return some (← mkExpectedTypeHint pf (← mkEq lhsGet rhsGet))

private def buildArrSetMergePf? (hOut subExpr vsOut hRem remExpr vsRem _asExpr : Lean.Expr)
    (subList remList : List ArrayFieldTag) (hsub hnd_as hnd_sub : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr × Array Lean.Expr)) := do
  let (hc?, hyps) ← if hRem == hOut then
      pure (none, #[])
    else
      let hc ← mkFreshExprMVar (mkApp2 (mkConst ``FullHdr.CfgEq) hRem hOut)
      pure (some hc, #[hc])
  if let some hRemVals ← proveRemValsPreservedMeta? hOut remExpr remList vsRem vsOut then
    let eqMerge ← match hc? with
      | none =>
        if vsRem == vsOut then
          mkAppM ``ArrSet.merge #[subExpr, hsub, hnd_as, hnd_sub]
        else
          mkAppM ``arrSet_merge_congr #[hsub, hnd_as, hnd_sub, hRemVals]
      | some hc =>
        let hHdr ← mkAppOptM ``ArrSet.congr_hdr
          #[some hRem, some hOut, some hc, some remExpr, some vsRem]
        let hRemTotal ← mkEqTrans hHdr hRemVals
        mkAppM ``arrSet_merge_congr #[hsub, hnd_as, hnd_sub, hRemTotal]
    return some (vsOut, eqMerge, hyps)
  let vsMerged := mkMergedArrValsExpr subList vsOut vsRem
  let mkRflSlot (v : Lean.Expr) (_ : ArrayFieldTag) (tE : Lean.Expr) :
      MetaM (Option Lean.Expr) := do
    let lGet := mkApp2 (mkConst ``ArrVals.get) v tE
    let rGet := mkApp2 (mkConst ``ArrVals.get) vsMerged tE
    return some (← mkExpectedTypeHint (← mkEqRefl lGet) (← mkEq lGet rGet))
  let some hIn ← buildArrSetValsCongrList? hOut subExpr vsOut vsMerged subList (mkRflSlot vsOut)
    | return none
  let some hOutVals ←
      buildArrSetValsCongrList? hOut remExpr vsRem vsMerged remList (mkRflSlot vsRem)
    | return none
  let hOutTotal ← match hc? with
    | none => pure hOutVals
    | some hc =>
      let hHdr ← mkAppOptM ``ArrSet.congr_hdr
        #[some hRem, some hOut, some hc, some remExpr, some vsRem]
      mkEqTrans hHdr hOutVals
  let eqMerge ← mkAppM ``arrSet_merge_congr_both #[hsub, hnd_as, hnd_sub, hIn, hOutTotal]
  return some (vsMerged, eqMerge, hyps)

/-- Pure `Eq.mp (congrFun pf m) h` heap cast avoiding `withLocalDeclD` IR specializations. -/
private def mkCastHeapImp (srcPred dstPred pf : Lean.Expr) : Lean.Expr :=
  let mem64 := mkApp (mkConst ``Mem) (mkNatLit 64)
  let betaLam := Lean.Expr.lam `_ mem64 (Lean.Expr.sort .zero) .default
  let eqApp := mkApp6 (mkConst ``congrFun [.one, .one]) mem64 betaLam srcPred dstPred pf (.bvar 1)
  let castBody := mkApp4 (mkConst ``Eq.mp [.zero]) (mkApp srcPred (.bvar 1))
    (mkApp dstPred (.bvar 1)) eqApp (.bvar 0)
  Lean.Expr.lam `m mem64 (Lean.Expr.lam `h (mkApp srcPred (.bvar 0)) castBody .default) .default

private def mkPermFold (asExpr subExpr nilExpr hnd_as hnd_sub : Lean.Expr) : FC.Fold :=
  fun outs => do
    let #[subAtom] := outs | return none
    let subAtom ← instantiateMVars subAtom
    unless subAtom.isAppOfArity ``ArrSet 3 do return none
    let hOut := subAtom.getArg! 0
    let subOut := subAtom.getArg! 1
    let vsOut := subAtom.getArg! 2
    unless subOut == subExpr do return none
    let some hInv ← tryMkDecideProof (← mkSubsetProp asExpr subExpr) | return none
    let remBack ← mkFilterNotMem subExpr asExpr
    let some hremB ← tryMkDecideProof (← mkEq remBack nilExpr) | return none
    let hRefl ← mkEqRefl (mkApp3 (mkConst ``ArrSet) hOut asExpr vsOut)
    let pf ← mkAppM ``arrSet_carve_empty_rem #[hInv, hnd_sub, hnd_as, hremB, hRefl]
    let lhs := mkApp3 (mkConst ``ArrSet) hOut asExpr vsOut
    return some (lhs, mkCastHeapImp subAtom lhs pf, #[])

private def mkCarveFold (asExpr subExpr remExpr hsub hnd_as hnd_sub : Lean.Expr)
    (subList remList : List ArrayFieldTag) : FC.Fold :=
  fun outs => do
    let #[subAtom, remAtom] := outs | return none
    let subAtom ← instantiateMVars subAtom
    let remAtom ← instantiateMVars remAtom
    unless subAtom.isAppOfArity ``ArrSet 3 && remAtom.isAppOfArity ``ArrSet 3 do return none
    let hOut := subAtom.getArg! 0
    let subOut := subAtom.getArg! 1
    let vsOut := subAtom.getArg! 2
    let hRem := remAtom.getArg! 0
    let remOut := remAtom.getArg! 1
    let vsRem := remAtom.getArg! 2
    unless subOut == subExpr && remOut == remExpr do return none
    let some (vsFinal, eqMerge, hyps) ←
      buildArrSetMergePf? hOut subExpr vsOut hRem remExpr vsRem asExpr subList remList
        hsub hnd_as hnd_sub
      | return none
    let lhs := mkApp3 (mkConst ``ArrSet) hOut asExpr vsFinal
    let rhsM ← mkAppM ``Std.ExtHashMap.sep #[subAtom, remAtom]
    return some (lhs, mkCastHeapImp rhsM lhs eqMerge, hyps)

private def carveArrSetBranch (hSrc asExpr vsSrc : Lean.Expr) (asList : List ArrayFieldTag)
    (tgt : Lean.Expr) : FC.GrindContextM FC.ProcResult := do
  let hTgt := tgt.getArg! 0
  let subExpr := tgt.getArg! 1
  let vsTgt := tgt.getArg! 2
  let some subList ← FC.withCtx (evalTagList? subExpr) | return .noProgress
  if subList.isEmpty then return .noProgress
  unless subList.all (tagListContains asList ·) do return .noProgress
  let some (hsub, hnd_as, hnd_sub) ← FC.withCtx do
      let some hsub ← tryMkDecideProof (← mkSubsetProp subExpr asExpr) | return none
      let some hnd_as ← tryMkDecideProof (← mkNodupProp asExpr) | return none
      let some hnd_sub ← tryMkDecideProof (← mkNodupProp subExpr) | return none
      return some (hsub, hnd_as, hnd_sub)
    | return .noProgress
  let remList := asList.filter (!tagListContains subList ·)
  let isPerm := remList.isEmpty
  if isPerm && subExpr == asExpr && (hTgt == hSrc || hTgt.hasExprMVar) &&
      (vsTgt == vsSrc || vsTgt.hasExprMVar) then
    return .noProgress
  let hFirstOut := if !hTgt.hasExprMVar && hTgt != hSrc then hTgt else hSrc
  let vsFirstOut := if !vsTgt.hasExprMVar && vsTgt != vsSrc then vsTgt else vsSrc
  let some hCon ← proveArrSetHdrValsEq? hSrc subExpr vsSrc hFirstOut vsFirstOut subList
    | return .noProgress
  if isPerm then
    let nilExpr := mkTagListExpr []
    let some eq ← FC.withCtx do
        let remExpr ← mkFilterNotMem asExpr subExpr
        let some hrem ← tryMkDecideProof (← mkEq remExpr nilExpr) | return none
        return some (← mkAppM ``arrSet_carve_empty_rem #[hsub, hnd_as, hnd_sub, hrem, hCon])
      | return .noProgress
    let rhs := mkApp3 (mkConst ``ArrSet) hFirstOut subExpr vsFirstOut
    let fold := mkPermFold asExpr subExpr nilExpr hnd_as hnd_sub
    return .rewrite rhs eq m!"ArrSet congruence/perm ({subList.length} tags)" fold
  let some (eq, rhs, remExpr) ← FC.withCtx do
      let eq ← mkAppM ``arrSet_carve_congr_left #[hsub, hnd_as, hnd_sub, hCon]
      let some (_, _, rhs) := (← inferType eq).eq? | return none
      let remExpr ← if rhs.appArg!.isAppOfArity ``ArrSet 3 then pure (rhs.appArg!.getArg! 1)
        else mkFilterNotMem asExpr subExpr
      return some (eq, rhs, remExpr)
    | return .noProgress
  FC.recordArrSetCarve asExpr subExpr remExpr
  let fold := mkCarveFold asExpr subExpr remExpr hsub hnd_as hnd_sub subList remList
  return .rewrite rhs eq m!"carve ArrSet ({subList.length}/{asList.length} tags)" fold

private def mkExtractFold (hSrc asExpr vsSrc tagE remExpr ha hnd : Lean.Expr)
    (tag : ArrayFieldTag) (isArray64 : Bool) : FC.Fold :=
  fun outs => do
    let #[elemOut, remOut] := outs | return none
    let elemOut ← instantiateMVars elemOut
    let remOut ← instantiateMVars remOut
    unless remOut.isAppOfArity ``ArrSet 3 do return none
    let hRem := remOut.getArg! 0
    let remListOut := remOut.getArg! 1
    let vsRem := remOut.getArg! 2
    unless remListOut == remExpr do return none
    let some (_, newList) ← parseArrAtomOrArray tag isArray64 elemOut | return none
    unless hRem == hSrc && vsRem == vsSrc do return none
    let vsNew := mkApp3 (mkConst ``ArrVals.set) vsSrc tagE newList
    let (_, hUnfoldBack) := mkArrAtomToArrayPf hSrc vsNew tag isArray64
    let some hnin ← tryMkDecideProof (← mkAppM ``Not #[← mkMemProp tagE remExpr]) | return none
    let hRemEq ← mkEqSymm
      (mkAppN (mkConst ``ArrSet.set_of_not_mem) #[hSrc, remExpr, vsSrc, tagE, hnin, newList])
    let hAtomBack ← mkEqSymm hUnfoldBack
    let hAtomBack' ← mkExpectedTypeHint hAtomBack
      (← mkEq elemOut (mkApp3 (mkConst ``arrAtom) hSrc tagE vsNew))
    let eqIns ← mkAppM ``arrSet_insert_filter_congr #[ha, hnd, hAtomBack', hRemEq]
    let lhs := mkApp3 (mkConst ``ArrSet) hSrc asExpr vsNew
    let rhsM ← mkAppM ``Std.ExtHashMap.sep #[elemOut, remOut]
    return some (lhs, mkCastHeapImp rhsM lhs eqIns, #[])

private def extractSingleArrayBranch (hSrc asExpr vsSrc : Lean.Expr) (asList : List ArrayFieldTag)
    (tgt : Lean.Expr) : FC.GrindContextM FC.ProcResult := do
  let some (tag, hTgt, isArray64, hAddrEq?) ← matchSingleArrayTarget? asList hSrc tgt
    | return .noProgress
  let tagE := mkConst (tagCtorName tag)
  let some (ha, hnd) ← FC.withCtx do
      let some ha ← tryMkDecideProof (← mkMemProp tagE asExpr) | return none
      let some hnd ← tryMkDecideProof (← mkNodupProp asExpr) | return none
      return some (ha, hnd)
    | return .noProgress
  let hAtom := if !hTgt.hasExprMVar && hTgt != hSrc then hTgt else hSrc
  let hHdr? ← if hAtom != hSrc then do
      let some hc ← dischargeCfgEq? hSrc hAtom | return .noProgress
      pure (some (← FC.withCtx (mkAppM ``arrAtom_congr_hdr #[hc, tagE, vsSrc])))
    else pure none
  let some (eq, rhs, remExpr) ← FC.withCtx do
      let (atomExpr0, hUnfold) := mkArrAtomToArrayPf hAtom vsSrc tag isArray64
      let pf0 ← match hHdr? with
        | some hh => mkEqTrans (← mkEqSymm hh) hUnfold
        | none => pure hUnfold
      let (_, hAtomEq) ← match hAddrEq? with
        | none => pure (atomExpr0, pf0)
        | some hAE =>
          let some (_, _, r) := (← inferType hAE).eq? | pure (atomExpr0, pf0)
          let fn := atomExpr0.appFn!.appFn!
          let valsArg := atomExpr0.appArg!
          let hCongr ← mkCongrFun (← mkCongrArg fn hAE) valsArg
          let pf1 ← mkEqTrans pf0 hCongr
          pure (mkApp2 fn r valsArg, pf1)
      let eq ← mkAppM ``arrSet_extract_congr #[ha, hnd, hAtomEq]
      let some (_, _, rhs) := (← inferType eq).eq? | return none
      let remExpr ← if rhs.appArg!.isAppOfArity ``ArrSet 3 then pure (rhs.appArg!.getArg! 1)
        else mkFilterNe asExpr tagE
      return some (eq, rhs, remExpr)
    | return .noProgress
  let fold := mkExtractFold hSrc asExpr vsSrc tagE remExpr ha hnd tag isArray64
  return .rewrite rhs eq m!"extract {tagShortName tag} from ArrSet" fold

/-- Lazy goal-driven `@[frameproc]` for `Spec.ArrSet`:
1. If an unmatched target atom is `ArrSet h' sub vs'`, carves `sub` from `ArrSet h as vs` via
   `ArrSet.carve` + `decide` (or permutes/transports via `ArrSet.congr_hdr`/`congr_vals` when
   `sub` covers `as`), with an `ArrSet.merge` repack closure.
2. If an unmatched target atom is `array` / `array64` at `h'.<tag>`, extracts only `<tag>` via
   `ArrSet.extract_filter` + `decide` + `arrAtom_congr_hdr`, leaving the remaining tags folded.
Never explodes `ArrSet` eagerly. -/
public def arrSetCarveProcImpl : FC.FrameProc := fun inp => do
  let src ← instantiateMVars inp.src
  let tgt ← instantiateMVars inp.tgt
  unless src.isAppOfArity ``ArrSet 3 do return .noProgress
  let hSrc := src.getArg! 0
  let asExpr := src.getArg! 1
  let vsSrc := src.getArg! 2
  let some asList ← FC.withCtx (evalTagList? asExpr) | return .noProgress
  if tgt.isAppOfArity ``ArrSet 3 then
    return ← carveArrSetBranch hSrc asExpr vsSrc asList tgt
  extractSingleArrayBranch hSrc asExpr vsSrc asList tgt

/-! ## 5. `fcarve` Tactic (`by` and `sym =>` Modes) -/

private partial def findCarveSite? (e : Lean.Expr) (subExpr : Lean.Expr)
    (subList : List ArrayFieldTag) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let rec visit (cur : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
    if cur.isAppOfArity ``ArrSet 3 then
      let h := cur.getArg! 0
      let asExpr := cur.getArg! 1
      let vs := cur.getArg! 2
      if let some asList ← evalTagList? asExpr then
        if subList.all (tagListContains asList ·) then
          if let some hsub ← tryMkDecideProof (← mkSubsetProp subExpr asExpr) then
            if let some hnd_as ← tryMkDecideProof (← mkNodupProp asExpr) then
              if let some hnd_sub ← tryMkDecideProof (← mkNodupProp subExpr) then
                let remList := asList.filter (!tagListContains subList ·)
                if remList.isEmpty then
                  let remExpr ← mkFilterNotMem asExpr subExpr
                  if let some hrem ← tryMkDecideProof (← mkEq remExpr (mkTagListExpr [])) then
                    let eq := mkAppN (mkConst ``arrSet_perm_eq)
                      #[h, asExpr, subExpr, vs, hsub, hnd_as, hnd_sub, hrem]
                    return some (cur, eq)
                let eq := mkAppN (mkConst ``ArrSet.carve)
                  #[h, asExpr, vs, subExpr, hsub, hnd_as, hnd_sub]
                return some (cur, eq)
    match cur with
    | .app f a =>
      if let some r ← visit f then return some r
      visit a
    | .lam n d b bi =>
      withLocalDecl n bi d fun x => do
        if let some (pat, eq) ← visit (b.instantiate1 x) then
          if pat.containsFVar x.fvarId! || eq.containsFVar x.fvarId! then return none
          return some (pat, eq)
        return none
    | .forallE n d b bi =>
      if let some r ← visit d then return some r
      withLocalDecl n bi d fun x => do
        if let some (pat, eq) ← visit (b.instantiate1 x) then
          if pat.containsFVar x.fvarId! || eq.containsFVar x.fvarId! then return none
          return some (pat, eq)
        return none
    | _ => return none
  visit e

private partial def collectSpecTags (e : Lean.Expr) (acc : List ArrayFieldTag) :
    MetaM (List ArrayFieldTag) := do
  if e.isAppOfArity ``ArrSet 3 then
    if let some ts ← evalTagList? (e.getArg! 1) then
      return ts.foldl (fun a t => if tagListContains a t then a else a ++ [t]) acc
  if e.isAppOfArity ``LeanQbe.T.array64 2 || e.isAppOfArity ``LeanQbe.T.array 3 then
    let addr := if e.isAppOfArity ``LeanQbe.T.array64 2 then e.getArg! 0 else e.getArg! 1
    if addr.isApp then
      if let some pn := addr.getAppFn.constName? then
        if let some t := tagOfPrefix? ``FullHdr pn then
          return if tagListContains acc t then acc else acc ++ [t]
  match e with
  | .app f a =>
    let acc ← collectSpecTags f acc
    collectSpecTags a acc
  | _ => return acc

private def resolveCarveSubExpr (stxTerm : Term) (isList : Bool) :
    TermElabM (Lean.Expr × List ArrayFieldTag) := do
  if isList then
    let listTy := mkApp (mkConst ``List [.zero]) (mkConst ``ArrayFieldTag)
    let e ← Term.withSynthesize (Term.elabTerm stxTerm (some listTy))
    let e ← instantiateMVars e
    let some ts ← evalTagList? e |
      throwError "fcarve: expected concrete `List ArrayFieldTag`, got{indentExpr e}"
    return (e, ts)
  else
    let e ← Term.withSynthesize (Term.elabTerm stxTerm none)
    let e ← instantiateMVars e
    if let some ts ← evalTagList? e then
      return (e, ts)
    let eUnf ← match ← withDefault (unfoldDefinition? e) with
      | some u => pure u.headBeta
      | none => pure e
    let ts ← collectSpecTags eUnf []
    if ts.isEmpty then
      throwError "fcarve for: could not extract any `ArrayFieldTag`s from{indentExpr e}"
    return (mkTagListExpr ts, ts)

private def carveExprAtSub (e subExpr : Lean.Expr) (subList : List ArrayFieldTag) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if let some (pat, eq) ← findCarveSite? e subExpr subList then
    let patTy ← inferType pat
    let abs ← kabstract e pat
    let some (_, _, rhsPat) := (← inferType eq).eq? | return none
    let eNew := (abs.instantiate1 rhsPat).headBeta
    let pf ← mkCongrArg (Lean.Expr.lam `x patTy abs .default) eq
    return some (eNew, pf)
  -- Unfold outer `*Mem` predicate inside `(Pred) m` once if needed
  let e' := e.consumeMData
  if e'.isApp then
    let pred := e'.appFn!
    if !pred.isAppOf ``Std.ExtHashMap.sep && !pred.isAppOf ``ArrSet then
      if let some predUnf ← withDefault (unfoldDefinition? pred) then
        let eUnf := mkApp predUnf.headBeta e'.appArg!
        if let some (pat, eq) ← findCarveSite? eUnf subExpr subList then
          let patTy ← inferType pat
          let abs ← kabstract eUnf pat
          let some (_, _, rhsPat) := (← inferType eq).eq? | return none
          let eNew := (abs.instantiate1 rhsPat).headBeta
          let pfUnf ← mkCongrArg (Lean.Expr.lam `x patTy abs .default) eq
          let pf ← mkExpectedTypeHint pfUnf (← mkEq e eNew)
          return some (eNew, pf)
  return none

private def applyCarveToDecl (mvarId : MVarId) (d : LocalDecl) (ty' eq : Lean.Expr)
    (inGrind : Bool) : MetaM MVarId := do
  if inGrind then
    let pf' ← mkEqMP eq d.toExpr
    let mAssert ← mvarId.assert d.userName ty' pf'
    let (_, mIntro) ← mAssert.intro1P
    let dIntro ← mIntro.getDecl
    let lctx' := dIntro.lctx.setKind d.fvarId .implDetail
    let mClean ← mkFreshExprMVarAt lctx' dIntro.localInstances dIntro.type
      .syntheticOpaque dIntro.userName
    mIntro.assign mClean
    return mClean.mvarId!
  else
    return (← mvarId.replaceLocalDecl d.fvarId ty' eq).mvarId

private def runFcarveCore (mvarId : MVarId) (subExpr : Lean.Expr) (subList : List ArrayFieldTag)
    (hyp? : Option Ident) (inGrind : Bool) : MetaM MVarId := mvarId.withContext do
  let lctx ← getLCtx
  if let some hId := hyp? then
    let some d := lctx.findFromUserName? hId.getId |
      throwError "fcarve: unknown hypothesis `{hId.getId}`"
    let ty ← instantiateMVars d.type
    let some (ty', eq) ← carveExprAtSub ty subExpr subList |
      throwError "fcarve: no matching `ArrSet` containing `{subExpr}` in `{hId.getId}`"
    return ← applyCarveToDecl mvarId d ty' eq inGrind
  let tgt ← instantiateMVars (← mvarId.getType)
  if let some (tgt', eq) ← carveExprAtSub tgt subExpr subList then
    return ← mvarId.replaceTargetEq tgt' eq
  let decls := lctxNonImplDecls lctx
  let rec goDecls (i : Nat) : MetaM (Option MVarId) := do
    if h : i < decls.size then
      let d := decls[i]
      let ty ← instantiateMVars d.type
      if let some (ty', eq) ← carveExprAtSub ty subExpr subList then
        return some (← applyCarveToDecl mvarId d ty' eq inGrind)
      goDecls (i + 1)
    else return none
  if let some m' ← goDecls 0 then
    return m'
  throwError "fcarve: no `ArrSet` containing `{subExpr}` found in target or hypotheses"

private def findCarvePairIndices (atoms : Array Lean.Expr) (subExpr remExpr : Lean.Expr) :
    Option (Nat × Nat) :=
  let rec go (i : Nat) (iSub? iRem? : Option Nat) : Option (Nat × Nat) :=
    if h : i < atoms.size then
      let a := atoms[i]
      let (iSub?', iRem?') :=
        if a.isAppOfArity ``ArrSet 3 then
          let aTags := a.getArg! 1
          if iSub?.isNone && aTags == subExpr then (some i, iRem?)
          else if iRem?.isNone && aTags == remExpr then (iSub?, some i)
          else (iSub?, iRem?)
        else (iSub?, iRem?)
      go (i + 1) iSub?' iRem?'
    else match iSub?, iRem? with
      | some iSub, some iRem => if iSub == iRem then none else some (iSub, iRem)
      | _, _ => none
  go 0 none none

private def tagListSameSet (a b : List ArrayFieldTag) : Bool :=
  a.length == b.length && a.all (tagListContains b ·) && b.all (tagListContains a ·)

private def findCarvePairIndicesM (atoms : Array Lean.Expr) (subExpr remExpr : Lean.Expr)
    (subList remList : List ArrayFieldTag) : MetaM (Option (Nat × Nat)) := do
  if let some pair := findCarvePairIndices atoms subExpr remExpr then
    return some pair
  let mut iSub? : Option Nat := none
  let mut iRem? : Option Nat := none
  for i in [:atoms.size] do
    let a := atoms[i]!
    if a.isAppOfArity ``ArrSet 3 then
      if let some aList ← evalTagList? (a.getArg! 1) then
        if iSub?.isNone && tagListSameSet aList subList then
          iSub? := some i
        else if iRem?.isNone && tagListSameSet aList remList then
          iRem? := some i
  match iSub?, iRem? with
  | some iSub, some iRem => return if iSub == iRem then none else some (iSub, iRem)
  | _, _ => return none

private def collectOtherAtomsOrder (atoms : Array Lean.Expr) (iSub iRem : Nat) :
    Array Lean.Expr × Array Nat :=
  let rec go (idx : Nat) (others : Array Lean.Expr) (restOrd : Array Nat) :
      Array Lean.Expr × Array Nat :=
    if h : idx < atoms.size then
      if idx == iSub || idx == iRem then go (idx + 1) others restOrd
      else go (idx + 1) (others.push atoms[idx]) (restOrd.push idx)
    else (others, #[iSub, iRem] ++ restOrd)
  go 0 #[] #[]

private def mergeOneCarve (curPf asExpr subExpr remExpr : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  let dTy ← FC.withCtx do return (← instantiateMVars (← inferType curPf)).headBeta
  let some (pred, mem) ← FC.withCtx (FC.spatialView? dTy) | return none
  let sc ← FC.ensureSC (← FC.withCtx (inferType mem))
  let (atoms0, hCanon) ← FC.withCtx (sc.toCanon pred)
  let some (asList, subList) ← FC.withCtx do
      let some a ← evalTagList? asExpr | return none
      let some s ← evalTagList? subExpr | return none
      return some (a, s)
    | return none
  let remList := asList.filter (!tagListContains subList ·)
  let some (iSub, iRem) ← FC.withCtx (findCarvePairIndicesM atoms0 subExpr remExpr subList remList)
    | return none
  let subAtom := atoms0[iSub]!
  let remAtom := atoms0[iRem]!
  let subTags := subAtom.getArg! 1
  let remTags := remAtom.getArg! 1
  let hOut := subAtom.getArg! 0
  let vsOut := subAtom.getArg! 2
  let hRem := remAtom.getArg! 0
  let vsRem := remAtom.getArg! 2
  let some (vsFinal, eqMerge, hyps) ← FC.withCtx do
      let some hsub ← tryMkDecideProof (← mkSubsetProp subTags asExpr) | return none
      let some hnd_as ← tryMkDecideProof (← mkNodupProp asExpr) | return none
      let some hnd_sub ← tryMkDecideProof (← mkNodupProp subTags) | return none
      let remCanon ← mkFilterNotMem asExpr subTags
      let hRemNorm? ← if remTags == remCanon then pure none
        else do
          let some hsr ← tryMkDecideProof (← mkSubsetProp remCanon remTags) | return none
          let some hnr1 ← tryMkDecideProof (← mkNodupProp remTags) | return none
          let some hnr2 ← tryMkDecideProof (← mkNodupProp remCanon) | return none
          let fRem ← mkFilterNotMem remTags remCanon
          let some hEmpty ← tryMkDecideProof (← mkEq fRem (mkTagListExpr [])) | return none
          pure (some (mkAppN (mkConst ``arrSet_perm_eq)
            #[hRem, remTags, remCanon, vsRem, hsr, hnr1, hnr2, hEmpty]))
      let some (vsF, eqM, hyps) ←
        buildArrSetMergePf? hOut subTags vsOut hRem remCanon vsRem asExpr subList remList
          hsub hnd_as hnd_sub
        | return none
      let eqM' ← match hRemNorm? with
        | none => pure eqM
        | some hRN =>
          let hSepR ← sc.congrSep subAtom remAtom none (some hRN)
          FC.pGet (← FC.pTrans hSepR (some eqM)) (sc.mkSep subAtom remAtom)
      return some (vsF, eqM', hyps)
    | return none
  let blocked ← if hyps.isEmpty then pure #[] else FC.dischargeRuleHyps hyps
  unless blocked.isEmpty do return none
  let mergedAtom := mkApp3 (mkConst ``ArrSet) hOut asExpr vsFinal
  let (others, order) := collectOtherAtomsOrder atoms0 iSub iRem
  let pfNext ← FC.withCtx do
    let hPerm ← sc.permute atoms0 order
    let pf0 ← FC.castHeap curPf (← FC.pTrans hCanon hPerm) mem
    if others.isEmpty then
      FC.castHeap pf0 (some eqMerge) mem
    else
      let hSplit ← FC.pSymm (← sc.appendCanon #[subAtom, remAtom] others)
      let pfa ← FC.castHeap pf0 hSplit mem
      let hSep ← sc.congrSep (sc.mkSep subAtom remAtom)
        (sc.canon others) (some eqMerge) none
      let pf1 ← FC.castHeap pfa hSep mem
      let (_, hJoin) ← sc.toCanon (sc.mkSep mergedAtom (sc.canon others))
      FC.castHeap pf1 hJoin mem
  return some pfNext

private def postHeapArrSetMergeFallback (hProof : Lean.Expr)
    (carves : Array (Lean.Expr × Lean.Expr × Lean.Expr)) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr)) := do
  if carves.isEmpty then return none
  let rec goCarves (i : Nat) (curPf : Lean.Expr) (changed : Bool) :
      FC.GrindContextM (Lean.Expr × Bool) := do
    if h : i < carves.size then
      let (asExpr, subExpr, remExpr) := carves[i]
      if let some pfNext ← mergeOneCarve curPf asExpr subExpr remExpr then
        goCarves (i + 1) pfNext true
      else
        goCarves (i + 1) curPf changed
    else
      return (curPf, changed)
  let (curPf, changed) ← goCarves 0 hProof false
  if !changed then return none
  FC.withCtx do
    let pfFinal ← instantiateMVars curPf
    let ty' := (← instantiateMVars (← inferType pfFinal)).headBeta
    return some (pfFinal, ty')

private def reduceArrValsGetSide? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some (v, tagE) := unwrapArrValsGet? e | return none
  let some tag ← evalTag? tagE | return none
  let tagLit := mkConst (tagCtorName tag)
  let some (val, pf) ← reduceArrValsGet? v tagLit | return none
  try
    let pf' ← mkExpectedTypeHint pf (← mkEq e val)
    return some (val, pf')
  catch _ =>
    return none

private def dischargeArrValsEq? (a b : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  if (unwrapArrValsGet? a).isNone && (unwrapArrValsGet? b).isNone then return none
  let (a', ha?) ← match ← FC.withCtx (reduceArrValsGetSide? a) with
    | some (x, h) => pure (x, some h)
    | none => pure (a, none)
  let (b', hb?) ← match ← FC.withCtx (reduceArrValsGetSide? b) with
    | some (x, h) => pure (x, some h)
    | none => pure (b, none)
  if ha?.isNone && hb?.isNone then return none
  if a' == b' then
    return some (← FC.withCtx (FC.pGet (← FC.pTrans ha? (← FC.pSymm hb?)) a))
  let some hMid? ← FC.proveArgEq? a' b' | return none
  return some (← FC.withCtx (FC.pGet (← FC.pTrans ha? (← FC.pTrans hMid? (← FC.pSymm hb?))) a))


public def postHeapArrSetMergeFallbackImpl (hProof : Lean.Expr)
    (carves : Array (Lean.Expr × Lean.Expr × Lean.Expr)) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr)) :=
  postHeapArrSetMergeFallback hProof carves

public def extractMergedArrValsTermsImpl (ty : Lean.Expr) : Array (Name × Lean.Expr) :=
  extractMergedArrValsTerms ty

public def dischargeArrValsEqImpl (a b : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) :=
  dischargeArrValsEq? a b

public def isArrSetProtectedHead (n : Name) : Bool :=
  n == ``LeanQbe.T.Examples.Kissat.Spec.ArrSet ||
  n == ``LeanQbe.T.Examples.Kissat.Spec.ArrSet.sepL ||
  n == ``LeanQbe.T.Examples.Kissat.Spec.arrAtom

/-- Core handler shared by `fcarve` and `sym => fcarve` tactic elaborators. -/
private def runFcarveElab (mvarId : MVarId) (stxTerm : Term) (isList : Bool)
    (hyp? : Option Ident) (inGrind : Bool) : TermElabM MVarId := do
  let (subExpr, subList) ← mvarId.withContext (resolveCarveSubExpr stxTerm isList)
  runFcarveCore mvarId subExpr subList hyp? inGrind

public def evalTacFcarveListImpl (ts : Syntax.TSepArray `term ",") (h? : Option Ident) :
    TacticM Unit := do
  let listStx : Term ← `([$ts,*])
  replaceMainGoal [← runFcarveElab (← getMainGoal) listStx true h? false]

public def evalTacFcarveForImpl (spec : Term) (h? : Option Ident) : TacticM Unit := do
  replaceMainGoal [← runFcarveElab (← getMainGoal) spec false h? false]

public def evalGrindFcarveListImpl (ts : Syntax.TSepArray `term ",") (h? : Option Ident) :
    Lean.Elab.Tactic.Grind.GrindTacticM Unit := do
  let listStx : Term ← `([$ts,*])
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let m' ← runFcarveElab g.mvarId listStx true h? true
  Lean.Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := m' }]

public def evalGrindFcarveForImpl (spec : Term) (h? : Option Ident) :
    Lean.Elab.Tactic.Grind.GrindTacticM Unit := do
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let m' ← runFcarveElab g.mvarId spec false h? true
  Lean.Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := m' }]

/-! ## 6. Linear `sep_perm` Engine (13–41-Array AC Permutations & `ArrSet` Alignment) -/

private partial def collectLocalCfgEqs : MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let env ← getEnv
  let decls := lctxNonImplDecls (← getLCtx)
  let rec scan (ty pf : Lean.Expr) (depth : Nat)
      (acc : Array (Lean.Expr × Lean.Expr × Lean.Expr)) :
      MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let ty' := ty.consumeMData
    if ty'.isAppOfArity ``FullHdr.CfgEq 2 then
      return acc.push (ty'.getArg! 0, ty'.getArg! 1, pf)
    if depth > 0 then
      if let .const sName _ := ty'.getAppFn then
        if isStructure env sName && !isClass env sName then
          let ctor := getStructureCtor env sName
          if ctor.numFields ≤ 24 && (ty'.getAppArgs.any (·.isFVar)) then
            let mut cur := acc
            for j in [:ctor.numFields] do
              let projPf := Expr.proj sName j pf
              let projTy ← instantiateMVars (← inferType projPf)
              if ← isProp projTy then
                cur ← scan projTy projPf (depth - 1) cur
            return cur
    return acc
  let mut out : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in decls do
    let ty ← instantiateMVars d.type
    if !ty.hasExprMVar && (← isProp ty) then
      out ← scan ty d.toExpr 2 out
  return out

private def findLocalCfgEq? (cfgs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (h1 h2 : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if h1 == h2 then
    return some (mkApp (mkConst ``FullHdr.CfgEq.refl) h1)
  let c1 := mkApp (mkConst ``FullHdr.cfg) h1
  let c2 := mkApp (mkConst ``FullHdr.cfg) h2
  if ← withoutModifyingState (withDefault (isDefEq c1 c2)) then
    return some (← mkExpectedTypeHint (← mkEqRefl c2) (mkApp2 (mkConst ``FullHdr.CfgEq) h1 h2))
  for (a, b, pf) in cfgs do
    if a == h1 && b == h2 then return some pf
    if a == h2 && b == h1 then return some (mkApp3 (mkConst ``FullHdr.CfgEq.symm) a b pf)
  return none

private def proveHdrPtrEq? (cfgs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (p1 p2 : Lean.Expr) : MetaM (Option FC.Pf) := do
  if p1 == p2 then return some none
  if ← withoutModifyingState (withReducible (isDefEq p1 p2)) then return some none
  let r1 ← match ← FC.reduceRecordProjChainProof? p1 (unfoldLets := true) with
    | some (x, _) => pure x | none => pure p1
  let r2 ← match ← FC.reduceRecordProjChainProof? p2 (unfoldLets := true) with
    | some (x, _) => pure x | none => pure p2
  if r1 == r2 || (← withoutModifyingState (withReducible (isDefEq r1 r2))) then
    return some (some (← mkExpectedTypeHint (← mkEqRefl r1) (← mkEq p1 p2)))
  if r1.isApp && r2.isApp then
    if let (some fn1, some fn2) := (r1.getAppFn.constName?, r2.getAppFn.constName?) then
      if fn1 == fn2 then
        if let some tag := tagOfPrefix? ``FullHdr fn1 then
          let h1 := r1.appArg!
          let h2 := r2.appArg!
          if let some hc ← findLocalCfgEq? cfgs h1 h2 then
            let tE := mkConst (tagCtorName tag)
            let hp := mkApp4 (mkConst ``ArrayFieldTag.ptr_congr_hdr) h1 h2 hc tE
            let hpSym ← mkEqSymm hp
            return some (some (← mkExpectedTypeHint hpSym (← mkEq p1 p2)))
  if ← withoutModifyingState (withDefault (isDefEq p1 p2)) then
    return some none
  return none

private def proveArrSetAtomEq? (cfgs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (a b : Lean.Expr) : MetaM (Option FC.Pf) := do
  let h1 := a.getArg! 0; let as1 := a.getArg! 1; let vs1 := a.getArg! 2
  let h2 := b.getArg! 0; let as2 := b.getArg! 1; let vs2 := b.getArg! 2
  let some l1 ← evalTagList? as1 | return none
  let some l2 ← evalTagList? as2 | return none
  unless tagListSameSet l1 l2 do return none
  let some hc ← findLocalCfgEq? cfgs h1 h2 | return none
  let hPerm? : Option Lean.Expr ←
    if as1 == as2 then pure none
    else do
      let some hsub ← tryMkDecideProof (← mkSubsetProp as2 as1) | return none
      let some hnd1 ← tryMkDecideProof (← mkNodupProp as1) | return none
      let some hnd2 ← tryMkDecideProof (← mkNodupProp as2) | return none
      let remE ← mkFilterNotMem as1 as2
      let some hrem ← tryMkDecideProof (← mkEq remE (mkTagListExpr [])) | return none
      pure (some (mkAppN (mkConst ``arrSet_perm_eq) #[h1, as1, as2, vs1, hsub, hnd1, hnd2, hrem]))
  let hHdr? : Option Lean.Expr ←
    if h1 == h2 then pure none
    else pure (some (mkApp5 (mkConst ``ArrSet.congr_hdr) h1 h2 hc as2 vs1))
  let hVals? : Option Lean.Expr ←
    if vs1 == vs2 then pure none
    else if ← withoutModifyingState (withDefault (isDefEq vs1 vs2)) then pure none
    else do
      let some hv ← proveRemValsPreservedMeta? h2 as2 l2 vs1 vs2 | return none
      pure (some hv)
  return some (← FC.pTrans hPerm? (← FC.pTrans hHdr? hVals?))

private def proveSepAtomEq? (cfgs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (a b : Lean.Expr) : MetaM (Option FC.Pf) := do
  if a == b then return some none
  if ← withoutModifyingState (withReducible (isDefEq a b)) then return some none
  if a.isAppOfArity ``ArrSet 3 && b.isAppOfArity ``ArrSet 3 then
    if let some pf ← proveArrSetAtomEq? cfgs a b then return some pf
  if a.isAppOfArity ``LeanQbe.T.array 3 && b.isAppOfArity ``LeanQbe.T.array 3 then
    if ← withoutModifyingState (withReducible (isDefEq (a.getArg! 0) (b.getArg! 0))) then
      if let some hp ← proveHdrPtrEq? cfgs (a.getArg! 1) (b.getArg! 1) then
        let v1 := a.getArg! 2; let v2 := b.getArg! 2
        let hv? ←
          if v1 == v2 || (← withoutModifyingState (withDefault (isDefEq v1 v2))) then
            pure (some none)
          else match ← findLocalEqPf? eqs v1 v2 with
            | some p => pure (some (some p)) | none => pure none
        if let some hv := hv? then
          let f0 := mkApp (mkConst ``LeanQbe.T.array) (a.getArg! 0)
          let hFn : FC.Pf ← match hp with
            | none => pure none
            | some h => pure (some (← mkCongrArg f0 h))
          let hFull : FC.Pf ← match hFn, hv with
            | none, none => pure none
            | some hf, none => pure (some (← mkCongrFun hf v1))
            | none, some h => pure (some (← mkCongrArg (mkApp f0 (a.getArg! 1)) h))
            | some hf, some h => pure (some (← mkCongr hf h))
          return some hFull
  if a.isAppOfArity ``LeanQbe.T.array64 2 && b.isAppOfArity ``LeanQbe.T.array64 2 then
    if let some hp ← proveHdrPtrEq? cfgs (a.getArg! 0) (b.getArg! 0) then
      let v1 := a.getArg! 1; let v2 := b.getArg! 1
      let hv? ←
        if v1 == v2 || (← withoutModifyingState (withDefault (isDefEq v1 v2))) then pure (some none)
        else match ← findLocalEqPf? eqs v1 v2 with
          | some p => pure (some (some p)) | none => pure none
      if let some hv := hv? then
        let f0 := mkConst ``LeanQbe.T.array64
        let hFn : FC.Pf ← match hp with
          | none => pure none
          | some h => pure (some (← mkCongrArg f0 h))
        let hFull : FC.Pf ← match hFn, hv with
          | none, none => pure none
          | some hf, none => pure (some (← mkCongrFun hf v1))
          | none, some h => pure (some (← mkCongrArg (mkApp f0 (a.getArg! 0)) h))
          | some hf, some h => pure (some (← mkCongr hf h))
        return some hFull
  if let some hEq ← findLocalEqPf? eqs a b then
    return some (some hEq)
  if ← withoutModifyingState (withDefault (isDefEq a b)) then
    return some none
  return none

private def isPrimitiveSpatialHead (n : Name) : Bool :=
  n == ``Std.ExtHashMap.sep || n == ``Std.ExtHashMap.emp ||
  n == ``ArrSet || n == ``arrAtom || n == ``Eq ||
  n == ``LeanQbe.T.array || n == ``LeanQbe.T.array64 ||
  n == ``LeanQbe.T.bytes || n == ``LeanQbe.T.cell64 ||
  n == `LeanQbe.T.cell || n == `LeanQbe.T.cell32 || n == `LeanQbe.T.cell8

private partial def expandSpatialExpr (sc : FC.SepCtx) (e : Lean.Expr)
    (extraDefs : Array Name) (autoWrap : Bool) (fuel : Nat := 16) : MetaM Lean.Expr := do
  if fuel == 0 then return e
  let e ← instantiateMVars e
  let e := e.consumeMData
  if sc.isEmp e then return e
  if let some (p, q) := sc.isSep? e then
    let p' ← expandSpatialExpr sc p extraDefs autoWrap (fuel - 1)
    let q' ← expandSpatialExpr sc q extraDefs autoWrap (fuel - 1)
    return sc.mkSep p' q'
  if e.isFVar then
    if let some v ← e.fvarId!.getValue? then
      return ← expandSpatialExpr sc v extraDefs autoWrap (fuel - 1)
    return e
  if let some cn := e.getAppFn.constName? then
    let wantUnfold := extraDefs.contains cn || (autoWrap && !isPrimitiveSpatialHead cn)
    if wantUnfold then
      if let some u ← withDefault (unfoldDefinition? e) then
        let u := u.headBeta
        if extraDefs.contains cn || sc.isEmp u || (sc.isSep? u).isSome ||
            u.isAppOfArity ``ArrSet 3 then
          return ← expandSpatialExpr sc u extraDefs autoWrap (fuel - 1)
  return e

private def extractTagFromArrayAtom? (atom : Lean.Expr) : MetaM (Option ArrayFieldTag) := do
  let addr? :=
    if atom.isAppOfArity ``LeanQbe.T.array64 2 then some (atom.getArg! 0)
    else if atom.isAppOfArity ``LeanQbe.T.array 3 then some (atom.getArg! 1)
    else none
  let some addr := addr? | return none
  let addrR ← match ← FC.reduceRecordProjChainProof? addr (unfoldLets := true) with
    | some (a', _) => pure a' | none => pure addr
  if addrR.isApp then
    if let some pn := addrR.getAppFn.constName? then
      if let some tag := tagOfPrefix? ``FullHdr pn then
        return some tag
  if addrR.isAppOfArity ``ArrayFieldTag.ptr 2 then
    return ← evalTag? (addrR.getArg! 1)
  return none

private partial def alignArrSetsSide (sc : FC.SepCtx) (atoms : Array Lean.Expr) (hPf : FC.Pf)
    (otherAtoms : Array Lean.Expr) (fuel : Nat := 16) :
    MetaM (Array Lean.Expr × FC.Pf) := do
  if fuel == 0 then return (atoms, hPf)
  -- Collect concrete ArrSet tag lists & single-array tags on the other side
  let mut otherSets : Array (Lean.Expr × List ArrayFieldTag) := #[]
  let mut otherTags : Array ArrayFieldTag := #[]
  for o in otherAtoms do
    if o.isAppOfArity ``ArrSet 3 then
      if let some ts ← evalTagList? (o.getArg! 1) then
        otherSets := otherSets.push (o.getArg! 1, ts)
    else if let some t ← extractTagFromArrayAtom? o then
      otherTags := otherTags.push t
  let mut changed := false
  let mut newAtoms : Array Lean.Expr := #[]
  let mut atomPfs : Array FC.Pf := #[]
  for a in atoms do
    if !changed && a.isAppOfArity ``ArrSet 3 then
      let h := a.getArg! 0; let asE := a.getArg! 1; let vs := a.getArg! 2
      if let some asList ← evalTagList? asE then
        if asList.isEmpty then
          let eqNil := mkApp2 (mkConst ``ArrSet.nil) h vs
          let eqNil' ← if asE == mkTagListExpr [] then pure eqNil
            else do
              let some hEqL ← tryMkDecideProof (← mkEq asE (mkTagListExpr [])) | pure eqNil
              let fn ← mkLam1 `l (← inferType asE) fun l => pure (mkApp3 (mkConst ``ArrSet) h l vs)
              mkEqTrans (← mkCongrArg fn hEqL) eqNil
          newAtoms := newAtoms.push sc.empE
          atomPfs := atomPfs.push (some eqNil')
          changed := true
          continue
        let hasExact := otherSets.any fun (_, ts) => tagListSameSet ts asList
        if !hasExact then
          -- 1. Try carving a strict subset ArrSet present on the other side
          let mut carved := false
          for (subE, subList) in otherSets do
            if !subList.isEmpty && subList.length < asList.length &&
                subList.all (tagListContains asList ·) then
              if let some hsub ← tryMkDecideProof (← mkSubsetProp subE asE) then
                if let some hndA ← tryMkDecideProof (← mkNodupProp asE) then
                  if let some hndS ← tryMkDecideProof (← mkNodupProp subE) then
                    let eq := mkAppN (mkConst ``ArrSet.carve)
                      #[h, asE, vs, subE, hsub, hndA, hndS]
                    let some (_, _, rhs) := (← inferType eq).eq? | pure ()
                    newAtoms := newAtoms.push rhs
                    atomPfs := atomPfs.push (some eq)
                    carved := true
                    changed := true
                    break
          if carved then continue
          -- 2. Try extracting a single array tag present on the other side
          let mut extracted := false
          for t in otherTags do
            if tagListContains asList t then
              let tE := mkConst (tagCtorName t)
              let is64 := tagEq t .score || tagEq t .sim_sig
              if let some ha ← tryMkDecideProof (← mkMemProp tE asE) then
                if let some hndA ← tryMkDecideProof (← mkNodupProp asE) then
                  let (_, hUnf) := mkArrAtomToArrayPf h vs t is64
                  let eq ← mkAppM ``arrSet_extract_congr #[ha, hndA, hUnf]
                  let some (_, _, rhs) := (← inferType eq).eq? | pure ()
                  newAtoms := newAtoms.push rhs
                  atomPfs := atomPfs.push (some eq)
                  extracted := true
                  changed := true
                  break
          if extracted then continue
    newAtoms := newAtoms.push a
    atomPfs := atomPfs.push none
  if !changed then return (atoms, hPf)
  let hStep ← sc.atomsCongr atoms newAtoms atomPfs
  let (flatAtoms, hFlat) ← sc.toCanon (sc.canon newAtoms)
  let hTot ← FC.pTrans hPf (← FC.pTrans hStep hFlat)
  alignArrSetsSide sc flatAtoms hTot otherAtoms (fuel - 1)

private def matchAtomsBipartite (cfgs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (lhsAtoms rhsAtoms : Array Lean.Expr) :
    MetaM (Option (Array Nat × Array FC.Pf)) := do
  if lhsAtoms.size != rhsAtoms.size then return none
  let n := lhsAtoms.size
  let mut used := Array.replicate n false
  let mut order := Array.replicate n 0
  let mut pfs : Array FC.Pf := Array.replicate n none
  let mut matched := Array.replicate n false
  -- Pass 1: exact syntactic equality O(1)
  for j in [:n] do
    let r := rhsAtoms[j]!
    for i in [:n] do
      if !used[i]! && lhsAtoms[i]! == r then
        used := used.set! i true
        order := order.set! j i
        pfs := pfs.set! j none
        matched := matched.set! j true
        break
  -- Pass 2: semantic / ArrSet / CfgEq / local-eq matching
  for j in [:n] do
    if !matched[j]! then
      let r := rhsAtoms[j]!
      let mut ok := false
      for i in [:n] do
        if !used[i]! then
          if let some pf ← proveSepAtomEq? cfgs eqs lhsAtoms[i]! r then
            used := used.set! i true
            order := order.set! j i
            pfs := pfs.set! j pf
            matched := matched.set! j true
            ok := true
            break
      unless ok do return none
  return some (order, pfs)

private def proveSepPermAttempt? (sc : FC.SepCtx)
    (cfgs eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr))
    (lhs0 rhs0 : Lean.Expr) (unfoldDefs : Array Name) (autoWrap : Bool) :
    MetaM (Option Lean.Expr) := do
  let lhs ← expandSpatialExpr sc lhs0 unfoldDefs autoWrap
  let rhs ← expandSpatialExpr sc rhs0 unfoldDefs autoWrap
  let (lAtoms0, hL0) ← sc.toCanon lhs
  let (rAtoms0, hR0) ← sc.toCanon rhs
  let (lAtoms, hL) ← alignArrSetsSide sc lAtoms0 hL0 rAtoms0
  let (rAtoms, hR) ← alignArrSetsSide sc rAtoms0 hR0 lAtoms
  let some (order, atomPfs) ← matchAtomsBipartite cfgs eqs lAtoms rAtoms | return none
  let hPerm ← sc.permute lAtoms order
  let permLhs := order.map fun i => lAtoms[i]!
  let hCongr ← sc.atomsCongr permLhs rAtoms atomPfs
  let hCore ← FC.pTrans hL (← FC.pTrans hPerm (← FC.pTrans hCongr (← FC.pSymm hR)))
  let pf ← FC.pGet hCore lhs
  try
    let pfHint ← mkExpectedTypeHint pf (← mkEq lhs0 rhs0)
    return some pfHint
  catch _ =>
    return none

private def proveSepPermEq? (lhs rhs : Lean.Expr) (unfoldDefs : Array Name := #[]) :
    MetaM (Option Lean.Expr) := do
  let predTy ← whnf (← inferType lhs)
  let .forallE _ memTy (.sort .zero) _ := predTy | return none
  let sc ← FC.mkSepCtx memTy
  let cfgs ← collectLocalCfgEqs
  let decls := lctxNonImplDecls (← getLCtx)
  let mut eqs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in decls do
    let ty ← instantiateMVars d.type
    if !ty.hasExprMVar then
      if let some (_, l, r) := ty.eq? then
        eqs := eqs.push (l, r, d.toExpr)
  if let some pf ← proveSepPermAttempt? sc cfgs eqs lhs rhs unfoldDefs false then
    return some pf
  proveSepPermAttempt? sc cfgs eqs lhs rhs unfoldDefs true

private def runSepPermCore (mvarId : MVarId) (unfoldDefs : Array Name)
    (usingTerm? : Option Term) : TermElabM Unit := do
  let (_, g) ← mvarId.intros
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let tgtClean := tgt.consumeMData
    if let some uStx := usingTerm? then
      let uPf ← Term.withSynthesize (Term.elabTerm uStx none)
      let uTy ← instantiateMVars (← inferType uPf)
      let some (pSrc, mSrc) ← FC.spatialView? uTy
        | throwError "sep_perm: `using` term is not a heap predicate application:{indentExpr uTy}"
      let some (pTgt, mTgt) ← FC.spatialView? tgtClean
        | throwError "sep_perm: goal is not a heap predicate application:{indentExpr tgtClean}"
      unless mSrc == mTgt || (← isDefEq mSrc mTgt) do
        throwError "sep_perm: heap mismatch between `{mSrc}` and `{mTgt}`"
      let some hEq ← proveSepPermEq? pSrc pTgt unfoldDefs
        | throwError "sep_perm: could not align spatial predicates"
      let pf ← mkAppM ``sep_mp_of_eq #[hEq, uPf]
      g.assign pf
      return
    if let some (_, lhs, rhs) := tgtClean.eq? then
      let some hEq ← proveSepPermEq? lhs rhs unfoldDefs
        | throwError "sep_perm: could not align spatial equality"
      g.assign hEq
      return
    if tgtClean.isAppOfArity ``Iff 2 then
      let lApp := tgtClean.getArg! 0
      let rApp := tgtClean.getArg! 1
      if let (some (pL, mL), some (pR, mR)) := (← FC.spatialView? lApp, ← FC.spatialView? rApp) then
        if mL == mR || (← isDefEq mL mR) then
          if let some hEq ← proveSepPermEq? pL pR unfoldDefs then
            let pf ← mkAppOptM ``sep_iff_of_eq #[none, none, none, some mL, some hEq]
            g.assign pf
            return
      throwError "sep_perm: could not align spatial `↔` goal"
    if let some (pTgt, mTgt) ← FC.spatialView? tgtClean then
      let decls := lctxNonImplDecls (← getLCtx)
      for d in decls.reverse do
        let dTy ← instantiateMVars d.type
        if let some (pSrc, mSrc) ← FC.spatialView? dTy then
          if mSrc == mTgt || (← withoutModifyingState (isDefEq mSrc mTgt)) then
            if let some hEq ← proveSepPermEq? pSrc pTgt unfoldDefs then
              let pf ← mkAppM ``sep_mp_of_eq #[hEq, d.toExpr]
              g.assign pf
              return
      throwError "sep_perm: no matching spatial hypothesis for heap `{mTgt}`"
    throwError "sep_perm: unsupported goal shape:{indentExpr tgtClean}"

private def resolveUnfoldDefs (ids? : Option (Syntax.TSepArray `ident ",")) :
    TermElabM (Array Name) := do
  let some ids := ids? | return #[]
  let mut out : Array Name := #[]
  for id in ids.getElems do
    out := out.push (← realizeGlobalConstNoOverload id)
  return out

public def evalTacSepPermImpl (ids? : Option (Syntax.TSepArray `ident ","))
    (usingTerm? : Option Term) : TacticM Unit := do
  let g ← getMainGoal
  let defs ← g.withContext (resolveUnfoldDefs ids?)
  runSepPermCore g defs usingTerm?
  replaceMainGoal []

public def evalGrindSepPermImpl (ids? : Option (Syntax.TSepArray `ident ","))
    (usingTerm? : Option Term) : Lean.Elab.Tactic.Grind.GrindTacticM Unit := do
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let defs ← g.mvarId.withContext (resolveUnfoldDefs ids?)
  runSepPermCore g.mvarId defs usingTerm?
  Lean.Elab.Tactic.Grind.replaceMainGoal []

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

namespace LeanQbe.T.Examples.Kissat.Spec

meta section

open Lean Meta Elab Command

private def mkListTyExpr (α : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List [.zero]) α

/-- Build `arrSetLens`, `arrSet_eq_wsAt`, `wsAt_eq_arrSet`, and `arrSetLens_congr_hdr`
directly in `MetaM` without syntax quotations to minimize exported `Lean.IR` bloat. -/
public def addArrSetLensDeclsImpl (ns : Name) : MetaM Unit := do
  let env ← getEnv
  let nLens := mkPrivateName env (ns ++ `arrSetLens)
  let nEqWs := mkPrivateName env (ns ++ `arrSet_eq_wsAt)
  let nWsEq := mkPrivateName env (ns ++ `wsAt_eq_arrSet)
  let nCongr := mkPrivateName env (ns ++ `arrSetLens_congr_hdr)
  let lvl2 : Level := .succ .one
  let fullHdr := mkConst ``FullHdr
  let tagTy := mkConst ``ArrayFieldTag
  let arrVals := mkConst ``ArrVals
  let listTag := mkListTyExpr tagTy
  let listTy := mkConst ``List [.zero]
  let listVal (e : Lean.Expr) :=
    mkApp listTy (mkApp (mkConst ``LeanQbe.T.Val) (mkApp (mkConst ``ArrayFieldTag.elemTy) e))
  let mem64 := mkApp (mkConst ``Mem) (mkNatLit 64)
  let predTy := Lean.Expr.forallE `m mem64 (Lean.Expr.sort .zero) .default
  let listPred := mkListTyExpr predTy
  let lensTy := mkApp2 (mkConst `LeanQbe.T.FC.Ext.SetLens [.zero, .zero, .zero]) tagTy arrVals
  let lensCtor := mkConst `LeanQbe.T.FC.Ext.SetLens.mk [.zero, .zero, .zero]
  let toSL := mkConst `LeanQbe.T.FC.Ext.SetLens.toStateLens [.zero, .zero, .zero]
  let wsAt := mkConst `LeanQbe.T.FC.Ext.Ws.At [.zero, .zero]
  let wsSepL := mkConst `LeanQbe.T.FC.Ext.Ws.sepL
  let nodupFn := mkConst ``List.Nodup [.zero]
  let lensVal := Lean.Expr.lam `a tagTy (listVal (.bvar 0)) .default
  let getFn := mkConst ``ArrVals.get
  let setFn := mkConst ``ArrVals.set
  let selfPf := mkConst ``ArrVals.get_set_self_get
  let nePf :=
    Lean.Expr.lam `vs arrVals
      (Lean.Expr.lam `a tagTy
        (Lean.Expr.lam `b tagTy
          (Lean.Expr.lam `v (listVal (.bvar 1))
            (Lean.Expr.lam `hne (mkApp3 (mkConst ``Ne [.one]) tagTy (.bvar 1) (.bvar 2))
              (mkApp5 (mkConst ``ArrVals.get_set_ne_get)
                (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 0) (.bvar 1))
              .default)
            .default)
          .default)
        .default)
      .default
  let mkLensBody (as hnd predE : Lean.Expr) :=
    mkAppN lensCtor #[tagTy, arrVals, as, hnd, lensVal, getFn, setFn, predE, selfPf, nePf]
  let lensType :=
    Lean.Expr.forallE `h fullHdr
      (Lean.Expr.forallE `as listTag
        (Lean.Expr.forallE `hnd (mkApp2 nodupFn tagTy (.bvar 0)) lensTy .default)
        .default)
      .default
  let lensValExpr :=
    Lean.Expr.lam `h fullHdr
      (Lean.Expr.lam `as listTag
        (Lean.Expr.lam `hnd (mkApp2 nodupFn tagTy (.bvar 0))
          (mkLensBody (.bvar 1) (.bvar 0) (mkApp (mkConst ``ArrSet.pred) (.bvar 2)))
          .default)
        .default)
      .default
  addAndCompile (.defnDecl {
    name := nLens, levelParams := [], type := lensType, value := lensValExpr,
    hints := .abbrev, safety := .safe
  })
  setReducibleAttribute nLens
  let hnilPf :=
    mkApp2 (mkConst ``Eq.refl [.one]) predTy
      (mkApp wsSepL (mkApp (mkConst ``List.nil [.zero]) predTy))
  let hconsPf :=
    Lean.Expr.lam `p predTy
      (Lean.Expr.lam `ps listPred
        (mkApp2 (mkConst ``Eq.refl [.one]) predTy
          (mkApp wsSepL (mkApp3 (mkConst ``List.cons [.zero]) predTy (.bvar 1) (.bvar 0))))
        .default)
      .default
  let mkBridgeTy (mkEqBody : Lean.Expr → Lean.Expr → Lean.Expr) :=
    Lean.Expr.forallE `h fullHdr
      (Lean.Expr.forallE `as listTag
        (Lean.Expr.forallE `hnd (mkApp2 nodupFn tagTy (.bvar 0))
          (Lean.Expr.forallE `vs arrVals
            (let arrE := mkApp3 (mkConst ``ArrSet) (.bvar 3) (.bvar 2) (.bvar 0)
             let sl :=
               mkApp3 toSL tagTy arrVals (mkApp3 (mkConst nLens) (.bvar 3) (.bvar 2) (.bvar 1))
             let wsE := mkApp4 wsAt tagTy arrVals sl (.bvar 0)
             mkEqBody arrE wsE)
            .default)
          .default)
        .default)
      .default
  let mkBridgeLam (body : Lean.Expr) :=
    Lean.Expr.lam `h fullHdr
      (Lean.Expr.lam `as listTag
        (Lean.Expr.lam `hnd (mkApp2 nodupFn tagTy (.bvar 0))
          (Lean.Expr.lam `vs arrVals body .default)
          .default)
        .default)
      .default
  let eqWsVal :=
    mkBridgeLam
      (mkApp6 (mkConst ``ArrSet.sepL_pred_eq) wsSepL hnilPf hconsPf (.bvar 3) (.bvar 2) (.bvar 0))
  addDecl (.thmDecl {
    name := nEqWs, levelParams := [],
    type := mkBridgeTy (fun arrE wsE => mkApp3 (mkConst ``Eq [.one]) predTy arrE wsE),
    value := eqWsVal
  })
  let wsEqVal :=
    mkBridgeLam
      (let arrE := mkApp3 (mkConst ``ArrSet) (.bvar 3) (.bvar 2) (.bvar 0)
       let sl :=
         mkApp3 toSL tagTy arrVals (mkApp3 (mkConst nLens) (.bvar 3) (.bvar 2) (.bvar 1))
       let wsE := mkApp4 wsAt tagTy arrVals sl (.bvar 0)
       mkApp4 (mkConst ``Eq.symm [.one]) predTy arrE wsE
         (mkApp4 (mkConst nEqWs) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))
  addDecl (.thmDecl {
    name := nWsEq, levelParams := [],
    type := mkBridgeTy (fun arrE wsE => mkApp3 (mkConst ``Eq [.one]) predTy wsE arrE),
    value := wsEqVal
  })
  let arrPredTy :=
    Lean.Expr.forallE `a tagTy (Lean.Expr.forallE `xs (listVal (.bvar 0)) predTy .default) .default
  let congrType :=
    Lean.Expr.forallE `h fullHdr
      (Lean.Expr.forallE `h' fullHdr
        (Lean.Expr.forallE `hc (mkApp2 (mkConst ``FullHdr.CfgEq) (.bvar 1) (.bvar 0))
          (Lean.Expr.forallE `as listTag
            (Lean.Expr.forallE `hnd (mkApp2 nodupFn tagTy (.bvar 0))
              (mkApp3 (mkConst ``Eq [lvl2]) lensTy
                (mkApp3 (mkConst nLens) (.bvar 3) (.bvar 1) (.bvar 0))
                (mkApp3 (mkConst nLens) (.bvar 4) (.bvar 1) (.bvar 0)))
              .default)
            .default)
          .default)
        .implicit)
      .implicit
  let congrVal :=
    Lean.Expr.lam `h fullHdr
      (Lean.Expr.lam `h' fullHdr
        (Lean.Expr.lam `hc (mkApp2 (mkConst ``FullHdr.CfgEq) (.bvar 1) (.bvar 0))
          (Lean.Expr.lam `as listTag
            (Lean.Expr.lam `hnd (mkApp2 nodupFn tagTy (.bvar 0))
              (let fn :=
                 Lean.Expr.lam `p arrPredTy (mkLensBody (.bvar 2) (.bvar 1) (.bvar 0)) .default
               let hp := mkApp3 (mkConst ``ArrSet.pred_congr_hdr) (.bvar 4) (.bvar 3) (.bvar 2)
               mkApp6 (mkConst ``congrArg [.one, lvl2]) arrPredTy lensTy
                 (mkApp (mkConst ``ArrSet.pred) (.bvar 3))
                 (mkApp (mkConst ``ArrSet.pred) (.bvar 4))
                 fn hp)
              .default)
            .default)
          .default)
        .implicit)
      .implicit
  addDecl (.thmDecl { name := nCongr, levelParams := [], type := congrType, value := congrVal })

end

end LeanQbe.T.Examples.Kissat.Spec
