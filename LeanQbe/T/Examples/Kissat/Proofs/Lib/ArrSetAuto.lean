/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import Lean.Elab.Command
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Examples.Kissat.Spec.ArrSet
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Kissat `ArrSet` Auto-Carving & `fcarve` Tactic (`Proofs.Lib.ArrSetAuto`)

Lazy goal-driven `framecalc` automation and explicit carving tactics for `Spec.ArrSet`:
1. `@[scoped framecalc]` core array-set equations (`ArrSet.nil`, `ArrSet.cons`, `arrAtom_eq_array`)
   under `namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto`.
2. `@[frameproc LeanQbe.T.Examples.Kissat.Spec.ArrSet] arrSetCarveProc`: goal-driven subset
   carving (`ArrSet.carve` / `ArrSet.extract_filter`), `FullHdr.CfgEq` header transport
   (`ArrSet.congr_hdr`), `ArrVals` value congruence (`ArrSet.congr_vals` /
   `ArrSet.set_of_not_mem`), and `ArrSet.merge` repack fold closures. Never eagerly explodes `41`
   array atoms.
3. `fcarve` tactic (`by` and `sym =>` modes):
   - `fcarve [tag₁, ..., tagₖ] (at hyp)?`
   - `fcarve for tgtSpec (at hyp)?`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

section Theorems

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Scoped `@[framecalc]` Equations & Congruence Helpers -/

attribute [scoped framecalc]
  LeanQbe.T.Examples.Kissat.Spec.ArrSet.nil
  LeanQbe.T.Examples.Kissat.Spec.ArrSet.cons
  LeanQbe.T.Examples.Kissat.Spec.arrAtom_eq_array

public theorem arrSet_congr_vals_nil (h : FullHdr) (vs vs' : ArrVals) :
    ArrSet h [] vs = ArrSet h [] vs' := rfl

public theorem arrSet_congr_vals_cons (h : FullHdr) (a : ArrayFieldTag)
    (as : List ArrayFieldTag) (vs vs' : ArrVals)
    (ha : ArrVals.get vs a = ArrVals.get vs' a) (has : ArrSet h as vs = ArrSet h as vs') :
    ArrSet h (a :: as) vs = ArrSet h (a :: as) vs' := by
  rw [ArrSet.cons, ArrSet.cons, arrAtom_congr_vals ha.symm, has]

public theorem arrSet_carve_empty_rem {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hrem : as.filter (· ∉ sub) = [])
    (hCon : ArrSet h sub vs = ArrSet h' sub vs') :
    ArrSet h as vs = ArrSet h' sub vs' := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub, hrem, ArrSet.nil, sep_emp, hCon]

public theorem arrSet_carve_congr_left {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hL : ArrSet h sub vs = ArrSet h' sub vs') :
    ArrSet h as vs = (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) := by
  rw [ArrSet.carve sub hsub hnd_as hnd_sub, hL]

public theorem arrSet_merge_congr {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hRem : ArrSet h (as.filter (· ∉ sub)) vs = ArrSet h' (as.filter (· ∉ sub)) vs') :
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h' as vs' := by
  rw [hRem, ArrSet.merge sub hsub hnd_as hnd_sub]

public theorem arrSet_merge_congr_both {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' vsMerged : ArrVals}
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup)
    (hIn : ArrSet h' sub vs' = ArrSet h' sub vsMerged)
    (hOut : ArrSet h (as.filter (· ∉ sub)) vs =
      ArrSet h' (as.filter (· ∉ sub)) vsMerged) :
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) =
      ArrSet h' as vsMerged := by
  rw [hIn, hOut, ArrSet.merge sub hsub hnd_as hnd_sub]

public theorem arrSet_merge_ofFn {h h' : FullHdr} {as sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hc : h.CfgEq h')
    (hsub : sub ⊆ as) (hnd_as : as.Nodup) (hnd_sub : sub.Nodup) :
    let vsMerged := ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a
    (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs) = ArrSet h' as vsMerged := by
  intro vsMerged
  have hIn : ArrSet h' sub vs' = ArrSet h' sub vsMerged :=
    ArrSet.congr_vals fun a ha => by simp [vsMerged, ha]
  have hOut : ArrSet h (as.filter (· ∉ sub)) vs =
      ArrSet h' (as.filter (· ∉ sub)) vsMerged := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun a ha => by
      have hnin : a ∉ sub := by
        simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp ha).2
      simp [vsMerged, hnin]
  exact arrSet_merge_congr_both hsub hnd_as hnd_sub hIn hOut

public theorem arrSet_extract_congr {h : FullHdr} {as : List ArrayFieldTag}
    {vs : ArrVals} {a : ArrayFieldTag} {atom : Mem 64 → Prop}
    (ha : a ∈ as) (hnd : as.Nodup) (hat : arrAtom h a vs = atom) :
    ArrSet h as vs = (atom ⋆ ArrSet h (as.filter (· ≠ a)) vs) := by
  rw [ArrSet.extract_filter ha hnd, hat]

public theorem arrSet_insert_filter_congr {h h' : FullHdr} {as : List ArrayFieldTag}
    {vs vs' : ArrVals} {a : ArrayFieldTag} {atom : Mem 64 → Prop}
    (ha : a ∈ as) (hnd : as.Nodup) (hat : atom = arrAtom h' a vs')
    (hRem : ArrSet h (as.filter (· ≠ a)) vs = ArrSet h' (as.filter (· ≠ a)) vs') :
    (atom ⋆ ArrSet h (as.filter (· ≠ a)) vs) = ArrSet h' as vs' := by
  rw [hat, hRem, ← ArrSet.extract_filter ha hnd]

/-! ## 2. Tag Reflection & Kernel Decision Helpers -/

end Theorems

meta section

open Lean Meta Elab Tactic
open LeanQbe.T.Examples.Kissat.Spec

private def tagShortName : ArrayFieldTag → String
  | .values => "values"
  | .lit_mark => "lit_mark"
  | .mark => "mark"
  | .flags => "flags"
  | .level => "level"
  | .reason => "reason"
  | .trail => "trail"
  | .trail_pos => "trail_pos"
  | .tmp_lits => "tmp_lits"
  | .min_clr => "min_clr"
  | .frame_trail => "frame_trail"
  | .frame_dec => "frame_dec"
  | .watch_vec => "watch_vec"
  | .repr => "repr"
  | .min_stk => "min_stk"
  | .arena => "arena"
  | .watch_stk => "watch_stk"
  | .walk_vals => "walk_vals"
  | .phases => "phases"
  | .phases_target => "phases_target"
  | .phases_best => "phases_best"
  | .walk_best => "walk_best"
  | .heap => "heap"
  | .pos => "pos"
  | .shrink_stk => "shrink_stk"
  | .q_prev => "q_prev"
  | .q_next => "q_next"
  | .q_stamp => "q_stamp"
  | .wsort => "wsort"
  | .work_stk1 => "work_stk1"
  | .work_stk2 => "work_stk2"
  | .tarjan_mark => "tarjan_mark"
  | .tarjan_reach => "tarjan_reach"
  | .score => "score"
  | .sim_sig => "sim_sig"
  | .glue_used => "glue_used"
  | .last_learned => "last_learned"
  | .delayed => "delayed"
  | .red_refs => "red_refs"
  | .extend_stk => "extend_stk"
  | .scratch_buf => "scratch_buf"

private def tagCtorName (t : ArrayFieldTag) : Name :=
  ``ArrayFieldTag ++ Name.mkSimple (tagShortName t)

private def tagHdrProjName (t : ArrayFieldTag) : Name :=
  ``FullHdr ++ Name.mkSimple (tagShortName t)

private def tagValsProjName (t : ArrayFieldTag) : Name :=
  ``ArrVals ++ Name.mkSimple (tagShortName t)

private def tagEq (a b : ArrayFieldTag) : Bool :=
  tagShortName a == tagShortName b

private def tagListContains (xs : List ArrayFieldTag) (t : ArrayFieldTag) : Bool :=
  xs.any (tagEq · t)

private def tagElemTyExpr : ArrayFieldTag → Lean.Expr
  | .values | .lit_mark | .mark
  | .walk_vals | .phases | .phases_target | .phases_best | .walk_best =>
    mkConst ``LeanQbe.T.i8
  | .score | .sim_sig => mkConst ``LeanQbe.T.i64
  | _ => mkConst ``LeanQbe.T.i32

private def allTagsList : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .min_clr, .frame_trail, .frame_dec, .watch_vec, .repr, .min_stk, .arena, .watch_stk,
   .walk_vals, .phases, .phases_target, .phases_best, .walk_best, .heap, .pos, .shrink_stk,
   .q_prev, .q_next, .q_stamp, .wsort, .work_stk1, .work_stk2, .tarjan_mark, .tarjan_reach,
   .score, .sim_sig, .glue_used, .last_learned, .delayed, .red_refs, .extend_stk, .scratch_buf]

private def ctorToTagMap : Std.HashMap Name ArrayFieldTag :=
  allTagsList.foldl (fun m t => m.insert (tagCtorName t) t) {}

private def hdrProjToTagMap : Std.HashMap Name ArrayFieldTag :=
  allTagsList.foldl (fun m t => m.insert (tagHdrProjName t) t) {}

private initialize tagListCacheRef : IO.Ref (Std.HashMap Lean.Expr (Option (List ArrayFieldTag))) ←
  IO.mkRef {}

initialize FC.registerAddrCacheClearer (tagListCacheRef.set {})

private def evalTag? (e : Lean.Expr) : MetaM (Option ArrayFieldTag) := do
  let e ← whnf e
  let some cn := e.getAppFn.constName? | return none
  return ctorToTagMap[cn]?

private partial def evalTagList? (e0 : Lean.Expr) : MetaM (Option (List ArrayFieldTag)) := do
  let e ← instantiateMVars e0
  if e.hasFVar || e.hasExprMVar then return none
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

private def mkFilterNotMem (as sub : Lean.Expr) : MetaM Lean.Expr := do
  let tagTy := mkConst ``ArrayFieldTag
  withLocalDeclD `x tagTy fun x => do
    let memP ← mkMemProp x sub
    let predBody ← mkAppM ``Not #[memP]
    let decInst ← synthInstance (← mkAppM ``Decidable #[predBody])
    let decPredBody ← mkAppOptM ``decide #[predBody, some decInst]
    let pred ← mkLambdaFVars #[x] decPredBody
    mkAppM ``List.filter #[pred, as]

private def mkFilterNe (as a : Lean.Expr) : MetaM Lean.Expr := do
  let tagTy := mkConst ``ArrayFieldTag
  withLocalDeclD `x tagTy fun x => do
    let neP ← mkAppM ``Ne #[x, a]
    let decInst ← synthInstance (← mkAppM ``Decidable #[neP])
    let decNe ← mkAppOptM ``decide #[neP, some decInst]
    let pred ← mkLambdaFVars #[x] decNe
    mkAppM ``List.filter #[pred, as]

/-! ## 3. Header & `ArrVals` Congruence Proofs -/

private def dischargeCfgEq? (h h' : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  if h == h' then
    return some (← FC.withCtx (mkAppM ``FullHdr.CfgEq.refl #[h]))
  FC.discharge? (mkApp2 (mkConst ``FullHdr.CfgEq) h h')

/-- Reduce `ArrVals.get v tag` (for concrete `tag`) to a field projection or update-normalized
list expression, returning `(val, eq : ArrVals.get v tag = val)`. -/
private partial def reduceArrValsSetToCtor (v0 : Lean.Expr) (fuel : Nat := 16) :
    MetaM Lean.Expr := do
  if fuel == 0 then return v0
  let v ← if v0.isFVar then
      match ← v0.fvarId!.getValue? with
      | some val => pure val
      | none => pure v0
    else pure v0
  if v.isAppOfArity ``ArrVals.set 3 then
    let inner ← reduceArrValsSetToCtor (v.getArg! 0) (fuel - 1)
    let app := mkApp3 (mkConst ``ArrVals.set) inner (v.getArg! 1) (v.getArg! 2)
    let some unf0 ← withDefault (unfoldDefinition? app) | return app
    let mut cur := unf0.headBeta
    for _ in [:8] do
      match ← reduceMatcher? cur with
      | .reduced e' => cur := e'.headBeta
      | _ => break
    return cur
  return v

private def reduceArrValsGet? (v tagE : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := mkApp2 (mkConst ``ArrVals.get) v tagE
  let vNorm ← reduceArrValsSetToCtor v
  let eNorm := mkApp2 (mkConst ``ArrVals.get) vNorm tagE
  let some eUnf0 ← withDefault (unfoldDefinition? eNorm) | return none
  let mut cur := eUnf0.headBeta
  for _ in [:8] do
    match ← reduceMatcher? cur with
    | .reduced e' => cur := e'.headBeta
    | _ => break
  let (res, pf) ← match ← FC.reduceRecordProjChainProof? cur (unfoldLets := true) with
    | some (r, p) => pure (r, ← mkExpectedTypeHint p (← mkEq e r))
    | none => pure (cur, ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq e cur))
  return some (res, pf)

/-- Prove `ArrSet h sub vsSrc = ArrSet h sub vsTgt` by peeling non-member `ArrVals.set` updates
and falling back to pointwise `ArrVals.get` + `FC.proveArgEq?` along `subList`. -/
private partial def proveArrSetValsEq? (hExpr subExpr : Lean.Expr) (subList : List ArrayFieldTag)
    (vsSrc vsTgt : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  if vsSrc == vsTgt then
    return some (← FC.withCtx (mkEqRefl (mkApp3 (mkConst ``ArrSet) hExpr subExpr vsSrc)))
  if vsTgt.isAppOfArity ``ArrVals.set 3 then
    let vsInner := vsTgt.getArg! 0
    let tagE := vsTgt.getArg! 1
    let valE := vsTgt.getArg! 2
    if let some tag ← FC.withCtx (evalTag? tagE) then
      if !tagListContains subList tag then
        let notMem ← FC.withCtx do mkAppM ``Not #[← mkMemProp tagE subExpr]
        if let some hnin ← FC.withCtx (tryMkDecideProof notMem) then
          if let some hRest ← proveArrSetValsEq? hExpr subExpr subList vsSrc vsInner then
            let hStep := mkAppN (mkConst ``ArrSet.set_of_not_mem)
              #[hExpr, subExpr, vsInner, tagE, hnin, valE]
            return some (← FC.withCtx (mkEqTrans hRest (← mkEqSymm hStep)))
  if vsSrc.isAppOfArity ``ArrVals.set 3 then
    let vsInner := vsSrc.getArg! 0
    let tagE := vsSrc.getArg! 1
    let valE := vsSrc.getArg! 2
    if let some tag ← FC.withCtx (evalTag? tagE) then
      if !tagListContains subList tag then
        let notMem ← FC.withCtx do mkAppM ``Not #[← mkMemProp tagE subExpr]
        if let some hnin ← FC.withCtx (tryMkDecideProof notMem) then
          if let some hRest ← proveArrSetValsEq? hExpr subExpr subList vsInner vsTgt then
            let hStep := mkAppN (mkConst ``ArrSet.set_of_not_mem)
              #[hExpr, subExpr, vsInner, tagE, hnin, valE]
            return some (← FC.withCtx (mkEqTrans hStep hRest))
  let litExpr := mkTagListExpr subList
  let rec goList : List ArrayFieldTag → FC.GrindContextM (Option Lean.Expr)
    | [] =>
      return some (mkApp3 (mkConst ``arrSet_congr_vals_nil) hExpr vsSrc vsTgt)
    | t :: ts => do
      let tE := mkConst (tagCtorName t)
      let some (valS, hGetS) ← FC.withCtx (reduceArrValsGet? vsSrc tE) | return none
      let some (valT, hGetT) ← FC.withCtx (reduceArrValsGet? vsTgt tE) | return none
      let some hVal? ← FC.withCtx (FC.proveArgEq? valS valT) | return none
      let hSlot ← FC.withCtx do
        let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsSrc tE
        let rhsGet := mkApp2 (mkConst ``ArrVals.get) vsTgt tE
        let hEq ← FC.pGet (← FC.pTrans (some hGetS) (← FC.pTrans hVal? (← FC.pSymm (some hGetT))))
          lhsGet
        mkExpectedTypeHint hEq (← mkEq lhsGet rhsGet)
      let some hTail ← goList ts | return none
      let tsE := mkTagListExpr ts
      return some
        (mkAppN (mkConst ``arrSet_congr_vals_cons) #[hExpr, tE, tsE, vsSrc, vsTgt, hSlot, hTail])
  let some hLit ← goList subList | return none
  if subExpr == litExpr then
    return some hLit
  let some hSubEq ← FC.withCtx (tryMkDecideProof (← mkEq subExpr litExpr)) | return none
  FC.withCtx do
    let fnS ← withLocalDeclD `l (← inferType subExpr) fun l =>
      mkLambdaFVars #[l] (mkApp3 (mkConst ``ArrSet) hExpr l vsSrc)
    let fnT ← withLocalDeclD `l (← inferType subExpr) fun l =>
      mkLambdaFVars #[l] (mkApp3 (mkConst ``ArrSet) hExpr l vsTgt)
    let h1 ← mkCongrArg fnS hSubEq
    let h2 ← mkCongrArg fnT (← mkEqSymm hSubEq)
    return some (← mkEqTrans h1 (← mkEqTrans hLit h2))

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
    (isArray64 : Bool) : MetaM (Lean.Expr × Lean.Expr) := do
  let tagE := mkConst (tagCtorName tag)
  let hdrProj := mkConst (tagHdrProjName tag)
  let valsProj := mkConst (tagValsProjName tag)
  let hTy := mkConst ``FullHdr
  let vsTy := mkConst ``ArrVals
  withLocalDeclD `hVar hTy fun hVar =>
    withLocalDeclD `vsVar vsTy fun vsVar => do
      let lhsAbs := mkApp3 (mkConst ``arrAtom) hVar tagE vsVar
      let rhsAbs := if isArray64 then
          mkApp2 (mkConst ``LeanQbe.T.array64) (mkApp hdrProj hVar) (mkApp valsProj vsVar)
        else
          mkApp3 (mkConst ``LeanQbe.T.array) (tagElemTyExpr tag)
            (mkApp hdrProj hVar) (mkApp valsProj vsVar)
      let stepTy ← mkForallFVars #[hVar, vsVar] (← mkEq lhsAbs rhsAbs)
      let stepPf ← mkLambdaFVars #[hVar, vsVar] (← mkEqRefl rhsAbs)
      let pf := mkApp (mkLambda `step .default stepTy (mkApp2 (mkBVar 0) hExpr vsExpr)) stepPf
      let rhs := rhsAbs.replaceFVars #[hVar, vsVar] #[hExpr, vsExpr]
      return (rhs, pf)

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
      if let some tag := hdrProjToTagMap[projName]? then
        if tagListContains asList tag && (← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy)) then
          return some (tag, addrRed.appArg!, isArray64, none)
  if addrRed.isAppOfArity ``ArrayFieldTag.ptr 2 then
    if let some tag ← FC.withCtx (evalTag? (addrRed.getArg! 1)) then
      if tagListContains asList tag && (← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy)) then
        return some (tag, addrRed.getArg! 0, isArray64, none)
  -- E-graph fallback for aliased array base pointers (`p = h.heap`)
  for tag in asList do
    unless ← FC.withCtx (isDefEq (tagElemTyExpr tag) elemTy) do continue
    let srcPtr := mkApp (mkConst (tagHdrProjName tag)) hSrc
    if let some hEq ← FC.egraphEq? srcPtr addr then
      return some (tag, hSrc, isArray64, some hEq)
  return none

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
  let fields := allTagsList.toArray.map fun t =>
    let proj := mkConst (tagValsProjName t)
    mkApp proj (if tagListContains subList t then vsSub else vsRem)
  mkAppN (mkConst ``ArrVals.mk) fields

private def valsProjNamesSet : Std.HashSet Name :=
  allTagsList.foldl (fun s t => s.insert (tagValsProjName t)) {}

private def isSynthesizedMergedArrVals (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``ArrVals.mk 41 &&
  let args := e.getAppArgs
  (args.all fun a =>
    a.isApp && (a.getAppFn.constName?.any valsProjNamesSet.contains)) &&
  (args.any fun a => a.appArg! != args[0]!.appArg!)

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
  if subExpr == litExpr then
    return some hLit
  let some hSubEq ← tryMkDecideProof (← mkEq subExpr litExpr) | return none
  let fnS ← withLocalDeclD `l (← inferType subExpr) fun l =>
    mkLambdaFVars #[l] (mkApp3 (mkConst ``ArrSet) hExpr l vsSrc)
  let fnT ← withLocalDeclD `l (← inferType subExpr) fun l =>
    mkLambdaFVars #[l] (mkApp3 (mkConst ``ArrSet) hExpr l vsTgt)
  let h1 ← mkCongrArg fnS hSubEq
  let h2 ← mkCongrArg fnT (← mkEqSymm hSubEq)
  return some (← mkEqTrans h1 (← mkEqTrans hLit h2))

private def unwrapArrValsGet? (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``ArrVals.get 2 then
    some (e.getArg! 0, e.getArg! 1)
  else if e.isAppOfArity ``CoeFun.coe 5 && (e.getArg! 0).consumeMData.isConstOf ``ArrVals then
    some (e.getArg! 3, e.getArg! 4)
  else
    none

private partial def collectLocalValsAndUnivEqs (vsSrc vsTgt : Lean.Expr) :
    MetaM (Array (Lean.Expr × Lean.Expr × Lean.Expr) × Array Lean.Expr) := do
  let env ← getEnv
  let lctx ← getLCtx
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
            let mut accEqs := eqs
            let mut accUnivs := univs
            for j in [:ctor.numFields] do
              let projPf := Expr.proj sName j pf
              let projTy ← instantiateMVars (← inferType projPf)
              if ← isProp projTy then
                (accEqs, accUnivs) ← scan projTy projPf (depth - 1) accEqs accUnivs
            return (accEqs, accUnivs)
    return (eqs, univs)
  let mut eqs := #[]
  let mut univs := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.hasExprMVar then continue
    if !(← isProp ty) then continue
    (eqs, univs) ← scan ty d.toExpr 1 eqs univs
  return (eqs, univs)

private def tryUnivPresForTag? (univs : Array Lean.Expr) (vsSrc vsTgt tE : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  for uPf in univs do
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
      for x in xs do
        let id := x.mvarId!
        if ← id.isAssigned then continue
        let xTy ← instantiateMVars (← id.getType)
        unless ← isProp xTy do return none
        if xTy.hasExprMVar then return none
        let some xPf ← tryMkDecideProof xTy | return none
        id.assign xPf
      let pf ← instantiateMVars pf0
      let pf ← if sym then mkEqSymm pf else pure pf
      let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsSrc tE
      let rhsGet := mkApp2 (mkConst ``ArrVals.get) vsTgt tE
      return some (← mkExpectedTypeHint pf (← mkEq lhsGet rhsGet))
    if res?.isSome then return res?
  return none

private partial def proveRemValsPreservedMeta? (hMid remExpr : Lean.Expr)
    (remList : List ArrayFieldTag) (vsRem vsOut : Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  if vsRem == vsOut then
    return some (← mkEqRefl (mkApp3 (mkConst ``ArrSet) hMid remExpr vsRem))
  if vsOut.isAppOfArity ``ArrVals.set 3 then
    let vsInner := vsOut.getArg! 0
    let tagE := vsOut.getArg! 1
    let valE := vsOut.getArg! 2
    if let some tag ← evalTag? tagE then
      if !tagListContains remList tag then
        let notMem ← mkAppM ``Not #[← mkMemProp tagE remExpr]
        if let some hnin ← tryMkDecideProof notMem then
          if let some hRest ← proveRemValsPreservedMeta? hMid remExpr remList vsRem vsInner then
            let hStep := mkAppN (mkConst ``ArrSet.set_of_not_mem)
              #[hMid, remExpr, vsInner, tagE, hnin, valE]
            return some (← mkEqTrans hRest (← mkEqSymm hStep))
  let (eqs, univs) ← collectLocalValsAndUnivEqs vsRem vsOut
  let findEq (a b : Lean.Expr) : MetaM (Option Lean.Expr) := do
    if a == b || (← withNewMCtxDepth (withReducible (isDefEq a b))) then
      return some (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
    for (l, r, pf) in eqs do
      if l == a && r == b then
        return some (← mkExpectedTypeHint pf (← mkEq a b))
      if r == a && l == b then
        return some (← mkExpectedTypeHint (← mkEqSymm pf) (← mkEq a b))
    return none
  buildArrSetValsCongrList? hMid remExpr vsRem vsOut remList fun _ tE => do
    if let some pf ← tryUnivPresForTag? univs vsRem vsOut tE then
      return some pf
    let lhsGet := mkApp2 (mkConst ``ArrVals.get) vsRem tE
    let rhsGet := mkApp2 (mkConst ``ArrVals.get) vsOut tE
    if let some pf ← findEq lhsGet rhsGet then
      return some pf
    let some (valR, hGetR) ← reduceArrValsGet? vsRem tE | return none
    let some (valO, hGetO) ← reduceArrValsGet? vsOut tE | return none
    let some hMidEq ← findEq valR valO | return none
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

/-- Lazy goal-driven `@[frameproc]` for `Spec.ArrSet`:
1. If an unmatched target atom is `ArrSet h' sub vs'`, carves `sub` from `ArrSet h as vs` via
   `ArrSet.carve` + `decide` (or permutes/transports via `ArrSet.congr_hdr`/`congr_vals` when
   `sub` covers `as`), with an `ArrSet.merge` repack closure.
2. If an unmatched target atom is `array` / `array64` at `h'.<tag>`, extracts only `<tag>` via
   `ArrSet.extract_filter` + `decide` + `arrAtom_congr_hdr`, leaving the remaining tags folded.
Never explodes `ArrSet` eagerly. -/
@[frameproc LeanQbe.T.Examples.Kissat.Spec.ArrSet]
public def arrSetCarveProc : FC.FrameProc := fun inp => do
  let src ← instantiateMVars inp.src
  let tgt ← instantiateMVars inp.tgt
  unless src.isAppOfArity ``ArrSet 3 do return .noProgress
  let hSrc := src.getArg! 0
  let asExpr := src.getArg! 1
  let vsSrc := src.getArg! 2
  let some asList ← FC.withCtx (evalTagList? asExpr) | return .noProgress
  -- Case 1: Target is `ArrSet h' sub vs'`
  if tgt.isAppOfArity ``ArrSet 3 then
    let hTgt := tgt.getArg! 0
    let subExpr := tgt.getArg! 1
    let vsTgt := tgt.getArg! 2
    let some subList ← FC.withCtx (evalTagList? subExpr) | return .noProgress
    if subList.isEmpty then return .noProgress
    unless subList.all (tagListContains asList ·) do return .noProgress
    let some hsub ← FC.withCtx (tryMkDecideProof (← mkSubsetProp subExpr asExpr))
      | return .noProgress
    let some hnd_as ← FC.withCtx (tryMkDecideProof (← mkNodupProp asExpr)) | return .noProgress
    let some hnd_sub ← FC.withCtx (tryMkDecideProof (← mkNodupProp subExpr)) | return .noProgress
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
      let remExpr ← FC.withCtx (mkFilterNotMem asExpr subExpr)
      let nilExpr := mkTagListExpr []
      let some hrem ← FC.withCtx (tryMkDecideProof (← mkEq remExpr nilExpr))
        | return .noProgress
      let eq ← FC.withCtx (mkAppM ``arrSet_carve_empty_rem #[hsub, hnd_as, hnd_sub, hrem, hCon])
      let rhs := mkApp3 (mkConst ``ArrSet) hFirstOut subExpr vsFirstOut
      let fold : FC.Fold := fun outs => do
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
        let imp ← withLocalDeclD `m (mkApp (mkConst ``Mem) (mkNatLit 64)) fun m =>
          withLocalDeclD `h (mkApp subAtom m) fun hh => do
            mkLambdaFVars #[m, hh] (← FC.castHeap hh (some pf) m)
        return some (lhs, imp, #[])
      return .rewrite rhs eq m!"ArrSet congruence/perm ({subList.length} tags)" fold
    -- Strict subset carve:
    -- `ArrSet h as vs = (ArrSet h' sub vs' ⋆ ArrSet h (as.filter (· ∉ sub)) vs)`
    let eq ← FC.withCtx (mkAppM ``arrSet_carve_congr_left #[hsub, hnd_as, hnd_sub, hCon])
    let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
    let remExpr ← if rhs.appArg!.isAppOfArity ``ArrSet 3 then pure (rhs.appArg!.getArg! 1)
      else FC.withCtx (mkFilterNotMem asExpr subExpr)
    let fold : FC.Fold := fun outs => do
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
      let imp ← withLocalDeclD `m (mkApp (mkConst ``Mem) (mkNatLit 64)) fun m =>
        withLocalDeclD `h (mkApp rhsM m) fun hh => do
          mkLambdaFVars #[m, hh] (← FC.castHeap hh (some eqMerge) m)
      return some (lhs, imp, hyps)
    FC.recordArrSetCarve asExpr subExpr remExpr
    return .rewrite rhs eq m!"carve ArrSet ({subList.length}/{asList.length} tags)" fold
  -- Case 2: Target is a single `array` or `array64` at `h'.<tag>`
  let some (tag, hTgt, isArray64, hAddrEq?) ← matchSingleArrayTarget? asList hSrc tgt
    | return .noProgress
  let tagE := mkConst (tagCtorName tag)
  let some ha ← FC.withCtx (tryMkDecideProof (← mkMemProp tagE asExpr)) | return .noProgress
  let some hnd ← FC.withCtx (tryMkDecideProof (← mkNodupProp asExpr)) | return .noProgress
  let hAtom := if !hTgt.hasExprMVar && hTgt != hSrc then hTgt else hSrc
  let hHdr? ← if hAtom != hSrc then do
      let some hc ← dischargeCfgEq? hSrc hAtom | return .noProgress
      pure (some (← FC.withCtx (mkAppM ``arrAtom_congr_hdr #[hc, tagE, vsSrc])))
    else pure none
  let (atomExpr0, hUnfold) ← FC.withCtx (mkArrAtomToArrayPf hAtom vsSrc tag isArray64)
  let (_, hAtomEq) ← FC.withCtx do
    let pf0 ← match hHdr? with
      | some hh => mkEqTrans (← mkEqSymm hh) hUnfold
      | none => pure hUnfold
    match hAddrEq? with
    | none => pure (atomExpr0, pf0)
    | some hAE =>
      let some (_, _, r) := (← inferType hAE).eq? | return (atomExpr0, pf0)
      let fn := atomExpr0.appFn!.appFn!
      let valsArg := atomExpr0.appArg!
      let hCongr ← mkCongrFun (← mkCongrArg fn hAE) valsArg
      let pf1 ← mkEqTrans pf0 hCongr
      pure (mkApp2 fn r valsArg, pf1)
  let eq ← FC.withCtx (mkAppM ``arrSet_extract_congr #[ha, hnd, hAtomEq])
  let some (_, _, rhs) := (← FC.withCtx (inferType eq)).eq? | return .noProgress
  let remExpr ← if rhs.appArg!.isAppOfArity ``ArrSet 3 then pure (rhs.appArg!.getArg! 1)
    else FC.withCtx (mkFilterNe asExpr tagE)
  let fold : FC.Fold := fun outs => do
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
    let (_, hUnfoldBack) ← mkArrAtomToArrayPf hSrc vsNew tag isArray64
    let some hnin ← tryMkDecideProof (← mkAppM ``Not #[← mkMemProp tagE remExpr]) | return none
    let hRemEq ← mkEqSymm
      (mkAppN (mkConst ``ArrSet.set_of_not_mem) #[hSrc, remExpr, vsSrc, tagE, hnin, newList])
    let hAtomBack ← mkEqSymm hUnfoldBack
    let hAtomBack' ← mkExpectedTypeHint hAtomBack
      (← mkEq elemOut (mkApp3 (mkConst ``arrAtom) hSrc tagE vsNew))
    let eqIns ← mkAppM ``arrSet_insert_filter_congr #[ha, hnd, hAtomBack', hRemEq]
    let lhs := mkApp3 (mkConst ``ArrSet) hSrc asExpr vsNew
    let rhsM ← mkAppM ``Std.ExtHashMap.sep #[elemOut, remOut]
    let imp ← withLocalDeclD `m (mkApp (mkConst ``Mem) (mkNatLit 64)) fun m =>
      withLocalDeclD `h (mkApp rhsM m) fun hh => do
        mkLambdaFVars #[m, hh] (← FC.castHeap hh (some eqIns) m)
    return some (lhs, imp, #[])
  return .rewrite rhs eq m!"extract {tagShortName tag} from ArrSet" fold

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
        if let some t := hdrProjToTagMap[pn]? then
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

private def runFcarveCore (mvarId : MVarId) (subExpr : Lean.Expr) (subList : List ArrayFieldTag)
    (hyp? : Option Ident) (inGrind : Bool) : MetaM MVarId := mvarId.withContext do
  let lctx ← getLCtx
  if let some hId := hyp? then
    let some d := lctx.findFromUserName? hId.getId |
      throwError "fcarve: unknown hypothesis `{hId.getId}`"
    let ty ← instantiateMVars d.type
    let some (ty', eq) ← carveExprAtSub ty subExpr subList |
      throwError "fcarve: no matching `ArrSet` containing `{subExpr}` in `{hId.getId}`"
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
  let tgt ← instantiateMVars (← mvarId.getType)
  if let some (tgt', eq) ← carveExprAtSub tgt subExpr subList then
    return ← mvarId.replaceTargetEq tgt' eq
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (ty', eq) ← carveExprAtSub ty subExpr subList then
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
  throwError "fcarve: no `ArrSet` containing `{subExpr}` found in target or hypotheses"

private def postHeapArrSetMergeFallback (hProof : Lean.Expr)
    (carves : Array (Lean.Expr × Lean.Expr × Lean.Expr)) :
    FC.GrindContextM (Option (Lean.Expr × Lean.Expr)) := do
  if carves.isEmpty then return none
  let mut curPf := hProof
  let mut changed := false
  for (asExpr, subExpr, remExpr) in carves do
    let dTy ← FC.withCtx do return (← instantiateMVars (← inferType curPf)).headBeta
    let some (pred, mem) ← FC.withCtx (FC.spatialView? dTy) | break
    let sc ← FC.ensureSC (← FC.withCtx (inferType mem))
    let (atoms0, hCanon) ← FC.withCtx (sc.toCanon pred)
    let some asList ← FC.withCtx (evalTagList? asExpr) | continue
    let some subList ← FC.withCtx (evalTagList? subExpr) | continue
    let remList := asList.filter (!tagListContains subList ·)
    let mut iSub? : Option Nat := none
    let mut iRem? : Option Nat := none
    for i in [:atoms0.size] do
      let a := atoms0[i]!
      if a.isAppOfArity ``ArrSet 3 then
        let aTags := a.getArg! 1
        if iSub?.isNone && aTags == subExpr then
          iSub? := some i
        else if iRem?.isNone && aTags == remExpr then
          iRem? := some i
    let (some iSub, some iRem) := (iSub?, iRem?) | continue
    if iSub == iRem then continue
    let some hsub ← FC.withCtx (tryMkDecideProof (← mkSubsetProp subExpr asExpr)) | continue
    let some hnd_as ← FC.withCtx (tryMkDecideProof (← mkNodupProp asExpr)) | continue
    let some hnd_sub ← FC.withCtx (tryMkDecideProof (← mkNodupProp subExpr)) | continue
    let subAtom := atoms0[iSub]!
    let remAtom := atoms0[iRem]!
    let hOut := subAtom.getArg! 0
    let vsOut := subAtom.getArg! 2
    let hRem := remAtom.getArg! 0
    let vsRem := remAtom.getArg! 2
    let some (vsFinal, eqMerge, hyps) ← FC.withCtx <|
      buildArrSetMergePf? hOut subExpr vsOut hRem remExpr vsRem asExpr subList remList
        hsub hnd_as hnd_sub
      | continue
    let blocked ← if hyps.isEmpty then pure #[] else FC.dischargeRuleHyps hyps
    unless blocked.isEmpty do continue
    let mergedAtom := mkApp3 (mkConst ``ArrSet) hOut asExpr vsFinal
    let others := (List.range atoms0.size).toArray.filterMap fun idx =>
      if idx == iSub || idx == iRem then none else some atoms0[idx]!
    let order := #[iSub, iRem] ++ (List.range atoms0.size).toArray.filter
      (fun idx => idx != iSub && idx != iRem)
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
    curPf := pfNext
    changed := true
  if !changed then return none
  let pfFinal ← FC.withCtx (instantiateMVars curPf)
  let ty' ← FC.withCtx do return (← instantiateMVars (← inferType pfFinal)).headBeta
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

initialize
  FC.postHeapMergeFallbackHookRef.set postHeapArrSetMergeFallback
  FC.postHeapLetExtractHookRef.set extractMergedArrValsTerms
  FC.dischargeEqHookRef.set dischargeArrValsEq?
  FC.registerProtectedSpatialHead fun n =>
    n == ``LeanQbe.T.Examples.Kissat.Spec.ArrSet ||
    n == ``LeanQbe.T.Examples.Kissat.Spec.ArrSet.sepL ||
    n == ``LeanQbe.T.Examples.Kissat.Spec.arrAtom

end

public meta section

open Lean Meta Elab Tactic

/-- Carve an explicit list of `ArrayFieldTag`s out of `ArrSet h as vs` (`by` mode). -/
syntax (name := tacFcarveList) "fcarve " "[" term,* "]" (" at " ident)? : tactic

/-- Carve tags required by `tgtSpec` out of `ArrSet h as vs` (`by` mode). -/
syntax (name := tacFcarveFor) "fcarve " "for " term (" at " ident)? : tactic

/-- Carve an explicit list of `ArrayFieldTag`s out of `ArrSet h as vs` (`sym =>` mode). -/
syntax (name := grindFcarveList) "fcarve " "[" term,* "]" (" at " ident)? : grind

/-- Carve tags required by `tgtSpec` out of `ArrSet h as vs` (`sym =>` mode). -/
syntax (name := grindFcarveFor) "fcarve " "for " term (" at " ident)? : grind

@[tactic tacFcarveList] def evalTacFcarveList : Tactic := fun stx => do
  let `(tactic| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  let listStx : Term ← `([$ts,*])
  let g ← getMainGoal
  let (subExpr, subList) ← g.withContext (resolveCarveSubExpr listStx true)
  let g' ← runFcarveCore g subExpr subList h? false
  replaceMainGoal [g']

@[tactic tacFcarveFor] def evalTacFcarveFor : Tactic := fun stx => do
  let `(tactic| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  let g ← getMainGoal
  let (subExpr, subList) ← g.withContext (resolveCarveSubExpr spec false)
  let g' ← runFcarveCore g subExpr subList h? false
  replaceMainGoal [g']

@[grind_tactic grindFcarveList] def evalGrindFcarveList :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  let listStx : Term ← `([$ts,*])
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let (subExpr, subList) ← g.mvarId.withContext (resolveCarveSubExpr listStx true)
  let m' ← runFcarveCore g.mvarId subExpr subList h? true
  Lean.Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := m' }]

@[grind_tactic grindFcarveFor] def evalGrindFcarveFor :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let (subExpr, subList) ← g.mvarId.withContext (resolveCarveSubExpr spec false)
  let m' ← runFcarveCore g.mvarId subExpr subList h? true
  Lean.Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := m' }]

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto

namespace LeanQbe.T.Examples.Kissat.Spec

open LeanQbe.T

/-- Per-tag spatial predicate for `ArrSet.lens`, reducing directly to `array` / `array64`
on concrete `ArrayFieldTag` constructors. -/
@[expose] public def ArrSet.pred (h : FullHdr) :
    (a : ArrayFieldTag) → List (Val a.elemTy) → Mem 64 → Prop
  | .values, xs => array (t := i8) h.values xs
  | .lit_mark, xs => array (t := i8) h.lit_mark xs
  | .mark, xs => array (t := i8) h.mark xs
  | .flags, xs => array (t := i32) h.flags xs
  | .level, xs => array (t := i32) h.level xs
  | .reason, xs => array (t := i32) h.reason xs
  | .trail, xs => array (t := i32) h.trail xs
  | .trail_pos, xs => array (t := i32) h.trail_pos xs
  | .tmp_lits, xs => array (t := i32) h.tmp_lits xs
  | .min_clr, xs => array (t := i32) h.min_clr xs
  | .frame_trail, xs => array (t := i32) h.frame_trail xs
  | .frame_dec, xs => array (t := i32) h.frame_dec xs
  | .watch_vec, xs => array (t := i32) h.watch_vec xs
  | .repr, xs => array (t := i32) h.repr xs
  | .min_stk, xs => array (t := i32) h.min_stk xs
  | .arena, xs => array (t := i32) h.arena xs
  | .watch_stk, xs => array (t := i32) h.watch_stk xs
  | .walk_vals, xs => array (t := i8) h.walk_vals xs
  | .phases, xs => array (t := i8) h.phases xs
  | .phases_target, xs => array (t := i8) h.phases_target xs
  | .phases_best, xs => array (t := i8) h.phases_best xs
  | .walk_best, xs => array (t := i8) h.walk_best xs
  | .heap, xs => array (t := i32) h.heap xs
  | .pos, xs => array (t := i32) h.pos xs
  | .shrink_stk, xs => array (t := i32) h.shrink_stk xs
  | .q_prev, xs => array (t := i32) h.q_prev xs
  | .q_next, xs => array (t := i32) h.q_next xs
  | .q_stamp, xs => array (t := i32) h.q_stamp xs
  | .wsort, xs => array (t := i32) h.wsort xs
  | .work_stk1, xs => array (t := i32) h.work_stk1 xs
  | .work_stk2, xs => array (t := i32) h.work_stk2 xs
  | .tarjan_mark, xs => array (t := i32) h.tarjan_mark xs
  | .tarjan_reach, xs => array (t := i32) h.tarjan_reach xs
  | .score, xs => array64 h.score xs
  | .sim_sig, xs => array64 h.sim_sig xs
  | .glue_used, xs => array (t := i32) h.glue_used xs
  | .last_learned, xs => array (t := i32) h.last_learned xs
  | .delayed, xs => array (t := i32) h.delayed xs
  | .red_refs, xs => array (t := i32) h.red_refs xs
  | .extend_stk, xs => array (t := i32) h.extend_stk xs
  | .scratch_buf, xs => array (t := i32) h.scratch_buf xs

public theorem ArrSet.pred_get_eq_arrAtom (h : FullHdr) (a : ArrayFieldTag) (vs : ArrVals) :
    ArrSet.pred h a (vs.get a) = arrAtom h a vs := by
  cases a <;> rfl

public theorem ArrSet.pred_congr_hdr {h h' : FullHdr} (hc : h.CfgEq h') :
    ArrSet.pred h' = ArrSet.pred h := by
  funext a xs
  have hp := ArrayFieldTag.ptr_congr_hdr hc a
  cases a <;> dsimp only [ArrSet.pred, ArrayFieldTag.ptr] at hp ⊢ <;> rw [hp]

public theorem ArrSet.sepL_pred_eq (sepL' : List (Mem 64 → Prop) → Mem 64 → Prop)
    (hnil : sepL' [] = Std.ExtHashMap.emp)
    (hcons : ∀ p ps, sepL' (p :: ps) = Std.ExtHashMap.sep p (sepL' ps))
    (h : FullHdr) (as : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet h as vs = sepL' (as.map fun a => ArrSet.pred h a (vs.get a)) := by
  unfold ArrSet
  induction as with
  | nil => simp only [List.map_nil, ArrSet.sepL, hnil]
  | cons a tl ih =>
    simp only [List.map_cons, ArrSet.sepL, hcons, ArrSet.pred_get_eq_arrAtom, ih]

public meta section

open Lean Elab Command in
/-- Emit local `arrSetLens` (`SetLens ArrayFieldTag ArrVals`) and `Ws.At` ↔ `ArrSet` bridges in
any proof module that privately imports `LeanQbe.T.Logic.FrameCalcExt.StateLens` (kept private so
`StateLens`'s `"slice"` syntax token never pollutes unrelated downstream modules). -/
elab "c0_arr_set_lens!" : command => do
  let idLens := mkIdent `arrSetLens
  let idEqWs := mkIdent `arrSet_eq_wsAt
  let idWsEq := mkIdent `wsAt_eq_arrSet
  let idCongr := mkIdent `arrSetLens_congr_hdr
  elabCommand (← `(command|
    @[reducible] private def $idLens (h : LeanQbe.T.Examples.Kissat.Spec.FullHdr)
        (as : List LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag) (hnd : as.Nodup) :
        LeanQbe.T.FC.Ext.SetLens
          LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag
          LeanQbe.T.Examples.Kissat.Spec.ArrVals :=
      { tags := as, nodup := hnd, Val := fun a => List (LeanQbe.T.Val a.elemTy),
        get := LeanQbe.T.Examples.Kissat.Spec.ArrVals.get,
        set := LeanQbe.T.Examples.Kissat.Spec.ArrVals.set,
        pred := LeanQbe.T.Examples.Kissat.Spec.ArrSet.pred h,
        get_set_self := LeanQbe.T.Examples.Kissat.Spec.ArrVals.get_set_self_get,
        get_set_ne := fun vs _ _ v hne =>
          LeanQbe.T.Examples.Kissat.Spec.ArrVals.get_set_ne_get vs hne v }))
  elabCommand (← `(command|
    private theorem $idEqWs (h : LeanQbe.T.Examples.Kissat.Spec.FullHdr)
        (as : List LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag) (hnd : as.Nodup)
        (vs : LeanQbe.T.Examples.Kissat.Spec.ArrVals) :
        LeanQbe.T.Examples.Kissat.Spec.ArrSet h as vs =
          LeanQbe.T.FC.Ext.Ws.At ($idLens h as hnd).toStateLens vs :=
      LeanQbe.T.Examples.Kissat.Spec.ArrSet.sepL_pred_eq
        LeanQbe.T.FC.Ext.Ws.sepL rfl (fun _ _ => rfl) h as vs))
  elabCommand (← `(command|
    private theorem $idWsEq (h : LeanQbe.T.Examples.Kissat.Spec.FullHdr)
        (as : List LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag) (hnd : as.Nodup)
        (vs : LeanQbe.T.Examples.Kissat.Spec.ArrVals) :
        LeanQbe.T.FC.Ext.Ws.At ($idLens h as hnd).toStateLens vs =
          LeanQbe.T.Examples.Kissat.Spec.ArrSet h as vs :=
      ($idEqWs h as hnd vs).symm))
  elabCommand (← `(command|
    private theorem $idCongr {h h' : LeanQbe.T.Examples.Kissat.Spec.FullHdr}
        (hc : h.CfgEq h') (as : List LeanQbe.T.Examples.Kissat.Spec.ArrayFieldTag)
        (hnd : as.Nodup) : $idLens h' as hnd = $idLens h as hnd := by
      unfold $idLens
      rw [LeanQbe.T.Examples.Kissat.Spec.ArrSet.pred_congr_hdr hc]))

end

c0_arr_set_lens!

example (h : FullHdr) (vs : ArrVals) :
    ArrSet h ArrayFieldTag.all vs =
      LeanQbe.T.FC.Ext.Ws.At
        (arrSetLens h ArrayFieldTag.all ArrayFieldTag.all_nodup).toStateLens vs :=
  arrSet_eq_wsAt h ArrayFieldTag.all ArrayFieldTag.all_nodup vs

end LeanQbe.T.Examples.Kissat.Spec
