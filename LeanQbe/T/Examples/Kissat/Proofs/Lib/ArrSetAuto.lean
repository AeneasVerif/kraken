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

initialize FC.registerAddrCacheClearer (tagListCacheRef.set {})

private def evalTag? (e : Lean.Expr) : MetaM (Option ArrayFieldTag) := do
  let e ← whnf e
  let some cn := e.getAppFn.constName? | return none
  return tagOfPrefix? ``ArrayFieldTag cn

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
@[frameproc LeanQbe.T.Examples.Kissat.Spec.ArrSet]
public def arrSetCarveProc : FC.FrameProc := fun inp => do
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
  let some (iSub, iRem) := findCarvePairIndices atoms0 subExpr remExpr | return none
  let subAtom := atoms0[iSub]!
  let remAtom := atoms0[iRem]!
  let hOut := subAtom.getArg! 0
  let vsOut := subAtom.getArg! 2
  let hRem := remAtom.getArg! 0
  let vsRem := remAtom.getArg! 2
  let some (vsFinal, eqMerge, hyps) ← FC.withCtx do
      let some hsub ← tryMkDecideProof (← mkSubsetProp subExpr asExpr) | return none
      let some hnd_as ← tryMkDecideProof (← mkNodupProp asExpr) | return none
      let some hnd_sub ← tryMkDecideProof (← mkNodupProp subExpr) | return none
      buildArrSetMergePf? hOut subExpr vsOut hRem remExpr vsRem asExpr subList remList
        hsub hnd_as hnd_sub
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

/-- Core handler shared by `fcarve` and `sym => fcarve` tactic elaborators. -/
private def runFcarveElab (mvarId : MVarId) (stxTerm : Term) (isList : Bool)
    (hyp? : Option Ident) (inGrind : Bool) : TermElabM MVarId := do
  let (subExpr, subList) ← mvarId.withContext (resolveCarveSubExpr stxTerm isList)
  runFcarveCore mvarId subExpr subList hyp? inGrind

@[tactic tacFcarveList] def evalTacFcarveList : Tactic := fun stx => do
  let `(tactic| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  let listStx : Term ← `([$ts,*])
  replaceMainGoal [← runFcarveElab (← getMainGoal) listStx true h? false]

@[tactic tacFcarveFor] def evalTacFcarveFor : Tactic := fun stx => do
  let `(tactic| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  replaceMainGoal [← runFcarveElab (← getMainGoal) spec false h? false]

@[grind_tactic grindFcarveList] def evalGrindFcarveList :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve [$ts,*] $[at $h?]?) := stx | throwUnsupportedSyntax
  let listStx : Term ← `([$ts,*])
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let m' ← runFcarveElab g.mvarId listStx true h? true
  Lean.Elab.Tactic.Grind.replaceMainGoal [{ g with mvarId := m' }]

@[grind_tactic grindFcarveFor] def evalGrindFcarveFor :
    Lean.Elab.Tactic.Grind.GrindTactic := fun stx => do
  let `(grind| fcarve for $spec $[at $h?]?) := stx | throwUnsupportedSyntax
  let g ← Lean.Elab.Tactic.Grind.getMainGoal
  let m' ← runFcarveElab g.mvarId spec false h? true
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

section
open Lean Meta Elab Command

private def mkListTyExpr (α : Lean.Expr) : Lean.Expr :=
  mkApp (mkConst ``List [.zero]) α

/-- Build `arrSetLens`, `arrSet_eq_wsAt`, `wsAt_eq_arrSet`, and `arrSetLens_congr_hdr`
directly in `MetaM` without syntax quotations to minimize exported `Lean.IR` bloat. -/
private def addArrSetLensDecls (ns : Name) : MetaM Unit := do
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
/-- Emit local `arrSetLens` (`SetLens ArrayFieldTag ArrVals`) and `Ws.At` ↔ `ArrSet` bridges in
any proof module that privately imports `LeanQbe.T.Logic.FrameCalcExt.StateLens` (kept private so
`StateLens`'s `"slice"` syntax token never pollutes unrelated downstream modules). -/
elab "c0_arr_set_lens!" : command => do
  let ns ← getCurrNamespace
  liftTermElabM (addArrSetLensDecls ns)

end

end

c0_arr_set_lens!

example (h : FullHdr) (vs : ArrVals) :
    ArrSet h ArrayFieldTag.all vs =
      LeanQbe.T.FC.Ext.Ws.At
        (arrSetLens h ArrayFieldTag.all ArrayFieldTag.all_nodup).toStateLens vs :=
  arrSet_eq_wsAt h ArrayFieldTag.all ArrayFieldTag.all_nodup vs

end LeanQbe.T.Examples.Kissat.Spec
