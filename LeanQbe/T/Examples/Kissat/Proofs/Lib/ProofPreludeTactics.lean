/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.ArrSet
import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public meta import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetSimpAttr
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit

/-!
# Kissat `ProofPrelude` Meta Tactic & Macro Engine (`Proofs.Lib.ProofPreludeTactics`)

Internal `meta` implementation of `arr_congr`, `arr_lens_sub`, `closeArrPureGoal?`, `hdr_bounds`,
`hdr_bounds_preserve`, `hdr_bounds_set!`, and `sort_kit_heap!`, imported via `public meta import`
by `ProofPreludeSyntax` so compiled tactic IR stays out of non-meta proof closures.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Lib

meta section

open Lean Elab Meta Tactic
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

private partial def evalTagLitList? (e : Lean.Expr) (fuel : Nat := 64) :
    MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let cur ← whnf e
  let tagTy := mkConst ``ArrayFieldTag
  if cur.isAppOfArity ``List.nil 1 then
    return some (mkApp (mkConst ``List.nil [.zero]) tagTy)
  if cur.isAppOfArity ``List.cons 3 then
    let hd ← whnf (cur.getArg! 1)
    let some _ := hd.constName? | return none
    let some tl ← evalTagLitList? (cur.getArg! 2) (fuel - 1) | return none
    return some (mkApp3 (mkConst ``List.cons [.zero]) tagTy hd tl)
  return none

private def unrollForallMem (m : MVarId) (thm : Name) : TermElabM (List MVarId) := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  let .forallE _ _ (.forallE _ memP _ _) _ := ty
    | throwError "expected `∀ a ∈ as, ...`, got{indentExpr ty}"
  unless memP.isAppOfArity ``Membership.mem 5 do
    throwError "expected membership premise, got{indentExpr memP}"
  let asE := memP.getArg! 3
  let some litE ← evalTagLitList? asE | throwError "could not evaluate tag list `{asE}`"
  let mut cur := m
  if asE != litE then
    let heq ← mkDecideProof (← mkEq asE litE)
    let heqStx ← Term.exprToSyntax heq
    let tac ← `(tactic| refine $(mkIdent (`_root_ ++ thm)) $heqStx ?_)
    let gs ← Tactic.run cur (evalTactic tac)
    let some g0 := gs.head? | return []
    cur := g0
  let mut out : Array MVarId := #[]
  let mut todo := cur
  for _ in [:64] do
    let t ← todo.withContext do instantiateMVars (← todo.getType)
    let .forallE _ _ (.forallE _ mp _ _) _ := t | break
    let xs := (mp.getArg! 3).consumeMData
    if xs.isAppOfArity ``List.nil 1 then
      let gs ← Tactic.run todo (evalTactic (← `(tactic| exact fun _ h => by cases h)))
      if gs.isEmpty then return out.toList
      return out.toList ++ gs
    if xs.isAppOfArity ``List.cons 3 then
      let [gHd, gTl] ← Tactic.run todo
          (evalTactic (← `(tactic| rw [List.forall_mem_cons]; constructor)))
        | return out.toList ++ [todo]
      out := out.push gHd
      todo := gTl
    else
      break
  return out.toList ++ [todo]

public partial def evalArrCongrImpl : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if ty.isEq then
    let lhs := (ty.getArg! 1).consumeMData
    let rhs := (ty.getArg! 2).consumeMData
    if lhs.isAppOfArity ``ArrSet 3 && rhs.isAppOfArity ``ArrSet 3 then
      let sEq ← saveState
      try
        evalTactic (← `(tactic| exact rfl))
        return
      catch _ => restoreState sEq
      let sEq2 ← saveState
      try
        evalTactic (← `(tactic| refine arrSet_congr_hdr_vals (by assumption) ?_))
        evalArrCongrImpl
        return
      catch _ => restoreState sEq2
      evalTactic (← `(tactic| refine ArrSet.congr_vals ?_))
      evalArrCongrImpl
      return
  let s ← saveState
  try
    evalTactic (← `(tactic| exact fun _ _ => rfl))
    return
  catch _ => restoreState s
  let s2 ← saveState
  try
    evalTactic (← `(tactic|
      (intro a ha;
       try simp (discharger := first | exact ha | decide) only [
         ArrVals.coe_eq_get, ArrVals.get_ofFn_get, arrVals_get_set_ne_of_not_mem_get];
       first
       | (simp only [ha, ↓reduceIte]; rfl)
       | rfl)))
    return
  catch _ => restoreState s2
  let s3 ← saveState
  try
    let gs ← unrollForallMem g ``arrVals_forall_mem_eq_of_list
    for sg in gs do
      setGoals [sg]
      evalTactic (← `(tactic|
        (simp (discharger := first | decide | assumption) only [
           arrset_simp, ArrVals.get_set_self_get, ArrVals.get_set_ne_get,
           ArrVals.get_ofFn_get] at *;
         first | rfl | assumption | decide | omega)))
    setGoals []
    return
  catch _ =>
    restoreState s3
  evalTactic (← `(tactic|
    (intro a ha;
     try simp (discharger := first | exact ha | decide) only [
       ArrVals.coe_eq_get, ArrVals.get_ofFn_get, arrVals_get_set_ne_of_not_mem_get];
     cases a <;> first | exact absurd ha (by decide) | rfl)))

public def evalArrLensSubImpl : TacticM Unit := do
  evalTactic (← `(tactic|
    first
    | exact arrLensOk_subset (by decide) (by assumption)
    | exact arrLensOk_subset_congr_hdr (by assumption) (by decide) (by assumption))) <|> do
  let g ← getMainGoal
  let gUnf ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``ArrLensOk 3 then
      let some u ← withDefault (unfoldDefinition? ty) | pure g
      g.replaceTargetDefEq u
    else pure g
  let lenHyps ← gUnf.withContext do
    let mut hs : Array Lean.Expr := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOfArity ``ArrLensOk 3 then
        hs := hs.push d.toExpr
    pure hs
  let cfgHyps ← gUnf.withContext do
    let mut hs : Array Lean.Expr := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOfArity ``FullHdr.CfgEq 2 then
        hs := hs.push d.toExpr
    pure hs
  let gs ← unrollForallMem gUnf ``arrLensOk_eq_of_list
  for sg in gs do
    setGoals [sg]
    evalTactic (← `(tactic|
      (try simp (discharger := first | decide | assumption) only [
         ArrVals.get_set_self, ArrVals.get_set_ne, ArrVals.get_ofFn] at *;
       repeat (first
         | erw [ArrVals.get_set_self]
         | erw [ArrVals.get_set_ne _ (by first | decide | assumption)]
         | erw [ArrVals.get_ofFn]))))
    if (← getUnsolvedGoals).isEmpty then continue
    let mut solved := false
    let tryDirect : TacticM Bool := do
      let s ← saveState
      try
        evalTactic (← `(tactic| first | rfl | assumption))
        if (← getUnsolvedGoals).isEmpty then return true
      catch _ => pure ()
      restoreState s
      for lh in lenHyps do
        let s1 ← saveState
        try
          let lhStx ← Term.exprToSyntax lh
          evalTactic (← `(tactic| exact $lhStx _ (by decide)))
          if (← getUnsolvedGoals).isEmpty then return true
        catch _ => pure ()
        restoreState s1
      return false
    if ← tryDirect then
      solved := true
    else
      for ch in cfgHyps do
        let s2 ← saveState
        try
          let chStx ← Term.exprToSyntax ch
          evalTactic (← `(tactic| rw [expectedArrLen_congr_hdr $chStx]))
          if ← tryDirect then
            solved := true
            break
        catch _ => pure ()
        restoreState s2
        let s3 ← saveState
        try
          let chStx ← Term.exprToSyntax ch
          evalTactic (← `(tactic| rw [← expectedArrLen_congr_hdr $chStx]))
          if ← tryDirect then
            solved := true
            break
        catch _ => pure ()
        restoreState s3
    unless solved do
      evalTactic (← `(tactic|
        (try simp only [arrset_simp] at *;
         first | rfl | assumption | omega)))
  setGoals []

public def closeArrPureGoalImpl (prop : Lean.Expr) :
    FC.GrindContextM (Option Lean.Expr) := do
  let prop ← FC.withCtx (instantiateMVars prop)
  if prop.hasExprMVar then return none
  let kind? ← FC.withCtx do
    let p ← whnfR prop
    if p.isAppOfArity ``ArrLensOk 3 then return some true
    if let some (ty, lhs, _) := p.eq? then
      if ty.consumeMData.isConstOf ``ArrVals || lhs.consumeMData.isAppOfArity ``ArrSet 3 then
        return some false
    match p with
    | .forallE _ d _ _ =>
      if d.consumeMData.isConstOf ``ArrayFieldTag then return some false
    | _ => pure ()
    return none
  let some isLens := kind? | return none
  FC.withCtx do
    try
      let m ← mkFreshExprMVar prop
      let gs ← Term.TermElabM.run' <| Tactic.run m.mvarId! do
        if isLens then evalArrLensSubImpl else evalArrCongrImpl
      if gs.isEmpty then
        let pf ← instantiateMVars m
        unless pf.hasExprMVar do return some pf
      return none
    catch _ =>
      return none

private def isHdrBoundsStructName (n : Name) : Bool :=
  match n with
  | .str _ s => s.endsWith "HdrBounds" || s.endsWith "CapBounds"
  | _ => false

private partial def collectHdrBoundsFields (ty pf : Lean.Expr) (pfx : String)
    (unfoldDimacs : Bool) (depth : Nat)
    (acc : Array (Name × Lean.Expr × Lean.Expr)) :
    MetaM (Array (Name × Lean.Expr × Lean.Expr)) := do
  let env ← getEnv
  let ty' := ty.consumeMData
  if depth > 0 then
    if let .const sName _ := ty'.getAppFn then
      if isStructure env sName && !isClass env sName then
        let fields := getStructureFieldsFlattened env sName (includeSubobjectFields := false)
        let mut cur := acc
        for fName in fields do
          let projPf ← mkProjection pf fName
          let projTy ← instantiateMVars (← inferType projPf)
          if ← isProp projTy then
            let subName := s!"{pfx}_{fName}"
            if let .const subS _ := projTy.consumeMData.getAppFn then
              if isHdrBoundsStructName subS then
                cur ← collectHdrBoundsFields projTy projPf subName unfoldDimacs (depth - 1) cur
                continue
            let outTy ← if unfoldDimacs then
                Meta.deltaExpand projTy (· == ``Ref.dimacsBound)
              else pure projTy
            let outPf ← mkExpectedTypeHint projPf outTy
            cur := cur.push (Name.mkSimple subName, outTy, outPf)
        return cur
  return acc

private def assertProjectedFacts (mvarId : MVarId) (facts : Array (Name × Lean.Expr × Lean.Expr)) :
    MetaM MVarId := do
  let mut g := mvarId
  for (nm, ty, pf) in facts do
    let g1 ← g.assert nm ty pf
    let (_, g2) ← g1.intro1P
    g := g2
  return g

public def evalHdrBoundsImpl (hb? : Option Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let mut facts : Array (Name × Lean.Expr × Lean.Expr) := #[]
  if let some hbStx := hb? then
    let pf ← elabTerm hbStx none
    let ty ← instantiateMVars (← inferType pf)
    facts ← collectHdrBoundsFields ty pf "hb" true 3 facts
  else
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let .const sName _ := ty.consumeMData.getAppFn then
        if isHdrBoundsStructName sName then
          facts ← collectHdrBoundsFields ty d.toExpr s!"{d.userName}" true 3 facts
  if facts.isEmpty then
    throwError "hdr_bounds: no `*HdrBounds` or `*CapBounds` hypothesis found"
  replaceMainGoal [← assertProjectedFacts g facts]

private def cfgCapFieldPairs : Array (Name × Name) :=
  #[(``FullHdrCfg.max_vars, ``FullHdr.max_vars),
    (``FullHdrCfg.arena_cap, ``FullHdr.arena_cap),
    (``FullHdrCfg.wcap, ``FullHdr.wcap),
    (``FullHdrCfg.min_depth, ``FullHdr.min_depth),
    (``FullHdrCfg.delayed_cap, ``FullHdr.delayed_cap),
    (``FullHdrCfg.red_cap, ``FullHdr.red_cap),
    (``FullHdrCfg.extend_cap, ``FullHdr.extend_cap),
    (``FullHdrCfg.scratch_cap, ``FullHdr.scratch_cap)]

private def collectCfgCapEqs : MetaM (Array (Name × Lean.Expr × Lean.Expr)) := do
  let mut out : Array (Name × Lean.Expr × Lean.Expr) := #[]
  let mut idx := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let ty' := ty.consumeMData
    if ty'.isAppOfArity ``FullHdr.CfgEq 2 then
      let h1 := ty'.getArg! 0
      let h2 := ty'.getArg! 1
      for (cf, hf) in cfgCapFieldPairs do
        let eqPf0 ← mkAppM ``congrArg #[mkConst cf, d.toExpr]
        let eqTy ← mkEq (mkApp (mkConst hf) h2) (mkApp (mkConst hf) h1)
        let eqPf ← mkExpectedTypeHint eqPf0 eqTy
        out := out.push (Name.mkSimple s!"_hcfg_{idx}", eqTy, eqPf)
        idx := idx + 1
  return out

private def collectScalarEqFVars : MetaM (Array FVarId) := do
  let mut out : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (eqTy, _, _) := ty.consumeMData.eq? then
      let fn := eqTy.consumeMData.getAppFn
      if fn.isConstOf ``BitVec || fn.isConstOf ``Nat then
        out := out.push d.fvarId
  return out

private partial def solveHdrBoundsGoal (mvarId : MVarId) (eqIds : Array FVarId)
    (depth : Nat := 3) : TacticM Unit := do
  setGoals [mvarId]
  let ty ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  if depth > 0 then
    if let .const sName _ := ty.consumeMData.getAppFn then
      if isStructure (← getEnv) sName && !isClass (← getEnv) sName then
        evalTactic (← `(tactic| constructor))
        let sgs ← getUnsolvedGoals
        for sg in sgs do
          solveHdrBoundsGoal sg eqIds (depth - 1)
        setGoals []
        return
  let ok ← try
      evalTactic (← `(tactic| first | assumption | rfl))
      pure (← getUnsolvedGoals).isEmpty
    catch _ => pure false
  if ok then return
  for fid in eqIds do
    if (← getUnsolvedGoals).isEmpty then return
    let gCur ← getMainGoal
    let t ← gCur.withContext (Term.exprToSyntax (mkFVar fid))
    try evalTactic (← `(tactic| rw [$t:term])) catch _ => pure ()
  if (← getUnsolvedGoals).isEmpty then return
  evalTactic (← `(tactic|
    first
    | assumption
    | rfl
    | (try simp only [Ref.dimacsBound] at *; omega)))

public def evalHdrBoundsPreserveImpl : TacticM Unit := do
  let gs ← getUnsolvedGoals
  let some g0 := gs.head? | throwNoGoalsToBeSolved
  let tail := gs.tail
  let (facts, cfgEqs) ← g0.withContext do
    let mut fs : Array (Name × Lean.Expr × Lean.Expr) := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let .const sName _ := ty.consumeMData.getAppFn then
        if isHdrBoundsStructName sName then
          fs ← collectHdrBoundsFields ty d.toExpr s!"_hb_{d.userName}" false 3 fs
    let cs ← collectCfgCapEqs
    return (fs, cs)
  let g1 ← assertProjectedFacts g0 (facts ++ cfgEqs)
  let eqIds ← g1.withContext collectScalarEqFVars
  solveHdrBoundsGoal g1 eqIds 3
  setGoals tail

public def mkHdrBoundsSetLemmasImpl (boundsId pfxId : Lean.Ident)
    (fields : Array Lean.Ident) (proofTac : Lean.TSyntax `tactic) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let mut cmds : Array (Lean.TSyntax `command) := #[]
  for f in fields do
    let thmId := Lean.mkIdentFrom f (pfxId.getId.appendAfter f.getId.toString)
    let setId := Lean.mkIdentFrom f (`LeanQbe.T.Examples.Kissat.Spec.FullHdr ++
      Lean.Name.mkSimple s!"set_{f.getId}")
    let c ← `(public theorem $thmId {h : LeanQbe.T.Examples.Kissat.Spec.FullHdr}
        (hb : $boundsId h) (v : BitVec 64) : $boundsId ($setId h v) := by
      $proofTac:tactic)
    cmds := cmds.push c
  return ⟨Lean.mkNullNode cmds⟩

public def mkSortKitHeapWrappersImpl (nameId : Lean.Ident) (keyFn : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `command) := do
  let n := nameId.getId
  let mhId := Lean.mkIdentFrom nameId (n.appendAfter "MaxHeap")
  let exId := Lean.mkIdentFrom nameId (n.appendAfter "MaxHeapExcept")
  let hpId := Lean.mkIdentFrom nameId (n.appendAfter "HoleParent")
  let dnId := Lean.mkIdentFrom nameId (n.appendAfter "_sift_done")
  let stId := Lean.mkIdentFrom nameId (n.appendAfter "_sift_step")
  let rgId := Lean.mkIdentFrom nameId (n.appendAfter "_root_ge")
  `(private abbrev $mhId (xs : List (BitVec 32)) (lo n : Nat) : Prop :=
      SortKit.NatMaxHeap (fun ys k => ($keyFn) (ys[k]?.getD 0#32)) xs lo n
    private abbrev $exId (xs : List (BitVec 32)) (lo n root : Nat) : Prop :=
      SortKit.NatMaxHeapExcept (fun ys k => ($keyFn) (ys[k]?.getD 0#32)) xs lo n root
    private abbrev $hpId (xs : List (BitVec 32)) (lo n root : Nat) : Prop :=
      SortKit.NatHoleParent (fun ys k => ($keyFn) (ys[k]?.getD 0#32)) xs lo n root
    private theorem $dnId {xs : List (BitVec 32)} {lo n root : Nat}
        (hmax : $exId xs lo n root)
        (h1 : 2 * root + 1 < n → ($keyFn) (xs[2 * root + 1]?.getD 0#32) ≤
          ($keyFn) (xs[root]?.getD 0#32))
        (h2 : 2 * root + 2 < n → ($keyFn) (xs[2 * root + 2]?.getD 0#32) ≤
          ($keyFn) (xs[root]?.getD 0#32)) :
        $mhId xs lo n :=
      SortKit.natMaxHeap_sift_done hmax h1 h2
    private theorem $stId {xs : List (BitVec 32)} {lo n root ch : Nat}
        (hlo : lo ≤ root) (hch : ch < n) (hrel : ch = 2 * root + 1 ∨ ch = 2 * root + 2)
        (hil : root < xs.length) (hjl : ch < xs.length)
        (hmax : $exId xs lo n root) (hpar : $hpId xs lo n root)
        (hlt : ($keyFn) (xs[root]?.getD 0#32) < ($keyFn) (xs[ch]?.getD 0#32))
        (hmaxch :
          (2 * root + 1 < n →
            ($keyFn) (xs[2 * root + 1]?.getD 0#32) ≤ ($keyFn) (xs[ch]?.getD 0#32)) ∧
          (2 * root + 2 < n →
            ($keyFn) (xs[2 * root + 2]?.getD 0#32) ≤ ($keyFn) (xs[ch]?.getD 0#32))) :
        $exId (SortKit.swapIdx xs root ch) lo n ch ∧
        $hpId (SortKit.swapIdx xs root ch) lo n ch :=
      SortKit.natMaxHeap_sift_step 0#32 ($keyFn) hlo hch hrel hil hjl hmax hpar hlt hmaxch
    private theorem $rgId {xs : List (BitVec 32)} {n : Nat} (hmh : $mhId xs 0 n) :
        ∀ j < n, ($keyFn) (xs[j]?.getD 0#32) ≤ ($keyFn) (xs[0]?.getD 0#32) :=
      SortKit.natMaxHeap_root_ge hmh)

end

end LeanQbe.T.Examples.Kissat.Proofs.Lib
