/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
public meta import Lean.Elab.Tactic
meta import Lean.Elab.Tactic.Omega
public meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
public meta import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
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

private def arrCongrSimpNames : List Name :=
  [``ArrVals.coe_eq_get, ``ArrVals.get_ofFn_get, ``arrVals_get_set_ne_of_not_mem_get]
private def arrCongrSubNames : List Name :=
  [``ArrVals.get_set_self_get, ``ArrVals.get_set_ne_get, ``ArrVals.get_ofFn_get]
private def arrLensSimpNames : List Name :=
  [``ArrVals.get_set_self, ``ArrVals.get_set_ne, ``ArrVals.get_ofFn]

private def tryMeta (act : MetaM Bool) : MetaM Bool := do
  let st ← saveState
  try if ← act then return true catch _ => pure ()
  restoreState st; return false

private def closeDecide (g : MVarId) : MetaM Bool :=
  tryMeta <| g.withContext do
    g.assign (← mkDecideProof (← instantiateMVars (← g.getType))); return true

private def closeFast (g : MVarId) (withDec := false) (withOmega := false) : MetaM Bool := do
  if ← tryMeta (do g.refl; return true) then return true
  if ← tryMeta (do g.assumption; return true) then return true
  if withDec then if ← closeDecide g then return true
  if withOmega then
    if ← tryMeta (do
        let some g' ← g.falseOrByContra | return true
        g'.withContext do Elab.Tactic.Omega.omega (← getLocalHyps).toList g'
        g.isAssigned) then return true
  return false

private def mkSimpThmsList (names : List Name) (useArrSet := false)
    (extraFVars : List FVarId := []) : MetaM SimpTheorems := do
  let mut thms ← if useArrSet then
      match ← getSimpExtension? `arrset_simp with | some ext => ext.getTheorems | none => pure {}
    else pure {}
  thms ← simpOnlyBuiltins.foldlM (·.addConst ·) thms
  for n in names do thms ← thms.addConst n
  for fv in extraFVars do thms ← thms.add (.fvar fv) #[] (.fvar fv)
  return thms

private def dischHaOrDec (ha : FVarId) : Simp.Discharge := fun e => do
  if ← isDefEq (← ha.getType) e then return some (.fvar ha)
  try return some (← mkDecideProof e) catch _ => return none

private def dischDecOrAssump : Simp.Discharge := fun e => do
  try return some (← mkDecideProof e) catch _ => pure ()
  for d in ← getLCtx do
    if !d.isImplementationDetail then if ← isDefEq d.type e then return some d.toExpr
  return none

private def runSimpGoal (g : MVarId) (thms : SimpTheorems)
    (simprocs : Simp.SimprocsArray := #[]) (allHyps := false)
    (disch? : Option Simp.Discharge := none) : MetaM (Option MVarId) := do
  let fvs ← if allHyps then g.getNondepPropHyps else pure #[]
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false })
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simpGoal g ctx simprocs (discharge? := disch?)
    (simplifyTarget := true) (fvarIdsToSimp := fvs)).1.map (·.2)

private partial def evalTagLitList? (e : Lean.Expr) (fuel : Nat := 64) :
    MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let cur ← whnf e; let tagTy := mkConst ``ArrayFieldTag
  if cur.isAppOfArity ``List.nil 1 then return some (mkApp (mkConst ``List.nil [.zero]) tagTy)
  if cur.isAppOfArity ``List.cons 3 then
    let hd ← whnf (cur.getArg! 1)
    let some _ := hd.constName? | return none
    let some tl ← evalTagLitList? (cur.getArg! 2) (fuel - 1) | return none
    return some (mkApp3 (mkConst ``List.cons [.zero]) tagTy hd tl)
  return none

private def unrollForallMem (m : MVarId) (thm : Name) : MetaM (List MVarId) := m.withContext do
  let ty ← instantiateMVars (← m.getType)
  let .forallE _ _ (.forallE _ memP _ _) _ := ty
    | throwError "expected `∀ a ∈ as, ...`, got{indentExpr ty}"
  unless memP.isAppOfArity ``Membership.mem 5 do
    throwError "expected membership premise, got{indentExpr memP}"
  let asE := memP.getArg! 3
  let some litE ← evalTagLitList? asE | throwError "could not evaluate tag list `{asE}`"
  let mut cur := m
  if asE != litE then
    let heq ← mkDecideProof (← mkEq asE litE); let c ← mkConstWithFreshMVarLevels thm
    let (mvs, _, _) ← cur.withContext (forallMetaTelescope (← inferType c))
    let heqMv := mvs[mvs.size - 2]!
    unless ← cur.withContext (isDefEq (← inferType heqMv) (← inferType heq)) do
      throwError "unrollForallMem: failed to unify list equality"
    heqMv.mvarId!.assign heq
    let some g0 := (← cur.withContext (cur.apply (mkAppN c (mvs.extract 0 (mvs.size - 1))))).head?
      | return []
    cur := g0
  let mut out : Array MVarId := #[]; let mut todo := cur
  for _ in [:64] do
    let .forallE _ _ (.forallE _ mp _ _) _ ← todo.withContext (instantiateMVars (← todo.getType))
      | break
    let xs := (mp.getArg! 3).consumeMData
    if xs.isAppOfArity ``List.nil 1 then
      let (_, g1) ← todo.intro1; let (h, g2) ← g1.intro1
      return out.toList ++ (← g2.cases h).toList.map (·.mvarId)
    if xs.isAppOfArity ``List.cons 3 then
      let r ← todo.withContext do
        todo.rewrite (← todo.getType) (← mkConstWithFreshMVarLevels ``List.forall_mem_cons)
      let [gHd, gTl] ← (← todo.replaceTargetEq r.eNew r.eqProof).constructor
        | return out.toList ++ [todo]
      out := out.push gHd; todo := gTl
    else break
  return out.toList ++ [todo]

private def arrCongrCore (g : MVarId) : MetaM Unit := do
  let mut g := g
  let ty ← g.withContext (instantiateMVars (← g.getType))
  if ty.isEq && (ty.getArg! 1).consumeMData.isAppOfArity ``ArrSet 3 &&
      (ty.getArg! 2).consumeMData.isAppOfArity ``ArrSet 3 then
    if ← tryMeta (do g.refl; return true) then return
    let s ← saveState
    let next? ← try
        let c ← mkConstWithFreshMVarLevels ``arrSet_congr_hdr_vals
        let [gA, gR] ← g.withContext (g.apply c) | restoreState s; pure none
        gA.assumption; pure (some gR)
      catch _ => restoreState s; pure none
    g ← match next? with
      | some gR => pure gR
      | none =>
        let [gR] ← g.withContext (g.apply (← mkConstWithFreshMVarLevels ``ArrSet.congr_vals))
          | throwError "arr_congr: ArrSet.congr_vals failed"
        pure gR
  if ← tryMeta (do let (_, g1) ← g.intro1; let (_, g2) ← g1.intro1; g2.refl; return true) then
    return
  if ← tryMeta (do
      let (_, g1) ← g.intro1; let (ha, g2) ← g1.intro1
      let some g3 ← runSimpGoal g2 (← g2.withContext (mkSimpThmsList arrCongrSimpNames))
          #[] false (some (dischHaOrDec ha)) | return true
      if ← tryMeta (do g3.refl; return true) then return true
      let sp ← ({} : Simp.Simprocs).add `reduceIte (post := false)
      match ← runSimpGoal g3 (← g3.withContext (mkSimpThmsList [] false [ha])) #[sp] with
      | none => return true | some g4 => g4.refl; return true) then return
  if ← tryMeta (do
      for sg in ← unrollForallMem g ``arrVals_forall_mem_eq_of_list do
        match ← runSimpGoal sg (← sg.withContext (mkSimpThmsList arrCongrSubNames true))
            #[] true (some dischDecOrAssump) with
        | none => pure () | some sg' => if !(← closeFast sg' true true) then return false
      return true) then return
  let (a, g1) ← g.intro1; let (ha, g2) ← g1.intro1
  let some g3 ← runSimpGoal g2 (← g2.withContext (mkSimpThmsList arrCongrSimpNames))
      #[] false (some (dischHaOrDec ha)) | return
  for sg in ← g3.cases a do
    if ← tryMeta (do sg.mvarId.refl; return true) then continue
    let ha' := (sg.subst.apply (.fvar ha)).fvarId!
    sg.mvarId.withContext do
      let negPf ← mkDecideProof (mkNot (← instantiateMVars (← ha'.getType)))
      sg.mvarId.assign (← mkAppOptM ``absurd
        #[none, some (← sg.mvarId.getType), some (.fvar ha'), some negPf])

public def evalArrCongrImpl : TacticM Unit := do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  arrCongrCore g; setGoals tail

private def tryErwStep (g : MVarId) : MetaM (Option MVarId) := do
  for nm in arrLensSimpNames do
    let s ← saveState
    try
      let r ← g.withContext <| withTransparency .default do
        g.rewrite (← g.getType) (← mkConstWithFreshMVarLevels nm)
      let mut ok := true
      for m in r.mvarIds do
        if !(← closeDecide m) && !(← tryMeta (do m.assumption; return true)) then
          ok := false; break
      if ok then return some (← g.replaceTargetEq r.eNew r.eqProof)
    catch _ => pure ()
    restoreState s
  return none

private def tryApplyLensSub (g : MVarId) : MetaM Bool := do
  let tryWith (thm : Name) (withHdr : Bool) : MetaM Bool := tryMeta <| g.withContext do
    let c ← mkConstWithFreshMVarLevels thm
    let (mvs, _, resTy) ← forallMetaTelescope (← inferType c)
    unless ← isDefEq resTy (← g.getType) do return false
    let n := mvs.size
    if withHdr then mvs[n - 3]!.mvarId!.assumption
    mvs[n - 1]!.mvarId!.assumption
    unless ← closeDecide mvs[n - 2]!.mvarId! do return false
    g.assign (mkAppN c mvs); return true
  if ← tryWith ``arrLensOk_subset false then return true
  tryWith ``arrLensOk_subset_congr_hdr true

private def arrLensSubCore (g : MVarId) : MetaM Unit := do
  if ← tryApplyLensSub g then return
  let gUnf ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if ty.isAppOfArity ``ArrLensOk 3 then
      match ← withDefault (unfoldDefinition? ty) with
      | some u => g.replaceTargetDefEq u | none => pure g
    else pure g
  let (lenHyps, cfgHyps) ← gUnf.withContext do
    let mut ls : Array Lean.Expr := #[]; let mut cs : Array Lean.Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``ArrLensOk 3 then ls := ls.push d.toExpr
      else if ty.isAppOfArity ``FullHdr.CfgEq 2 then cs := cs.push d.toExpr
    return (ls, cs)
  let tryDirect (m : MVarId) : MetaM Bool := do
    if ← closeFast m then return true
    for lh in lenHyps do
      if ← tryMeta (do
          let [gMem] ← m.withContext (m.apply lh) | return false
          closeDecide gMem) then return true
    return false
  for sg in ← unrollForallMem gUnf ``arrLensOk_eq_of_list do
    let some sg0 ← runSimpGoal sg (← sg.withContext (mkSimpThmsList arrLensSimpNames))
        #[] true (some dischDecOrAssump) | continue
    let mut cur := sg0
    for _ in [:32] do
      let some cur' ← tryErwStep cur | break
      cur := cur'
    if ← tryDirect cur then continue
    let mut solved := false
    for ch in cfgHyps do
      if solved then break
      for symm in [false, true] do
        if ← tryMeta (do
            let pf ← cur.withContext (mkAppM ``expectedArrLen_congr_hdr #[ch])
            let r ← cur.withContext (cur.rewrite (← cur.getType) pf (symm := symm))
            if !r.mvarIds.isEmpty then return false
            let cur' ← cur.replaceTargetEq r.eNew r.eqProof
            if ← tryMeta (do cur'.refl; return true) then return true
            tryDirect cur') then solved := true; break
    unless solved do
      match ← runSimpGoal cur (← cur.withContext (mkSimpThmsList [] true)) #[] true with
      | none => pure ()
      | some cur' => unless ← closeFast cur' false true do throwError "arr_lens_sub failed"

public def evalArrLensSubImpl : TacticM Unit := do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  arrLensSubCore g; setGoals tail

public def closeArrPureGoalImpl (prop : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  let prop ← FC.withCtx (instantiateMVars prop)
  if prop.hasExprMVar then return none
  let some isLens ← FC.withCtx (do
      let p ← whnfR prop
      if p.isAppOfArity ``ArrLensOk 3 then return some true
      if let some (ty, lhs, _) := p.eq? then
        if ty.consumeMData.isConstOf ``ArrVals || lhs.consumeMData.isAppOfArity ``ArrSet 3 then
          return some false
      if let .forallE _ d _ _ := p then
        if d.consumeMData.isConstOf ``ArrayFieldTag then return some false
      return none) | return none
  FC.withCtx do
    try
      let m ← mkFreshExprMVar prop
      if isLens then arrLensSubCore m.mvarId! else arrCongrCore m.mvarId!
      if ← m.mvarId!.isAssigned then
        let pf ← instantiateMVars m
        unless pf.hasExprMVar do return some pf
      return none
    catch _ => return none

private def isHdrBoundsStructName (n : Name) : Bool :=
  match n with | .str _ s => s.endsWith "HdrBounds" || s.endsWith "CapBounds" | _ => false

private partial def collectHdrBoundsFields (ty pf : Lean.Expr) (pfx : String) (unfoldDimacs : Bool)
    (depth : Nat) (acc : Array (Name × Lean.Expr × Lean.Expr)) :
    MetaM (Array (Name × Lean.Expr × Lean.Expr)) := do
  let env ← getEnv
  if depth > 0 then
    if let .const sName _ := ty.consumeMData.getAppFn then
      if isStructure env sName && !isClass env sName then
        let mut cur := acc
        for fName in getStructureFieldsFlattened env sName (includeSubobjectFields := false) do
          let projPf ← mkProjection pf fName
          let projTy ← instantiateMVars (← inferType projPf)
          if ← isProp projTy then
            let subName := s!"{pfx}_{fName}"
            if let .const subS _ := projTy.consumeMData.getAppFn then
              if isHdrBoundsStructName subS then
                cur ← collectHdrBoundsFields projTy projPf subName unfoldDimacs (depth - 1) cur
                continue
            let outTy ← if unfoldDimacs then Meta.deltaExpand projTy (· == ``Ref.dimacsBound)
              else pure projTy
            cur := cur.push (Name.mkSimple subName, outTy, ← mkExpectedTypeHint projPf outTy)
        return cur
  return acc

private def collectAllHdrBounds (pfx : String) (unfoldDimacs : Bool) :
    MetaM (Array (Name × Lean.Expr × Lean.Expr)) := do
  let mut fs : Array (Name × Lean.Expr × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let .const sName _ := ty.consumeMData.getAppFn then
      if isHdrBoundsStructName sName then
        fs ← collectHdrBoundsFields ty d.toExpr s!"{pfx}{d.userName}" unfoldDimacs 3 fs
  return fs

private def assertProjectedFacts (mvarId : MVarId) (facts : Array (Name × Lean.Expr × Lean.Expr)) :
    MetaM MVarId := do
  let mut g := mvarId
  for (nm, ty, pf) in facts do g := (← (← g.assert nm ty pf).intro1P).2
  return g

public def evalHdrBoundsImpl (hb? : Option Term) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let facts ← match hb? with
    | some hbStx =>
      let pf ← elabTerm hbStx none
      collectHdrBoundsFields (← instantiateMVars (← inferType pf)) pf "hb" true 3 #[]
    | none => collectAllHdrBounds "" true
  if facts.isEmpty then throwError "hdr_bounds: no `*HdrBounds` or `*CapBounds` hypothesis found"
  replaceMainGoal [← assertProjectedFacts g facts]

private def cfgCapFieldPairs : List (Name × Name) := [
  (``FullHdrCfg.max_vars, ``FullHdr.max_vars), (``FullHdrCfg.arena_cap, ``FullHdr.arena_cap),
  (``FullHdrCfg.wcap, ``FullHdr.wcap), (``FullHdrCfg.min_depth, ``FullHdr.min_depth),
  (``FullHdrCfg.delayed_cap, ``FullHdr.delayed_cap), (``FullHdrCfg.red_cap, ``FullHdr.red_cap),
  (``FullHdrCfg.extend_cap, ``FullHdr.extend_cap),
  (``FullHdrCfg.scratch_cap, ``FullHdr.scratch_cap)]

private def collectCfgCapEqs : MetaM (Array (Name × Lean.Expr × Lean.Expr)) := do
  let mut out : Array (Name × Lean.Expr × Lean.Expr) := #[]; let mut idx := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty' := (← instantiateMVars d.type).consumeMData
    if ty'.isAppOfArity ``FullHdr.CfgEq 2 then
      let (h1, h2) := (ty'.getArg! 0, ty'.getArg! 1)
      for (cf, hf) in cfgCapFieldPairs do
        let eqTy ← mkEq (mkApp (mkConst hf) h2) (mkApp (mkConst hf) h1)
        let eqPf ← mkExpectedTypeHint (← mkAppM ``congrArg #[mkConst cf, d.toExpr]) eqTy
        out := out.push (Name.mkSimple s!"_hcfg_{idx}", eqTy, eqPf); idx := idx + 1
  return out

private def collectScalarEqFVars : MetaM (Array FVarId) := do
  let mut out : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (eqTy, _, _) := (← instantiateMVars d.type).consumeMData.eq? then
      let fn := eqTy.consumeMData.getAppFn
      if fn.isConstOf ``BitVec || fn.isConstOf ``Nat then out := out.push d.fvarId
  return out

private partial def solveHdrBoundsGoal (mvarId : MVarId) (eqIds : Array FVarId)
    (depth : Nat := 3) : MetaM Unit := do
  let ty ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  if depth > 0 then
    if let .const sName _ := ty.consumeMData.getAppFn then
      if isStructure (← getEnv) sName && !isClass (← getEnv) sName then
        for sg in ← mvarId.constructor do solveHdrBoundsGoal sg eqIds (depth - 1)
        return
  if ← closeFast mvarId then return
  let mut cur := mvarId
  for fid in eqIds do
    let s ← saveState
    try
      let r ← cur.withContext (cur.rewrite (← cur.getType) (.fvar fid))
      if r.mvarIds.isEmpty then
        cur ← cur.replaceTargetEq r.eNew r.eqProof
        if ← tryMeta (do cur.refl; return true) then return
      else restoreState s
    catch _ => restoreState s
  if ← closeFast cur then return
  let thms ← cur.withContext (mkSimpThmsList [``Ref.dimacsBound])
  match ← runSimpGoal cur thms #[] true with
  | none => return
  | some cur' => unless ← closeFast cur' false true do throwError "hdr_bounds_preserve failed"

public def evalHdrBoundsPreserveImpl : TacticM Unit := do
  let g0 :: tail ← getGoals | throwNoGoalsToBeSolved
  let (facts, cfgEqs) ← g0.withContext do
    return (← collectAllHdrBounds "_hb_" false, ← collectCfgCapEqs)
  let g1 ← assertProjectedFacts g0 (facts ++ cfgEqs)
  solveHdrBoundsGoal g1 (← g1.withContext collectScalarEqFVars) 3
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
