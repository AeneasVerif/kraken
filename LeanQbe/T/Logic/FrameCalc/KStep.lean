module

public import LeanQbe.T.Logic.FrameCalc.Std
public meta import LeanQbe.T.Logic.FrameCalc.Std
public import Kraken.Tactics
public meta import Kraken.Tactics
public meta import Lean.Meta.Sym.Simp

/-!
# `framecalc` Kraken `kstep` adapter

`kframe` (a `sym =>` tactic) frames the heap goal `kstep` returns for a load or store:

1. The heap goal `(Eq (?bs.At a) ⋆ ?R) m`, the coupled `?bs.length = n`, and every other goal
   sharing their metavariables (the continuation, for loads) form one root goal list.
2. The heap goal and its length goal are cleaned with `simp` (Kraken's address arithmetic and
   width matches).
3. `framecalc` frames them; facts about post-store heaps `Mem.storeInt m …` come from the `Store`
   module's heap procedure. The continuation is left in the extended context.
-/

set_option autoImplicit false

public meta section

namespace FC.KStep

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

def isHeapGoal (g : Meta.Grind.Goal) : MetaM Bool := do
  let t ← instantiateMVars (← g.mvarId.getType)
  return t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.hasExprMVar

private initialize kframeBaseThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none

private def getKFrameBaseThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← kframeBaseThmsRef.get then return thms
  let decls : Array Name := #[
    ``Int.add_zero, ``Int.zero_add,
    ``Nat.add_zero, ``Nat.zero_add, ``Nat.sub_zero,
    ``BitVec.add_zero, ``BitVec.zero_add, ``BitVec.ofInt_toInt,
    ``BitVec.ofInt_ofNat, ``BitVec.setWidth_eq, ``BitVec.extractLsb'_eq_self, ``Int64.toInt_zero,
    ``UInt64.toBitVec_ofBitVec, ``UInt64.ofBitVec_toBitVec,
    ``UInt64.toBitVec_ofNat, ``UInt64.toNat_toBitVec
  ]
  let mut thms : Sym.Simp.Theorems := {}
  for d in decls do
    thms := thms.insert (← Sym.Simp.mkTheoremFromDecl d)
  kframeBaseThmsRef.set (some thms)
  return thms

/-- `Sym.Simp.Methods` for cleaning Kraken's address arithmetic and width matches. -/
private def mkKFrameSimpMethods : MetaM Sym.Simp.Methods := do
  let ksimpThms ← ksimpExt.getTheorems
  let baseThms ← getKFrameBaseThms
  return {
    pre := Sym.Simp.zeta >> Sym.Simp.beta
    post := Sym.Simp.beta >> Sym.Simp.zeta >>
      Sym.Simp.reduceProj >> Sym.Simp.reduceMatcher >>
      Sym.Simp.evalGround >> baseThms.rewrite >> ksimpThms.rewrite
  }

/-- `Sym.simp` a goal; returns `none` if it closed it, or the (possibly unchanged) goal. -/
def simpGoal (g : MVarId) (methods : Sym.Simp.Methods) : Sym.SymM (Option MVarId) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let tShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs t)
    match ← Sym.simp tShared methods with
    | .rfl _ _ => return some g
    | .step t' pf _ _ =>
      if t'.isTrue then
        let u ← Sym.getLevel t
        g.assign (mkApp4 (mkConst ``Eq.mpr [u]) t t' pf (mkConst ``True.intro))
        return none
      else
        return some (← g.replaceTargetEq t' pf)

syntax (name := kframeTac) "kframe" : grind

/-- Pack `roots` (whose metavariables `packMvs` do not escape to any other goal) into an existential
`∃ x₁ ... xₖ, R₁ ∧ ... ∧ Rₘ`, frame it in a fresh E-graph inside the ambient `GrindTacticM` so
existential hypotheses such as `region` can open without hitting rule 4, and discharge `packMvs`
and `roots` via `Classical.choose` / `Classical.choose_spec`. -/
private def frameExistential (memId : MVarId) (roots : List MVarId) (packMvs : Array MVarId) :
    GrindTacticM (List Meta.Grind.Goal) := do
  let mctx ← getMCtx
  let packMvs := packMvs.qsort fun a b => (mctx.getDecl a).index < (mctx.getDecl b).index
  let exTy ← memId.withContext do
    let rec buildEx (i : Nat) (map : Std.HashMap MVarId Expr) : MetaM Expr := do
      if h : i < packMvs.size then
        let mv := packMvs[i]
        let d ← mv.getDecl
        let ty ← FC.substMVars map (← instantiateMVars d.type)
        withLocalDeclD d.userName ty fun x => do
          let body ← buildEx (i + 1) (map.insert mv x)
          let pred ← mkLambdaFVars #[x] body
          let u ← getLevel ty
          return mkApp2 (mkConst ``Exists [u]) ty pred
      else
        let rootTys ← roots.mapM fun r => do
          FC.substMVars map (← instantiateMVars (← r.getType))
        let rec mkAnds : List Expr → Expr
          | [] => mkConst ``True
          | [t] => t
          | t :: ts => mkApp2 (mkConst ``And) t (mkAnds ts)
        return mkAnds rootTys
    buildEx 0 {}
  let exGoal ← memId.withContext <| mkFreshExprSyntheticOpaqueMVar exTy
  let res ← FC.runFreshInAmbient exGoal.mvarId! {} (FC.frameRoots [exGoal.mvarId!])
  memId.withContext do
    let mut curPf ← instantiateMVars exGoal
    for mv in packMvs do
      let w ← mkAppM ``Classical.choose #[curPf]
      mv.assign w
      curPf ← mkAppM ``Classical.choose_spec #[curPf]
    let rec assignRoots (rs : List MVarId) (pf : Expr) : MetaM Unit := do
      match rs with
      | [] => pure ()
      | [r] => r.assign pf
      | r :: rs' =>
        r.assign (← mkAppM ``And.left #[pf])
        assignRoots rs' (← mkAppM ``And.right #[pf])
    assignRoots roots curPf
  return res

@[grind_tactic kframeTac] def evalKFrame : GrindTactic := fun _ => do
  let goals ← Elab.Tactic.Grind.getGoals
  let some memG ← goals.findM? (fun g => do return (← isHeapGoal g)) |
    throwError "kframe: no heap goal"
  let mvs ← getMVarsNoDelayed (← instantiateMVars (← memG.mvarId.getType))
  let sharing ← goals.filterM fun g => do
    if g.mvarId == memG.mvarId || mvs.contains g.mvarId then return false
    let t ← instantiateMVars (← g.mvarId.getType)
    return (← getMVarsNoDelayed t).any mvs.contains
  -- expose the heap term (look through the stepper's state `let`s) and clean only the heap
  -- predicate with `Sym.simp` (Kraken's address arithmetic and width matches); the heap term
  -- itself is left as `kstep` built it, so it stays comparable with earlier facts
  let simpMethods ← mkKFrameSimpMethods
  let memId ← memG.mvarId.withContext do
    let t ← instantiateMVars (← memG.mvarId.getType)
    let mem ← Elab.Tactic.Grind.liftGrindM (FC.normMemSym t.appArg!)
    let fn ← Elab.Tactic.Grind.liftGrindM do
      Sym.shareCommonWithoutChecks (← Sym.foldProjs t.appFn!)
    let r ← Elab.Tactic.Grind.liftGrindM (Sym.simp fn simpMethods)
    match r with
    | .rfl _ _ => memG.mvarId.replaceTargetDefEq (mkApp t.appFn! mem)
    | .step fn' pf _ _ =>
      memG.mvarId.replaceTargetEq (mkApp fn' mem) (← mkCongrFun pf mem)
  let mut roots := [memId]
  let mut contRoots := #[]
  for g in sharing do
    let t ← instantiateMVars (← g.mvarId.getType)
    if t.isAppOf `Kraken.Effects.All then
      roots := roots ++ [g.mvarId]
      contRoots := contRoots.push g.mvarId
    else if let some g' ← Elab.Tactic.Grind.liftGrindM (simpGoal g.mvarId simpMethods) then
      roots := roots ++ [g']
  -- When no continuation goal shares the heap metavariables (stores), pack the metavariables
  -- into an existential goal so `framecalc` can open `region` hypotheses without hitting rule 4.
  let canPack ← do
    if !contRoots.isEmpty then
      pure none
    else
      let mut packMvs : Array MVarId := #[]
      for r in roots do
        let ty ← instantiateMVars (← r.getType)
        for mv in ← getMVarsNoDelayed ty do
          if roots.contains mv || packMvs.contains mv then continue
          let d ← mv.getDecl
          if d.kind.isSyntheticOpaque then continue
          packMvs := packMvs.push mv
      if packMvs.isEmpty then
        pure none
      else
        let memDecl ← memId.getDecl
        let fvarsInMem (e : Expr) : Bool :=
          (e.find? fun sub => sub.isFVar && !memDecl.lctx.contains sub.fvarId!).isNone
        let memSubset (lctx : LocalContext) : Bool :=
          memDecl.lctx.foldl (init := true) fun ok decl =>
            ok && (decl.isImplementationDetail || lctx.contains decl.fvarId)
        let mvsOk ← packMvs.allM fun mv => do
          let d ← mv.getDecl
          let dTy ← instantiateMVars d.type
          if (← getMVarsNoDelayed dTy).any (!packMvs.contains ·) then
            return false
          return fvarsInMem dTy && memSubset d.lctx
        let rootsOk ← if mvsOk then
          roots.allM fun r => do
            let rDecl ← r.getDecl
            let rTy ← instantiateMVars rDecl.type
            return fvarsInMem rTy && memSubset rDecl.lctx
        else pure false
        if !rootsOk then
          pure none
        else
          let sharedOutside ← goals.anyM fun g => do
            if roots.contains g.mvarId || g.mvarId == memG.mvarId ||
                sharing.any (·.mvarId == g.mvarId) || packMvs.contains g.mvarId then
              return false
            if ← g.mvarId.isAssigned then return false
            let t ← instantiateMVars (← g.mvarId.getType)
            return (← getMVarsNoDelayed t).any packMvs.contains
          pure (if sharedOutside then none else some packMvs)
  -- framecalc's own fresh E-graph (lazy context internalisation), reusing the ambient `Sym.State`
  let res ← match canPack with
    | some packMvs => frameExistential memId roots packMvs
    | none => FC.runFreshInAmbient memId { contRoots } (FC.frameRoots roots)
  let others ← goals.filterM fun g => do
    return !(roots.contains g.mvarId) && g.mvarId != memG.mvarId &&
      !(sharing.any (·.mvarId == g.mvarId)) && !(← g.mvarId.isAssigned)
  Elab.Tactic.Grind.setGoals (others ++ res)

end FC.KStep

end
