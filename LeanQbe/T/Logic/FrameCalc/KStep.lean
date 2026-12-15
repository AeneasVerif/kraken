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
set_option compiler.extract_closed false
set_option genInjectivity false
set_option genSizeOf false
set_option genSizeOfSpec false

public meta section

namespace FC.KStep

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTacticM GrindTactic)

@[noinline] private def instExpr (e : Expr) : MetaM Expr :=
  instantiateMVars e

@[inline] private def instPure (mctx : MetavarContext) (e : Expr) : Expr :=
  if !e.hasMVar then e else (instantiateMVarsCore mctx e).1

@[noinline] private def mvarType (g : MVarId) : MetaM Expr := do
  instExpr (← g.getType)

@[noinline] private def assignMVar (g : MVarId) (val : Expr) : MetaM Unit :=
  modifyMCtx fun m => Lean.assignExp m g val

@[noinline] private def throwNoHeapGoal {α : Type} : MetaM α := do
  throw (.error (← getRef) (MessageData.ofFormat "kframe: no heap goal"))

private def isHeapGoalPure (mctx : MetavarContext) (g : Meta.Grind.Goal) : Bool :=
  match mctx.findDecl? g.mvarId with
  | some d =>
    let t := instPure mctx d.type
    t.getAppFn.isConstOf ``Std.ExtHashMap.sep && t.hasExprMVar
  | none => false

def isHeapGoal (g : Meta.Grind.Goal) : MetaM Bool := do
  return isHeapGoalPure (← getMCtx) g

private initialize kframeBaseThmsRef : IO.Ref (Option Sym.Simp.Theorems) ← IO.mkRef none

private partial def insertBaseThms (ds : List Name) (thms : Sym.Simp.Theorems) :
    MetaM Sym.Simp.Theorems := do
  match ds with
  | [] => return thms
  | d :: rest =>
    let thm ← Sym.Simp.mkTheoremFromDecl d
    insertBaseThms rest (thms.insert thm)

private def getKFrameBaseThms : MetaM Sym.Simp.Theorems := do
  if let some thms ← kframeBaseThmsRef.get then return thms
  let decls : List Name := [
    ``Int.add_zero, ``Int.zero_add,
    ``Nat.add_zero, ``Nat.zero_add, ``Nat.sub_zero,
    ``BitVec.add_zero, ``BitVec.zero_add, ``BitVec.ofInt_toInt,
    ``BitVec.ofInt_ofNat, ``BitVec.setWidth_eq, ``BitVec.extractLsb'_eq_self, ``Int64.toInt_zero,
    ``UInt64.toBitVec_ofBitVec, ``UInt64.ofBitVec_toBitVec,
    ``UInt64.toBitVec_ofNat, ``UInt64.toNat_toBitVec
  ]
  let thms ← insertBaseThms decls {}
  kframeBaseThmsRef.set (some thms)
  return thms

@[noinline] private partial def runSimprocs (ss : List Sym.Simp.Simproc) (e : Expr) :
    Sym.Simp.SimpM Sym.Simp.Result :=
  match ss with
  | [] => return .rfl
  | [s] => s e
  | s :: rest => (s >> runSimprocs rest) e

/-- `Sym.Simp.Methods` for cleaning Kraken's address arithmetic and width matches. -/
private def mkKFrameSimpMethods : MetaM Sym.Simp.Methods := do
  let ksimpThms ← ksimpExt.getTheorems
  let baseThms ← getKFrameBaseThms
  return {
    pre := runSimprocs [Sym.Simp.zeta, Sym.Simp.beta]
    post := runSimprocs [
      Sym.Simp.beta, Sym.Simp.zeta, Sym.Simp.reduceProj, Sym.Simp.reduceMatcher,
      Sym.Simp.evalGround, baseThms.rewrite, ksimpThms.rewrite
    ]
  }

@[noinline] private def runSymSimp (e : Expr) (methods : Sym.Simp.Methods) :
    Sym.SymM Sym.Simp.Result := do
  let eShared ← Sym.shareCommonWithoutChecks (← Sym.foldProjs e)
  Sym.simp eShared methods

@[noinline] private def applySimpGoalRes (g : MVarId) (t : Expr) (r : Sym.Simp.Result) :
    MetaM (Option MVarId) := do
  match r with
  | .rfl _ _ => return some g
  | .step t' pf _ _ =>
    if t'.isTrue then
      let u ← getLevel t
      assignMVar g (mkApp4 (mkConst ``Eq.mpr [u]) t t' pf (mkConst ``True.intro))
      return none
    else
      return some (← g.replaceTargetEq t' pf)

/-- `Sym.simp` a goal; returns `none` if it closed it, or the (possibly unchanged) goal. -/
@[noinline] def simpGoal (g : MVarId) (methods : Sym.Simp.Methods) : Sym.SymM (Option MVarId) :=
  g.withContext do
    let t ← mvarType g
    let r ← runSymSimp t methods
    applySimpGoalRes g t r

syntax (name := kframeTac) "kframe" : grind

private partial def hasMVarList (ms : List MVarId) (mv : MVarId) : Bool :=
  match ms with
  | [] => false
  | m :: rest => m == mv || hasMVarList rest mv

private partial def hasMVarArr (ms : Array MVarId) (mv : MVarId) (i : Nat := 0) : Bool :=
  if h : i < ms.size then
    ms[i] == mv || hasMVarArr ms mv (i + 1)
  else false

private partial def anyMVarMatch (xs ys : Array MVarId) (want : Bool) (i : Nat := 0) : Bool :=
  if h : i < xs.size then
    (hasMVarArr ys xs[i] == want) || anyMVarMatch xs ys want (i + 1)
  else false

private partial def hasGoalMVar (gs : List Meta.Grind.Goal) (mv : MVarId) : Bool :=
  match gs with
  | [] => false
  | g :: rest => g.mvarId == mv || hasGoalMVar rest mv

private partial def lookupMVar (map : List (MVarId × Expr)) (id : MVarId) : Option Expr :=
  match map with
  | [] => none
  | (k, v) :: rest => if k == id then some v else lookupMVar rest id

@[noinline] private def substMVarPairs (map : List (MVarId × Expr)) (e : Expr) : MetaM Expr := do
  let e ← instExpr e
  if map.isEmpty || !e.hasMVar then return e
  return e.replace fun
    | .mvar id => lookupMVar map id
    | _ => none

private partial def insertMVarByIdx (mctx : MetavarContext) (mv : MVarId) (idx : Nat) :
    List MVarId → List MVarId
  | [] => [mv]
  | x :: xs =>
    if idx < (mctx.getDecl x).index then mv :: x :: xs
    else x :: insertMVarByIdx mctx mv idx xs

private partial def sortMVarIds (mctx : MetavarContext) (mvs : Array MVarId) (i : Nat)
    (acc : List MVarId) : List MVarId :=
  if h : i < mvs.size then
    let mv := mvs[i]
    sortMVarIds mctx mvs (i + 1) (insertMVarByIdx mctx mv (mctx.getDecl mv).index acc)
  else acc

private partial def buildAnds (roots : List MVarId) (map : List (MVarId × Expr)) : MetaM Expr := do
  match roots with
  | [] => return mkConst ``True
  | [r] => substMVarPairs map (← r.getType)
  | r :: rs =>
    let t ← substMVarPairs map (← r.getType)
    let rest ← buildAnds rs map
    return mkApp2 (mkConst ``And) t rest

private partial def buildEx (mvs : List MVarId) (roots : List MVarId)
    (map : List (MVarId × Expr)) : MetaM Expr := do
  match mvs with
  | [] => buildAnds roots map
  | mv :: rest =>
    let d ← mv.getDecl
    let ty ← substMVarPairs map d.type
    withLocalDeclNoLocalInstanceUpdate d.userName .default ty fun x => do
      let body ← buildEx rest roots ((mv, x) :: map)
      let pred ← mkLambdaFVars #[x] body
      let u ← getLevel ty
      return mkApp2 (mkConst ``Exists [u]) ty pred

private partial def assignPackMvs (mvs : List MVarId) (curPf : Expr) : MetaM Expr := do
  match mvs with
  | [] => return curPf
  | mv :: rest =>
    let w ← mkAppM ``Classical.choose #[curPf]
    assignMVar mv w
    let nextPf ← mkAppM ``Classical.choose_spec #[curPf]
    assignPackMvs rest nextPf

private partial def assignRoots (rs : List MVarId) (pf : Expr) : MetaM Unit := do
  match rs with
  | [] => pure ()
  | [r] => assignMVar r pf
  | r :: rs' =>
    assignMVar r (← mkAppM ``And.left #[pf])
    assignRoots rs' (← mkAppM ``And.right #[pf])

@[noinline] private def mkExGoalMeta (memId : MVarId) (roots : List MVarId)
    (packMvs : Array MVarId) : MetaM (List MVarId × Expr) := do
  let sortedMvs := sortMVarIds (← getMCtx) packMvs 0 []
  let exGoal ← memId.withContext do
    let exTy ← buildEx sortedMvs roots []
    mkFreshExprSyntheticOpaqueMVar exTy
  return (sortedMvs, exGoal)

@[noinline] private def dischargeExGoalMeta (memId : MVarId) (sortedMvs roots : List MVarId)
    (exGoal : Expr) : MetaM Unit :=
  memId.withContext do
    let curPf ← assignPackMvs sortedMvs (← instExpr exGoal)
    assignRoots roots curPf

/-- Pack `roots` (whose metavariables `packMvs` do not escape to any other goal) into an existential
`∃ x₁ ... xₖ, R₁ ∧ ... ∧ Rₘ`, frame it in a fresh E-graph inside the ambient `GrindTacticM` so
existential hypotheses such as `region` can open without hitting rule 4, and discharge `packMvs`
and `roots` via `Classical.choose` / `Classical.choose_spec`. -/
@[noinline] private def frameExistential (memId : MVarId) (roots : List MVarId)
    (packMvs : Array MVarId) : GrindTacticM (List Meta.Grind.Goal) := do
  let (sortedMvs, exGoal) ← mkExGoalMeta memId roots packMvs
  let res ← FC.runFreshInAmbient exGoal.mvarId! {} (FC.frameRoots [exGoal.mvarId!])
  dischargeExGoalMeta memId sortedMvs roots exGoal
  return res

private partial def findHeapGoal (mctx : MetavarContext) (goals : List Meta.Grind.Goal) :
    Option Meta.Grind.Goal :=
  match goals with
  | [] => none
  | g :: rest =>
    if isHeapGoalPure mctx g then some g
    else findHeapGoal mctx rest

private partial def collectSharing (mctx : MetavarContext) (goals : List Meta.Grind.Goal)
    (memId : MVarId) (mvs : Array MVarId) (accRev : List Meta.Grind.Goal) :
    MetaM (List Meta.Grind.Goal) := do
  match goals with
  | [] => return accRev.reverse
  | g :: rest =>
    let keep ←
      if g.mvarId == memId || hasMVarArr mvs g.mvarId then pure false
      else do
        let t := (mctx.getDecl g.mvarId).type
        pure (anyMVarMatch (← getMVarsNoDelayed t) mvs true)
    collectSharing mctx rest memId mvs (if keep then g :: accRev else accRev)

private partial def collectPackMvsArr (mctx : MetavarContext) (roots : List MVarId)
    (mvs : Array MVarId) (i : Nat) (acc : Array MVarId) : Array MVarId :=
  if h : i < mvs.size then
    let mv := mvs[i]
    let acc' :=
      if hasMVarList roots mv || hasMVarArr acc mv then acc
      else if (mctx.getDecl mv).kind.isSyntheticOpaque then acc
      else acc.push mv
    collectPackMvsArr mctx roots mvs (i + 1) acc'
  else acc

private partial def collectPackMvs (mctx : MetavarContext) (allRoots : List MVarId)
    (rem : List MVarId) (acc : Array MVarId) : MetaM (Array MVarId) := do
  match rem with
  | [] => return acc
  | r :: rest =>
    let ty := (mctx.getDecl r).type
    let acc' := collectPackMvsArr mctx allRoots (← getMVarsNoDelayed ty) 0 acc
    collectPackMvs mctx allRoots rest acc'

private def fvarsInLCtx (lctx : LocalContext) (e : Expr) : Bool :=
  (e.find? fun sub => sub.isFVar && !lctx.contains sub.fvarId!).isNone

private partial def lctxSubsetArr (memLCtx : LocalContext) (fvars : Array FVarId)
    (target : LocalContext) (i : Nat) : Bool :=
  if h : i < fvars.size then
    let ok := match memLCtx.find? fvars[i] with
      | some decl => decl.isImplementationDetail || target.contains decl.fvarId
      | none => true
    ok && lctxSubsetArr memLCtx fvars target (i + 1)
  else true

private partial def checkPackMvsOk (mctx : MetavarContext) (memLCtx : LocalContext)
    (memFVars : Array FVarId) (packMvs : Array MVarId) (i : Nat) : MetaM Bool := do
  if h : i < packMvs.size then
    let d := mctx.getDecl packMvs[i]
    let dTy := instPure mctx d.type
    if !(fvarsInLCtx memLCtx dTy && lctxSubsetArr memLCtx memFVars d.lctx 0) then return false
    if anyMVarMatch (← getMVarsNoDelayed dTy) packMvs false then return false
    checkPackMvsOk mctx memLCtx memFVars packMvs (i + 1)
  else return true

private partial def checkRootsOk (mctx : MetavarContext) (memLCtx : LocalContext)
    (memFVars : Array FVarId) (roots : List MVarId) : Bool :=
  match roots with
  | [] => true
  | r :: rest =>
    let rDecl := mctx.getDecl r
    let rTy := instPure mctx rDecl.type
    fvarsInLCtx memLCtx rTy && lctxSubsetArr memLCtx memFVars rDecl.lctx 0 &&
      checkRootsOk mctx memLCtx memFVars rest

private partial def checkSharedOutside (mctx : MetavarContext) (goals : List Meta.Grind.Goal)
    (roots : List MVarId) (memGId : MVarId) (sharing : List Meta.Grind.Goal)
    (packMvs : Array MVarId) : MetaM Bool := do
  match goals with
  | [] => return false
  | g :: rest =>
    let mv := g.mvarId
    if hasMVarList roots mv || mv == memGId || hasGoalMVar sharing mv || hasMVarArr packMvs mv ||
        (mctx.getExprAssignmentExp mv).isSome then
      checkSharedOutside mctx rest roots memGId sharing packMvs
    else
      let t := (mctx.getDecl mv).type
      if anyMVarMatch (← getMVarsNoDelayed t) packMvs true then return true
      else checkSharedOutside mctx rest roots memGId sharing packMvs

@[noinline] private def findPackMVs (goals : List Meta.Grind.Goal) (memGId : MVarId)
    (sharing : List Meta.Grind.Goal) (memId : MVarId) (roots : List MVarId)
    (contRoots : Array MVarId) : MetaM (Option (Array MVarId)) := do
  if !contRoots.isEmpty then return none
  let mctx ← getMCtx
  let packMvs ← collectPackMvs mctx roots roots #[]
  if packMvs.isEmpty then return none
  let memDecl := mctx.getDecl memId
  let memFVars := memDecl.lctx.getFVarIds
  if !checkRootsOk mctx memDecl.lctx memFVars roots then return none
  let ok ← checkPackMvsOk mctx memDecl.lctx memFVars packMvs 0
  if !ok then return none
  let shared ← checkSharedOutside mctx goals roots memGId sharing packMvs
  return if shared then none else some packMvs

private partial def collectOthers (mctx : MetavarContext) (goals : List Meta.Grind.Goal)
    (roots : List MVarId) (memGId : MVarId) (sharing : List Meta.Grind.Goal)
    (accRev : List Meta.Grind.Goal) : List Meta.Grind.Goal :=
  match goals with
  | [] => accRev.reverse
  | g :: rest =>
    let mv := g.mvarId
    let keep := !hasMVarList roots mv && mv != memGId && !hasGoalMVar sharing mv &&
      (mctx.getExprAssignmentExp mv).isNone
    collectOthers mctx rest roots memGId sharing (if keep then g :: accRev else accRev)

private partial def collectRootsSym (gs : List Meta.Grind.Goal) (simpMethods : Sym.Simp.Methods)
    (rootsRev : List MVarId) (contRoots : Array MVarId) :
    Sym.SymM (List MVarId × Array MVarId) := do
  match gs with
  | [] => return (rootsRev.reverse, contRoots)
  | g :: rest =>
    let t ← mvarType g.mvarId
    if t.isAppOf `Kraken.Effects.All then
      collectRootsSym rest simpMethods (g.mvarId :: rootsRev) (contRoots.push g.mvarId)
    else
      match ← simpGoal g.mvarId simpMethods with
      | some g' => collectRootsSym rest simpMethods (g' :: rootsRev) contRoots
      | none => collectRootsSym rest simpMethods rootsRev contRoots

@[noinline] private def applyMemSimpRes (g : MVarId) (fn mem : Expr) (r : Sym.Simp.Result) :
    MetaM MVarId := do
  match r with
  | .rfl _ _ => g.replaceTargetDefEq (mkApp fn mem)
  | .step fn' pf _ _ => g.replaceTargetEq (mkApp fn' mem) (← mkCongrFun pf mem)

@[noinline] private def prepGoalsSym (memGId : MVarId) (sharing : List Meta.Grind.Goal)
    (simpMethods : Sym.Simp.Methods) : Sym.SymM (MVarId × List MVarId × Array MVarId) := do
  let memId ← memGId.withContext do
    let t ← mvarType memGId
    let mem ← FC.normMemSym t.appArg!
    let r ← runSymSimp t.appFn! simpMethods
    applyMemSimpRes memGId t.appFn! mem r
  let (roots, contRoots) ← collectRootsSym sharing simpMethods [memId] #[]
  return (memId, roots, contRoots)

@[noinline] private def findHeapAndSharing (goals : List Meta.Grind.Goal) :
    MetaM (MVarId × List Meta.Grind.Goal × Sym.Simp.Methods) := do
  let mctx ← getMCtx
  let some memG := findHeapGoal mctx goals | throwNoHeapGoal
  let mvs ← getMVarsNoDelayed (mctx.getDecl memG.mvarId).type
  let sharing ← collectSharing mctx goals memG.mvarId mvs []
  let simpMethods ← mkKFrameSimpMethods
  return (memG.mvarId, sharing, simpMethods)

@[grind_tactic kframeTac] def evalKFrame : GrindTactic := fun _ => do
  let goals ← Elab.Tactic.Grind.getGoals
  let (memGId, sharing, simpMethods) ← findHeapAndSharing goals
  -- expose the heap term (look through the stepper's state `let`s) and clean only the heap
  -- predicate with `Sym.simp` (Kraken's address arithmetic and width matches); the heap term
  -- itself is left as `kstep` built it, so it stays comparable with earlier facts
  let (memId, roots, contRoots) ←
    Elab.Tactic.Grind.liftGrindM (prepGoalsSym memGId sharing simpMethods)
  -- When no continuation goal shares the heap metavariables (stores), pack the metavariables
  -- into an existential goal so `framecalc` can open `region` hypotheses without hitting rule 4.
  let canPack ← findPackMVs goals memGId sharing memId roots contRoots
  -- framecalc's own fresh E-graph (lazy context internalisation), reusing the ambient `Sym.State`
  let res ← match canPack with
    | some packMvs => frameExistential memId roots packMvs
    | none => FC.runFreshInAmbient memId { contRoots } (FC.frameRoots roots)
  let mctx ← getMCtx
  Elab.Tactic.Grind.setGoals (collectOthers mctx goals roots memGId sharing [] ++ res)

end FC.KStep

end
