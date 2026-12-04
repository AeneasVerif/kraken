module

public import LeanQbe.T.Logic.C0HeadStepRules
public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.C0StepTactics
public import LeanQbe.T.Logic.C0StepAttr
public import LeanQbe.T.Logic.FrameCalc.HeadCore
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.C0StepAttr
public meta import LeanQbe.T.Logic.C0StepRules
public meta import LeanQbe.T.Logic.C0StepTactics
public meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# `C0HeadStepTactics`: Legacy `C0HeadStep` Memory Solver, `c0_m*`, and Guard Extensions

Core `O(1)` head-only steppers (`c0_hstep*`, `c0_hsteps*`, `c0_hcall`) now live in
`LeanQbe.T.Logic.FrameCalc.HeadCore`. This module plugs legacy `headMemSolveRes` into
`FC.HeadCore.headMemSolverRef` and keeps `c0_m*`, `c0_split`, `c0_to_group`, `c0_guard_exit*`,
`c0_hstraight (exit := ...)`, and `c0_join_ite` compatible for existing callers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.C0HeadStep

open LeanQbe.T
open Lean Meta Elab Tactic

/-! ## 1. Two-Level `(footprintHead, AddrKey)` Memory Solver (`O(1)` Dispatch) -/

private meta def footprints : TacticM (Array Name) := withMainContext do
  let mut keys : Array Name := #[]
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 3 then
      for c in FC.Head.sepClauses t.appFn! do
        if let some k := c.getAppFn.consumeMData.constName? then
          unless keys.contains k do keys := keys.push k
  return keys

private meta def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  if ← g.isAssigned then return true
  let s ← saveState
  try
    setGoals [g]; evalTactic tac
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

private meta def closeFrameFast (g : MVarId) : TacticM Bool := do
  if ← g.isAssigned then return true
  let s ← saveState
  try withReducible g.assumption; return true
  catch _ => s.restore; withReducible (closeWith g (← `(tactic| c0_frame)))

private meta def closeBoundFast (g : MVarId) (useBound : Bool := true) : TacticM Bool := do
  if ← g.isAssigned then return true
  let s ← saveState
  try g.assumption; return true catch _ => s.restore
  let s2 ← saveState
  try g.refl; return true catch _ => s2.restore
  if useBound then closeWith g (← `(tactic| c0_bound)) else return false

private meta def ppGoalType (g : MVarId) : TacticM String :=
  g.withContext do return (← Meta.ppExpr (← instantiateMVars (← g.getType))).pretty

private meta inductive MemTryRes where
  | ok | applyFailed | frameFailed (msg : String) | sideFailed (msg : String)
  | unassigned (msg : String)

private meta def tryHeadMemLemma (g : MVarId) (nm : Name) (useBound : Bool := true) :
    TacticM MemTryRes := do
  let s ← saveState
  let gs ← try withReducible <| g.apply (← mkConstWithFreshMVarLevels nm)
    catch _ => s.restore; return .applyFailed
  for g' in gs do
    let rawTy ← instantiateMVars (← g'.getType)
    let ty := rawTy.consumeMData
    if ty.isAppOf ``Std.ExtHashMap.sep then
      let g'' ← if rawTy.isMData then g'.change ty (checkDefEq := false) else pure g'
      unless ← closeFrameFast g'' do
        let msg ← ppGoalType g''; s.restore; return .frameFailed msg
  for g' in gs do
    if ← g'.isAssigned then continue
    let rawTy ← instantiateMVars (← g'.getType)
    let g'' ← if rawTy.isMData then g'.change rawTy.consumeMData (checkDefEq := false) else pure g'
    if ← isProp (← g''.getType) then
      unless ← closeBoundFast g'' useBound do
        let msg ← ppGoalType g''; s.restore; return .sideFailed msg
  for g' in gs do
    unless ← g'.isAssigned do
      let msg ← ppGoalType g'; s.restore; return .unassigned msg
  return .ok

private meta def formatHeadMemDiag (isLoad : Bool) (goalStr : String) (keys untagged : Array Name)
    (triedCount : Nat) (nearMisses : Array String) : String :=
  let attr := if isLoad then "c0_load" else "c0_store"
  let header := s!"c0_hstep: no @[{attr}] lemma closed:\n  {goalStr}"
  let fpLine :=
    if keys.isEmpty then "\nfootprints: none (no separation-logic `⋆` hypothesis in local context)"
    else s!"\nfootprints: {keys}"
  let untaggedLine :=
    if untagged.isEmpty then "" else s!"\nuntagged footprints (missing @[{attr}]?): {untagged}"
  let detailLine :=
    if !nearMisses.isEmpty then
      let shown := nearMisses.toList.take 4
      let extra := if nearMisses.size > 4 then s!"\n  ... ({nearMisses.size - 4} more)" else ""
      "\ncandidate failures:\n" ++ String.intercalate "\n" shown ++ extra
    else if triedCount > 0 then
      s!"\nchecked {triedCount} @[{attr}] lemma(s), none matched the goal address/type"
    else ""
  header ++ fpLine ++ untaggedLine ++ detailLine

/-- Close a `loadVal m t addr = some ?v` (`isLoad := true`) or
`storeOk m t addr ∧ (?P ⋆ ?R) (storeMem m t addr val)` goal using two-level
`(footprintHead, AddrKey)` dispatch (`O(1)` on normal loads/stores), with a full-footprint
fallback on miss for reducible/`let`-bound address aliases. -/
meta def headMemSolveRes (isLoad : Bool) (g : MVarId) (addr : Lean.Expr)
    (useBound : Bool := true) : TacticM (Except String Unit) := do
  setGoals [g]
  let keys ← footprints
  let env ← getEnv
  let mut tried : NameSet := {}
  let mut triedCount : Nat := 0
  let mut nearMisses : Array String := #[]
  let tryBatch (lems : Array Name) (tried : NameSet) (cnt : Nat) (near : Array String) :
      TacticM (Bool × NameSet × Nat × Array String) := do
    let mut tr := tried; let mut c := cnt; let mut nmArr := near
    for nm in lems do
      if tr.contains nm then continue
      tr := tr.insert nm; c := c + 1
      match ← tryHeadMemLemma g nm useBound with
      | .ok => return (true, tr, c, nmArr)
      | .applyFailed => pure ()
      | .frameFailed s => nmArr := nmArr.push s!"  - `{nm}`: frame failed: {s}"
      | .sideFailed s => nmArr := nmArr.push s!"  - `{nm}`: side goal failed: {s}"
      | .unassigned s => nmArr := nmArr.push s!"  - `{nm}`: unassigned goal: {s}"
    return (false, tr, c, nmArr)
  -- Pass 1: `O(1)` two-level `(footprintHead, AddrKey)` bucket lookup across all footprints
  for k in keys do
    let (ok, tr, c, nr) ← tryBatch (C0Step.c0MemLemmasForAddr env isLoad k addr)
      tried triedCount nearMisses
    tried := tr; triedCount := c; nearMisses := nr
    if ok then return .ok ()
  -- Pass 2: Completeness fallback for any untried lemmas (reducible/`let`-bound aliases)
  let mut untagged : Array Name := #[]
  for k in keys do
    let allLems := C0Step.c0MemLemmas env isLoad k
    if allLems.isEmpty then untagged := untagged.push k
    let (ok, tr, c, nr) ← tryBatch allLems tried triedCount nearMisses
    tried := tr; triedCount := c; nearMisses := nr
    if ok then return .ok ()
  return .error (formatHeadMemDiag isLoad (← ppGoalType g) keys untagged triedCount nearMisses)

/-- Throwing variant of `headMemSolveRes`. -/
meta def headMemSolve (isLoad : Bool) (g : MVarId) (addr : Lean.Expr)
    (useBound : Bool := true) : TacticM Unit := do
  match ← headMemSolveRes isLoad g addr useBound with
  | .ok () => pure ()
  | .error msg => throwError msg

meta initialize
  FC.HeadCore.headMemSolverRef.set fun isLoad g addr useBound =>
    headMemSolveRes isLoad g addr useBound

/-! ## 2. Legacy `C0Step`-Backed `MData`-Clean Compatibility Tactics -/

private meta def stepOnceClean : TacticM Bool := do
  let g0 ← getMainGoal
  let (g, _) ← FC.Head.unwrapGoalMData g0
  if g != g0 then replaceMainGoal [g]
  let ok ← LeanQbe.T.C0Step.stepOnce
  if ok then
    setGoals (← (← getUnsolvedGoals).mapM fun g' => Prod.fst <$> FC.Head.unwrapGoalMData g')
  return ok

private meta partial def c0StepsLoop (strictMem : Bool) (fuel : Nat) :
    TacticM (Bool × Option String) := do
  if fuel = 0 then return (false, none)
  let gs ← getUnsolvedGoals
  let mut out : Array MVarId := #[]
  let mut anyProgressed := false
  let mut firstMemErr : Option String := none
  for g in gs do
    if ← g.isAssigned then continue
    let (g, _) ← FC.Head.unwrapGoalMData g
    setGoals [g]
    let sStep ← saveState
    try
      if ← LeanQbe.T.C0Step.stepOnce then
        anyProgressed := true
        setGoals (← (← getUnsolvedGoals).mapM fun g' => Prod.fst <$> FC.Head.unwrapGoalMData g')
        let (_, subErr) ← c0StepsLoop strictMem (fuel - 1)
        if firstMemErr.isNone then firstMemErr := subErr
        out := out ++ (← getUnsolvedGoals)
      else
        out := out.push g
    catch e =>
      sStep.restore
      let msg ← e.toMessageData.toString
      trace[c0_step] "{msg}"
      if strictMem then throw e
      if firstMemErr.isNone then firstMemErr := some msg
      out := out.push g
  setGoals out.toList
  return (anyProgressed, firstMemErr)

private meta def c0StepsClean (fuel : Nat) (strictMem : Bool := false) : TacticM Unit := do
  let (progressed, err?) ← c0StepsLoop strictMem fuel
  if !progressed then
    if let some msg := err? then throwError msg

private meta def unwrapStepGoal (stripInner : Bool) (g : MVarId) : TacticM (MVarId × Lean.Expr) :=
  if stripInner then FC.Head.unwrapGoalMData g else FC.Head.unwrapOuterMData g

private meta def stepOnceCompat (stripInner : Bool) : TacticM Bool :=
  if stripInner then stepOnceClean else LeanQbe.T.C0Step.stepOnce

private meta partial def c0SplitLoop (stripInner : Bool) (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then return
  let g0 ← getMainGoal
  let (g, ty) ← unwrapStepGoal stripInner g0
  if g != g0 then replaceMainGoal [g]
  if FC.Head.isWpHeadExpr ty ``LeanQbe.T.Expr.jnz then
    let _ ← stepOnceCompat stripInner
    return
  if ← stepOnceCompat stripInner then c0SplitLoop stripInner (fuel - 1)

private meta partial def c0ToGroupLoop (stripInner : Bool) (fuel : Nat) : TacticM Unit := do
  if fuel = 0 then
    if stripInner then
      setGoals (← (← getUnsolvedGoals).mapM fun g' => Prod.fst <$> FC.Head.unwrapGoalMData g')
    return
  let mut out : Array MVarId := #[]
  for g in ← getUnsolvedGoals do
    if ← g.isAssigned then continue
    let (g, ty) ← unwrapStepGoal stripInner g
    setGoals [g]
    if FC.Head.isWpHeadExpr ty ``LeanQbe.T.Expr.group then
      out := out.push g
    else if ← stepOnceCompat stripInner then
      c0ToGroupLoop stripInner (fuel - 1)
      out := out ++ (← getUnsolvedGoals)
    else out := out.push g
  setGoals out.toList

/-- Single `C0Step.stepOnce` step with outer and inner `Expr`-argument `MData` stripping. -/
elab "c0_mstep" : tactic => do
  unless ← stepOnceClean do throwError "c0_mstep: no step applies"

/-- Full `C0Step.steps` executor with outer and inner `MData` stripping. -/
elab "c0_msteps" : tactic => c0StepsClean 10000

/-- Strict `C0Step.steps` executor with outer and inner `MData` stripping. -/
elab "c0_msteps!" : tactic => c0StepsClean 10000 (strictMem := true)

/-- Step straight-line ops on the main goal via `C0Step.stepOnce` until the next `Expr.jnz`. -/
elab "c0_msplit" : tactic => c0SplitLoop true 100

/-- Step all goals via `C0Step.stepOnce`, stopping each branch at `Expr.group`. -/
elab "c0_mto_group" : tactic => c0ToGroupLoop true 500

/-- Step straight-line ops on the main goal via `C0Step.stepOnce` until the next `Expr.jnz`. -/
elab "c0_split" : tactic => c0SplitLoop false 100

/-- Step all goals via `C0Step.stepOnce`, stopping each branch at `Expr.group`. -/
elab "c0_to_group" : tactic => c0ToGroupLoop false 500

/-! ## 3. Guard-Exit Cascading Steppers (`c0_guard_exit`, `c0_hstraight (exit := ...)`) -/

private meta def isWpGoal (g : MVarId) : MetaM Bool :=
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta.consumeMData
    return ty.isAppOf ``LeanQbe.T.wp || ty.isAppOf ``LeanQbe.T.Func.wp

private meta def evalExitTacOn? (gs : List MVarId)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Bool := do
  let s ← saveState
  try
    setGoals gs
    evalTactic (← `(tactic| all_goals ($tac:tacticSeq)))
    if (← getUnsolvedGoals).isEmpty then
      return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

private meta def stepStraightOnGoal (strictMem : Bool) (g : MVarId) :
    TacticM (List MVarId) := do
  setGoals [g]
  let (_, err?) ←
    FC.HeadCore.headStepsLoop { unrollGroup := false, splitJnz := false, strictMem } 5000
  if strictMem then
    if let some msg := err? then throwError msg
  return ← getUnsolvedGoals

private meta partial def splitSideAndSingleWp? (gs : List MVarId) :
    MetaM (Option (List MVarId × MVarId)) := do
  let mut sides : List MVarId := []
  let mut wps : List MVarId := []
  for g in gs do
    if ← isWpGoal g then
      wps := wps ++ [g]
    else
      sides := sides ++ [g]
  match wps with
  | [gWp] => return some (sides, gWp)
  | _ => return none

private meta partial def guardExitLoop (strictMem : Bool)
    (exitTac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (fuel : Nat) (peeled : Bool)
    (exits : Array MVarId) (g : MVarId) : TacticM (Array MVarId × List MVarId) := do
  let gs ← stepStraightOnGoal strictMem g
  if gs.isEmpty then
    return (exits, [])
  if fuel = 0 then
    return (exits, gs)
  let some (topSides, gCur) ← splitSideAndSingleWp? gs | return (exits, gs)
  let isJnz ← gCur.withContext do
    let ty := (← instantiateMVars (← gCur.getType)).consumeMData.headBeta.consumeMData
    return FC.Head.isWpHeadExpr ty ``LeanQbe.T.Expr.jnz
  if !isJnz then
    return (exits, gs)
  let sBeforeSplit ← saveState
  setGoals [gCur]
  let ok ← FC.HeadCore.headStepOnce
    { unrollGroup := false, splitJnz := true, pruneJnz := true, strictMem }
  if !ok then
    sBeforeSplit.restore
    return (exits, topSides ++ [← FC.Head.normStoppedGoal gCur])
  let splitGoals ← getUnsolvedGoals
  let exitsWithTop := exits ++ topSides.toArray
  let contArm (nextGs : List MVarId) (exAcc : Array MVarId) :
      TacticM (Array MVarId × List MVarId) := do
    if nextGs.isEmpty then
      return (exAcc, [])
    if let some (sides, gNext) ← splitSideAndSingleWp? nextGs then
      if let [gOnly] := nextGs then
        guardExitLoop strictMem exitTac? (fuel - 1) true exAcc gOnly
      else
        let isNextJnz ← gNext.withContext do
          let ty := (← instantiateMVars (← gNext.getType)).consumeMData.headBeta.consumeMData
          return FC.Head.isWpHeadExpr ty ``LeanQbe.T.Expr.jnz
        if isNextJnz then
          guardExitLoop strictMem exitTac? (fuel - 1) true (exAcc ++ sides.toArray) gNext
        else
          return (exAcc, nextGs)
    else
      return (exAcc, nextGs)
  match splitGoals with
  | [] => return (exitsWithTop, [])
  | [gOnly] =>
      guardExitLoop strictMem exitTac? (fuel - 1) true exitsWithTop gOnly
  | [g1, g2] =>
      let gs1 ← stepStraightOnGoal strictMem g1
      let gs2 ← stepStraightOnGoal strictMem g2
      match exitTac? with
      | some tac =>
          if ← evalExitTacOn? gs1 tac then
            contArm gs2 exitsWithTop
          else if ← evalExitTacOn? gs2 tac then
            contArm gs1 exitsWithTop
          else
            let _ := peeled
            sBeforeSplit.restore
            return (exits, topSides ++ [← FC.Head.normStoppedGoal gCur])
      | none =>
          let hasWp1 ← gs1.anyM fun m => (isWpGoal m : MetaM Bool)
          let hasWp2 ← gs2.anyM fun m => (isWpGoal m : MetaM Bool)
          if !hasWp1 && hasWp2 then
            contArm gs2 (exitsWithTop ++ gs1.toArray)
          else if hasWp1 && !hasWp2 then
            contArm gs1 (exitsWithTop ++ gs2.toArray)
          else if !hasWp1 && !hasWp2 then
            return (exitsWithTop ++ gs1.toArray ++ gs2.toArray, [])
          else
            sBeforeSplit.restore
            return (exits, topSides ++ [← FC.Head.normStoppedGoal gCur])
  | multi =>
      return (exitsWithTop, multi)

private meta def runGuardExit (strictMem : Bool)
    (exitTac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : TacticM Unit := do
  let mut allOut : Array MVarId := #[]
  for g in ← getUnsolvedGoals do
    if ← g.isAssigned then continue
    let (exits, live) ← guardExitLoop strictMem exitTac? 256 false #[] g
    allOut := allOut ++ exits ++ live.toArray
  setGoals allOut.toList

private meta def runGuardExitWithKey (strictMem : Bool) (key : Syntax)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Unit := do
  unless key.getId == `exit do
    throwErrorAt key "expected `(exit := ...)`"
  runGuardExit strictMem (some tac)

/-- Cascading early-return extension of `c0_hstraight` / `c0_hstraight!`. -/
syntax "c0_hstraight" " (" ident " := " ("by")? tacticSeq ")" : tactic
syntax "c0_hstraight!" " (" ident " := " ("by")? tacticSeq ")" : tactic

elab_rules : tactic
  | `(tactic| c0_hstraight ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey false key tac
  | `(tactic| c0_hstraight! ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey true key tac

/-- Cascading C0 early-return guard stepper. -/
syntax "c0_guard_exit" : tactic
syntax "c0_guard_exit!" : tactic
syntax "c0_guard_exit" " (" ident " := " ("by")? tacticSeq ")" : tactic
syntax "c0_guard_exit!" " (" ident " := " ("by")? tacticSeq ")" : tactic

elab_rules : tactic
  | `(tactic| c0_guard_exit) => runGuardExit false none
  | `(tactic| c0_guard_exit!) => runGuardExit true none
  | `(tactic| c0_guard_exit ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey false key tac
  | `(tactic| c0_guard_exit! ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey true key tac

/-- Alias for `c0_guard_exit` matching `c0_h*` head-stepper naming conventions. -/
syntax "c0_hguard_exit" : tactic
syntax "c0_hguard_exit!" : tactic
syntax "c0_hguard_exit" " (" ident " := " ("by")? tacticSeq ")" : tactic
syntax "c0_hguard_exit!" " (" ident " := " ("by")? tacticSeq ")" : tactic

elab_rules : tactic
  | `(tactic| c0_hguard_exit) => runGuardExit false none
  | `(tactic| c0_hguard_exit!) => runGuardExit true none
  | `(tactic| c0_hguard_exit ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey false key tac
  | `(tactic| c0_hguard_exit! ($key:ident := $[by]? $tac:tacticSeq)) =>
      runGuardExitWithKey true key tac

/-- Apply `wp_join_ite` with invariant `P` to flatten a `jnz`-headed `Expr.group`. -/
syntax "c0_join_ite " term : tactic

elab_rules : tactic
  | `(tactic| c0_join_ite $P:term) => do
      evalTactic (← `(tactic| refine LeanQbe.T.wp_join_ite $P ?_ ?_ ?_))

end LeanQbe.T.C0HeadStep

end
