module

public import LeanQbe.T.Logic.C0StepRules
public import LeanQbe.T.Logic.C0StepAttr
public import LeanQbe.T.Logic.Rules
public import Kraken.SeparationTactics
public meta import Lean.Elab.Tactic
public meta import LeanQbe.T.Logic.C0StepAttr
public meta import LeanQbe.T.Logic.Rules

/-!
# C0 proof-scaling tactics (`c0_frame`, `c0_bound`, `c0_step`, `c0_steps`, `c0_steps!`)
-/

set_option autoImplicit false

public section

/-! ## 5. Tactics -/

namespace LeanQbe.T.C0Step

open Lean Meta Elab Tactic

meta initialize registerTraceClass `c0_step

/-- Frame inference: close `(P ⋆ ?R) m` (or any `⋆`-permutation) from a hypothesis by AC
matching, instantiating metavariables (Kraken `ecancel`). -/
macro "c0_frame" : tactic => `(tactic| first | assumption | ecancel)

/-- Discharge C0 arithmetic side goals (bounds, address equalities, sizes). -/
macro "c0_bound" : tactic => `(tactic| first
  | assumption | rfl | decide | omega | bv_omega
  | (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, BitVec.reduceToNat] at *;
      omega)
  | (simp only [bv_c0, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, BitVec.reduceToNat] at *;
      done))

/-- Discharge division/remainder definedness side goals (`b ≠ 0`, `sdivDefined a b = true`). -/
macro "c0_div_bound" : tactic => `(tactic| first
  | c0_bound
  | (refine LeanQbe.T.sdivDefined_of_pos ?_ ?_ <;> (first
      | c0_bound
      | (simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero,
          decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)
      | (intro h0; have := congrArg BitVec.toInt h0;
          simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero,
            decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)
      | (simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero,
          decide_eq_true_eq, decide_eq_false_iff_not] at *; bv_omega)))
  | (rw [LeanQbe.T.sdivDefined_iff]; refine ⟨?_, ?_⟩ <;> (first
      | c0_bound
      | (intro h0; have := congrArg BitVec.toInt h0;
          simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero,
            decide_eq_true_eq, decide_eq_false_iff_not] at *; omega)
      | (rintro ⟨_, _⟩;
          simp only [BitVec.slt, BitVec.sle, BitVec.reduceToInt, BitVec.toInt_zero,
            decide_eq_true_eq, decide_eq_false_iff_not] at *; bv_omega))))

/-- Lemmas from `t_wp_unfold_all` excluded from straight-line `c0_let_simp` because `stepOnce`
handles them explicitly (`load`, `store`, `jnz`, and UB-guarded `udiv`/`urem`/`sdiv`/`srem`). -/
private meta def c0LetExcluded : Array Name := #[
  ``LeanQbe.T.wp_load, ``LeanQbe.T.wp_store, ``LeanQbe.T.wp_jnz,
  ``LeanQbe.T.wp_let_udiv_eq, ``LeanQbe.T.wp_let_urem_eq,
  ``LeanQbe.T.wp_let_sdiv_eq, ``LeanQbe.T.wp_let_srem_eq
]

private meta def isExcludedSimpArg (stx : Syntax) : Bool :=
  match stx.find? (·.isIdent) with
  | some (.ident _ _ val preresolved) =>
    let base := val.eraseMacroScopes
    c0LetExcluded.any fun nm =>
      nm == base || preresolved.any fun
        | .decl n _ => n == nm
        | _ => false
  | _ => false

/-- Derive `c0_let_simp` directly from `Logic/Rules.lean`'s `t_wp_unfold_all` so the two lemma
lists never drift, filtering out memory/branch/UB-division rules handled by `stepOnce` and
appending C0 `BitVec`/`Nat` reductions. -/
meta def mkC0LetSimpTactic : MacroM (TSyntax `tactic) := do
  let stx ← Lean.expandMacros (← `(tactic| t_wp_unfold_all))
  match stx with
  | `(tactic| simp only [$ls,*]) =>
    let kept := ls.getElems.filter (!isExcludedSimpArg ·.raw)
    let extras ← `(tactic| simp only [
      BitVec.reduceSignExtend, BitVec.reduceSetWidth, BitVec.reduceAdd, BitVec.reduceMul,
      Nat.reduceDiv])
    match extras with
    | `(tactic| simp only [$es,*]) =>
      let all := kept ++ es.getElems
      `(tactic| simp only [$all,*])
    | _ => Macro.throwError "c0_let_simp: unexpected extra simp syntax"
  | _ => Macro.throwError "c0_let_simp: unexpected expansion of `t_wp_unfold_all`"

/-- Pure-`let` unfolding for `wp` (shared with `Logic/Rules.lean`'s `t_wp_unfold_all`, minus
`load`/`store`/`jnz` and UB-guarded `udiv`/`urem`/`sdiv`/`srem`, which `c0_step` handles). -/
elab "c0_let_simp" : tactic => do
  evalTactic (← liftMacroM mkC0LetSimpTactic)

/-- Normalize a branch hypothesis with `bv_c0`. -/
macro "c0_cond" h:ident : tactic =>
  `(tactic| (try simp only [bv_c0, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true,
    Bool.not_eq_false, beq_iff_eq, bne_iff_ne, ne_eq] at $h:ident))

/-- Top-level `⋆` clauses of a `sep`-tree predicate (partially applied `sep p q`). -/
private meta partial def sepClauses (e : Lean.Expr) : List Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOf ``Std.ExtHashMap.sep && e.getAppNumArgs ≥ 2 then
    sepClauses (e.getArg! (e.getAppNumArgs - 2)) ++
      sepClauses (e.getArg! (e.getAppNumArgs - 1))
  else [e]

/-- Footprint heads occurring in the `⋆` hypotheses of the main goal (newest first). -/
private meta def footprints : TacticM (Array Name) := withMainContext do
  let mut keys : Array Name := #[]
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOf ``Std.ExtHashMap.sep && t.getAppNumArgs ≥ 3 then
      let p := t.appFn!.consumeMData
      for c in sepClauses p do
        if let some k := c.getAppFn.consumeMData.constName? then
          unless keys.contains k do keys := keys.push k
  return keys

/-- Run `tac` on goal `g`, requiring it to be closed. -/
private meta def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  if ← g.isAssigned then return true
  let s ← saveState
  try
    setGoals [g]
    evalTactic tac
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

private meta def ppGoalType (g : MVarId) : TacticM String :=
  g.withContext do
    return (← Meta.ppExpr (← instantiateMVars (← g.getType))).pretty

private meta inductive MemTryResult where
  | ok
  | applyFailed
  | frameFailed (goalStr : String)
  | sideFailed (goalStr : String)
  | unassigned (goalStr : String)

/-- Try `apply nm` on `g`, closing frame goals with `c0_frame` and the rest with `c0_bound`. -/
private meta def tryMemLemma (g : MVarId) (nm : Name) : TacticM MemTryResult := do
  let s ← saveState
  let gs ← try withReducible <| g.apply (← mkConstWithFreshMVarLevels nm)
    catch _ => s.restore; return .applyFailed
  for g' in gs do
    let rawTy ← instantiateMVars (← g'.getType)
    let ty := rawTy.consumeMData
    if ty.isAppOf ``Std.ExtHashMap.sep then
      let gFrame ←
        if rawTy.isMData then g'.change ty (checkDefEq := false) else pure g'
      unless ← withReducible (closeWith gFrame (← `(tactic| c0_frame))) do
        let msg ← ppGoalType gFrame
        s.restore
        return .frameFailed msg
  for g' in gs do
    if ← g'.isAssigned then continue
    if ← isProp (← g'.getType) then
      unless ← closeWith g' (← `(tactic| c0_bound)) do
        let msg ← ppGoalType g'
        s.restore
        return .sideFailed msg
  for g' in gs do
    unless ← g'.isAssigned do
      let msg ← ppGoalType g'
      s.restore
      return .unassigned msg
  return .ok

private meta def formatMemDiag (isLoad : Bool) (goalStr : String) (keys untagged : Array Name)
    (triedCount : Nat) (nearMisses : Array String) : String :=
  let attr := if isLoad then "c0_load" else "c0_store"
  let header := s!"c0_step: no @[{attr}] lemma closed:\n  {goalStr}"
  let fpLine :=
    if keys.isEmpty then
      "\nfootprints: none (no separation-logic `⋆` hypothesis in local context)"
    else
      s!"\nfootprints: {keys}"
  let untaggedLine :=
    if untagged.isEmpty then ""
    else s!"\nuntagged footprints (missing @[{attr}]?): {untagged}"
  let detailLine :=
    if !nearMisses.isEmpty then
      let shown := nearMisses.toList.take 4
      let extra := if nearMisses.size > 4 then s!"\n  ... ({nearMisses.size - 4} more)" else ""
      "\ncandidate failures:\n" ++ String.intercalate "\n" shown ++ extra
    else if triedCount > 0 then
      s!"\nchecked {triedCount} @[{attr}] lemma(s), none matched the goal address/type"
    else ""
  header ++ fpLine ++ untaggedLine ++ detailLine

/-- Try each untried lemma in `lems` on `g`, updating `tried`, `triedCount`, and `nearMisses`. -/
private meta def tryMemBucket (g : MVarId) (lems : Array Name) (tried : NameSet)
    (triedCount : Nat) (nearMisses : Array String) :
    TacticM (Bool × NameSet × Nat × Array String) := do
  let mut tried := tried
  let mut triedCount := triedCount
  let mut nearMisses := nearMisses
  for nm in lems do
    if tried.contains nm then continue
    tried := tried.insert nm
    triedCount := triedCount + 1
    match ← tryMemLemma g nm with
    | .ok => return (true, tried, triedCount, nearMisses)
    | .applyFailed => pure ()
    | .frameFailed s => nearMisses := nearMisses.push s!"  - `{nm}`: frame failed: {s}"
    | .sideFailed s => nearMisses := nearMisses.push s!"  - `{nm}`: side goal failed: {s}"
    | .unassigned s => nearMisses := nearMisses.push s!"  - `{nm}`: unassigned goal: {s}"
  return (false, tried, triedCount, nearMisses)

/-- Close a `loadVal m t a = some ?v` (`isLoad`) or `storeOk … ∧ (?P ⋆ ?R) (storeMem …)` goal
via two-level `(footprintHead, AddrKey)` `O(1)` lookup in `c0MemLemmasForAddr` first, falling
back to remaining lemmas in `c0MemLemmas` and returning a crisp diagnostic on failure. -/
private meta def memSolveRes (isLoad : Bool) (g : MVarId) : TacticM (Except String Unit) := do
  let rawTy ← instantiateMVars (← g.getType)
  let g ←
    if rawTy.isMData then g.change rawTy.consumeMData (checkDefEq := false) else pure g
  setGoals [g]
  evalTactic (← `(tactic| try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm]))
  let g ← getMainGoal
  let gTy := (← instantiateMVars (← g.getType)).consumeMData
  let addr? := (C0Step.extractMemGoalAddr? isLoad gTy).map (·.consumeMData)
  let keys ← footprints
  let env ← getEnv
  let mut triedCount : Nat := 0
  let mut tried : NameSet := {}
  let mut nearMisses : Array String := #[]
  -- Pass 1: O(1) `(footprintHead, AddrKey)` bucket lookup across active footprints.
  if let some addr := addr? then
    for k in keys do
      let bucket := C0Step.c0MemLemmasForAddr env isLoad k addr
      let (ok, t', c', nm') ← tryMemBucket g bucket tried triedCount nearMisses
      tried := t'
      triedCount := c'
      nearMisses := nm'
      if ok then return .ok ()
  -- Pass 2: fallback over remaining untried lemmas in `c0MemLemmas` for completeness.
  let mut untagged : Array Name := #[]
  for k in keys do
    let lems := C0Step.c0MemLemmas env isLoad k
    if lems.isEmpty then
      untagged := untagged.push k
    let (ok, t', c', nm') ← tryMemBucket g lems tried triedCount nearMisses
    tried := t'
    triedCount := c'
    nearMisses := nm'
    if ok then return .ok ()
  let goalStr ← ppGoalType g
  return .error (formatMemDiag isLoad goalStr keys untagged triedCount nearMisses)

/-- Close a `loadVal m t a = some ?v` (`isLoad`) or `storeOk … ∧ (?P ⋆ ?R) (storeMem …)` goal
with a footprint-indexed `c0_load` / `c0_store` lemma. -/
meta def memSolve (isLoad : Bool) (g : MVarId) : TacticM Unit := do
  match ← memSolveRes isLoad g with
  | .ok () => pure ()
  | .error msg => throwError msg

/-- Is `bodies` (a `Tup Cont sig → Blocks …` lambda) free of back-edges (a pure join point)? -/
private meta def isJoin (bodies : Lean.Expr) : Bool :=
  match bodies with
  | .lam _ _ b _ => !b.hasLooseBVars
  | _ => false

/-- Find a join-continuation hypothesis `∀ xs m, wp … → J xs m` for the fvar `J`. -/
private meta def findJoinHyp (J : FVarId) : TacticM (Option Lean.Expr) := withMainContext do
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    let ok ← forallTelescopeReducing d.type fun xs concl => do
      if xs.size < 1 then return false
      let prem ← inferType xs[xs.size - 1]!
      return concl.getAppFn.isFVarOf J && prem.isAppOf ``LeanQbe.T.wp
    if ok then return some d.toExpr
  return none

/-- After a store, drop the `⋆` hypotheses about the old memory `m0` (and `m0` itself). -/
private meta def clearStale (m0 : Lean.Expr) : TacticM Unit := withMainContext do
  let .fvar mId := m0 | return
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Std.ExtHashMap.sep && t.appArg! == m0 then
      try liftMetaTactic1 fun g => some <$> g.clear d.fvarId catch _ => pure ()
  try liftMetaTactic1 fun g => some <$> g.clear mId catch _ => pure ()

/-- Head `OpCode` constructor name of an `Expr.let_` term, if visible. -/
private meta def letOpCode? (e : Lean.Expr) : Option Name :=
  if e.isAppOf ``LeanQbe.T.Expr.let_ && e.getAppNumArgs == 6 then
    let op := (e.getArg! 4).headBeta
    if op.isAppOf ``LeanQbe.T.Op.mk && op.getAppNumArgs == 5 then
      (op.getArg! 3).getAppFn.constName?
    else if op.isAppOf ``LeanQbe.T.op2 && op.getAppNumArgs == 7 then
      (op.getArg! 4).getAppFn.constName?
    else none
  else none

/-- Step a UB-guarded division/remainder `let_` (`udiv`/`urem`/`sdiv`/`srem`), auto-closing its
definedness side condition with `c0_div_bound` when possible and continuing on the body. -/
private meta def stepDiv (g : MVarId) (lem : Name) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| try simp only [LeanQbe.T.op2_eq_mk]))
    let g ← getMainGoal
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    let [hSide, hk] := gs.take 2 | s.restore; return false
    setGoals [hSide]
    evalTactic (← `(tactic| try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm]))
    let hSide ← getMainGoal
    let sideClosed ← closeWith hSide (← `(tactic| c0_div_bound))
    setGoals [hk]
    evalTactic (← `(tactic| try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm]))
    evalTactic (← `(tactic| try c0_let_simp))
    let hkRest ← getUnsolvedGoals
    setGoals ((if sideClosed then [] else [hSide]) ++ hkRest)
    return true
  catch _ => s.restore; return false

private meta inductive StepResult where
  | progressed
  | stuck
  | memFailed (msg : String)

/-- Single step returning `.memFailed msg` (with state restored) on unmatched loads/stores. -/
private meta def stepOnceRes : TacticM StepResult := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty := ty.headBeta
  if ty.isAppOf ``LeanQbe.T.Func.wp && ty.getAppNumArgs ≥ 4 then
    let f := ty.getArg! 3
    let some c := f.getAppFn.constName? | return .stuck
    evalTactic (← `(tactic| (unfold LeanQbe.T.Func.wp $(mkIdent c):ident; try c0_let_simp)))
    return .progressed
  if ty.isAppOf ``LeanQbe.T.wp && ty.getAppNumArgs == 6 then
    let e := (ty.getArg! 4).headBeta
    match e.getAppFn.constName? with
    | some ``LeanQbe.T.Expr.let_ =>
      match letOpCode? e with
      | some ``LeanQbe.T.OpCode.udiv =>
        return if ← stepDiv g ``LeanQbe.T.wp_udiv_of then .progressed else .stuck
      | some ``LeanQbe.T.OpCode.urem =>
        return if ← stepDiv g ``LeanQbe.T.wp_urem_of then .progressed else .stuck
      | some ``LeanQbe.T.OpCode.sdiv =>
        return if ← stepDiv g ``LeanQbe.T.wp_sdiv_of then .progressed else .stuck
      | some ``LeanQbe.T.OpCode.srem =>
        return if ← stepDiv g ``LeanQbe.T.wp_srem_of then .progressed else .stuck
      | _ =>
        let s ← saveState
        try evalTactic (← `(tactic| c0_let_simp)); return .progressed
        catch _ => s.restore; return .stuck
    | some ``LeanQbe.T.Expr.jump | some ``LeanQbe.T.Expr.ret | some ``LeanQbe.T.Expr.exit =>
      let s ← saveState
      try evalTactic (← `(tactic| c0_let_simp)); return .progressed
      catch _ => s.restore; return .stuck
    | some ``LeanQbe.T.Expr.load =>
      let s ← saveState
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``LeanQbe.T.wp_load_of)
      let [hl, hk] := gs.take 2 | s.restore; return .stuck
      match ← memSolveRes true hl with
      | .ok () =>
        setGoals [hk]
        evalTactic (← `(tactic| (try c0_let_simp)))
        return .progressed
      | .error msg =>
        s.restore
        return .memFailed msg
    | some ``LeanQbe.T.Expr.store =>
      let s ← saveState
      let m0 := ty.getArg! 5
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``LeanQbe.T.wp_store_sep)
      let [hs, hk] := gs.take 2 | s.restore; return .stuck
      match ← memSolveRes false hs with
      | .ok () =>
        setGoals [hk]
        let mId := mkIdent `m
        let hmId := mkIdent `hm
        evalTactic (← `(tactic| intro $mId:ident $hmId:ident))
        evalTactic (← `(tactic| try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
          Std.ExtHashMap.sep_emp] at $hmId:ident))
        clearStale m0
        evalTactic (← `(tactic| try c0_let_simp))
        return .progressed
      | .error msg =>
        s.restore
        return .memFailed msg
    | some ``LeanQbe.T.Expr.jnz =>
      let hc := mkIdent `hc
      evalTactic (← `(tactic|
        refine LeanQbe.T.wp_jnz_of (fun $hc:ident => ?_) (fun $hc:ident => ?_)))
      evalTactic (← `(tactic| all_goals
        (try simp only [LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm] at $hc:ident)
        c0_cond $hc
        try (exfalso; c0_bound)
        try c0_let_simp))
      return .progressed
    | some ``LeanQbe.T.Expr.group =>
      if e.getAppNumArgs == 6 && isJoin (e.getArg! 4) then
        let s1 ← whnfR (e.getArg! 3)
        let isSingle :=
          s1.isAppOfArity ``List.cons 3 &&
          (← whnfR (s1.getArg! 2)).isAppOfArity ``List.nil 1
        if isSingle then
          let J := mkIdent `J
          let hJ := mkIdent `hJ
          evalTactic (← `(tactic| refine LeanQbe.T.wp_unroll_group fun $J:ident $hJ:ident => ?_))
          evalTactic (← `(tactic| try c0_let_simp))
          return .progressed
      return .stuck
    | some ``LeanQbe.T.Blocks.get =>
      let s ← saveState
      try evalTactic (← `(tactic| c0_let_simp)); return .progressed
      catch _ => s.restore; return .stuck
    | _ => return .stuck
  if let .fvar J := ty.getAppFn then
    if let some h ← findJoinHyp J then
      let gs ← g.apply h
      setGoals gs
      evalTactic (← `(tactic| (try c0_let_simp)))
      return .progressed
  return .stuck

/-- One symbolic-execution step on the main goal; `false` if no step applies. -/
meta def stepOnce : TacticM Bool := do
  match ← stepOnceRes with
  | .progressed => return true
  | .stuck => return false
  | .memFailed msg => throwError msg

private meta partial def stepsLoop (strictMem : Bool) (fuel : Nat) :
    TacticM (Bool × Option String) := do
  if fuel = 0 then return (false, none)
  let gs ← getUnsolvedGoals
  let mut out : Array MVarId := #[]
  let mut anyProgressed := false
  let mut firstMemErr : Option String := none
  for g in gs do
    if ← g.isAssigned then continue
    setGoals [g]
    match ← stepOnceRes with
    | .progressed =>
      anyProgressed := true
      let (_, subErr) ← stepsLoop strictMem (fuel - 1)
      if firstMemErr.isNone then firstMemErr := subErr
      out := out ++ (← getUnsolvedGoals)
    | .stuck =>
      out := out ++ (← getUnsolvedGoals)
    | .memFailed msg =>
      trace[c0_step] "{msg}"
      if strictMem then throwError msg
      if firstMemErr.isNone then firstMemErr := some msg
      out := out ++ (← getUnsolvedGoals)
  setGoals out.toList
  return (anyProgressed, firstMemErr)

/-- Repeat `stepOnce` on every goal until no step applies. When `strictMem` is `true`, any
unmatched `loadVal` / `storeMem` goal throws immediately; otherwise `trace[c0_step]` records
the diagnostic and an error is thrown if no step progressed at all. -/
meta def steps (fuel : Nat) (strictMem : Bool := false) : TacticM Unit := do
  let (progressed, err?) ← stepsLoop strictMem fuel
  if !progressed then
    if let some msg := err? then
      throwError msg

/-- Discharge a `call` with the environment hypothesis `h : ∀ args m Q X, spec … → Γ f …`;
the remaining goal is the callee contract with the continuation as postcondition. -/
macro "c0_call" h:term : tactic =>
  `(tactic| (refine LeanQbe.T.wp_call_of_spec _ _ ($h _ _ _ _ ?_); try c0_let_simp))

/-- One C0 symbolic-execution step (see module docs). -/
elab "c0_step" : tactic => do
  unless ← stepOnce do throwError "c0_step: no step applies"

/-- Symbolically execute all straight-line code, branches and join points; stops at loops,
calls, returns, and jumps to loop heads. Emits `trace[c0_step]` diagnostics on unmatched
`load`/`store` goals and throws if stuck with zero progress on a `load`/`store`. -/
elab "c0_steps" : tactic => steps 10000

/-- Strict `c0_steps`: throws a crisp diagnostic error immediately whenever any `load` or `store`
fails to match a `@[c0_load]` / `@[c0_store]` lemma. -/
elab "c0_steps!" : tactic => steps 10000 (strictMem := true)

end LeanQbe.T.C0Step

end
