module

public import LeanQbe.T.CleanCode
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
public meta import Lean.Elab.Tactic
meta import LeanQbe.T.CodeWp

/-!
# `@[scoped isel_step]` Tactic Engine (`IselStepAttr`)

Re-exports `LeanQbe.T.CleanCode` alongside the `@[scoped isel_step]` attribute and
`isel_step` / `isel_steps` tactics matching unresolved `` `Program.wp `` via non-reducing
`forallTelescope`. Pure backend modules import `LeanQbe.T.CleanCode` directly so they stay
free of `Lean.Elab.Tactic`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

/-! ## Head-Indexed `@[scoped isel_step]` Attribute & Tactic Engine -/

namespace IselStep

open Lean Meta Elab Tactic

/-- Rule shape registered under `@[scoped isel_step]`. -/
meta inductive RuleKind where
  | wp
  | x64FallsTo
  | armFallsTo
  deriving BEq, Inhabited

/-- Metadata extracted from a `@[scoped isel_step]` rule. -/
meta structure IselStepEntry where
  ruleName : Name
  headKey  : Name
  isLast   : Bool
  nIntros  : Nat
  kind     : RuleKind := .wp
  deriving BEq, Inhabited

/-- Scoped environment extension storing registered `@[isel_step]` rules. -/
meta initialize iselStepExt :
    SimpleScopedEnvExtension IselStepEntry (Array IselStepEntry) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := fun arr e => arr.push e
  }

/-- Extract a canonical operation/helper head name by peeling `Kraken.Directive.instr` and
known single-instruction wrappers (using unresolved `Name` literals to remain arch-free). -/
private meta partial def extractInstrKey (e : Lean.Expr) : Name :=
  let e := e.consumeMData.headBeta
  let nm := e.getAppFn.consumeMData.constName?.getD Name.anonymous
  if nm == ``Kraken.Directive.instr && e.getAppNumArgs ≥ 1 then
    extractInstrKey e.appArg!
  else if (nm == `LeanQbe.T.Amd64.ins || nm == `LeanQbe.T.Amd64.ins32 ||
           nm == `LeanQbe.T.Amd64.ins16 || nm == `LeanQbe.T.Amd64.ins8 ||
           nm == `LeanQbe.T.Amd64.insI || nm == `LeanQbe.T.Amd64.ins32I ||
           nm == `LeanQbe.T.Amd64.ins16I || nm == `LeanQbe.T.Amd64.ins8I ||
           nm == `LeanQbe.T.Amd64.x64Avx128 || nm == `LeanQbe.T.Amd64.x64Avx128I ||
           nm == `LeanQbe.T.Arm64.ins || nm == `LeanQbe.T.Arm64.insI ||
           nm == `LeanQbe.T.Arm64.armIselInsI ||
           nm == `Kraken.X64.Instr.regular || nm == `Kraken.X64.Instr.avx ||
           nm == `Kraken.AArch64.Instr.mk) && e.getAppNumArgs ≥ 1 then
    extractInstrKey e.appArg!
  else if (nm == `LeanQbe.T.Amd64.insW || nm == `LeanQbe.T.Amd64.insWI ||
           nm == `LeanQbe.T.Amd64.x64InsI ||
           nm == `LeanQbe.T.Amd64.x64Avx || nm == `LeanQbe.T.Amd64.x64AvxI) &&
          e.getAppNumArgs ≥ 2 then
    extractInstrKey e.appArg!
  else
    nm

private meta def wpProgArgIdx? (nm : Name) : Option Nat :=
  if nm == `Program.wp || nm == `Kraken.X64.Program.wp || nm == `Kraken.AArch64.Program.wp then
    some 1
  else if nm == ``LeanQbe.T.CodeWp then
    some 7
  else
    none

private meta def isWpName (nm : Name) : Bool :=
  (wpProgArgIdx? nm).isSome

/-- Inspect `... → Program.wp (hd :: rest) ...` or `... → FallsTo hd s P` using
non-reducing `forallTelescope`. -/
private meta def analyzeIselRule (declName : Name) : MetaM IselStepEntry := do
  let info ← getConstInfo declName
  forallTelescope info.type fun xs body => do
    let body := body.consumeMData.headBeta
    let some fnNm := body.getAppFn.constName?
      | throwError "isel_step: conclusion must be Program.wp or FallsTo"
    if let some progIdx := wpProgArgIdx? fnNm then
      let args := body.getAppArgs
      unless args.size > progIdx do
        throwError "isel_step: expected {fnNm} with > {progIdx} arguments, got {args.size}"
      let prog := args[progIdx]!.consumeMData
      unless prog.isAppOfArity ``List.cons 3 do
        throwError "isel_step: program must start with List.cons, got {prog}"
      let hd := prog.getArg! 1 |>.consumeMData
      let tl := prog.getArg! 2 |>.consumeMData
      let isLast := tl.getAppFn.isConstOf ``List.nil
      let headKey := extractInstrKey hd
      if xs.isEmpty then
        throwError "isel_step: rule {declName} must take a continuation hypothesis"
      let lastHyp := xs.back!
      let lastTy ← inferType lastHyp
      let nIntros ← forallTelescope lastTy fun ys _ => pure ys.size
      return { ruleName := declName, headKey, isLast, nIntros, kind := .wp }
    else if fnNm == `LeanQbe.T.Amd64.Directive.FallsTo ||
            fnNm == `LeanQbe.T.Arm64.armDirFallsTo then
      let args := body.getAppArgs
      unless args.size ≥ 3 do
        throwError "isel_step: expected FallsTo with ≥ 3 arguments, got {args.size}"
      let headKey := extractInstrKey args[0]!
      let kind :=
        if fnNm == `LeanQbe.T.Amd64.Directive.FallsTo then .x64FallsTo else .armFallsTo
      return { ruleName := declName, headKey, isLast := false, nIntros := 0, kind }
    else
      throwError "isel_step: expected Program.wp or FallsTo, got {fnNm}"

meta initialize registerBuiltinAttribute {
  name := `isel_step
  descr := "Register a single-instruction Program.wp stepping rule for isel_step / isel_steps"
  add := fun decl stx kind => do
    let _ := stx
    let entry ← (analyzeIselRule decl).run' {} {}
    iselStepExt.add entry kind
}

private meta def isWpGoal (g : MVarId) : MetaM Bool := do
  let ty ← instantiateMVars (← g.getType)
  forallTelescope ty fun _ body =>
    let body := body.consumeMData.headBeta
    let nm := body.getAppFn.constName?.getD Name.anonymous
    pure (match wpProgArgIdx? nm with | some idx => body.getAppNumArgs > idx | none => false)

private meta partial def unpackPostHyp (g : MVarId) (fvarId : FVarId) : MetaM MVarId :=
  g.withContext do
    let ty := (← instantiateMVars (← fvarId.getType)).consumeMData.headBeta
    if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 then
      let s ← saveState
      try
        let g1 ← g.replaceLocalDeclDefEq fvarId ty
        let #[rc] ← g1.cases fvarId | s.restore; return g
        let mut cur := rc.mvarId
        for f in rc.fields.reverse do
          if let .fvar fid := f then
            cur ← unpackPostHyp cur fid
        return cur
      catch _ =>
        s.restore; return g
    else if ty.isAppOfArity ``Eq 3 then
      let s ← saveState
      try
        let g1 ← g.replaceLocalDeclDefEq fvarId ty
        let (_, g2) ← Lean.Meta.substCore g1 fvarId (symm := false)
        return g2
      catch _ =>
        s.restore
        let s2 ← saveState
        try
          let g1 ← g.replaceLocalDeclDefEq fvarId ty
          let (_, g2) ← Lean.Meta.substCore g1 fvarId (symm := true)
          return g2
        catch _ =>
          s2.restore; return g
    else if ty.isConstOf ``True then
      let s ← saveState
      try return (← g.clear fvarId) catch _ => s.restore; return g
    else
      return g

private meta def filterCandidates (entries : Array IselStepEntry) (key : Name) (isLast : Bool) :
    Array IselStepEntry :=
  let matchesKey (e : IselStepEntry) := e.headKey == key || e.headKey == Name.anonymous
  if isLast then
    let exact := entries.filter fun e => e.kind == .wp && e.isLast && matchesKey e
    let cons := entries.filter fun e => e.kind == .wp && !e.isLast && matchesKey e
    let falls := entries.filter fun e => e.kind != .wp && matchesKey e
    exact ++ cons ++ falls
  else
    let wp := entries.filter fun e => e.kind == .wp && !e.isLast && matchesKey e
    let falls := entries.filter fun e => e.kind != .wp && matchesKey e
    wp ++ falls

private meta def tryEntries (g : MVarId) (tailGoals : List MVarId) (isLast : Bool)
    (cands : Array IselStepEntry) : TacticM Bool := do
  for e in cands do
    let s ← saveState
    try
      match e.kind with
      | .wp =>
        let subgoals ← g.apply (← mkConstWithFreshMVarLevels e.ruleName)
          { newGoals := .nonDependentOnly }
        if subgoals.isEmpty then s.restore; continue
        let hk ←
          if !e.isLast then
            match ← subgoals.findM? (fun m => liftM (isWpGoal m)) with
            | some m => pure m
            | none => pure subgoals.getLast!
          else
            pure subgoals.getLast!
        let others := subgoals.filter (· != hk)
        let (_, hk') ← hk.introN e.nIntros
        let hkFinal ←
          if isLast && !e.isLast then
            let [hq] ← hk'.withContext do
                hk'.apply (← mkConstWithFreshMVarLevels ``LeanQbe.T.CodeWp.nil)
                  { newGoals := .nonDependentOnly }
              | s.restore; continue
            pure hq
          else
            pure hk'
        setGoals (hkFinal :: others ++ tailGoals)
        return true
      | .x64FallsTo | .armFallsTo =>
        let stepNm :=
          if e.kind == .x64FallsTo then `LeanQbe.T.Amd64.x64_wp_step_dir
          else `LeanQbe.T.Arm64.arm_wp_step_dir
        let [hdGoal, hkGoal] ← g.apply (← mkConstWithFreshMVarLevels stepNm)
            { newGoals := .nonDependentOnly }
          | s.restore; continue
        let sideGoals ← hdGoal.withContext do
          hdGoal.apply (← mkConstWithFreshMVarLevels e.ruleName)
            { newGoals := .nonDependentOnly }
        let (_, hk1) ← hkGoal.intro1
        let (hp, hk2) ← hk1.intro1
        let hk3 ← unpackPostHyp hk2 hp
        let hkFinal ←
          if isLast then
            let [hq] ← hk3.withContext do
                hk3.apply (← mkConstWithFreshMVarLevels ``LeanQbe.T.CodeWp.nil)
                  { newGoals := .nonDependentOnly }
              | s.restore; continue
            pure hq
          else
            pure hk3
        setGoals (sideGoals ++ hkFinal :: tailGoals)
        return true
    catch _ => s.restore
  return false

/-- Perform one head-indexed `Program.wp` step using active `@[scoped isel_step]` rules. -/
meta def iselStepOnce (entries : Array IselStepEntry) : TacticM Bool := do
  if (← getGoals).isEmpty then return false
  withMainContext do
  let g ← getMainGoal
  let tailGoals := (← getGoals).tail!
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let fnNm := ty.getAppFn.constName?.getD Name.anonymous
  let some progIdx := wpProgArgIdx? fnNm | return false
  unless ty.getAppNumArgs > progIdx do return false
  let prog0 := ty.getAppArgs[progIdx]!.consumeMData
  let prog ←
    if prog0.isAppOfArity ``List.cons 3 then pure prog0
    else if prog0.isAppOf ``emitClean || prog0.isAppOf ``List.map ||
            prog0.isAppOf ``List.append || prog0.isAppOf ``HAppend.hAppend then whnf prog0
    else pure prog0
  unless prog.isAppOfArity ``List.cons 3 do return false
  let hd := prog.getArg! 1 |>.consumeMData
  let tl0 := prog.getArg! 2 |>.consumeMData
  let tl ←
    if tl0.isAppOf ``List.nil || tl0.isAppOfArity ``List.cons 3 then pure tl0
    else if tl0.isAppOf ``emitClean || tl0.isAppOf ``List.map ||
            tl0.isAppOf ``List.append || tl0.isAppOf ``HAppend.hAppend then whnf tl0
    else pure tl0
  let isLast := tl.getAppFn.isConstOf ``List.nil
  let key := extractInstrKey hd
  let cands := filterCandidates entries key isLast
  if ← tryEntries g tailGoals isLast cands then return true
  let inner :=
    if hd.isAppOfArity ``Kraken.Directive.instr 3 then hd.appArg!.consumeMData else hd
  if let some inner' ← unfoldDefinition? inner then
    let key' := extractInstrKey inner'
    if key' != key then
      let cands' := filterCandidates entries key' isLast
      if ← tryEntries g tailGoals isLast cands' then return true
  return false

/-- Execute a single `@[scoped isel_step]` step on a `Program.wp` goal. -/
elab "isel_step" : tactic => do
  let entries := iselStepExt.getState (← getEnv)
  unless ← iselStepOnce entries do
    throwError "isel_step: no matching @[isel_step] rule for goal"

/-- Repeat head-indexed `isel_step` across straight-line `Program.wp` instruction sequences. -/
elab "isel_steps" : tactic => do
  let entries := iselStepExt.getState (← getEnv)
  let mut fuel := 64
  while fuel > 0 do
    fuel := fuel - 1
    if !(← iselStepOnce entries) then break

end IselStep

/-! ## `nolab_auto`: Automated `NoLab` Label-Cleanliness Discharger -/

theorem emitCleanMap3_noLab {I D α β : Type} {x : Option (List I × α × β)}
    {c : List (Kraken.Directive I D)} {a : α} {b : β}
    (h : x.map (fun (ci, cl, s') => (emitClean ci, cl, s')) = some (c, a, b)) (l : String) :
    (Kraken.Directive.label l : Kraken.Directive I D) ∉ c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, _, _⟩, _, h1⟩
  simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩
  exact emitClean_noLab ci l

theorem emitCleanMap4_noLab {I D α β γ : Type} {x : Option (List I × α × β × γ)}
    {c : List (Kraken.Directive I D)} {a : α} {b : β} {g : γ}
    (h : x.map (fun (ci, cl, s', sa') => (emitClean ci, cl, s', sa')) = some (c, a, b, g))
    (l : String) :
    (Kraken.Directive.label l : Kraken.Directive I D) ∉ c := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨ci, _, _, _⟩, _, h1⟩
  simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩
  exact emitClean_noLab ci l

theorem emitCleanAppend_noLab {I D : Type} {a b : List (Kraken.Directive I D)} {l : String}
    (ha : Kraken.Directive.label l ∉ a) (hb : Kraken.Directive.label l ∉ b) :
    Kraken.Directive.label l ∉ a ++ b :=
  fun h => (List.mem_append.mp h).elim ha hb

/-- Structural discharger for `Kraken.Directive.label l ∉ c` goals over `emitClean*` emitters. -/
theorem empty_elim_nolab {P : Prop} (e : Empty) : P := e.elim

theorem map_pair_nolab {α β : Type} {x : Option α} {f : α → β} {y : β} {Q : Prop}
    (h : x.map f = some y) (hk : ∀ a, x = some a → f a = y → Q) : Q := by
  rcases Option.map_eq_some_iff.mp h with ⟨a, hx, hf⟩
  exact hk a hx hf

theorem bind_nolab {α β : Type} {x : Option α} {f : α → Option β} {y : β} {Q : Prop}
    (h : (x >>= f) = some y) (hk : ∀ a, x = some a → f a = some y → Q) : Q := by
  rcases Option.bind_eq_some_iff.mp h with ⟨a, hx, hf⟩
  exact hk a hx hf

theorem opt_bind_nolab {α β : Type} {x : Option α} {f : α → Option β} {y : β} {Q : Prop}
    (h : x.bind f = some y) (hk : ∀ a, x = some a → f a = some y → Q) : Q := by
  rcases Option.bind_eq_some_iff.mp h with ⟨a, hx, hf⟩
  exact hk a hx hf

fc_recipe! nolabStepR := "
  try intros
  first
  | (apply empty_elim_nolab; assumption)
  | contradiction
  | (simp only [List.not_mem_nil, not_false_eq_true]; done)
  | exact emitClean_noLab _ _
  | (apply emitCleanPair_noLab; assumption)
  | (apply emitCleanOpt_noLab; assumption)
  | (apply emitCleanMap3_noLab; assumption)
  | (apply emitCleanMap4_noLab; assumption)
  | (apply emitCleanAppend_noLab <;> frecipe nolabStepR)
  | (split <;> frecipe nolabStepR)"

fc_recipe! nolabStepAtR (h) := "
  try intros
  repeat' (first
    | frecipe nolabStepR
    | (apply bind_nolab $h; intro _ _ $h)
    | (apply opt_bind_nolab $h; intro _ _ $h)
    | (apply map_pair_nolab $h; intro _ $h _nolab_hmk;
       simp only [Prod.mk.injEq] at _nolab_hmk;
       first
       | (rcases _nolab_hmk with ⟨_nolab_heq, _⟩; subst _nolab_heq)
       | subst _nolab_hmk)
    | (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at $h;
       first
       | contradiction
       | (rcases $h with ⟨_nolab_heq, _⟩; subst _nolab_heq)
       | subst $h)
    | (dsimp only [Bind.bind, Option.bind, Option.map, Pure.pure] at $h;
       simp only [Option.bind_eq_bind, Option.bind_some, Option.none_bind,
         Option.map_some, Option.map_none] at $h)
    | (dsimp only at $h; split at $h)
    | (split at $h))"

macro "nolab_step" h:(colGt ident)? : tactic =>
  match h with
  | some id => `(tactic| frecipe nolabStepAtR $id:ident)
  | none => `(tactic| frecipe nolabStepR)

macro "nolab_auto" h:(colGt ident)? : tactic =>
  match h with
  | some id => `(tactic| frecipe nolabStepAtR $id:ident)
  | none => `(tactic| frecipe nolabStepR)

end LeanQbe.T
