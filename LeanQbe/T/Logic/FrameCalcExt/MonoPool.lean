/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc.C0Stepper
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.CanonicalEnv
import Kraken.Separation
meta import Lean
meta import Lean.Elab.Tactic
meta import Lean.Elab.Tactic.Omega
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Repack

/-!
# Monotone-State Pool/Arena Automation (`FrameCalcExt.MonoPool`)

Generic, zero-TCB (`<= std3`, `0` domain imports) FrameCalc automation for monotone allocator/pool
states (`PoolState`, `ArenaState`, `CaCtxRef`, etc.):
* Pure typeclasses `MonoState`, `MonoDenotes`, `MonoHeap` + `wp_call_spec`, `wp_call_nz_1`,
  `wp_call_nz_2` CPS combinators.
* Extensible meta registries (`registerMonoExtRel`, `registerMonoPred`, `registerMonoConstPred`,
  `registerMonoEq`, `registerMonoHeap`) feeding a single BFS `Extends` / `Denotes.mono` pure closer
  registered in `FC.registerFcallPureCloser`.
* Tactics: `pool_mono`, `pool_mono_heap`, `with_fail`, `fcall_nz` (works in `by` and `sym =>`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FC.Ext

open Std Std.ExtHashMap LeanQbe.T

/-! ## 1. Generic Monotone-State Typeclasses & Pure Combinators (`<= std3`) -/

@[expose] public section

/-- Reflexive-transitive monotone state extension relation (`PoolState.Extends`,
`ArenaState.Extends`, `caCtxExtends`, etc.). -/
class MonoState (S : Type _) where
  Extends : S → S → Prop
  refl : ∀ s : S, Extends s s
  trans : ∀ {a b c : S}, Extends a b → Extends b c → Extends a c

/-- Pure predicate monotone under `MonoState.Extends` (e.g. `BigInt.Denotes · h z`). -/
class MonoDenotes {S : Type _} [MonoState S] (P : S → Prop) where
  mono : ∀ {s s' : S}, MonoState.Extends s s' → P s → P s'

/-- Separation-logic heap predicate monotone under `MonoState.Extends`
(e.g. `BigRat.At · p q`, `ArfAt · p v`, `FmpzPolyAt · p P`, `QqbarAt · p P z`). -/
class MonoHeap {S : Type _} [MonoState S] (H : S → Mem 64 → Prop) where
  mono : ∀ {s s' : S} {m : Mem 64}, MonoState.Extends s s' → H s m → H s' m

end

public section

theorem mono_extends_refl {S : Type _} [MonoState S] (s : S) :
    MonoState.Extends s s :=
  MonoState.refl s

theorem mono_extends_trans {S : Type _} [MonoState S] {a b c : S}
    (h1 : MonoState.Extends a b) (h2 : MonoState.Extends b c) :
    MonoState.Extends a c :=
  MonoState.trans h1 h2

theorem mono_heap_sep {S : Type _} [MonoState S] {H : S → Mem 64 → Prop} [MonoHeap H]
    {s s' : S} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : MonoState.Extends s s') (hm : (H s ⋆ R) m) :
    (H s' ⋆ R) m :=
  sep_mono (P' := H s') (fun _ h => MonoHeap.mono hExt h) hm

theorem mono_heap_sep_right {S : Type _} [MonoState S] {H : S → Mem 64 → Prop} [MonoHeap H]
    {s s' : S} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : MonoState.Extends s s') (hm : (R ⋆ H s) m) :
    (R ⋆ H s') m := by
  rw [sep_comm] at hm ⊢
  exact mono_heap_sep hExt hm

/-- Direct spec application for `wp Γ Q X (.call fn args k) m`. -/
theorem wp_call_spec_ext {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hHas _ m _ X hPre, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Pure CPS combinator for 1-result fallible C0 call `h = fn(...); if (h == 0) return fail; k(h)`.
-/
theorem wp_call_nz_1 {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {failArgs : Tup (Arg Val) rs} {k : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → Q (vals failArgs) m') ∧ (r.1 ≠ 0#64 → wp Γ Q X (k r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) (k p.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
    evalBits_eq_beq, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  exact hr

/-- Pure CPS combinator for 2-result fallible C0 call
`(h, v) = fn(...); if (h == 0) return fail; k(h, v)`. -/
theorem wp_call_nz_2 {Γ : Env} {fn : String} {as rs : List Ty} {t2 : Ty}
    {S : Spec as [i64, t2]} {args : Tup (Arg Val) as}
    {failArgs : Tup (Arg Val) rs} {k : Val i64 → Val t2 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → Q (vals failArgs) m') ∧ (r.1 ≠ 0#64 → wp Γ Q X (k r.1 r.2.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64, t2]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) (k p.1 p.2.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, v, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  simp only [wp_let_cmp_eq, wp_jnz, wp_ret, Arg.val_var, Arg.val_imm, liftCmp,
    evalBits_eq_beq, cast_eq, beq_iff_eq, beq_eq_false_iff_ne]
  exact hr

syntax (name := tacPoolMono) "pool_mono" : tactic
syntax (name := grindPoolMono) "pool_mono" : grind

syntax (name := tacPoolMonoHeap) "pool_mono_heap" ppSpace term (" using " term)? : tactic

syntax (name := tacWithFail) "with_fail" ppSpace term : tactic
syntax (name := tacFexitFail) "fexit_fail" : tactic

syntax (name := tacFcallNz) "fcall_nz" ppSpace colGt term
  (" => " (colGt ident)+)? (" using " colGt term)? (" on_fail " colGt term)? : tactic

end

/-! ## 2. Extensible BFS `Extends` / `Denotes.mono` Closer & Tactics -/

meta section

open Lean Meta Elab Tactic
open Lean.Elab.Tactic.Grind (GrindTactic GrindTacticM)

/-- Registered reflexive-transitive extension relation (`relName s1 s2`). -/
public structure MonoExtRel where
  relName : Name
  reflThm : Name
  transThm : Name
  deriving Inhabited

/-- Registered monotone pure predicate (`predName ... s ...`). -/
public structure MonoPredRule where
  predName : Name
  stateArgIdx : Nat
  extRelName : Name
  monoThm : Name
  deriving Inhabited

/-- Registered constant-handle constructor for a monotone predicate
(e.g., `BigInt.Denotes st 1#64 0` via `BigInt.Denotes.zero`). -/
public structure MonoConstPredRule where
  predName : Name
  stateArgIdx : Nat
  handleArgIdx : Nat
  handleVal : Nat
  valArgIdx : Nat
  ctorThm : Name
  deriving Inhabited

/-- Registered projection equality preserved along an extension relation
(e.g. `st'.limbs.length = st.limbs.length` from `PoolState.Extends st st'`). -/
public structure MonoEqRule where
  extRelName : Name
  eqThm : Name
  deriving Inhabited

/-- Registered monotone spatial heap predicate (`heapName ... s ...`). -/
public structure MonoHeapRule where
  heapName : Name
  stateArgIdx : Nat
  extRelName : Name
  monoThm : Name
  deriving Inhabited

initialize monoExtRelsRef : IO.Ref (Array MonoExtRel) ← IO.mkRef #[
  { relName := ``MonoState.Extends
    reflThm := ``mono_extends_refl
    transThm := ``mono_extends_trans }
]

initialize monoPredRulesRef : IO.Ref (Array MonoPredRule) ← IO.mkRef #[]
initialize monoConstPredRulesRef : IO.Ref (Array MonoConstPredRule) ← IO.mkRef #[]
initialize monoEqRulesRef : IO.Ref (Array MonoEqRule) ← IO.mkRef #[]
initialize monoHeapRulesRef : IO.Ref (Array MonoHeapRule) ← IO.mkRef #[]

public def registerMonoExtRel (r : MonoExtRel) : IO Unit :=
  monoExtRelsRef.modify fun arr =>
    if arr.any (·.relName == r.relName) then arr else arr.push r

public def registerMonoPred (r : MonoPredRule) : IO Unit :=
  monoPredRulesRef.modify fun arr =>
    if arr.any (fun x => x.predName == r.predName && x.extRelName == r.extRelName) then arr
    else arr.push r

public def registerMonoConstPred (r : MonoConstPredRule) : IO Unit :=
  monoConstPredRulesRef.modify fun arr => arr.push r

public def registerMonoEq (r : MonoEqRule) : IO Unit :=
  monoEqRulesRef.modify fun arr =>
    if arr.any (·.eqThm == r.eqThm) then arr else arr.push r

public def registerMonoHeap (r : MonoHeapRule) : IO Unit :=
  monoHeapRulesRef.modify fun arr =>
    if arr.any (fun x => x.heapName == r.heapName && x.extRelName == r.extRelName) then arr
    else arr.push r

private def matchExtRelApp? (relName : Name) (e : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := e.cleanupAnnotations.headBeta
  let fn := e.getAppFn
  if fn.isConstOf relName then
    let args := e.getAppArgs
    if args.size ≥ 2 then
      return some (args[args.size - 2]!, args[args.size - 1]!)
  return none

/-- BFS over all `rel.relName a b` hypotheses in the local context, returning a kernel proof of
`rel.relName src dst` via `reflThm` / `transThm`. -/
def findExtendsPath? (rel : MonoExtRel) (src dst : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let src ← instantiateMVars src
  let dst ← instantiateMVars dst
  if src.hasExprMVar || dst.hasExprMVar then return none
  if ← withNewMCtxDepth (isDefEq src dst) then
    try
      return some (← mkAppM rel.reflThm #[src])
    catch _ => return none
  let lctx ← getLCtx
  let mut edges : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let dTy ← instantiateMVars d.type
    if dTy.hasExprMVar then continue
    if let some (a, b) ← matchExtRelApp? rel.relName dTy then
      edges := edges.push (a, b, d.toExpr)
  if edges.isEmpty then return none
  -- Direct 1-edge check first (common case, O(|edges|))
  for (a, b, pf) in edges do
    if (← withNewMCtxDepth (isDefEq a src)) && (← withNewMCtxDepth (isDefEq b dst)) then
      return some pf
  -- BFS up to depth 16
  let mut visited : Array Lean.Expr := #[src]
  let mut queue : Array (Lean.Expr × Option Lean.Expr) := #[(src, none)]
  let mut qIdx : Nat := 0
  let maxNodes : Nat := 64
  while qIdx < queue.size && visited.size < maxNodes do
    let (cur, curPf?) := queue[qIdx]!
    qIdx := qIdx + 1
    for (a, b, ePf) in edges do
      if ← withNewMCtxDepth (isDefEq a cur) then
        let nextPf ← match curPf? with
          | none => pure ePf
          | some p => mkAppM rel.transThm #[p, ePf]
        if ← withNewMCtxDepth (isDefEq b dst) then
          return some nextPf
        let mut seen := false
        for v in visited do
          if ← withNewMCtxDepth (isDefEq v b) then
            seen := true; break
        if !seen then
          visited := visited.push b
          queue := queue.push (b, some nextPf)
  return none

private def bv64NatLitVal? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    return ← Meta.getNatValue? (e.getArg! 1)
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let ty ← whnfR (e.getArg! 0)
    if ty.isAppOfArity ``BitVec 1 then
      return ← Meta.getNatValue? (e.getArg! 1)
  return none

/-- Try to prove `prop` using registered `MonoExtRel`, `MonoPredRule`, `MonoConstPredRule`,
`MonoEqRule`, or direct `lctx` match (for ground `.Wf` etc.). -/
def solveMonoPureMeta? (prop0 : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let prop ← instantiateMVars prop0
  let propW := prop.cleanupAnnotations.headBeta
  let fn := propW.getAppFn
  let args := propW.getAppArgs
  let extRels ← monoExtRelsRef.get
  -- 1. Registered extension relation `Extends s1 s2`
  if let .const nm _ := fn then
    for rel in extRels do
      if rel.relName == nm && args.size ≥ 2 then
        let s1 := args[args.size - 2]!
        let s2 := args[args.size - 1]!
        if let some pf ← findExtendsPath? rel s1 s2 then
          if ← isDefEq (← inferType pf) prop then
            return some pf
  -- 2. Registered monotone pure predicate (e.g. `BigInt.Denotes st h ?z`)
  if let .const nm _ := fn then
    let predRules ← monoPredRulesRef.get
    for rule in predRules do
      if rule.predName != nm || rule.stateArgIdx ≥ args.size then continue
      let sDst ← instantiateMVars args[rule.stateArgIdx]!
      if sDst.hasExprMVar then continue
      -- Require every non-value key arg (e.g. handle `h`) that is already ground, and reject
      -- completely unconstrained calls if ALL non-state args are MVars
      let mut hasGroundNonState := false
      for i in [:args.size] do
        if i != rule.stateArgIdx && !(← instantiateMVars args[i]!).hasExprMVar then
          hasGroundNonState := true
      if !hasGroundNonState then continue
      let some rel := extRels.find? (·.relName == rule.extRelName) | continue
      -- 2a. Scan lctx (newest first) for matching predicate at an ancestor state `sSrc`
      let lctx ← getLCtx
      let decls := lctx.decls.toArray.reverse
      for d? in decls do
        let some d := d? | continue
        if d.isImplementationDetail then continue
        let dTy ← instantiateMVars d.type
        if dTy.hasExprMVar then continue
        let dW := dTy.cleanupAnnotations.headBeta
        if !dW.getAppFn.isConstOf nm then continue
        let dArgs := dW.getAppArgs
        if dArgs.size != args.size then continue
        let sSrc := dArgs[rule.stateArgIdx]!
        -- Check ground non-state args first (no MVar mutation yet!)
        let mut groundOk := true
        for i in [:args.size] do
          if i == rule.stateArgIdx then continue
          let ta ← instantiateMVars args[i]!
          if !ta.hasExprMVar then
            if !(← withNewMCtxDepth (isDefEq ta dArgs[i]!)) then
              groundOk := false; break
        if !groundOk then continue
        -- Check if `sSrc = sDst` directly or via BFS `Extends` path
        let saved ← saveState
        let pf? ← (do
          let pf ←
            if ← withNewMCtxDepth (isDefEq sSrc sDst) then
              pure d.toExpr
            else
              let some path ← findExtendsPath? rel sSrc sDst | return none
              mkAppM rule.monoThm #[path, d.toExpr]
          if ← isDefEq (← inferType pf) prop then
            return some pf
          return none)
        if pf?.isSome then return pf?
        restoreState saved
      -- 2b. Constant-handle constructor rules (e.g. `1#64 -> 0`, `3#64 -> 1`)
      let constRules ← monoConstPredRulesRef.get
      for cr in constRules do
        if cr.predName != nm || cr.handleArgIdx ≥ args.size then continue
        let hArg ← instantiateMVars args[cr.handleArgIdx]!
        let some hNat ← bv64NatLitVal? hArg | continue
        if hNat != cr.handleVal then continue
        let saved ← saveState
        try
          let pf ← mkAppM cr.ctorThm #[sDst]
          if ← isDefEq (← inferType pf) prop then
            return some pf
          restoreState saved
        catch _ => restoreState saved
  -- 3. Direct ground match in lctx (e.g. `st3.Wf`, `ar3.Wf`, `inWords.toNat = inWs.length`)
  if !propW.hasExprMVar then
    let lctx ← getLCtx
    for d in lctx do
      if d.isImplementationDetail then continue
      let dTy ← instantiateMVars d.type
      if dTy.hasExprMVar then continue
      if ← withNewMCtxDepth (isDefEq dTy propW) then
        return some d.toExpr
  -- 4. Registered projection equalities along `Extends` (e.g. `limbs.length`, `scratch.length`)
  if !propW.hasExprMVar then
    if let some (_, lhs, rhs) := propW.eq? then
      let eqRules ← monoEqRulesRef.get
      for er in eqRules do
        let some rel := extRels.find? (·.relName == er.extRelName) | continue
        let saved ← saveState
        try
          let pfMv ← mkFreshExprMVar none
          let cand ← mkAppM er.eqThm #[pfMv]
          let candTy ← inferType cand
          let tryDir (rev : Bool) : MetaM (Option Lean.Expr) := do
            let tgt ← if rev then mkEq rhs lhs else pure propW
            if ← isDefEq candTy tgt then
              let extTy ← instantiateMVars (← inferType pfMv)
              if let some (s1, s2) ← matchExtRelApp? rel.relName extTy then
                if let some path ← findExtendsPath? rel s1 s2 then
                  if ← isDefEq pfMv path then
                    let pf ← instantiateMVars cand
                    let pf' ← if rev then mkEqSymm pf else pure pf
                    return some pf'
            return none
          if let some pf ← tryDir false then return some pf
          restoreState saved
          if let some pf ← tryDir true then return some pf
          restoreState saved
        catch _ => restoreState saved
  return none

/-- Hook adapter for `FC.registerFcallPureCloser`. -/
def solveMonoPureGoal? (prop : Lean.Expr) : FC.GrindContextM (Option Lean.Expr) := do
  FC.withCtx (solveMonoPureMeta? prop)

initialize FC.registerFcallPureCloser solveMonoPureGoal?

@[tactic tacPoolMono] public def evalTacPoolMono : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← g.getType)
  let some pf ← g.withContext (solveMonoPureMeta? ty)
    | throwError "pool_mono: could not synthesize monotone state proof for{indentExpr ty}"
  g.assign pf
  replaceMainGoal []

@[grind_tactic grindPoolMono] public def evalGrindPoolMono : GrindTactic := fun _ => do
  let g ← Elab.Tactic.Grind.getMainGoal
  let ty ← g.mvarId.withContext do instantiateMVars (← g.mvarId.getType)
  let some pf ← g.mvarId.withContext (solveMonoPureMeta? ty)
    | throwError "pool_mono: could not synthesize monotone state proof for{indentExpr ty}"
  g.mvarId.assign pf
  Elab.Tactic.Grind.replaceMainGoal []

/-- Upgrade a monotone heap predicate `(H s ⋆ R) m` to `(H s' ⋆ R) m` via `MonoHeap`. -/
@[tactic tacPoolMonoHeap] public def evalTacPoolMonoHeap : Tactic := fun stx => do
  let hole : Term := ⟨mkNode ``Lean.Parser.Term.syntheticHole
    #[mkAtom "?", mkNode ``Lean.Parser.Term.hole #[mkAtom "_"]]⟩
  refineCore (Syntax.mkApp (mkCIdent ``LeanQbe.T.FC.Ext.mono_heap_sep) #[⟨stx[1]⟩, hole])
    `pool_mono_heap (allowNaturalHoles := false)
  let g ← getMainGoal
  let cfg ← g.withContext (FC.elabConfig (if stx[2].isNone then none else some ⟨stx[2][1]⟩) none)
  unless (← FC.frameMeta [g] cfg).isEmpty do
    throwError "pool_mono_heap: `framecalc` failed to close frame goal"
  replaceMainGoal []

/-- Register a lexical early-failure continuation `_fc_fail` in the current goal context for
subsequent `fcall_nz` steps. -/
@[tactic tacWithFail] public def evalTacWithFail : Tactic := fun stx => do
  let g ← getMainGoal
  let (pf, ty) ← g.withContext do
    let e ← Term.elabTerm stx[1] none; Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e; return (e, ← instantiateMVars (← inferType e))
  replaceMainGoal [(← (← g.assert `_fc_fail ty pf).intro1P).2]

private def tryCloseFailWith (g : MVarId) (failPf : Lean.Expr)
    (useFrame allowOmega : Bool) : TacticM Bool := do
  let s ← saveState
  try
    let subgoals ← g.apply failPf { newGoals := .all }
    if subgoals.isEmpty then setGoals []; return true
    let gLast := subgoals.getLast!
    if useFrame then
      unless (← FC.frameMeta [gLast] (← gLast.withContext (FC.elabConfig none none))).isEmpty do
        s.restore; return false
    else gLast.assumption
    for sg in subgoals.dropLast do
      if ← sg.isAssigned then continue
      if let some pf ← sg.withContext (solveMonoPureMeta? (← instantiateMVars (← sg.getType))) then
        sg.assign pf
      else if allowOmega then
        setGoals [sg]; Elab.Tactic.Omega.omegaDefault
        unless (← getUnsolvedGoals).isEmpty do s.restore; return false
      else s.restore; return false
    setGoals []; return true
  catch _ => s.restore; return false

private def closeFailGoalWith (g : MVarId) (failPf : Lean.Expr) : TacticM Unit := do
  setGoals [g]; try FC.HeadCore.runWpUnfold catch _ => pure ()
  let g ← getMainGoal
  if ← tryCloseFailWith g failPf true false then return
  if ← tryCloseFailWith g failPf true true then return
  if ← tryCloseFailWith g failPf false false then return
  setGoals (← g.apply failPf)

private def findLocalFailHyp? (g : MVarId) : MetaM (Option Lean.Expr) := g.withContext do
  let lctx ← getLCtx
  for d in lctx.decls.toArray.reverse do
    let some d := d | continue
    if d.userName == `_fc_fail then return some d.toExpr
  return none

/-- Discharge an early-failure branch using the ambient `_fc_fail` registered by `with_fail`. -/
@[tactic tacFexitFail] public def evalTacFexitFail : Tactic := fun _ => do
  let g ← getMainGoal
  let some failPf ← findLocalFailHyp? g
    | throwError "fexit_fail: no ambient `_fc_fail` in context; register one with `with_fail`"
  closeFailGoalWith g failPf

/-- Execute a fallible C0 call (`fcall! hSpec`), step the immediately following
`if (res == 0) return fail;` branch, close the failure branch via `on_fail` / `_fc_fail` +
`pool_mono` + `framecalc`, specialize the postcondition `hPost hnz`, and bind user names. -/
@[tactic tacFcallNz] public def evalTacFcallNz : Tactic := fun stx => do
  let specStx : Term := ⟨stx[1]⟩
  let ids : Option (Array Ident) :=
    if stx[2].isNone then none else some (stx[2][1].getArgs.map (⟨·⟩))
  let uStx : Option Term := if stx[3].isNone then none else some ⟨stx[3][1]⟩
  let fStx : Option Term := if stx[4].isNone then none else some ⟨stx[4][1]⟩
  let g0 ← getMainGoal
  let preFVars : FVarIdSet :=
    (← g0.getDecl).lctx.foldl (fun s d => s.insert d.fvarId) {}
  let decl ← g0.getDecl
  let specE ← g0.withContext (FC.elabUsing specStx)
  let usingE? ← g0.withContext do uStx.mapM (FC.elabUsing ·)
  let residual ← FC.runIsolated g0 fun eg => do
    let gs ← FC.C0Stepper.runFcallGoal { eg with mvarId := g0 } (some specE) usingE?
      (pendingDecls? := some (decl.lctx, decl.localInstances, {})) (v2 := true)
    return gs.map (·.mvarId)
  let some gCont := residual.head? | throwError "fcall_nz: `fcall!` produced no continuation goal"
  let extraSideGoals := residual.tail
  -- Rename newly introduced return value binders (and primary state `st_<id1>`)
  let mut gCur := gCont
  if let some nameIds := ids then
    let mut newValFVs : Array FVarId := #[]
    let mut newStateFV? : Option FVarId := none
    let extRels ← monoExtRelsRef.get
    let dCont ← gCur.getDecl
    for d in dCont.lctx do
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      let isP ← gCur.withContext (isProp d.type)
      if !isP then
        let tyW ← gCur.withContext (whnfR d.type)
        if tyW.isAppOfArity ``BitVec 1 then
          newValFVs := newValFVs.push d.fvarId
        else if newStateFV?.isNone then
          if let .const tyNm _ := tyW.getAppFn then
            if extRels.any (fun r => r.relName.getPrefix == tyNm) ||
                tyNm.toString.endsWith "State" then
              newStateFV? := some d.fvarId
    for i in [:min nameIds.size newValFVs.size] do
      gCur ← gCur.rename newValFVs[i]! nameIds[i]!.getId
    if let some stFv := newStateFV? then
      if nameIds.size ≥ 1 then
        gCur ← gCur.rename stFv (Name.mkSimple s!"st_{nameIds[0]!.getId.toString}")
  -- Identify the newly introduced guarded postcondition `r ≠ 0#64 → ...`
  let postHyp? : Option FVarId ← gCur.withContext do
    let dCur ← gCur.getDecl
    for d in dCur.lctx.decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail || preFVars.contains d.fvarId then continue
      let ty ← instantiateMVars d.type
      if let .forallE _ dom _ _ := ty.cleanupAnnotations then
        if dom.isAppOfArity ``Ne 3 || dom.not?.isSome then
          return some d.fvarId
    return none
  -- Step `if (r == 0) return fail;` via `wp_unfold` and split the two branches
  setGoals [gCur]
  FC.HeadCore.runWpUnfold
  let gUnf ← getMainGoal
  let [gZero, gNz] ← gUnf.apply (mkConst ``And.intro)
    | throwError "fcall_nz: expected `r = 0 → ... ∧ r ≠ 0 → ...` after `wp_unfold`"
  let (_, gZeroBody) ← gZero.intro1P
  let (hnzFv, gNzBody) ← gNz.intro1P
  -- Close failure branch if `on_fail` or `_fc_fail` is available
  let failPf? ← gZeroBody.withContext do
    match fStx with
    | some fs => pure (some (← Term.elabTerm fs none))
    | none => findLocalFailHyp? gZeroBody
  let mut leftGoals : List MVarId := []
  match failPf? with
  | some failPf =>
    closeFailGoalWith gZeroBody failPf
    leftGoals := ← getUnsolvedGoals
  | none =>
    leftGoals := [gZeroBody]
  -- Specialize guarded postcondition `hPost hnz` in the live branch
  let mut gLive := gNzBody
  if let some pFv := postHyp? then
    let specPf? ← gLive.withContext do
      try
        let app := mkApp (.fvar pFv) (.fvar hnzFv)
        let appTy ← inferType app
        return some (app, appTy)
      catch _ => return none
    if let some (app, appTy) := specPf? then
      let hName := match ids with
        | some arr =>
          if arr.size ≥ 1 then Name.mkSimple s!"h{arr[0]!.getId.toString}" else `hpost
        | none => `hpost
      let gAss ← gLive.assert hName appTy app
      let (newFv, gInt) ← gAss.intro1P
      gLive := gInt
      -- Unpack `P₁ ∧ P₂` (e.g. `ca_cert_phi_mul` / `ca_cert_zi_mul`) cleanly into two hypotheses
      let tyW ← gLive.withContext do instantiateMVars (← newFv.getDecl).type
      if tyW.isAppOfArity ``And 2 then
        let gs ← gLive.cases newFv
        if let some sg := gs[0]? then
          gLive := sg.mvarId
  setGoals (gLive :: leftGoals ++ extraSideGoals)

end

end LeanQbe.T.FC.Ext
