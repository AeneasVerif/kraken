module

public import LeanQbe.T.LeanLCNF.Sem.HBase
meta import Lean.Elab.Tactic

/-!
# Shared Splitter-Free Meta Tactic Engine (`NoSplitTactic`)

Consolidates the splitter-free match-reduction and implication-walk meta engines shared across
`HPrim`, `LowerSound2f`, `LowerSound2g`, `LowerSound3a{,Ext,Once}`, and `PerceusLetPrim`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers Runtime.Spec.Strings

/-! ## 1. Splitter-Free Branch & Monotonicity Combinators -/

theorem ite_mono_imp {c : Prop} {d₁ d₂ : Decidable c} {P₁ P₂ Q₁ Q₂ : Prop}
    (hT : c → P₁ → P₂) (hF : ¬c → Q₁ → Q₂) :
    @ite Prop c d₁ P₁ Q₁ → @ite Prop c d₂ P₂ Q₂ := by
  cases d₁ with
  | isFalse h1 => cases d₂ with | isFalse _ => exact hF h1 | isTrue h2 => exact absurd h2 h1
  | isTrue h1 => cases d₂ with | isFalse h2 => exact absurd h1 h2 | isTrue _ => exact hT h1

theorem dite_mono_imp {c : Prop} {d₁ d₂ : Decidable c} {P₁ P₂ : c → Prop} {Q₁ Q₂ : ¬c → Prop}
    (hT : ∀ hc : c, P₁ hc → P₂ hc) (hF : ∀ hnc : ¬c, Q₁ hnc → Q₂ hnc) :
    @dite Prop c d₁ P₁ Q₁ → @dite Prop c d₂ P₂ Q₂ := by
  cases d₁ with
  | isFalse h1 => cases d₂ with | isFalse _ => exact hF h1 | isTrue h2 => exact absurd h2 h1
  | isTrue h1 => cases d₂ with | isFalse h2 => exact absurd h1 h2 | isTrue _ => exact hT h1

theorem ite_post_rt_imp {c : Bool} {F₁ F₂ G₁ G₂ : Word → HState → Prop} {r : Word} {σ : HState}
    (hT : c = true → F₁ r σ → F₂ r σ) (hF : c = false → G₁ r σ → G₂ r σ)
    (h : (if c then F₁ else G₁) r σ) : (if c then F₂ else G₂) r σ := by
  cases c
  · rw [ite_eq_right Bool.false_ne_true] at h ⊢; exact hF rfl h
  · rw [ite_eq_left rfl] at h ⊢; exact hT rfl h

theorem and_rt_imp {P Q₁ Q₂ : Prop} (hQ : P → Q₁ → Q₂) : P ∧ Q₁ → P ∧ Q₂ :=
  fun ⟨hp, hq⟩ => ⟨hp, hQ hp hq⟩

theorem forall_rt_imp {α : Sort _} {P₁ P₂ : α → Prop}
    (h : ∀ x, P₁ x → P₂ x) : (∀ x, P₁ x) → (∀ x, P₂ x) := fun f x => h x (f x)

theorem hdec_rt_imp {a : BitVec 64} {ty : LcTy} {chk : Bool} {n : Nat}
    {K₁ K₂ : HState → Prop} {σ : HState} (hK : ∀ σ', K₁ σ' → K₂ σ')
    (h : HDecN a ty chk n K₁ σ) : HDecN a ty chk n K₂ σ := HDecN_mono hK n σ h

theorem eq_ndrec_symm_rt_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop} (h : b = a) (hp : p₁ → p₂) :
    @Eq.ndrec_symm α a (fun _ => Prop) p₁ b h → @Eq.ndrec_symm α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

theorem eq_ndrec_rt_imp {α : Sort _} {a b : α} {p₁ p₂ : Prop} (h : a = b) (hp : p₁ → p₂) :
    @Eq.ndrec α a (fun _ => Prop) p₁ b h → @Eq.ndrec α a (fun _ => Prop) p₂ b h := by
  subst h; exact hp

theorem dite_true_false {c : Prop} [Decidable c] {t : c → Prop} {e : ¬ c → Prop}
    (ht : ∀ hc : c, t hc → False) (he : ∀ hnc : ¬ c, e hnc → False) (h : dite c t e) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

theorem dite_bool_imp {c : Prop} [Decidable c] {t : c → Bool} {e : ¬c → Bool} {P : Prop}
    (ht : ∀ hc : c, t hc = true → P) (he : ∀ hnc : ¬c, e hnc = true → P) :
    dite c t e = true → P := by
  intro h; by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

theorem dite_bool_true_false {c : Prop} [Decidable c] {t : c → Bool} {e : ¬ c → Bool}
    (ht : ∀ hc : c, t hc = true → False) (he : ∀ hnc : ¬ c, e hnc = true → False)
    (h : dite c t e = true) : False := dite_bool_imp ht he h

theorem dite_opt_imp {α : Type _} {c : Prop} [Decidable c]
    {t : c → Option α} {e : ¬c → Option α} {v : α} {P : Prop}
    (ht : ∀ hc : c, t hc = some v → P) (he : ∀ hnc : ¬c, e hnc = some v → P) :
    dite c t e = some v → P := by
  intro h; by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

/-! ## 2. Tactic Syntax -/

/-- Reduce `Option`/`List`/`Bool` matchers and `_sparseCasesOn_*` without realizing splitters. -/
syntax "ns_reduce_opt" (Lean.Parser.Tactic.location)? : tactic
/-- Reduce `Option`/`List`/`Bool`/`Nat` matchers and `_sparseCasesOn_*` without splitters. -/
syntax "ns_reduce_nat" (Lean.Parser.Tactic.location)? : tactic
/-- Reduce Perceus `Option`/`List`/`Bool`/`Except`/`LcVal`/`PrimRetKind` matchers. -/
syntax "ns_reduce_perceus" (Lean.Parser.Tactic.location)? : tactic
/-- Unfold and WHNF the head constant on the LHS of an equality hypothesis. -/
syntax "ns_unfold_lhs" ident : tactic
/-- Splitter-free implication walker proving `H*Wp` postcondition monotonicity. -/
syntax "ns_hprim_mono" : tactic
/-- Splitter-free implication walker proving `H*Wp` return-width refinement. -/
syntax "ns_ret_ty_with" "[" ident,* "]" : tactic
/-- Splitter-free implication walker proving `H*Wp` `GlobalsPres` preservation. -/
syntax "ns_globals_pres_with" "[" ident,* "]" ";" "[" ident,* "]" ";" "[" ident,* "]" : tactic
/-- Reduce `Option`/`List`/`Bool` matchers and string-literal `dite` ladders at hypothesis `h`. -/
syntax "ns_step_str " ident : tactic
/-- Reduce Perceus matchers and string-literal `dite` ladders at hypothesis `h`. -/
syntax "ns_p_step_str " ident : tactic

/-! ## 3. Shared Meta Engine -/

section MetaEngine
open Lean Meta Elab Tactic

private inductive NsReduceMode | opt | optNat | perceus

@[noinline] private meta def nsWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

@[noinline] private meta def nsUnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let some ci := (← getEnv).find? nm | return none
  let some val := ci.value? | return none
  return some ((val.instantiateLevelParams ci.levelParams fn.constLevels!).betaRev e.getAppRevArgs)

@[noinline] private meta def nsHasCtorArg (mode : NsReduceMode) (args : Array Lean.Expr) :
    MetaM Bool :=
  let rec go (i : Nat) : MetaM Bool := do
    if h : i < args.size then
      let a' ← nsWhnf args[i]
      let ok := a'.isAppOf ``Option.none || a'.isAppOf ``Option.some || a'.isAppOf ``List.nil ||
        a'.isAppOf ``List.cons || a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false ||
        match mode with
        | .opt => false
        | .optNat => a'.isAppOf ``Nat.zero || a'.isAppOf ``Nat.succ
        | .perceus =>
          a'.isAppOf ``Except.ok || a'.isAppOf ``Except.error || a'.isAppOf ``LcVal.fap ||
            a'.isAppOf ``LcArg.var || a'.isAppOf ``LcArg.erased || a'.isAppOf ``Prod.mk ||
            a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.owned ||
            a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.borrowed ||
            a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.persistent
      if ok then return true else go (i + 1)
    else return false
  go 0

@[noinline] private meta partial def nsReduceStep (mode : NsReduceMode) (e : Lean.Expr) :
    MetaM Lean.Expr := do
  if (e.isApp && e.getAppFn.isLambda) || e.isLet then return ← nsWhnf e
  let some nm := e.getAppFn.constName? | return e
  if nm == ``Option.casesOn || nm == ``Option.rec || nm == ``List.casesOn || nm == ``List.rec ||
      nm == ``Eq.ndrec || nm == ``Eq.ndrec_symm then return ← nsWhnf e
  if let .perceus := mode then
    if nm == ``Except.casesOn || nm == ``Except.rec then return ← nsWhnf e
    if nm == ``Bind.bind || nm == ``Except.bind || nm == ``Pure.pure || nm == ``Except.pure then
      if let some u ← nsUnfoldHead? e then return ← nsWhnf u
  if nm == ``Option.bind && e.getAppNumArgs >= 4 then
    let optArg ← nsWhnf (e.getArg! 2)
    if optArg.isAppOf ``Option.none || optArg.isAppOf ``Option.some then
      if let some u ← nsUnfoldHead? e then return ← nsWhnf u
  if nm.toString.contains ".match_" || nm.toString.contains "_sparseCasesOn_" then
    if ← nsHasCtorArg mode e.getAppArgs then
      if let some u ← nsUnfoldHead? e then return ← nsWhnf u
  return e

@[noinline] private meta partial def nsReduceExpr (mode : NsReduceMode) (e : Lean.Expr) :
    MetaM Lean.Expr :=
  let rec loop (fuel : Nat) (cur : Lean.Expr) : MetaM Lean.Expr := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      let next ← Meta.transform cur (post := fun sub => return .done (← nsReduceStep mode sub))
      if next == cur then return cur else loop fuel' next
  loop 24 e

/-- Collect non-implementation-detail `LocalDecl`s in one single non-inlined pass. -/
@[noinline] private meta def nsLocalDecls : MetaM (List LocalDecl) := do
  let mut out : List LocalDecl := []
  for ld in ← getLCtx do
    if !ld.isImplementationDetail then out := ld :: out
  return out.reverse

@[noinline] private meta def nsReduceHyp (mode : NsReduceMode) (g : MVarId) (fv : FVarId) :
    MetaM MVarId := g.withContext do
  let ld ← fv.getDecl
  let ty ← instantiateMVars ld.type
  let ty' ← nsReduceExpr mode ty
  if ty' == ty then return g
  let (_, g2) ← (← g.assert ld.userName ty' (mkFVar fv)).intro1P
  g2.tryClear fv

@[noinline] private meta def nsReduceHyps (mode : NsReduceMode) :
    MVarId → List FVarId → MetaM MVarId
  | g, [] => pure g
  | g, fv :: fvs => do nsReduceHyps mode (← nsReduceHyp mode g fv) fvs

@[noinline] private meta def nsReduceTactic (mode : NsReduceMode) (loc : Option Lean.Syntax) :
    TacticM Unit := do
  let g0 ← getMainGoal
  let (ids, doGoal) ← match loc.map expandLocation with
    | none => pure ([], true)
    | some (.targets hyps type) => g0.withContext do
      let lctx ← getLCtx
      let fvs := hyps.toList.filterMap fun h => lctx.findFromUserName? h.getId |>.map (·.fvarId)
      pure (fvs, type)
    | some .wildcard => g0.withContext do
      pure ((← nsLocalDecls).map (·.fvarId), true)
  let mut gCur ← nsReduceHyps mode g0 ids
  if doGoal then
    gCur ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let tgt' ← nsReduceExpr mode tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

@[noinline] private meta def nsStepStrTactic (mode : NsReduceMode) (h : Lean.Ident) :
    TacticM Unit := do
  let reduceH : TacticM Unit := do
    let g ← getMainGoal
    let some fv ← g.withContext (return (← getLCtx).findFromUserName? h.getId |>.map (·.fvarId))
      | return
    replaceMainGoal [← nsReduceHyp mode g fv]
  reduceH
  evalTactic (← `(tactic|
    repeat (first | rw [dite_eq_left rfl] at $h:ident
                  | rw [dite_eq_right (by decide)] at $h:ident)))
  reduceH

@[noinline] private meta def nsUnfoldLhsTactic (hName : Lean.Name) : TacticM Unit := do
  let g ← getMainGoal
  let g' ← g.withContext do
    let some ld := (← getLCtx).findFromUserName? hName | throwError "unknown hyp {hName}"
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | throwError "expected Eq"
    let some lhs' ← nsUnfoldHead? lhs | return g
    let (_, g2) ← (← g.assert ld.userName (← mkEq (← nsWhnf lhs') rhs) (mkFVar ld.fvarId)).intro1P
    g2.tryClear ld.fvarId
  replaceMainGoal [g']

@[noinline] private meta def nsTryMeta (act : MetaM Bool) : MetaM Bool := do
  let st ← saveState
  try if ← act then return true catch _ => pure ()
  restoreState st; return false

@[noinline] private meta def nsTryTerm (act : TermElabM Bool) : TermElabM Bool := do
  let st ← saveState
  try if ← act then return true catch _ => pure ()
  restoreState st; return false

@[noinline] private meta def nsHasAnyVar (e : Lean.Expr) (fvs : Array FVarId) : Bool :=
  !fvs.isEmpty && (e.find? fun | .fvar fv => fvs.contains fv | _ => false).isSome

@[noinline] private meta def nsIsPostApp (e : Lean.Expr) (k : FVarId) : Bool :=
  e.getAppFn.isFVar && e.getAppFn.fvarId! == k

@[noinline] private meta def nsTrySubstEq (hv : FVarId) (g : MVarId) : MetaM MVarId :=
  g.withContext do
    if (← whnfR (← inferType (mkFVar hv))).eq?.isSome then
      try return (← substCore g hv (symm := false)).2
      catch _ => try return (← substCore g hv (symm := true)).2 catch _ => return g
    return g

@[noinline] private meta def nsTryExact (e : Lean.Expr) (g : MVarId) : MetaM Bool :=
  g.withContext <| nsTryMeta do
    if ← isDefEq (← inferType e) (← instantiateMVars (← g.getType)) then g.assign e; return true
    return false

@[noinline] private meta def nsTryExactSymm (e : Lean.Expr) (g : MVarId) : MetaM Bool := do
  if ← nsTryExact e g then return true
  nsTryMeta do nsTryExact (← mkAppM ``Eq.symm #[e]) g

@[noinline] private meta def nsPropHyps : MetaM (List LocalDecl) := do
  let rec filterProps : List LocalDecl → MetaM (List LocalDecl)
    | [] => pure []
    | ld :: rest => do
      let tl ← filterProps rest
      if ← Meta.isProp ld.type then return ld :: tl else return tl
  return (← filterProps (← nsLocalDecls)).reverse

@[noinline] private meta def nsAssignOrRefl (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.isAssigned then return true
  let tgt ← instantiateMVars (← g.getType)
  if !(← Meta.isProp tgt) then return false
  let rec tryHyps : List LocalDecl → MetaM Bool
    | [] => pure false
    | ld :: rest => do
      let ok ← nsTryMeta do
        if ← isDefEq ld.type tgt then g.assign ld.toExpr; return true else pure false
      if ok then return true else tryHyps rest
  if ← tryHyps (← nsLocalDecls) then return true
  if tgt.isEq then
    return ← nsTryMeta do
      if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then g.assign (← mkEqRefl tgt.appArg!); pure true
      else pure false
  return false

@[noinline] private meta def nsResolveSuffix? (fn : Lean.Name) (suffix : String) (lowerFirst : Bool)
    (special : Lean.Name → Option Lean.Name := fun _ => none) : MetaM (Option Lean.Name) := do
  let env ← getEnv
  let raw := (special fn).getD <| match fn with
    | .str p s =>
      let stem := match lowerFirst, s.toList with
        | true, c :: cs => String.ofList (c.toLower :: cs) | _, _ => s
      Lean.Name.mkStr p (stem ++ suffix)
    | _ => fn.appendAfter suffix
  let priv := mkPrivateName env raw
  return if env.contains priv then some priv else if env.contains raw then some raw else none

@[noinline] private meta def nsApplyHelperWithHv (lem : Lean.Name) (g : MVarId) :
    MetaM (List MVarId × List MVarId) := do
  let (hv, g') ← g.intro1
  let gs ← g'.withContext (withReducible (g'.apply (mkConst lem)))
  let rec assignMatching : List MVarId → MetaM Unit
    | [] => pure ()
    | sub :: rest => do
      if !(← sub.isAssigned) then
        sub.withContext do
          if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
            sub.assign (mkFVar hv)
      assignMatching rest
  assignMatching gs.reverse
  let rec filterUnassigned : List MVarId → MetaM (List MVarId)
    | [] => pure []
    | sub :: rest => do
      let tl ← filterUnassigned rest
      if ← sub.isAssigned then return tl else return sub :: tl
  return (gs, ← filterUnassigned gs)

private meta structure NsImpHooks where
  tacticName : Lean.Name
  trackedL : Array FVarId
  trackedR : Array FVarId
  monoMode : Bool := false
  genWithEq : Bool := false
  onPostLeaf : Lean.Expr → Lean.Expr → MVarId → TermElabM Bool
  onHDecN? : Option (MVarId → TermElabM (Option (List MVarId))) := none
  onHelperCall : Lean.Name → Lean.Expr → MVarId → TermElabM (Option (List MVarId))

@[noinline] private meta def nsStepIteDite (hk : NsImpHooks) (lhs rhs : Lean.Expr) (g : MVarId) :
    MetaM (List MVarId) := do
  let isDep := lhs.isAppOfArity ``dite 5
  let lem := if isDep then ``dite_mono_imp else ``ite_mono_imp
  let (cL, cR) := (lhs.getArg! 1, rhs.getArg! 1)
  let rawGs ← if cL == cR then do
    let (p1, q1, p2, q2) := (lhs.getArg! 3, lhs.getArg! 4, rhs.getArg! 3, rhs.getArg! 4)
    let mkBr (ty : Lean.Expr) (b1 b2 : Lean.Expr) :=
      if isDep then Lean.mkForall `hc .default ty
        (Lean.mkForall `_ .default (mkApp b1 (.bvar 0)) (mkApp b2 (.bvar 1)))
      else Lean.mkForall `_ .default ty (Lean.mkForall `_ .default b1 b2)
    let mT ← mkFreshExprSyntheticOpaqueMVar (mkBr cL p1 p2)
    let mF ← mkFreshExprSyntheticOpaqueMVar (mkBr (mkApp (mkConst ``Not) cL) q1 q2)
    g.assign (mkAppN (mkConst lem) #[cL, lhs.getArg! 2, rhs.getArg! 2, p1, p2, q1, q2, mT, mF])
    pure [mT.mvarId!, mF.mvarId!]
  else withReducible (g.apply (mkConst lem))
  rawGs.mapM fun g' => do
    let (hv, g'') ← g'.intro1
    if isDep || hk.monoMode then nsTrySubstEq hv g'' else pure g''

@[noinline] private meta def nsStepConnectives (hk : NsImpHooks) (lhs rhs : Lean.Expr)
    (g : MVarId) : MetaM (Option (List MVarId)) := do
  if lhs.isAppOfArity ``And 2 && rhs.isAppOfArity ``And 2 then
    if !hk.monoMode then
      let (l1, r1) := (lhs.appFn!.appArg!, rhs.appFn!.appArg!)
      if !nsHasAnyVar l1 hk.trackedL && !nsHasAnyVar r1 hk.trackedR then
        if ← (if l1 == r1 then pure true else withReducible (isDefEq l1 r1)) then
          let [gR] ← withReducible (g.apply (mkConst ``and_rt_imp))
            | throwTacticEx hk.tacticName g m!"unexpected and_rt_imp subgoals"
          return some [(← gR.intro1).2]
    return some (← withReducible (g.apply (mkConst ``And.imp)))
  if lhs.isAppOfArity ``Or 2 && rhs.isAppOfArity ``Or 2 then
    return some (← withReducible (g.apply (mkConst ``Or.imp)))
  if lhs.isAppOfArity ``Exists 2 && rhs.isAppOfArity ``Exists 2 then
    let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Exists.imp))
    return some (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
  if (lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5) ||
      (lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5) then
    return some (← nsStepIteDite hk lhs rhs g)
  if lhs.getAppNumArgs > 5 && lhs.getAppFn.isConstOf ``ite &&
      rhs.getAppNumArgs > 5 && rhs.getAppFn.isConstOf ``ite then
    let gs ← withReducible (g.apply (mkConst ``ite_post_rt_imp))
    return some (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
  if !hk.monoMode then
    if lhs.isAppOfArity ``Eq.ndrec_symm 6 && rhs.isAppOfArity ``Eq.ndrec_symm 6 then
      return some (← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_symm_rt_imp)))
    if lhs.isAppOfArity ``Eq.ndrec 6 && rhs.isAppOfArity ``Eq.ndrec 6 then
      return some (← withReducible (g.apply (← mkConstWithFreshMVarLevels ``eq_ndrec_rt_imp)))
  if lhs.isForall && rhs.isForall then
    if ← withReducible (isDefEq lhs.bindingDomain! rhs.bindingDomain!) then
      let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``forall_rt_imp))
      return some (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
  return none

@[noinline] private meta def nsStepSameHead (hk : NsImpHooks) (topWp fnL : Lean.Name)
    (depth : Nat) (lhs rhs : Lean.Expr) (g : MVarId) :
    TermElabM (Option (List (Lean.Name × Nat × MVarId))) := do
  let wrap (gs : List MVarId) := gs.map (topWp, depth + 1, ·)
  let env ← getEnv
  if hk.monoMode then
    let mut unfMono := fnL.toString.contains "_sparseCasesOn" ||
      fnL == ``Eq.ndrec_symm || fnL == ``Eq.ndrec
    if let (some maL, some maR) := (← matchMatcherApp? lhs, ← matchMatcherApp? rhs) then
      if maL.matcherName == maR.matcherName && !isCasesOnRecursor env maL.matcherName then
        unfMono := true
    if unfMono then
      if let (some l', some r') := (← nsUnfoldHead? lhs, ← nsUnfoldHead? rhs) then
        return some (wrap [← g.replaceTargetDefEq (Lean.mkForall `_ .default l' r')])
  let args := lhs.getAppArgs
  let cand? ← do
    if isCasesOnRecursor env fnL then
      if let some ma ← matchMatcherApp? lhs then
        pure (if h : 0 < ma.discrs.size then some ma.discrs[0] else none)
      else pure none
    else if let some (.recInfo rval) := env.find? fnL then
      let idx := rval.getMajorIdx
      pure (if h : idx < args.size then some args[idx] else none)
    else if !hk.monoMode && fnL.toString.contains "_sparseCasesOn_" && args.size >= 4 then
      pure (some args[2]!)
    else pure none
  if let some d := cand? then
    let d' ← if hk.monoMode then instantiateMVars d else nsWhnf (← instantiateMVars d)
    let doCases ← if hk.monoMode then pure true else Option.isNone <$> isConstructorApp? d'
    if doCases then
      let (fv, gCur) ← if d'.isFVar then pure (d'.fvarId!, g) else do
        let arg : GeneralizeArg ← if hk.genWithEq then
          pure { expr := d', hName? := some (← mkFreshUserName `heq) }
        else pure { expr := d' }
        let (newFvs, gNext) ← g.generalize #[arg]
        pure (newFvs[0]!, gNext)
      return some (wrap ((← gCur.cases fv).toList.map (·.mvarId)))
  if fnL != topWp then
    if let some subs ← hk.onHelperCall fnL lhs g then return some (wrap subs)
  if !hk.monoMode || fnL == topWp then
    let unf? ← match ← nsUnfoldHead? lhs, ← nsUnfoldHead? rhs with
      | some l', some r' => pure (some (l', r'))
      | _, _ => match ← unfoldDefinition? lhs, ← unfoldDefinition? rhs with
        | some l', some r' => pure (some (l', r'))
        | _, _ => pure none
    if let some (l', r') := unf? then
      let gUnf ← g.replaceTargetDefEq (Lean.mkForall `_ .default l' r')
      return some [(.anonymous, depth + 1, gUnf)]
  return none

@[noinline] private meta def nsStepImp (hk : NsImpHooks) (topWp : Lean.Name) (depth : Nat)
    (g : MVarId) : TermElabM (List (Lean.Name × Nat × MVarId)) := do
  if depth > 128 then throwTacticEx hk.tacticName g m!"depth exceeded at:\n{← g.getType}"
  let wrap (gs : List MVarId) := gs.map (topWp, depth + 1, ·)
  if !hk.monoMode then
    try if ← g.withContext (do g.contradiction {}; return true) then return [] catch _ => pure ()
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let .forallE _ dom body _ := tgt
      | throwTacticEx hk.tacticName g m!"expected implication target, got:\n{tgt}"
    if body.hasLooseBVars then return wrap [(← g.intro1).2]
    let (lhs, rhs) := (← nsWhnf dom, ← nsWhnf body)
    let tgtNorm := Lean.mkForall `_ .default lhs rhs
    let g ← if tgtNorm == tgt then pure g else g.replaceTargetDefEq tgtNorm
    if lhs.isConstOf ``False then
      let (hv, g') ← g.intro1
      g'.withContext do g'.assign (← mkAppOptM ``False.elim #[some rhs, some (mkFVar hv)])
      return []
    if !nsHasAnyVar lhs hk.trackedL && !nsHasAnyVar rhs hk.trackedR then
      if ← (if lhs == rhs then pure true else withReducible (isDefEq lhs rhs)) then
        let (hv, g') ← g.intro1; g'.assign (mkFVar hv); return []
    if ← hk.onPostLeaf lhs rhs g then return []
    if let some onDec := hk.onHDecN? then
      if lhs.isAppOf ``HDecN && rhs.isAppOf ``HDecN then
        if let some subs ← onDec g then return wrap subs
    if let some subs ← nsStepConnectives hk lhs rhs g then return wrap subs
    if let (some fnL, some fnR) := (lhs.getAppFn.constName?, rhs.getAppFn.constName?) then
      if fnL == fnR then
        if let some res ← nsStepSameHead hk topWp fnL depth lhs rhs g then return res
    throwTacticEx hk.tacticName g m!"unhandled goal:\n{lhs}\n⊢\n{rhs}"

@[noinline] private meta partial def nsWalkImp (hk : NsImpHooks) (topWp : Lean.Name) (g0 : MVarId) :
    TermElabM Unit :=
  let rec go : List (Lean.Name × Nat × MVarId) → TermElabM Unit
    | [] => pure ()
    | (curTop, curDepth, curG) :: rest => do
      go ((← nsStepImp hk curTop curDepth curG) ++ rest)
  go [(topWp, 0, g0)]

@[noinline] private meta def nsRunPostWalk (preferHwp : Bool)
    (mkHooks : FVarId → NsImpHooks) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let kFVar ← lctx.findFromUserName? `K |>.map (·.fvarId) |>.getDM (throwError "missing K")
    let (n1, n2) := if preferHwp then (`hwp, `h) else (`h, `hwp)
    let h ← (lctx.findFromUserName? n1 <|> lctx.findFromUserName? n2)
      |>.map (·.fvarId) |>.getDM (throwError "missing {n1}")
    let (_, gRev) ← g.revert #[h]
    let topWp := (← gRev.getType).bindingDomain!.getAppFn.constName?.getD .anonymous
    nsWalkImp (mkHooks kFVar) topWp gRev

@[noinline] private meta def nsPostConjLeaf (tac : Lean.Name) (kFVar : FVarId)
    (solveLeaf : MVarId → TermElabM Unit) (lhs rhs : Lean.Expr) (g : MVarId) :
    TermElabM Bool := do
  if !(nsIsPostApp lhs kFVar && rhs.isAppOfArity ``And 2) then return false
  if !(← withReducible (isDefEq lhs rhs.appArg!)) then return false
  let (hk, g') ← g.intro1
  let [lG, kG] ← withReducible (g'.apply (mkConst ``And.intro))
    | throwTacticEx tac g m!"unexpected And.intro subgoals"
  kG.assign (mkFVar hk); solveLeaf lG; return true

@[noinline] private meta def nsApplyMonoHyp (hHyp : FVarId) (gCur : MVarId) : MetaM Bool := do
  let (hv, g') ← gCur.intro1
  g'.withContext <| nsTryMeta do
    let [sub] ← withReducible (g'.apply (mkFVar hHyp)) | return false
    sub.withContext do
      if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
        sub.assign (mkFVar hv); return true
      return false

@[noinline] private meta def nsHPrimMonoTactic : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let req (nm : Lean.Name) : MetaM FVarId :=
      lctx.findFromUserName? nm |>.map (·.fvarId) |>.getDM (throwError "missing {nm}")
    let (k1, k2, hK, h) := (← req `K₁, ← req `K₂, ← req `hK, ← req `h)
    let optFv (nm : Lean.Name) := (lctx.findFromUserName? nm).map LocalDecl.fvarId
    let (x1?, x2?, hX?) := (optFv `X₁, optFv `X₂, optFv `hX)
    let (_, gRev) ← g.revert #[h]
    let topWp := (← gRev.getType).bindingDomain!.getAppFn.constName?.getD .anonymous
    nsWalkImp {
      tacticName := `ns_hprim_mono, monoMode := true
      trackedL := #[k1] ++ x1?.toArray, trackedR := #[k2] ++ x2?.toArray
      onPostLeaf := fun lhs rhs gCur => do
        if nsIsPostApp lhs k1 && nsIsPostApp rhs k2 then
          if ← nsApplyMonoHyp hK gCur then return true
        if let (some x1, some x2, some hx) := (x1?, x2?, hX?) then
          if nsIsPostApp lhs x1 && nsIsPostApp rhs x2 then
            if ← nsApplyMonoHyp hx gCur then return true
        return false
      onHelperCall := fun fnL _ gCur => do
        let some nm ← nsResolveSuffix? fnL "_mono" false | return none
        return some (← nsApplyHelperWithHv nm gCur).2
    } topWp gRev

@[noinline] private meta def nsAnyList {α : Type} (xs : List α) (f : α → MetaM Bool) :
    MetaM Bool :=
  let rec go : List α → MetaM Bool
    | [] => pure false
    | x :: tl => do if ← f x then return true else go tl
  go xs

@[noinline] private meta def nsAnyListTerm {α : Type} (xs : List α) (f : α → TermElabM Bool) :
    TermElabM Bool :=
  let rec go : List α → TermElabM Bool
    | [] => pure false
    | x :: tl => do if ← f x then return true else go tl
  go xs

@[noinline] private meta def nsSolveRetWidth (arr64 natSlow : Lean.Name) (g : MVarId) :
    MetaM Bool := do
  if ← g.isAssigned then return true
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.isEq then
      let ok ← nsTryMeta do
        if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then
          g.assign (← mkEqRefl tgt.appArg!); return true
        return false
      if ok then return true
    let hyps ← nsPropHyps
    let eqHyps ← hyps.filterM fun ld => return (← instantiateMVars ld.type).isEq
    let ok1 ← nsAnyList hyps fun ld => do
      if ← nsTryExactSymm ld.toExpr g then return true
      if tgt.isEq then
        let (lhs, rhs) := (tgt.appFn!.appArg!, tgt.appArg!)
        let tryBeq (a b : Lean.Expr) : MetaM Bool := nsTryMeta do
          if !(← isDefEq ld.type (← mkEq (← mkAppM ``BEq.beq #[a, b]) (mkConst ``Bool.true))) then
            return false
          nsTryExactSymm (← mkAppOptM ``Nat.eq_of_beq_eq_true #[some a, some b, some ld.toExpr]) g
        if (← tryBeq lhs rhs) || (← tryBeq rhs lhs) then return true
      nsTryMeta do nsTryExactSymm (← mkAppM arr64 #[ld.toExpr]) g
    if ok1 then return true
    nsAnyList eqHyps fun ld =>
      nsAnyList eqHyps fun ld2 =>
        nsTryMeta do nsTryExactSymm (← mkAppM natSlow #[ld.toExpr, ld2.toExpr]) g

@[noinline] private meta def nsSolveRetTyLeaf (arr64 natSlow natFast uintPure bitsEq fstI64 fstToW :
    Lean.Name) (g : MVarId) : TermElabM Unit := do
  if ← nsSolveRetWidth arr64 natSlow g then return
  g.withContext do
    let hyps ← nsPropHyps
    let eqHyps ← hyps.filterM fun ld => return (← instantiateMVars ld.type).isEq
    if ← nsAnyList eqHyps (fun ld => nsAnyList eqHyps fun ld2 =>
        nsTryMeta do nsTryExact (← mkAppM uintPure #[ld.toExpr, ld2.toExpr]) g) then return
    if ← nsTryMeta (do
        let [wG] ← g.apply (mkConst bitsEq) | return false
        nsSolveRetWidth arr64 natSlow wG) then return
    let tryFst (ld1 : LocalDecl) (lem : Lean.Name) : MetaM Bool := nsTryMeta do
      let [g1, g2] ← g.apply (mkConst lem) | return false
      if ← nsTryExact ld1.toExpr g1 then nsSolveRetWidth arr64 natSlow g2 else pure false
    if ← nsAnyList hyps (fun ld1 => do
        if ← tryFst ld1 fstI64 then return true else tryFst ld1 fstToW) then return
    if ← nsAnyList eqHyps (fun ldHp =>
        nsAnyList eqHyps fun ldInfo =>
          nsAnyList eqHyps fun ldFast => nsTryMeta do
            let hrw ← mkAppM natSlow #[ldHp.toExpr, ldInfo.toExpr]
            let hw1 ← mkAppM natFast #[ldInfo.toExpr, ldFast.toExpr]
            let prf ← mkAppM ``Eq.trans #[hw1, ← mkAppM ``congrArg #[mkConst ``Ty.bits, hrw]]
            nsTryExact prf g) then return
    throwTacticEx `ns_ret_ty g m!"leaf failed:\n{← instantiateMVars (← g.getType)}"

@[noinline] private meta def nsRetTyTactic (lems : Array Lean.Name) : TacticM Unit := do
  let #[arr64, natSlow, natFast, uintPure, bitsEq, fstI64, fstToW, beqOfEq] := lems
    | throwError "ns_ret_ty_with: expected 8 lemmas"
  let solvePhase1Sub (g : MVarId) : MetaM Bool := do
    if ← nsSolveRetWidth arr64 natSlow g then return true
    g.withContext do
      nsAnyList (← nsPropHyps) fun ld => do
        if ← nsTryExact ld.toExpr g then return true
        nsTryMeta do nsTryExact (← mkAppM beqOfEq #[← mkAppM arr64 #[ld.toExpr]]) g
  nsRunPostWalk true fun kFVar => {
    tacticName := `ns_ret_ty, trackedL := #[kFVar], trackedR := #[kFVar], genWithEq := true
    onPostLeaf := nsPostConjLeaf `ns_ret_ty kFVar
      (nsSolveRetTyLeaf arr64 natSlow natFast uintPure bitsEq fstI64 fstToW)
    onHDecN? := some fun gCur => do
      let s ← saveState
      try
        let (hdec, g') ← gCur.intro1
        let [mG] ← g'.withContext (withReducible (g'.apply (← mkAppOptM ``hdec_rt_imp
          #[none, none, none, none, none, none, none, none, some (mkFVar hdec)])))
          | restoreState s; return none
        return some [mG]
      catch _ => restoreState s; return none
    onHelperCall := fun fnL lhs gCur => do
      if !lhs.getAppArgs.any (· == mkFVar kFVar) then return none
      let special | .str p "HStringAppendWp" => some (Lean.Name.mkStr p "hStrAppendWp_retTy")
                  | _ => none
      let some rtName ← nsResolveSuffix? fnL "_retTy" true special | return none
      let ok ← nsTryMeta do
        let (gs, rem) ← nsApplyHelperWithHv rtName gCur
        let allOk ← rem.allM fun r => do
          if !(← r.withContext (Meta.isProp (← instantiateMVars (← r.getType)))) then return false
          solvePhase1Sub r
        if !allOk then return false
        gs.allM (·.isAssigned)
      return if ok then some [] else none
  }

@[noinline] private meta def nsTryApplyClose (lem : Lean.Name) (g : MVarId)
    (extra : MVarId → TermElabM Bool) : TermElabM Bool :=
  nsTryTerm do
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    let ok ← gs.reverse.allM fun sub => do
      if ← sub.isAssigned then return true
      if ← sub.withContext (Meta.isProp (← instantiateMVars (← sub.getType))) then extra sub
      else return true
    if !ok then return false
    gs.allM (·.isAssigned)

@[noinline] private meta def nsSolveGlobalsSubExtra (subLems : List Lean.Name) (sub : MVarId) :
    TermElabM Bool := do
  if ← nsAssignOrRefl sub then return true
  sub.withContext do
    let tgt ← instantiateMVars (← sub.getType)
    let decls ← nsLocalDecls
    if ← nsAnyList decls (fun ld =>
        nsAnyList subLems fun lem =>
          nsTryMeta do nsTryExact (← mkAppM lem #[ld.toExpr]) sub) then return true
    if tgt.isEq then
      let eqDecls ← decls.filterM fun ld => return (← instantiateMVars ld.type).isEq
      return ← nsAnyListTerm eqDecls fun ld =>
        nsTryTerm do
          let rem ← Lean.Elab.Tactic.run sub do
            let stx := mkIdent ld.userName
            evalTactic (← `(tactic| try rw [$stx:ident]; simp [mkArrObj]))
          return rem.isEmpty
    return false

@[noinline] private meta def nsGlobalsPresTactic (hdecLems subLems leafLems : Array Lean.Name) :
    TacticM Unit := do
  let (hdecL, subL, leafL) := (hdecLems.toList, subLems.toList, leafLems.toList)
  let solveSub := nsSolveGlobalsSubExtra subL
  let solveLeaf (gpG : MVarId) : TermElabM Unit := do
    if ← nsAnyListTerm leafL (fun lem => nsTryApplyClose lem gpG solveSub) then return
    throwTacticEx `ns_globals_pres gpG m!"leaf failed:\n{← gpG.getType}"
  nsRunPostWalk false fun kFVar => {
    tacticName := `ns_globals_pres, trackedL := #[kFVar], trackedR := #[kFVar]
    onPostLeaf := nsPostConjLeaf `ns_globals_pres kFVar solveLeaf
    onHDecN? := some fun gCur => do
      let ok ← nsTryTerm do
        let (hdec, g') ← gCur.intro1
        g'.withContext do
          if ← nsAnyListTerm hdecL (fun lem => nsTryApplyClose lem g' solveSub) then return true
          if hdecLems.size >= 2 then
            let decls ← nsLocalDecls
            let lem1 := hdecLems[1]!
            return ← nsAnyList decls fun ld =>
              nsAnyList decls fun ld2 =>
                nsTryMeta do nsTryExact (← mkAppM lem1 #[ld.toExpr, ld2.toExpr, mkFVar hdec]) g'
          return false
      return if ok then some [] else none
    onHelperCall := fun fnL lhs gCur => do
      if !lhs.getAppArgs.any (· == mkFVar kFVar) then return none
      let some gpName ← nsResolveSuffix? fnL "_globalsPres" true | return none
      let sApp ← saveState
      try
        let (_, rem) ← nsApplyHelperWithHv gpName gCur
        let mut left : List MVarId := []
        for r in rem do
          if !(← nsAssignOrRefl r) then
            let sDec ← saveState
            try
              let rs ← Lean.Elab.Tactic.run r (evalTactic (← `(tactic| decide)))
              if !rs.isEmpty then left := left ++ rs
            catch _ => restoreState sDec; left := left ++ [r]
        return some left
      catch _ => restoreState sApp; return none
  }

elab_rules : tactic
  | `(tactic| ns_reduce_opt $[$loc]?) => nsReduceTactic .opt loc
  | `(tactic| ns_reduce_nat $[$loc]?) => nsReduceTactic .optNat loc
  | `(tactic| ns_reduce_perceus $[$loc]?) => nsReduceTactic .perceus loc
  | `(tactic| ns_step_str $h:ident) => nsStepStrTactic .opt h
  | `(tactic| ns_p_step_str $h:ident) => nsStepStrTactic .perceus h
  | `(tactic| ns_unfold_lhs $h:ident) => nsUnfoldLhsTactic h.getId
  | `(tactic| ns_hprim_mono) => nsHPrimMonoTactic
  | `(tactic| ns_ret_ty_with [$[$ids],*]) => do
    nsRetTyTactic (← ids.mapM fun id => realizeGlobalConstNoOverload id)
  | `(tactic| ns_globals_pres_with [$[$hd],*] ; [$[$sb],*] ; [$[$lf],*]) => do
    nsGlobalsPresTactic (← hd.mapM fun id => realizeGlobalConstNoOverload id)
      (← sb.mapM fun id => realizeGlobalConstNoOverload id)
      (← lf.mapM fun id => realizeGlobalConstNoOverload id)

end MetaEngine

end LeanQbe.T.LeanLCNF.Sem

end
