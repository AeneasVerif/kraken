module

public import LeanQbe.T.LeanLCNF.Sem.HBase
meta import Lean.Elab.Tactic

/-!
# Shared Splitter-Free Meta Tactic Engine (`NoSplitTactic`)

Consolidates the splitter-free match-reduction and implication-walk meta engines shared across
`HPrim`, `LowerSound2f`, `LowerSound2g`, `LowerSound3a{,Ext,Once}`, and `PerceusLetPrim`.
-/

set_option autoImplicit false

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

/-- Shared `String.Pos.Raw.*` / cursor WP body factored for splitter-free `retTy`/`globalsPres`. -/
@[expose] def hStrPosOpBody (op : BitVec 64) (rw : Nat) (ws wi we : Word)
    (K : HPost) (X : HXPost) (σ : HState) : Prop :=
  match ws.toBV64?, wi.toBV64?, we.toBV64? with
  | some s, some idxV, some endV =>
    ∃ (k : Nat) (hk : k < σ.objs.length),
      let sObj := σ.objs[k]'hk
      let objs := σ.objs.eraseIdx k
      sObj.addr = s ∧ StrCanon sObj ∧ (∀ o ∈ objs, o.Wf) ∧
      let bs := strPayload sObj
      if op = 3#64 then
        let range := strPosExtractRange bs idxV endV
        let (b, e) := (range.1, range.2)
        let sub := if b < e then (bs.take e).drop b else []
        let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
        canAllocBytes σ.st (strAllocBytes (sub.length + 1)) ∧
        ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
          StrCanon rObj → K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
      else if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
        let nextK (newLimbs : List (BitVec 64)) : Prop :=
          if 33554429 < newLimbs.length then X panicCapCode σ
          else
            canAllocBytes σ.st (mpzAllocBytes newLimbs.length) ∧
            ∀ r st', r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let rObj := mkMpzObj r 1#32 newLimbs
              MpzCanon rObj →
              K ⟨.bits rw, r.setWidth rw⟩ { σ with st := st', objs := rObj :: σ.objs }
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            nextK (mpzLimbsSucc (iObj.limbs.take iObj.arrSize))
        else nextK [0x8000000000000000#64]
      else K ⟨.bits rw, (strPosOpVal op bs idxV endV).setWidth rw⟩ σ
  | _, _, _ => False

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

macro "ns_step_str" h:ident : tactic =>
  `(tactic| (
    ns_reduce_opt at $h:ident
    repeat (first | rw [dite_eq_left rfl] at $h:ident | rw [dite_eq_right (by decide)] at $h:ident)
    ns_reduce_opt at $h:ident))

macro "ns_p_step_str" h:ident : tactic =>
  `(tactic| (
    ns_reduce_perceus at $h:ident
    repeat (first | rw [dite_eq_left rfl] at $h:ident | rw [dite_eq_right (by decide)] at $h:ident)
    ns_reduce_perceus at $h:ident))

/-! ## 3. Shared Meta Engine -/

section MetaEngine
open Lean Meta Elab Tactic

private inductive NsReduceMode | opt | optNat | perceus

private meta def nsWhnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

private meta def nsUnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let some ci := (← getEnv).find? nm | return none
  let some val := ci.value? | return none
  return some ((val.instantiateLevelParams ci.levelParams fn.constLevels!).betaRev e.getAppRevArgs)

private meta partial def nsReduceStep (mode : NsReduceMode) (e : Lean.Expr) :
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
    let hasCtor ← e.getAppArgs.anyM fun a => do
      let a' ← nsWhnf a
      if a'.isAppOf ``Option.none || a'.isAppOf ``Option.some || a'.isAppOf ``List.nil ||
          a'.isAppOf ``List.cons || a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false then
        return true
      match mode with
      | .opt => return false
      | .optNat => return a'.isAppOf ``Nat.zero || a'.isAppOf ``Nat.succ
      | .perceus =>
        return a'.isAppOf ``Except.ok || a'.isAppOf ``Except.error || a'.isAppOf ``LcVal.fap ||
          a'.isAppOf ``LcArg.var || a'.isAppOf ``LcArg.erased || a'.isAppOf ``Prod.mk ||
          a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.owned ||
          a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.borrowed ||
          a'.isAppOf `LeanQbe.T.LeanLCNF.Sem.PrimRetKind.persistent
    if hasCtor then if let some u ← nsUnfoldHead? e then return ← nsWhnf u
  return e

private meta partial def nsReduceExpr (mode : NsReduceMode) (e : Lean.Expr) :
    MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:24] do
    let next ← Meta.transform cur (post := fun sub => return .done (← nsReduceStep mode sub))
    if next == cur then return cur
    cur := next
  return cur

private meta def nsReduceTactic (mode : NsReduceMode) (loc : Option Lean.Syntax) :
    TacticM Unit := do
  let mut gCur ← getMainGoal
  let (ids, doGoal) ← match loc.map expandLocation with
    | none => pure (#[], true)
    | some (.targets hyps type) => gCur.withContext do
      let fvs ← hyps.filterMapM fun h =>
        return (← getLCtx).findFromUserName? h.getId |>.map (·.fvarId)
      pure (fvs, type)
    | some .wildcard => gCur.withContext do
      let mut out := #[]
      for ld in ← getLCtx do if !ld.isImplementationDetail then out := out.push ld.fvarId
      pure (out, true)
  for fv in ids do
    gCur ← gCur.withContext do
      let ld ← fv.getDecl
      let ty ← instantiateMVars ld.type
      let ty' ← nsReduceExpr mode ty
      if ty' == ty then return gCur
      let (_, g2) ← (← gCur.assert ld.userName ty' (mkFVar fv)).intro1P
      g2.tryClear fv
  if doGoal then
    gCur ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let tgt' ← nsReduceExpr mode tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

private meta def nsUnfoldLhsTactic (hName : Lean.Name) : TacticM Unit := do
  let g ← getMainGoal
  let g' ← g.withContext do
    let some ld := (← getLCtx).findFromUserName? hName | throwError "unknown hyp {hName}"
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | throwError "expected Eq"
    let some lhs' ← nsUnfoldHead? lhs | return g
    let (_, g2) ← (← g.assert ld.userName (← mkEq (← nsWhnf lhs') rhs) (mkFVar ld.fvarId)).intro1P
    g2.tryClear ld.fvarId
  replaceMainGoal [g']

private meta def nsTryM {m : Type → Type} {s e : Type} [Monad m] [MonadBacktrack s m]
    [MonadExcept e m] (act : m Bool) : m Bool := do
  let st ← saveState
  try if ← act then return true catch _ => pure ()
  restoreState st; return false

private meta def nsHasAnyVar (e : Lean.Expr) (fvs : Array FVarId) : Bool :=
  !fvs.isEmpty && (e.find? fun | .fvar fv => fvs.contains fv | _ => false).isSome

private meta def nsIsPostApp (e : Lean.Expr) (k : FVarId) : Bool :=
  e.getAppFn.isFVar && e.getAppFn.fvarId! == k

private meta def nsTrySubstEq (hv : FVarId) (g : MVarId) : MetaM MVarId := g.withContext do
  if (← whnfR (← inferType (mkFVar hv))).eq?.isSome then
    try return (← substCore g hv (symm := false)).2
    catch _ => try return (← substCore g hv (symm := true)).2 catch _ => return g
  return g

private meta def nsTryExact (e : Lean.Expr) (g : MVarId) : MetaM Bool :=
  g.withContext <| nsTryM do
    if ← isDefEq (← inferType e) (← instantiateMVars (← g.getType)) then g.assign e; return true
    return false

private meta def nsTryExactSymm (e : Lean.Expr) (g : MVarId) : MetaM Bool := do
  if ← nsTryExact e g then return true
  nsTryM do nsTryExact (← mkAppM ``Eq.symm #[e]) g

private meta def nsPropHyps : MetaM (List LocalDecl) := do
  let mut out := []
  for ld in ← getLCtx do
    if !ld.isImplementationDetail then if ← Meta.isProp ld.type then out := ld :: out
  return out

private meta def nsAssignOrRefl (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.isAssigned then return true
  let tgt ← instantiateMVars (← g.getType)
  if !(← Meta.isProp tgt) then return false
  for ld in ← getLCtx do
    if !ld.isImplementationDetail then
      if ← nsTryM (do if ← isDefEq ld.type tgt then g.assign ld.toExpr; return true else pure false)
      then return true
  if tgt.isEq then
    return ← nsTryM do
      if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then g.assign (← mkEqRefl tgt.appArg!); pure true
      else pure false
  return false

private meta def nsResolveSuffix? (fn : Lean.Name) (suffix : String) (lowerFirst : Bool)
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

private meta def nsApplyHelperWithHv (lem : Lean.Name) (g : MVarId) :
    MetaM (List MVarId × List MVarId) := do
  let (hv, g') ← g.intro1
  let gs ← g'.withContext (withReducible (g'.apply (mkConst lem)))
  for sub in gs.reverse do
    if !(← sub.isAssigned) then
      sub.withContext do
        if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
          sub.assign (mkFVar hv)
  return (gs, ← gs.filterM fun sub => return !(← sub.isAssigned))

private meta structure NsImpHooks where
  tacticName : Lean.Name
  trackedL : Array FVarId
  trackedR : Array FVarId
  monoMode : Bool := false
  genWithEq : Bool := false
  onPostLeaf : Lean.Expr → Lean.Expr → MVarId → TermElabM Bool
  onHDecN? : Option (MVarId → TermElabM (Option (List MVarId))) := none
  onHelperCall : Lean.Name → Lean.Expr → MVarId → TermElabM (Option (List MVarId))

private meta def nsStepImp (hk : NsImpHooks) (topWp : Lean.Name) (depth : Nat) (g : MVarId) :
    TermElabM (List (Lean.Name × Nat × MVarId)) := do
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
    if lhs.isAppOfArity ``And 2 && rhs.isAppOfArity ``And 2 then
      if !hk.monoMode then
        let (l1, r1) := (lhs.appFn!.appArg!, rhs.appFn!.appArg!)
        if !nsHasAnyVar l1 hk.trackedL && !nsHasAnyVar r1 hk.trackedR then
          if ← (if l1 == r1 then pure true else withReducible (isDefEq l1 r1)) then
            let [gR] ← withReducible (g.apply (mkConst ``and_rt_imp))
              | throwTacticEx hk.tacticName g m!"unexpected and_rt_imp subgoals"
            return wrap [(← gR.intro1).2]
      return wrap (← withReducible (g.apply (mkConst ``And.imp)))
    if lhs.isAppOfArity ``Or 2 && rhs.isAppOfArity ``Or 2 then
      return wrap (← withReducible (g.apply (mkConst ``Or.imp)))
    if lhs.isAppOfArity ``Exists 2 && rhs.isAppOfArity ``Exists 2 then
      let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Exists.imp))
      return wrap (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
    if (lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5) ||
        (lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5) then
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
        g.assign (mkAppN (mkConst lem)
          #[cL, lhs.getArg! 2, rhs.getArg! 2, p1, p2, q1, q2, mT, mF])
        pure [mT.mvarId!, mF.mvarId!]
      else withReducible (g.apply (mkConst lem))
      return wrap (← rawGs.mapM fun g' => do
        let (hv, g'') ← g'.intro1
        if isDep || hk.monoMode then nsTrySubstEq hv g'' else pure g'')
    if lhs.getAppNumArgs > 5 && lhs.getAppFn.isConstOf ``ite &&
        rhs.getAppNumArgs > 5 && rhs.getAppFn.isConstOf ``ite then
      let gs ← withReducible (g.apply (mkConst ``ite_post_rt_imp))
      return wrap (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
    if !hk.monoMode then
      for (nm, imp) in
          [(``Eq.ndrec_symm, ``eq_ndrec_symm_rt_imp), (``Eq.ndrec, ``eq_ndrec_rt_imp)] do
        if lhs.isAppOfArity nm 6 && rhs.isAppOfArity nm 6 then
          return wrap (← withReducible (g.apply (← mkConstWithFreshMVarLevels imp)))
    if lhs.isForall && rhs.isForall then
      if ← withReducible (isDefEq lhs.bindingDomain! rhs.bindingDomain!) then
        let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``forall_rt_imp))
        return wrap (← gs.mapM fun g' => Prod.snd <$> g'.intro1)
    if let (some fnL, some fnR) := (lhs.getAppFn.constName?, rhs.getAppFn.constName?) then
      if fnL == fnR then
        let env ← getEnv
        if hk.monoMode then
          let mut unfMono := fnL.toString.contains "_sparseCasesOn" ||
            fnL == ``Eq.ndrec_symm || fnL == ``Eq.ndrec
          if let (some maL, some maR) := (← matchMatcherApp? lhs, ← matchMatcherApp? rhs) then
            if maL.matcherName == maR.matcherName && !isCasesOnRecursor env maL.matcherName then
              unfMono := true
          if unfMono then
            if let (some l', some r') := (← nsUnfoldHead? lhs, ← nsUnfoldHead? rhs) then
              return wrap [← g.replaceTargetDefEq (Lean.mkForall `_ .default l' r')]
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
            return wrap ((← gCur.cases fv).toList.map (·.mvarId))
        if fnL != topWp then
          if let some subs ← hk.onHelperCall fnL lhs g then return wrap subs
        if !hk.monoMode || fnL == topWp then
          let unf? ← match ← nsUnfoldHead? lhs, ← nsUnfoldHead? rhs with
            | some l', some r' => pure (some (l', r'))
            | _, _ => match ← unfoldDefinition? lhs, ← unfoldDefinition? rhs with
              | some l', some r' => pure (some (l', r'))
              | _, _ => pure none
          if let some (l', r') := unf? then
            let gUnf ← g.replaceTargetDefEq (Lean.mkForall `_ .default l' r')
            return [(.anonymous, depth + 1, gUnf)]
    throwTacticEx hk.tacticName g m!"unhandled goal:\n{lhs}\n⊢\n{rhs}"

private meta def nsWalkImp (hk : NsImpHooks) (topWp : Lean.Name) (g0 : MVarId) :
    TermElabM Unit := do
  let mut wl : List (Lean.Name × Nat × MVarId) := [(topWp, 0, g0)]
  while !wl.isEmpty do
    if let (curTop, curDepth, curG) :: rest := wl then
      wl := (← nsStepImp hk curTop curDepth curG) ++ rest

private meta def nsRunPostWalk (preferHwp : Bool)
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

private meta def nsPostConjLeaf (tac : Lean.Name) (kFVar : FVarId)
    (solveLeaf : MVarId → TermElabM Unit) (lhs rhs : Lean.Expr) (g : MVarId) :
    TermElabM Bool := do
  if !(nsIsPostApp lhs kFVar && rhs.isAppOfArity ``And 2) then return false
  if !(← withReducible (isDefEq lhs rhs.appArg!)) then return false
  let (hk, g') ← g.intro1
  let [lG, kG] ← withReducible (g'.apply (mkConst ``And.intro))
    | throwTacticEx tac g m!"unexpected And.intro subgoals"
  kG.assign (mkFVar hk); solveLeaf lG; return true

private meta def nsHPrimMonoTactic : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let req (nm : Lean.Name) : MetaM FVarId :=
      lctx.findFromUserName? nm |>.map (·.fvarId) |>.getDM (throwError "missing {nm}")
    let (k1, k2, hK, h) := (← req `K₁, ← req `K₂, ← req `hK, ← req `h)
    let optFv (nm : Lean.Name) := (lctx.findFromUserName? nm).map LocalDecl.fvarId
    let (x1?, x2?, hX?) := (optFv `X₁, optFv `X₂, optFv `hX)
    let applyHyp (hHyp : FVarId) (gCur : MVarId) : MetaM Bool := do
      let (hv, g') ← gCur.intro1
      g'.withContext <| nsTryM do
        let [sub] ← withReducible (g'.apply (mkFVar hHyp)) | return false
        sub.withContext do
          if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
            sub.assign (mkFVar hv); return true
          return false
    let (_, gRev) ← g.revert #[h]
    let topWp := (← gRev.getType).bindingDomain!.getAppFn.constName?.getD .anonymous
    nsWalkImp {
      tacticName := `ns_hprim_mono, monoMode := true
      trackedL := #[k1] ++ x1?.toArray, trackedR := #[k2] ++ x2?.toArray
      onPostLeaf := fun lhs rhs gCur => do
        if nsIsPostApp lhs k1 && nsIsPostApp rhs k2 then if ← applyHyp hK gCur then return true
        if let (some x1, some x2, some hx) := (x1?, x2?, hX?) then
          if nsIsPostApp lhs x1 && nsIsPostApp rhs x2 then if ← applyHyp hx gCur then return true
        return false
      onHelperCall := fun fnL _ gCur => do
        let some nm ← nsResolveSuffix? fnL "_mono" false | return none
        return some (← nsApplyHelperWithHv nm gCur).2
    } topWp gRev

private meta def nsSolveRetWidth (arr64 natSlow : Lean.Name) (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.isEq then
      if ← nsTryM (do
          if ← isDefEq tgt.appFn!.appArg! tgt.appArg! then
            g.assign (← mkEqRefl tgt.appArg!); return true
          return false) then return true
    let hyps ← nsPropHyps
    let eqHyps ← hyps.filterM fun ld => return (← instantiateMVars ld.type).isEq
    for ld in hyps do
      if ← nsTryExactSymm ld.toExpr g then return true
      if tgt.isEq then
        let (lhs, rhs) := (tgt.appFn!.appArg!, tgt.appArg!)
        for (a, b) in [(lhs, rhs), (rhs, lhs)] do
          if ← nsTryM (do
              if !(← isDefEq ld.type (← mkEq (← mkAppM ``BEq.beq #[a, b]) (mkConst ``Bool.true)))
              then return false
              let p0 ← mkAppOptM ``Nat.eq_of_beq_eq_true #[some a, some b, some ld.toExpr]
              nsTryExactSymm p0 g) then return true
      if ← nsTryM (do nsTryExactSymm (← mkAppM arr64 #[ld.toExpr]) g) then return true
    for ld in eqHyps do
      for ld2 in eqHyps do
        if ← nsTryM (do nsTryExactSymm (← mkAppM natSlow #[ld.toExpr, ld2.toExpr]) g) then
          return true
    return false

private meta def nsRetTyTactic (lems : Array Lean.Name) : TacticM Unit := do
  let #[arr64, natSlow, natFast, uintPure, bitsEq, fstI64, fstToW, beqOfEq] := lems
    | throwError "ns_ret_ty_with: expected 8 lemmas"
  let solveLeaf (g : MVarId) : TermElabM Unit := do
    if ← nsSolveRetWidth arr64 natSlow g then return
    g.withContext do
      let hyps ← nsPropHyps
      let eqHyps ← hyps.filterM fun ld => return (← instantiateMVars ld.type).isEq
      for ld in eqHyps do
        for ld2 in eqHyps do
          if ← nsTryM (do nsTryExact (← mkAppM uintPure #[ld.toExpr, ld2.toExpr]) g) then return
      if ← nsTryM (do
          let [wG] ← g.apply (mkConst bitsEq) | return false
          nsSolveRetWidth arr64 natSlow wG) then return
      for ld1 in hyps do
        for lem in [fstI64, fstToW] do
          if ← nsTryM (do
              let [g1, g2] ← g.apply (mkConst lem) | return false
              if ← nsTryExact ld1.toExpr g1 then nsSolveRetWidth arr64 natSlow g2 else pure false)
          then return
      for ldHp in eqHyps do
        for ldInfo in eqHyps do
          for ldFast in eqHyps do
            if ← nsTryM (do
                let hrw ← mkAppM natSlow #[ldHp.toExpr, ldInfo.toExpr]
                let hw1 ← mkAppM natFast #[ldInfo.toExpr, ldFast.toExpr]
                let prf ← mkAppM ``Eq.trans #[hw1, ← mkAppM ``congrArg #[mkConst ``Ty.bits, hrw]]
                nsTryExact prf g) then return
      throwTacticEx `ns_ret_ty g m!"leaf failed:\n{← instantiateMVars (← g.getType)}"
  let solvePhase1Sub (g : MVarId) : MetaM Bool := do
    if ← nsSolveRetWidth arr64 natSlow g then return true
    g.withContext do
      for ld in ← nsPropHyps do
        if ← nsTryExact ld.toExpr g then return true
        if ← nsTryM (do nsTryExact (← mkAppM beqOfEq #[← mkAppM arr64 #[ld.toExpr]]) g) then
          return true
      return false
  nsRunPostWalk true fun kFVar => {
    tacticName := `ns_ret_ty, trackedL := #[kFVar], trackedR := #[kFVar], genWithEq := true
    onPostLeaf := nsPostConjLeaf `ns_ret_ty kFVar solveLeaf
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
      let ok ← nsTryM do
        let (gs, rem) ← nsApplyHelperWithHv rtName gCur
        for r in rem do
          if !(← r.withContext (Meta.isProp (← instantiateMVars (← r.getType)))) then return false
          if !(← solvePhase1Sub r) then return false
        gs.allM (·.isAssigned)
      return if ok then some [] else none
  }

private meta def nsTryApplyClose (lem : Lean.Name) (g : MVarId)
    (extra : MVarId → TermElabM Bool) : TermElabM Bool :=
  nsTryM do
    let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
    for sub in gs.reverse do
      if !(← sub.isAssigned) then
        if ← sub.withContext (Meta.isProp (← instantiateMVars (← sub.getType))) then
          if !(← extra sub) then return false
    gs.allM (·.isAssigned)

private meta def nsGlobalsPresTactic (hdecLems subLems leafLems : Array Lean.Name) :
    TacticM Unit := do
  let solveSubExtra (sub : MVarId) : TermElabM Bool := do
    if ← nsAssignOrRefl sub then return true
    sub.withContext do
      let tgt ← instantiateMVars (← sub.getType)
      for ld in ← getLCtx do
        if !ld.isImplementationDetail then
          for lem in subLems do
            if ← nsTryM (do nsTryExact (← mkAppM lem #[ld.toExpr]) sub) then return true
      if tgt.isEq then
        for ld in ← getLCtx do
          if !ld.isImplementationDetail then
            if (← instantiateMVars ld.type).isEq then
              if ← nsTryM (do
                  let rem ← Lean.Elab.Tactic.run sub do
                    let stx := mkIdent ld.userName
                    evalTactic (← `(tactic| try rw [$stx:ident]; simp [mkArrObj]))
                  return rem.isEmpty) then return true
      return false
  let solveLeaf (gpG : MVarId) : TermElabM Unit := do
    for lem in leafLems do if ← nsTryApplyClose lem gpG solveSubExtra then return
    throwTacticEx `ns_globals_pres gpG m!"leaf failed:\n{← gpG.getType}"
  nsRunPostWalk false fun kFVar => {
    tacticName := `ns_globals_pres, trackedL := #[kFVar], trackedR := #[kFVar]
    onPostLeaf := nsPostConjLeaf `ns_globals_pres kFVar solveLeaf
    onHDecN? := some fun gCur => do
      let ok ← nsTryM do
        let (hdec, g') ← gCur.intro1
        g'.withContext do
          for lem in hdecLems do if ← nsTryApplyClose lem g' solveSubExtra then return true
          if hdecLems.size >= 2 then
            for ld in ← getLCtx do
              if !ld.isImplementationDetail then
                for ld2 in ← getLCtx do
                  if !ld2.isImplementationDetail then
                    if ← nsTryM (do
                        nsTryExact (← mkAppM hdecLems[1]! #[ld.toExpr, ld2.toExpr, mkFVar hdec]) g')
                    then return true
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
