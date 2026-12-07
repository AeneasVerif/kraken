module

public import LeanQbe.T.LeanLCNF.Sem.HPrimCore
meta import Lean.Elab.Tactic

/-!
# Tier-H Built-in Primitive Monotonicity & Fast-Path Lemmas (`HPrim`)

Re-exports `LeanQbe.T.LeanLCNF.Sem.HPrimCore` and provides `HPrim.wp_mono` and
`HNatPrimWp_add_fast`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

section HPrimMonoTactic

open Lean Meta Elab Tactic

private theorem ite_post_mono_imp {c : Bool} {F₁ F₂ G₁ G₂ : Word → HState → Prop}
    {r : Word} {σ : HState}
    (hT : c = true → F₁ r σ → F₂ r σ) (hF : c = false → G₁ r σ → G₂ r σ)
    (h : (if c then F₁ else G₁) r σ) : (if c then F₂ else G₂) r σ := by
  cases hc : c <;> simp only [hc] at h ⊢
  · exact hF hc h
  · exact hT hc h

private theorem forall_mono_imp {α : Sort _} {P₁ P₂ : α → Prop}
    (h : ∀ x, P₁ x → P₂ x) : (∀ x, P₁ x) → (∀ x, P₂ x) :=
  fun f x => h x (f x)

private meta def hasPostFn (e : Lean.Expr) (k : FVarId) (x? : Option FVarId) : Bool :=
  e.find? (fun sub =>
    match sub with
    | .fvar fv => fv == k || x? == some fv
    | _ => false) |>.isSome

private meta def isPostApp (e : Lean.Expr) (fvarId : FVarId) : Bool :=
  e.getAppFn.isFVar && e.getAppFn.fvarId! == fvarId

private meta def isAppliedIte (e : Lean.Expr) : Bool :=
  e.getAppNumArgs > 5 && e.getAppFn.isConstOf ``ite

private meta def whnfZetaBeta (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := false, proj := .no })
    (whnfCore e)

private meta def applyPostHyp (hHyp : FVarId) (g : MVarId) : MetaM Bool := do
  let (hv, g') ← g.intro1
  g'.withContext do
    try
      let gs ← withReducible (g'.apply (mkFVar hHyp))
      match gs with
      | [sub] =>
        sub.withContext do
          if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
            sub.assign (mkFVar hv)
            return true
          else
            return false
      | _ => return false
    catch _ => return false

private meta def resolveMonoLemma? (fn : Lean.Name) : MetaM (Option Lean.Name) := do
  let env ← getEnv
  let monoName := fn.appendAfter "_mono"
  let privName := mkPrivateName env monoName
  if env.contains privName then return some privName
  if env.contains monoName then return some monoName
  return none

private meta partial def solveMonoGoal (k1 k2 : FVarId) (hK : FVarId)
    (x1? x2? hX? : Option FVarId) (topWp : Lean.Name) (depth : Nat) (g : MVarId) : MetaM Unit := do
  if depth > 48 then
    throwTacticEx `hprim_mono g m!"depth exceeded at:\n{← g.getType}"
  let recLoop := solveMonoGoal k1 k2 hK x1? x2? hX? topWp (depth + 1)
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    match tgt with
    | .forallE _ dom body _ =>
      if body.hasLooseBVars then
        let (_, g') ← g.intro1
        recLoop g'
      else
        let lhs ← whnfZetaBeta dom
        let rhs ← whnfZetaBeta body
        let tgtNorm := Lean.mkForall `_ .default lhs rhs
        let g ← if tgtNorm == tgt then pure g else g.replaceTargetDefEq tgtNorm
        if lhs.isConstOf ``False then
          let (hv, g') ← g.intro1
          g'.withContext do
            g'.assign (← mkAppOptM ``False.elim #[some rhs, some (mkFVar hv)])
          return
        if !hasPostFn lhs k1 x1? && !hasPostFn rhs k2 x2? then
          if lhs == rhs || (← withReducible (isDefEq lhs rhs)) then
            let (hv, g') ← g.intro1
            g'.assign (mkFVar hv)
            return
        if isPostApp lhs k1 && isPostApp rhs k2 then
          if ← applyPostHyp hK g then return
        if let (some x1, some x2, some hx) := (x1?, x2?, hX?) then
          if isPostApp lhs x1 && isPostApp rhs x2 then
            if ← applyPostHyp hx g then return
        if lhs.isAppOfArity ``And 2 && rhs.isAppOfArity ``And 2 then
          let gs ← withReducible (g.apply (mkConst ``And.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Or 2 && rhs.isAppOfArity ``Or 2 then
          let gs ← withReducible (g.apply (mkConst ``Or.imp))
          gs.forM recLoop
          return
        if lhs.isAppOfArity ``Exists 2 && rhs.isAppOfArity ``Exists 2 then
          let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``Exists.imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if (lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5) ||
           (lhs.isAppOfArity ``dite 5 && rhs.isAppOfArity ``dite 5) then
          if let some splitGs ← splitTarget? g then
            splitGs.forM recLoop
            return
        if isAppliedIte lhs && isAppliedIte rhs then
          let gs ← withReducible (g.apply (mkConst ``ite_post_mono_imp))
          gs.forM fun g' => do
            let (_, g'') ← g'.intro1
            recLoop g''
          return
        if lhs.isForall && rhs.isForall then
          if ← withReducible (isDefEq lhs.bindingDomain! rhs.bindingDomain!) then
            let gs ← withReducible (g.apply (← mkConstWithFreshMVarLevels ``forall_mono_imp))
            gs.forM fun g' => do
              let (_, g'') ← g'.intro1
              recLoop g''
            return
        if let (some maL, some maR) := (← matchMatcherApp? lhs, ← matchMatcherApp? rhs) then
          if maL.matcherName == maR.matcherName then
            let mut gCur := g
            for d in maL.discrs do
              let d' ← instantiateMVars d
              if !d'.isFVar then
                let (_, gNext) ← gCur.generalize #[{ expr := d' }]
                gCur := gNext
            if let some splitGs ← splitTarget? gCur then
              splitGs.forM recLoop
              return
        if let some fn := lhs.getAppFn.constName? then
          if rhs.getAppFn.isConstOf fn then
            if fn != topWp then
              if let some monoName ← resolveMonoLemma? fn then
                let (hv, g') ← g.intro1
                let gs ← g'.withContext (withReducible (g'.apply (mkConst monoName)))
                for sub in gs.reverse do
                  if !(← sub.isAssigned) then
                    sub.withContext do
                      if ← withReducible (isDefEq (← sub.getType) (← inferType (mkFVar hv))) then
                        sub.assign (mkFVar hv)
                let rem ← gs.filterM (fun sub => return !(← sub.isAssigned))
                rem.forM recLoop
                return
            else if let (some lhs', some rhs') :=
                (← unfoldDefinition? lhs, ← unfoldDefinition? rhs) then
              let gUnf ← g.replaceTargetDefEq (Lean.mkForall `_ .default lhs' rhs')
              solveMonoGoal k1 k2 hK x1? x2? hX? .anonymous (depth + 1) gUnf
              return
        throwTacticEx `hprim_mono g m!"unhandled monotonicity goal:\n{lhs}\n⊢\n{rhs}"
    | _ =>
      throwTacticEx `hprim_mono g m!"expected implication target, got:\n{tgt}"

syntax "hprim_mono" : tactic

elab_rules : tactic
  | `(tactic| hprim_mono) => do
    let g ← getMainGoal
    g.withContext do
      let lctx ← getLCtx
      let k1 ← lctx.findFromUserName? `K₁ |>.map (·.fvarId) |>.getDM
        (throwError "hprim_mono: missing K₁")
      let k2 ← lctx.findFromUserName? `K₂ |>.map (·.fvarId) |>.getDM
        (throwError "hprim_mono: missing K₂")
      let hK ← lctx.findFromUserName? `hK |>.map (·.fvarId) |>.getDM
        (throwError "hprim_mono: missing hK")
      let x1? := (lctx.findFromUserName? `X₁).map (·.fvarId)
      let x2? := (lctx.findFromUserName? `X₂).map (·.fvarId)
      let hX? := (lctx.findFromUserName? `hX).map (·.fvarId)
      let h ← lctx.findFromUserName? `h |>.map (·.fvarId) |>.getDM
        (throwError "hprim_mono: missing h")
      let (_, gRev) ← g.revert #[h]
      let tgt ← gRev.getType
      let lhs := tgt.bindingDomain!
      let topWp := lhs.getAppFn.constName?.getD .anonymous
      solveMonoGoal k1 k2 hK x1? x2? hX? topWp 0 gRev

end HPrimMonoTactic

public section

/-! ## 3. Primitive Monotonicity & Fast-Path Lemmas -/

private theorem HNatArithSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatArithSlowWp rt op a b resW K₁ σ) : HNatArithSlowWp rt op a b resW K₂ σ := by
  hprim_mono

private theorem HNatBitsSlowWp_mono {rt : BitVec 64} {op : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HNatBitsSlowWp rt op a b resW K₁ σ) : HNatBitsSlowWp rt op a b resW K₂ σ := by
  hprim_mono

private theorem HNatReprFastWp_mono {n : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HNatReprFastWp n K₁ X₁ σ) : HNatReprFastWp n K₂ X₂ σ := by
  hprim_mono

private theorem HNatPrimWp_mono {rt : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ)
    {op : String} {as : List Word} {σ : HState}
    (h : HNatPrimWp rt op as K₁ X₁ σ) : HNatPrimWp rt op as K₂ X₂ σ := by
  hprim_mono

private theorem HUintOfNatWp_mono {rt : BitVec 64} {w : Nat} {wa : Word} {decAfter : Bool}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintOfNatWp rt w wa decAfter K₁ σ) : HUintOfNatWp rt w wa decAfter K₂ σ := by
  hprim_mono

private theorem HUintPrimWp_mono {rt : BitVec 64} {w : Nat} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HUintPrimWp rt w op as K₁ σ) : HUintPrimWp rt w op as K₂ σ := by
  hprim_mono

private theorem HStringAppendWp_mono {s1 s2 : BitVec 64} {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringAppendWp s1 s2 K₁ X₁ σ) : HStringAppendWp s1 s2 K₂ X₂ σ := by
  hprim_mono

private theorem HStringPrimWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimWp parts as K₁ X₁ σ) : HStringPrimWp parts as K₂ X₂ σ := by
  hprim_mono

private theorem HArraySetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArraySetWp arr idx v K₁ σ) : HArraySetWp arr idx v K₂ σ := by
  hprim_mono

private theorem HArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimWp op as K₁ X₁ σ) : HArrayPrimWp op as K₂ X₂ σ := by
  hprim_mono

private theorem HByteArrayPrimWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimWp op as K₁ X₁ σ) : HByteArrayPrimWp op as K₂ X₂ σ := by
  hprim_mono

private theorem HCharPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HCharPrimWp rt op as K₁ σ) : HCharPrimWp rt op as K₂ σ := by
  hprim_mono

private theorem HIntConvWp_mono {rt : BitVec 64} {code : Nat} {a : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntConvWp rt code a resW K₁ σ) : HIntConvWp rt code a resW K₂ σ := by
  hprim_mono

private theorem HIntAddSubCmpWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntAddSubCmpWp rt code a b resW K₁ σ) : HIntAddSubCmpWp rt code a b resW K₂ σ := by
  hprim_mono

private theorem HIntMulDivWp_mono {rt : BitVec 64} {code : Nat} {a b : BitVec 64} {resW : Nat}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntMulDivWp rt code a b resW K₁ σ) : HIntMulDivWp rt code a b resW K₂ σ := by
  hprim_mono

private theorem HInt64PrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HInt64PrimWp rt op as K₁ σ) : HInt64PrimWp rt op as K₂ σ := by
  hprim_mono

private theorem HIntPrimWp_mono {rt : BitVec 64} {op : String} {as : List Word}
    {K₁ K₂ : HPost} (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HIntPrimWp rt op as K₁ σ) : HIntPrimWp rt op as K₂ σ := by
  hprim_mono

private theorem HArrayUsetWp_mono {arr idx v : BitVec 64} {K₁ K₂ : HPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) {σ : HState}
    (h : HArrayUsetWp arr idx v K₁ σ) : HArrayUsetWp arr idx v K₂ σ := by
  hprim_mono

private theorem HArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HArrayPrimExtWp op as K₁ X₁ σ) : HArrayPrimExtWp op as K₂ X₂ σ := by
  hprim_mono

private theorem HByteArrayPrimExtWp_mono {op : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HByteArrayPrimExtWp op as K₁ X₁ σ) : HByteArrayPrimExtWp op as K₂ X₂ σ := by
  hprim_mono

private theorem HStringPrimExtWp_mono {parts : List String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HStringPrimExtWp parts as K₁ X₁ σ) : HStringPrimExtWp parts as K₂ X₂ σ := by
  hprim_mono

theorem HPrim.wp_mono {rt : BitVec 64} {name : String} {as : List Word}
    {K₁ K₂ : HPost} {X₁ X₂ : HXPost}
    (hK : ∀ r σ, K₁ r σ → K₂ r σ) (hX : ∀ c σ, X₁ c σ → X₂ c σ) {σ : HState}
    (h : HPrim.wp rt name as K₁ X₁ σ) : HPrim.wp rt name as K₂ X₂ σ := by
  hprim_mono

/-- Fast-path helper for `Nat.add` on small tagged scalars (no overflow). -/
theorem HNatPrimWp_add_fast {rt : BitVec 64} {a b : BitVec 64} {K : HPost} {X : HXPost}
    {σ : HState}
    (ha : (a &&& 1#64) ≠ 0#64) (hb : (b &&& 1#64) ≠ 0#64)
    (hnoovf : ¬(((a - 1#64) + b) < b))
    (hK : K (Word.i64 ((a - 1#64) + b)) σ) :
    HNatPrimWp rt "add" [Word.i64 a, Word.i64 b] K X σ := by
  have hbit0 : ∀ x : BitVec 64, (x &&& 1#64) ≠ 0#64 → x[0] = true := by
    intro x hx
    cases h0 : x[0]
    · exfalso; apply hx; apply BitVec.eq_of_getElem_eq; intro i hi
      cases i with | zero => simp [h0] | succ _ => simp
    · rfl
  have hne : ((a &&& b) &&& 1#64) ≠ 0#64 := by
    intro heq
    have h0 := congrArg (fun x : BitVec 64 => x[0]) heq
    simp [hbit0 a ha, hbit0 b hb] at h0
  have hfast : natBinFast? "add" a b = some (Word.i64 ((a - 1#64) + b)) := by
    simp [natBinFast?, hne, hnoovf]
  simpa [HNatPrimWp, natBinSlowInfo?, Word.i64, Word.toBV64?, hfast] using hK

end

end LeanQbe.T.LeanLCNF.Sem
