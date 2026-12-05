/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.InlineLemmas
import LeanQbe.T.OptLemmas

/-!
# Operational Determinism Across `Module.inlinePlan` and Left-Prefix Embeddings (`Det.InlineDet`)

Generic module-composition bridges shared by Bitblast (`kbMod`) and Vibesat (`vibesatHostInlMod`):
- `Module.inlinePlan_opsDet`: `Module.inlinePlan` preserves `Module.opsDet = true` on `Wf` modules.
- `interpFn_inlinePlan_eq_detOutcome`: executing a function inside `M.inlinePlan plan` yields the
  exact `detOutcome M fn args m` whenever `ModuleOk Γ M`, `M.externs = []`, `M.opsDet = true`.
- `interpFn_append_left`: embeddings `{ fns := M₁.fns ++ fs₂, externs := [], exits := [] }`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open LeanQbe.T.NvKit

private theorem bool_and_left_det {a b d : Bool} (h : (a && b) = true) (hd : b = true → d = true) :
    (a && d) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨h.1, hd h.2⟩

private theorem bool_and_both_det {a b c d : Bool} (h : (a && b) = true)
    (hc : a = true → c = true) (hd : b = true → d = true) : (c && d) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨hc h.1, hd h.2⟩

private theorem blocks_opsDet_get {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.opsDet = true → ∀ {ts} (i : Member ts sig), (bs.get i (Tup.units ts)).opsDet = true
  | _, .cons _ _, h, _, .here => by
    dsimp only [Blocks.opsDet] at h; exact ((Bool.and_eq_true _ _).mp h).1
  | _, .cons _ bs, h, _, .there i => by
    dsimp only [Blocks.opsDet] at h; exact blocks_opsDet_get bs ((Bool.and_eq_true _ _).mp h).2 i

private theorem blocks_opsDet_of_get {rs : List Ty} :
    {sig : List (List Ty)} → {bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig} →
    (∀ {ts} (i : Member ts sig), (bs.get i (Tup.units ts)).opsDet = true) →
    bs.opsDet = true
  | _, .nil, _ => rfl
  | _, .cons _ _, h => by
    dsimp only [Blocks.opsDet]; rw [Bool.and_eq_true]
    exact ⟨h .here, blocks_opsDet_of_get fun i => h (.there i)⟩

private theorem spliceRet_opsDet {calleeRs callerRs : List Ty} (j₁ : Unit)
    {G : Ctx (Arg (fun _ => Unit)) (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ : Expr (Arg (fun _ => Unit)) (fun _ => Unit) calleeRs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) calleeRs}
    (hwf : Wf G D e₁ e₂) :
    e₂.opsDet = true → (spliceRet (callerRs := callerRs) j₁ e₁).opsDet = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro h; cases hop
    dsimp only [spliceRet, flattenOp, Expr.opsDet] at h ⊢
    exact bool_and_left_det h (ih _ _)
  | load _ _ _ ih =>
    intro h; dsimp only [spliceRet, Expr.opsDet] at h ⊢
    exact ih _ _ h
  | store _ _ _ ih =>
    intro h; dsimp only [spliceRet, Expr.opsDet] at h ⊢
    exact ih h
  | call _ _ _ ih =>
    intro h; dsimp only [spliceRet, Expr.opsDet] at h ⊢
    exact ih _ _ h
  | jnz _ _ _ iht ihe =>
    intro h; dsimp only [spliceRet, Expr.opsDet] at h ⊢
    exact bool_and_both_det h iht ihe
  | jump _ _ | ret _ | exit _ _ | hlt =>
    intro _; rfl
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro h; dsimp only [spliceRet, Expr.opsDet] at h ⊢
    refine bool_and_both_det h (fun hb => ?_) (ihk (Tup.units sig) (Tup.units sig))
    exact blocks_opsDet_of_get fun {ts} i => by
      rw [spliceRetB_get]
      exact ihb (Tup.units sig) (Tup.units sig) i (toArgTup (Tup.units ts)) (Tup.units ts)
        (blocks_opsDet_get (b₂ (Tup.units sig)) hb i)

private theorem inlineExpr_opsDet {cands : List Fn}
    (hcands : ∀ fn ∈ cands, fn.Wf ∧ fn.opsDet = true) {rs : List Ty}
    {G : Ctx (fun _ => Unit) (fun _ => Unit)} {D : Ctx (fun _ => Unit) (fun _ => Unit)}
    {e₁ e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    e₂.opsDet = true → (inlineExpr cands e₁).opsDet = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    intro h; cases hop
    dsimp only [inlineExpr, Expr.opsDet] at h ⊢
    exact bool_and_left_det h (ih _ _)
  | load _ _ _ ih =>
    intro h; dsimp only [inlineExpr, Expr.opsDet] at h ⊢
    exact ih _ _ h
  | store _ _ _ ih =>
    intro h; dsimp only [inlineExpr, Expr.opsDet] at h ⊢
    exact ih h
  | @call _ _ f as bs args₁ _ _ _ _ _ ih =>
    intro h
    rw [inlineExpr_call]
    cases hlook : lookupCallee cands f as bs with
    | none =>
      dsimp only [Expr.opsDet] at h ⊢
      exact ih _ _ h
    | some _ =>
      obtain ⟨fn, hfn, _, ha, hr, rfl⟩ := lookupCallee_mem hlook
      subst ha; subst hr
      obtain ⟨hwf_fn, hdet_fn⟩ := hcands fn hfn
      have hexpr_fn :
          (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).opsDet = true := by
        change fn.body.opsDet = true at hdet_fn
        rwa [← Func.opsDet_eq_expr hwf_fn]
      dsimp only [Expr.opsDet, Blocks.opsDet]
      simp only [Bool.and_true, Bool.and_eq_true]
      dsimp only [Expr.opsDet] at h
      refine ⟨ih _ _ h, ?_⟩
      exact spliceRet_opsDet () (hwf_fn (Arg (fun _ => Unit)) (fun _ => Unit)
        (fun _ => Unit) (fun _ => Unit) args₁ (Tup.units fn.as)) hexpr_fn
  | jnz _ _ _ iht ihe =>
    intro h; dsimp only [inlineExpr, Expr.opsDet] at h ⊢
    exact bool_and_both_det h iht ihe
  | jump _ _ | ret _ | exit _ _ | hlt =>
    intro h; exact h
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro h; dsimp only [inlineExpr, Expr.opsDet] at h ⊢
    refine bool_and_both_det h (fun hb => ?_) (ihk (Tup.units sig) (Tup.units sig))
    exact blocks_opsDet_of_get fun {ts} i => by
      rw [inlineBlocks_get]
      exact ihb (Tup.units sig) (Tup.units sig) i (Tup.units ts) (Tup.units ts)
        (blocks_opsDet_get (b₂ (Tup.units sig)) hb i)

/-- `Module.inlinePlan` preserves `Module.opsDet = true` on any well-formed module. -/
public theorem Module.inlinePlan_opsDet {M : Module} (plan : InlPlan)
    (hwf : ∀ f ∈ M.fns, f.Wf) (hdet : M.opsDet = true) :
    (M.inlinePlan plan).opsDet = true := by
  have hP := inlineFnsPlan_preserve (fun fn => fn.Wf ∧ fn.opsDet = true) plan
    (fun cands fn hc hfn => by
      have hwf_inl : (fn.inline cands).Wf :=
        Func.inline_wf (fun c hcm => (hc c hcm).1) hfn.1
      have hdet_inl : (fn.inline cands).opsDet = true := by
        rw [Fn.opsDet, Func.opsDet_eq_expr hwf_inl]
        dsimp only [Fn.inline, Func.inline]
        have hexpr : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).opsDet = true := by
          have hfn_det : fn.body.opsDet = true := hfn.2
          rwa [← Func.opsDet_eq_expr hfn.1]
        exact inlineExpr_opsDet hc
          (hfn.1 (fun _ => Unit) (fun _ => Unit) (fun _ => Unit) (fun _ => Unit)
            (Tup.units fn.as) (Tup.units fn.as))
          hexpr
      refine ⟨Fn.renorm_wf _, ?_⟩
      change (Func.renorm (fn.inline cands).body).opsDet = true
      rw [Func.renorm_eq_self hwf_inl]
      exact hdet_inl)
    [] M.fns (fun _ h => nomatch h) (fun f hf => ⟨hwf f hf, List.all_eq_true.mp hdet f hf⟩)
  rw [Module.opsDet, List.all_eq_true]
  intro f hf
  exact (hP f hf).2

/-- Executing a function in `M.inlinePlan plan` produces the exact same `(r, m')` as
`detOutcome M fn args m` whenever `ModuleOk Γ M`, `M.externs = []`, `M.opsDet = true`,
and `Γ` accepts `(args, m)`. -/
public theorem interpFn_inlinePlan_eq_detOutcome {Γ : Env} {M : Module} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hdet : M.opsDet = true)
    {fn : Fn} (hfn : fn ∈ M.fns) {fnInl : Fn} (hfnInl : fnInl ∈ (M.inlinePlan plan).fns)
    (hnm : fnInl.name = fn.name) (has : fnInl.as = fn.as) (hrs : fnInl.rs = fn.rs)
    {args : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hΓ : Γ fn.name fn.as fn.rs args m Q (fun _ _ _ _ => False)) :
    ∃ fuel, interpFn (M.inlinePlan plan) fuel fnInl (has ▸ args) m =
      .ok (hrs ▸ (detOutcome M fn args m).1) (detOutcome M fn args m).2 := by
  have hInlOk : ModuleOk (Γ.orRun M) (M.inlinePlan plan) :=
    Module.inlinePlan_ok plan (hM.orRun hdet)
  have hspec := detOutcome_spec hM hext hfn hΓ
  obtain ⟨hq, f₀, hrun₀⟩ := hspec
  have hlook : lookupFn M fn.name fn.as fn.rs = some fn.body := lookupFn_of_mem hM.nodup hfn
  have hrunEnv : (Γ.orRun M) fn.name fn.as fn.rs args m
      (fun r m' => r = (detOutcome M fn args m).1 ∧ m' = (detOutcome M fn args m).2)
      (fun _ _ _ _ => False) :=
    Or.inr ⟨fn.body, f₀, .ok (detOutcome M fn args m).1 (detOutcome M fn args m).2,
      hlook, hrun₀, (fun h => by cases h), ⟨rfl, rfl⟩⟩
  have hrunEnvInl : (Γ.orRun M) fnInl.name fnInl.as fnInl.rs (has ▸ args) m
      (fun r m' => r = (hrs ▸ (detOutcome M fn args m).1) ∧ m' = (detOutcome M fn args m).2)
      (fun _ _ _ _ => False) := by
    have hEq := hrunEnv
    cases fnInl with | mk nm' as' rs' b' =>
    dsimp only at hnm has hrs
    subst hnm; subst has; subst hrs; exact hEq
  have hmemSig : (fnInl.name, fnInl.as, fnInl.rs) ∈ (M.inlinePlan plan).sigs := by
    rw [Module.sigs]; exact List.mem_append_left _ (List.mem_map_of_mem hfnInl)
  have hwp := hInlOk.ofModule.wp_mem hfnInl ⟨hmemSig, hrunEnvInl⟩
  obtain ⟨fuel, res, m', hrun, ⟨rfl, rfl⟩⟩ :=
    interpFn_terminates_of_wp hInlOk (by simp [Module.inlinePlan, hext]) hfnInl hwp
  exact ⟨fuel, hrun⟩

private theorem lookupFn_append_left {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup)
    {f : Sym} {as bs : List Ty} {body : Func as bs}
    (hl : lookupFn M₁ f as bs = some body) :
    lookupFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } f as bs = some body := by
  obtain ⟨fn, hfn, rfl, rfl, rfl, rfl⟩ := lookupFn_some hl
  exact lookupFn_of_mem (M := { fns := M₁.fns ++ fs₂, externs := [], exits := [] })
    (by simpa [Module.namesNodup, Module.names] using hnd)
    (List.mem_append_left _ hfn)

private theorem interpFlat_lookup_mono {M₁ M₂ : Module}
    (hlook : ∀ f as bs body, lookupFn M₁ f as bs = some body → lookupFn M₂ f as bs = some body) :
    ∀ {fuel : Nat} {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
      {tf : TFlat rs} {m m' : Mem 64} {r : Tup Val rs},
      interpFlat M₁ fuel ls vs tf m = .ok r m' →
      interpFlat M₂ fuel ls vs tf m = .ok r m'
  | 0, _, _, _, _, _, _, _, h => by dsimp only [interpFlat] at h; cases h
  | fuel + 1, rs, ls, vs, tf, m, m', r, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h ⊢
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some v => rw [hop] at h; exact interpFlat_lookup_mono hlook h
    | load t a k =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v => rw [hl] at h; exact interpFlat_lookup_mono hlook h
    | store v a k =>
      dsimp only [interpFlat] at h ⊢
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h ⊢
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ => rw [hl] at h; exact interpFlat_lookup_mono hlook h
    | call f bs args k =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupFn M₁ f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; rw [hlook _ _ _ _ hl]; dsimp only at h ⊢
          cases hc : interpFlat M₁ fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel => rw [hc] at h; cases h
          | ub => rw [hc] at h; cases h
          | exit _ _ _ => rw [hc] at h; cases h
          | ok rets m1 =>
            rw [hc] at h
            rw [interpFlat_lookup_mono hlook hc]
            exact interpFlat_lookup_mono hlook h
    | jnz c t e =>
      dsimp only [interpFlat] at h ⊢
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b with
        | true => exact interpFlat_lookup_mono hlook h
        | false => exact interpFlat_lookup_mono hlook h
    | jump j args =>
      dsimp only [interpFlat] at h ⊢
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h ⊢
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h ⊢
          cases hd : listTyDecEq ts' _ with
          | isFalse => rw [hd] at h; cases h
          | isTrue => rw [hd] at h; exact interpFlat_lookup_mono hlook h
    | ret vs' => exact h
    | exit _ args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | hlt => dsimp only [interpFlat] at h; cases h
    | group bodies k =>
      dsimp only [interpFlat] at h ⊢
      exact interpFlat_lookup_mono hlook h

/-- Left-prefix module embedding: any `interpFn M₁` execution lifts verbatim to
`{ fns := M₁.fns ++ fs₂, externs := [], exits := [] }` when combined names are `Nodup`. -/
public theorem interpFn_append_left {M₁ : Module} {fs₂ : List Fn}
    (hnd : ((M₁.fns ++ fs₂).map Fn.name).Nodup)
    {fn : Fn} {fuel : Nat} {args : Tup Val fn.as} {m m' : Mem 64}
    {r : Tup Val fn.rs} (hrun : interpFn M₁ fuel fn args m = .ok r m') :
    interpFn { fns := M₁.fns ++ fs₂, externs := [], exits := [] } fuel fn args m = .ok r m' :=
  interpFlat_lookup_mono (fun _ _ _ _ hl => lookupFn_append_left hnd hl) hrun

end LeanQbe.T
