/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.InlineSitePlanSeg
public import LeanQbe.T.InlineLemmas
public import LeanQbe.T.MainInline
import LeanQbe.T.OptLemmas

/-!
# Correctness, Compilation Soundness & `InlPlan` Compatibility of `SiteInlPlan`

Soundness proofs for per-call-site `SiteInlPlan` inlining (`Module.inlineSitePlan`), reusing
`InlineLemmas` (`spliceRet_wp`, `spliceRet_wf`, `spliceRet_callsOk`, `lookupCallee_mem`) and
`OptLemmas` (`Fn.renorm_*`) with standard Lean axioms only (`<= std3`):

* `inlineSite_wp`, `inlineSite_wf`, `inlineSite_callsOk`, `Func.inlineSite_{wf, spec}`,
  `Fn.inlineSite_{wf, spec}`.
* `selectSitePlanCands_mem`, `inlineFnsSitePlan_preserve`,
  `Module.inlineSitePlan_{sigs, names, namesNodup, externs, exits, fns_length}`,
  `Env.ofModule_inlineSitePlan`.
* `Module.inlineSitePlan_{ok, checkAcyclic, acyclic, wf, callsOk, spec, supportsSource}`.
* `compileModuleInlineSitePlan`, `compile_sound_inlineSitePlan`,
  `Compiled.fnSpec_*_inlineSitePlan`.
* `Module.inlineSitePlan_inlPlanToSitePlan` and `SiteInlSeg.ofInlSeg`: exact equivalence and
  certificate adapter from legacy `InlPlan` / `InlSeg`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## 1. Expression- and function-level `inlineExprSiteTree` soundness -/

/-- Project the `i`-th block's `SiteTree` from a `List SiteTree` (defaulting to `.empty`). -/
@[expose] def siteTreeAt :
    List SiteTree → {sig : List (List Ty)} → {tys : List Ty} → Member tys sig → SiteTree
  | [], _, _, _ => .empty
  | t :: _, _, _, .here => t
  | _ :: ts, _, _, .there i => siteTreeAt ts i

theorem inlineBlocksSiteTree_get (cands : List Fn) {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} :
    ∀ (ts : List SiteTree) {sig : List (List Ty)} {bs : Blocks V L rs sig}
      {tys : List Ty} (i : Member tys sig) (xs : Tup V tys),
      (inlineBlocksSiteTree cands ts bs).get i xs =
        inlineExprSiteTree cands (siteTreeAt ts i) (bs.get i xs)
  | [], _, .cons _ _, _, .here, _ => rfl
  | _ :: _, _, .cons _ _, _, .here, _ => rfl
  | [], _, .cons _ _, _, .there i, xs => inlineBlocksSiteTree_get cands [] i xs
  | _ :: ts, _, .cons _ _, _, .there i, xs => inlineBlocksSiteTree_get cands ts i xs

theorem inlineExprSiteTree_call (cands : List Fn) {V : Ty → Type} {L : List Ty → Type}
    {as bs rs : List Ty} {hint : InlineHint} (t : SiteTree) (f : Sym) (args : Tup (Arg V) as)
    (k : Tup V bs → Expr V L rs) :
    inlineExprSiteTree cands t (.call f (hint := hint) args k) =
      let (dec, tk) := match t with
        | .call d tk => (d, tk)
        | _ => (none, .empty)
      match dec with
      | some nm =>
          if nm == f then
            match lookupCallee cands f as bs with
            | some callee =>
                .group (sig := [bs])
                  (fun _ => .cons (fun xs => inlineExprSiteTree cands tk (k xs)) .nil)
                  (fun Js => spliceRet Js.1 (callee (Arg V) L args))
            | none => .call f (hint := hint) args fun xs => inlineExprSiteTree cands tk (k xs)
          else
            .call f (hint := hint) args fun xs => inlineExprSiteTree cands tk (k xs)
      | none =>
          .call f (hint := hint) args fun xs => inlineExprSiteTree cands tk (k xs) := by
  delta inlineExprSiteTree
  dsimp only [Expr.brecOn, Expr.rec, inlineExprSiteTree._f]
  cases t <;> rfl

private theorem inlineSite_wp_aux {Γ : Env} {cands : List Fn} (hcands : CandsWpOk Γ cands)
    {rs : List Ty} (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost} t m, wp Γ Q X e m → wp Γ Q X (inlineExprSiteTree cands t e) m := by
  induction e using Expr.induct with
  | let_ op k ih =>
      intro Q X t m h
      exact Op.wp_mono (fun r => ih r t m) h
  | load ty a k ih =>
      intro Q X t m ⟨v, hv, h⟩
      exact ⟨v, hv, ih v t m h⟩
  | store v a k ih =>
      intro Q X t m ⟨hok, h⟩
      exact ⟨hok, ih t _ h⟩
  | call f args k ih =>
      intro Q X t m ⟨P, E, hΓ, hP, hE⟩
      rw [inlineExprSiteTree_call]
      cases t with
      | call dec tk =>
          cases dec with
          | none => exact ⟨P, E, hΓ, fun r m' hr => ih r tk m' (hP r m' hr), hE⟩
          | some nm =>
              dsimp only
              split
              · cases hlook : lookupCallee cands f _ _ with
                | none => exact ⟨P, E, hΓ, fun r m' hr => ih r tk m' (hP r m' hr), hE⟩
                | some callee =>
                    obtain ⟨fn, hfn, rfl, hnr, ha, hr, rfl⟩ :=
                      lookupCallee_mem_stackBodiesNoRet hlook
                    subst ha; subst hr
                    intro Js hc
                    rcases Js with ⟨joinLbl, ⟨⟩⟩
                    have hc := hc.1
                    have ⟨hwf, hspec⟩ := hcands fn hfn
                    have hbody : wp Γ joinLbl X (fn.body Val Cont (vals args)) m :=
                      wp_mono (fun r m' hr => hc r m' (ih r tk m' (hP r m' hr))) hE
                        (fn.body Val Cont (vals args)) m (hspec (vals args) m P E hΓ)
                    have hstack : StackBodiesNoRet (fn.body (Arg Val) Cont args) :=
                      stackBodiesNoRet_of_wf
                        (hwf (Arg Val) (fun _ => Unit) Cont (fun _ => Unit)
                          args (Tup.units fn.as)) hnr
                    exact spliceRet_wp (hwf (Arg Val) Val Cont Cont args (vals args)) hstack m
                      (ctx_zip_vals args) (fun _ hm => nomatch hm) hbody
              · exact ⟨P, E, hΓ, fun r m' hr => ih r tk m' (hP r m' hr), hE⟩
      | empty | jnz _ _ | stackalloc _ _ | group _ _ =>
          exact ⟨P, E, hΓ, fun r m' hr => ih r .empty m' (hP r m' hr), hE⟩
  | roAddr _ _ _ =>
      intro _ _ _ _ h
      exact h.elim
  | fnAddr _ _ _ =>
      intro _ _ _ _ h
      exact h.elim
  | callTable tbl idx args k ih =>
      intro Q X t m ⟨f, hf, P, E, hΓ, hP, hE⟩
      exact ⟨f, hf, P, E, hΓ, fun r m' hr => ih r t m' (hP r m' hr), hE⟩
  | callInd _ _ _ _ =>
      intro _ _ _ _ h
      exact h.elim
  | stackalloc size align _ k ihb ihk =>
      intro Q X st m ⟨hok, hw⟩
      cases st with
      | stackalloc tb tk =>
          dsimp only [inlineExprSiteTree, wp]
          refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
          have hdone₀ : ∀ res m_out,
              (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m') →
              done res m_out :=
            fun res m_out ⟨m', hm', hkr⟩ => hdone res m_out ⟨m', hm', ihk res tk m' hkr⟩
          exact ihb p done tb m_all (hw p bs hal hlen m_all hm done hdone₀)
      | empty | call _ _ | jnz _ _ | group _ _ =>
          dsimp only [inlineExprSiteTree, wp]
          refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
          have hdone₀ : ∀ res m_out,
              (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k res) m') →
              done res m_out :=
            fun res m_out ⟨m', hm', hkr⟩ => hdone res m_out ⟨m', hm', ihk res .empty m' hkr⟩
          exact ihb p done .empty m_all (hw p bs hal hlen m_all hm done hdone₀)
  | jnz c t e iht ihe =>
      intro Q X st m h
      cases st with
      | jnz stt ste => exact ⟨fun hc => iht stt m (h.1 hc), fun hc => ihe ste m (h.2 hc)⟩
      | empty | call _ _ | stackalloc _ _ | group _ _ =>
          exact ⟨fun hc => iht .empty m (h.1 hc), fun hc => ihe .empty m (h.2 hc)⟩
  | jump _ _ | ret _ | exit _ _ | hlt =>
      intro _ _ _ _ h
      exact h
  | group bodies k ihb ihk =>
      intro Q X st m h Js hc
      cases st with
      | group tbs tk =>
          refine ihk Js tk m (h Js ?_)
          rw [closed_iff] at hc ⊢
          intro _ i xs m' hb
          exact hc i xs m' (by
            rw [inlineBlocksSiteTree_get]
            exact ihb Js i xs (siteTreeAt tbs i) m' hb)
      | empty | call _ _ | jnz _ _ | stackalloc _ _ =>
          refine ihk Js .empty m (h Js ?_)
          rw [closed_iff] at hc ⊢
          intro _ i xs m' hb
          exact hc i xs m' (by
            rw [inlineBlocksSiteTree_get]
            exact ihb Js i xs (siteTreeAt [] i) m' hb)

/-- Expression-level WP soundness of `inlineExprSiteTree` for ANY `SiteTree` under
`CandsWpOk Γ cands`. -/
theorem inlineSite_wp {Γ : Env} {cands : List Fn} (hcands : CandsWpOk Γ cands)
    {rs : List Ty} {Q : Post rs} {X : XPost} (e : Expr Val Cont rs) :
    ∀ t m, wp Γ Q X e m → wp Γ Q X (inlineExprSiteTree cands t e) m :=
  inlineSite_wp_aux hcands e

/-- Relational well-formedness preservation for `inlineExprSiteTree` for ANY `SiteTree`. -/
theorem inlineSite_wf {cands : List Fn} (hcands : CandsWfOk cands)
    {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ t, Wf G D (inlineExprSiteTree cands t e₁) (inlineExprSiteTree cands t e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih => intro t; exact .let_ hop fun xs₁ xs₂ => ih xs₁ xs₂ t
  | load ty ha _ ih => intro t; exact .load ty ha fun v₁ v₂ => ih v₁ v₂ t
  | store hv ha _ ih => intro t; exact .store hv ha (ih t)
  | call f hargs _ ih =>
      intro t
      rw [inlineExprSiteTree_call, inlineExprSiteTree_call]
      cases t with
      | call dec tk =>
          cases dec with
          | none => exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ tk
          | some nm =>
              dsimp only
              split
              · cases hlook : lookupCallee cands f _ _ with
                | none => exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ tk
                | some callee =>
                    obtain ⟨fn, hfn, rfl, ha, hr, rfl⟩ := lookupCallee_mem hlook
                    subst ha; subst hr
                    refine .group
                      (fun Js₁ Js₂ => WfB.cons (fun xs₁ xs₂ => (ih xs₁ xs₂ tk).append_D) .nil)
                      (fun Js₁ Js₂ => ?_)
                    rcases Js₁ with ⟨j₁, ⟨⟩⟩; rcases Js₂ with ⟨j₂, ⟨⟩⟩
                    exact spliceRet_wf (hcands fn hfn (Arg V₁) (Arg V₂) L₁ L₂ _ _)
                      (fun _ hp => mem_zip_argRel hargs _ hp) (fun _ h => nomatch h)
                      List.mem_cons_self
              · exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ tk
      | empty | jnz _ _ | stackalloc _ _ | group _ _ =>
          exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ .empty
  | roAddr sym _ ih =>
      intro t; exact .roAddr sym fun v₁ v₂ => ih v₁ v₂ t
  | fnAddr sym _ ih =>
      intro t; exact .fnAddr sym fun v₁ v₂ => ih v₁ v₂ t
  | callTable tbl hidx hargs _ ih =>
      intro t; exact .callTable tbl hidx hargs fun xs₁ xs₂ => ih xs₁ xs₂ t
  | callInd hfn hargs _ ih =>
      intro t; exact .callInd hfn hargs fun xs₁ xs₂ => ih xs₁ xs₂ t
  | stackalloc size align _ _ ihb ihk =>
      intro t
      cases t with
      | stackalloc tb tk =>
          exact .stackalloc size align (fun p₁ p₂ d₁ d₂ => ihb p₁ p₂ d₁ d₂ tb)
            (fun xs₁ xs₂ => ihk xs₁ xs₂ tk)
      | empty | call _ _ | jnz _ _ | group _ _ =>
          exact .stackalloc size align (fun p₁ p₂ d₁ d₂ => ihb p₁ p₂ d₁ d₂ .empty)
            (fun xs₁ xs₂ => ihk xs₁ xs₂ .empty)
  | jnz hc _ _ iht ihe =>
      intro t
      cases t with
      | jnz tt te => exact .jnz hc (iht tt) (ihe te)
      | empty | call _ _ | stackalloc _ _ | group _ _ => exact .jnz hc (iht .empty) (ihe .empty)
  | jump hj hargs => intro _; exact .jump hj hargs
  | ret hvs => intro _; exact .ret hvs
  | exit f hargs => intro _; exact .exit f hargs
  | hlt => intro _; exact .hlt
  | group _ _ ihb ihk =>
      intro t
      cases t with
      | group tbs tk =>
          exact .group
            (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => by
              rw [inlineBlocksSiteTree_get, inlineBlocksSiteTree_get]
              exact ihb Js₁ Js₂ i xs₁ xs₂ (siteTreeAt tbs i))
            (fun Js₁ Js₂ => ihk Js₁ Js₂ tk)
      | empty | call _ _ | jnz _ _ | stackalloc _ _ =>
          exact .group
            (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => by
              rw [inlineBlocksSiteTree_get, inlineBlocksSiteTree_get]
              exact ihb Js₁ Js₂ i xs₁ xs₂ (siteTreeAt [] i))
            (fun Js₁ Js₂ => ihk Js₁ Js₂ .empty)

/-- Call-signature and exit-target preservation for `inlineExprSiteTree` for ANY `SiteTree`. -/
theorem inlineSite_callsOk {allowed : List SigEntry} {exits : List Sym} {cands : List Fn}
    (hcands : CandsCallsOk allowed exits cands) {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) :
    ∀ t, e.callsOk allowed exits → (inlineExprSiteTree cands t e).callsOk allowed exits := by
  induction e using Expr.induct with
  | let_ _ _ ih => intro t h; exact ih (Tup.units _) t h
  | load _ _ _ ih => intro t h; exact ih () t h
  | store _ _ _ ih => intro t h; exact ih t h
  | call f args k ih =>
      intro t ⟨hmem, hk⟩
      rw [inlineExprSiteTree_call]
      cases t with
      | call dec tk =>
          cases dec with
          | none => exact ⟨hmem, ih (Tup.units _) tk hk⟩
          | some nm =>
              dsimp only
              split
              · cases hlook : lookupCallee cands f _ _ with
                | none => exact ⟨hmem, ih (Tup.units _) tk hk⟩
                | some callee =>
                    obtain ⟨fn, hfn, _, ha, hr, rfl⟩ := lookupCallee_mem hlook
                    subst ha; subst hr
                    dsimp only [Expr.callsOk, Blocks.callsOk]; simp only [and_true]
                    have ⟨hwf, hcalls⟩ := hcands fn hfn
                    exact ⟨ih (Tup.units _) tk hk,
                      spliceRet_callsOk (hwf (Arg _) _ _ _ args (Tup.units fn.as)) hcalls⟩
              · exact ⟨hmem, ih (Tup.units _) tk hk⟩
      | empty | jnz _ _ | stackalloc _ _ | group _ _ =>
          exact ⟨hmem, ih (Tup.units _) .empty hk⟩
  | roAddr _ _ ih =>
      intro t hk
      exact ih () t hk
  | fnAddr _ _ ih =>
      intro t hk
      exact ih () t hk
  | callTable _ _ _ _ ih =>
      intro t ⟨hmem, hk⟩
      exact ⟨hmem, ih (Tup.units _) t hk⟩
  | callInd _ _ _ ih =>
      intro t hk
      exact ih (Tup.units _) t hk
  | stackalloc _ _ _ _ ihb ihk =>
      intro t ⟨hb, hk⟩
      cases t with
      | stackalloc tb tk => exact ⟨ihb () () tb hb, ihk (Tup.units _) tk hk⟩
      | empty | call _ _ | jnz _ _ | group _ _ =>
          exact ⟨ihb () () .empty hb, ihk (Tup.units _) .empty hk⟩
  | jnz _ _ _ iht ihe =>
      intro t ⟨ht, he⟩
      cases t with
      | jnz tt te => exact ⟨iht tt ht, ihe te he⟩
      | empty | call _ _ | stackalloc _ _ | group _ _ => exact ⟨iht .empty ht, ihe .empty he⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ h; exact h
  | group _ _ ihb ihk =>
      intro t ⟨hb, hk⟩
      cases t with
      | group tbs tk =>
          exact ⟨Blocks.callsOk_of_get fun i => by
              rw [inlineBlocksSiteTree_get]
              exact ihb (Tup.units _) i (Tup.units _) (siteTreeAt tbs i) (Blocks.callsOk_get hb i),
            ihk (Tup.units _) tk hk⟩
      | empty | call _ _ | jnz _ _ | stackalloc _ _ =>
          exact ⟨Blocks.callsOk_of_get fun i => by
              rw [inlineBlocksSiteTree_get]
              exact ihb (Tup.units _) i (Tup.units _) (siteTreeAt [] i) (Blocks.callsOk_get hb i),
            ihk (Tup.units _) .empty hk⟩

/-- Closed-function well-formedness preservation for `Func.inlineSite`. -/
theorem Func.inlineSite_wf {cands : List Fn} (hcands : CandsWfOk cands) (ds : List (Option Sym))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.inlineSite cands ds f).Wf := by
  dsimp only [Func.inlineSite]
  split
  · exact hf
  · exact fun V₁ V₂ L₁ L₂ xs₁ xs₂ => LeanQbe.T.inlineSite_wf hcands (hf V₁ V₂ L₁ L₂ xs₁ xs₂) _

/-- Closed-function WP refinement for `Func.inlineSite`. -/
theorem Func.inlineSite_spec {Γ : Env} {cands : List Fn} (hcands : CandsWpOk Γ cands)
    (ds : List (Option Sym)) {as rs : List Ty} (f : Func as rs)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.inlineSite cands ds f) xs m Q X := by
  dsimp only [Func.inlineSite]
  split
  · exact h
  · exact LeanQbe.T.inlineSite_wp hcands (f Val Cont xs) _ m h

/-- Closed-function `callsOk` preservation for `Func.inlineSite`. -/
theorem Func.inlineSite_callsOk {allowed : List SigEntry} {exits : List Sym} {cands : List Fn}
    (hcands : CandsCallsOk allowed exits cands) (ds : List (Option Sym))
    {as rs : List Ty} {f : Func as rs}
    (h : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.inlineSite cands ds f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [Func.inlineSite]
  split
  · exact h
  · exact LeanQbe.T.inlineSite_callsOk hcands _ _ h

/-- Named-function well-formedness preservation for `Fn.inlineSite`. -/
theorem Fn.inlineSite_wf {cands : List Fn} (hcands : CandsWfOk cands) (ds : List (Option Sym))
    {fn : Fn} (hfn : fn.Wf) : (fn.inlineSite cands ds).Wf :=
  Func.inlineSite_wf hcands ds hfn

/-- Named-function WP refinement for `Fn.inlineSite`. -/
theorem Fn.inlineSite_spec {Γ : Env} {cands : List Fn} (hcands : CandsWpOk Γ cands)
    (ds : List (Option Sym)) (fn : Fn)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (fn.inlineSite cands ds).body xs m Q X :=
  Func.inlineSite_spec hcands ds fn.body h

/-! ## 2. Compilation wrapper, signature preservation, and `Module.inlineSitePlan_ok` -/

/-- Stack-checked module compilation after verified `Module.inlineSitePlan plan`. -/
@[expose] def compileModuleInlineSitePlan (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (M : Module) (hints : List I.Hints) (plan : SiteInlPlan) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  compileModule I lt raBytes extCallees exits nX (M.inlineSitePlan plan).fns hints

theorem selectSitePlanCands_mem (plan : SiteInlPlan) (cands : List Fn) (caller : Sym) :
    ∀ g ∈ selectSitePlanCands plan cands caller, g ∈ cands := by
  intro g hg
  dsimp only [selectSitePlanCands] at hg
  obtain ⟨nm, _, hlook⟩ := List.mem_filterMap.mp hg
  exact (lookupFnByName_mem hlook).1

theorem inlineFnsSitePlan_map_sig (plan : SiteInlPlan) :
    ∀ (cands fns : List Fn), (inlineFnsSitePlan plan cands fns).map Fn.sig = fns.map Fn.sig
  | _, [] => rfl
  | cands, fn :: rest => by
      dsimp only [inlineFnsSitePlan, Fn.renorm, Fn.inlineSite, Fn.sig]
      simp only [List.map_cons]
      exact congrArg (_ :: ·) (inlineFnsSitePlan_map_sig plan _ rest)

theorem inlineFnsSitePlan_length (plan : SiteInlPlan) (cands fns : List Fn) :
    (inlineFnsSitePlan plan cands fns).length = fns.length := by
  have h := congrArg List.length (inlineFnsSitePlan_map_name plan cands fns)
  simpa only [List.length_map] using h

theorem Module.inlineSitePlan_sigs (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).sigs = M.sigs := by
  simp only [Module.sigs, Module.inlineSitePlan, inlineFnsSitePlan_map_sig]

theorem Module.inlineSitePlan_names (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).names = M.names := by
  simp only [Module.names, Module.inlineSitePlan, inlineFnsSitePlan_map_name]

theorem Module.inlineSitePlan_namesNodup (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).namesNodup ↔ M.namesNodup := by
  simp only [Module.namesNodup, Module.inlineSitePlan_names]

theorem Module.inlineSitePlan_externs (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).externs = M.externs := rfl

theorem Module.inlineSitePlan_exits (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).exits = M.exits := rfl

theorem Module.inlineSitePlan_fns_length (M : Module) (plan : SiteInlPlan) :
    (M.inlineSitePlan plan).fns.length = M.fns.length :=
  inlineFnsSitePlan_length plan [] M.fns

theorem Env.ofModule_inlineSitePlan (M : Module) (Γ : Env) (plan : SiteInlPlan) :
    Env.ofModule (M.inlineSitePlan plan) Γ = Env.ofModule M Γ := by
  simp [Env.ofModule, Module.inlineSitePlan_sigs]

theorem inlineFnsSitePlan_preserve (P : Fn → Prop) (plan : SiteInlPlan)
    (hStep : ∀ (cands : List Fn) (ds : List (Option Sym)) (fn : Fn),
      (∀ c ∈ cands, P c) → P fn → P (fn.inlineSite cands ds).renorm) :
    ∀ (cands rest : List Fn),
      (∀ c ∈ cands, P c) → (∀ f ∈ rest, P f) →
      ∀ f ∈ inlineFnsSitePlan plan cands rest, P f
  | _, [], _, _, _, hf => by dsimp only [inlineFnsSitePlan] at hf; cases hf
  | cands, fn :: rest, hcands, hrest, f, hf => by
      dsimp only [inlineFnsSitePlan] at hf
      let ds := sitePlanFor plan fn.name
      let cs := selectSitePlanCands plan cands fn.name
      have hfn' : P (fn.inlineSite cs ds).renorm :=
        hStep cs ds fn (fun c hc => hcands c (selectSitePlanCands_mem plan cands fn.name c hc))
          (hrest fn List.mem_cons_self)
      rcases List.mem_cons.mp hf with rfl | htl
      · exact hfn'
      · have hcands' : ∀ c ∈ (fn.inlineSite cs ds).renorm :: cands, P c := fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hfn'
          · exact hcands c hc'
        exact inlineFnsSitePlan_preserve P plan hStep _ rest hcands'
          (fun g hg => hrest g (List.mem_cons_of_mem _ hg)) f htl

private theorem inlineFnsSitePlan_ok {Γ : Env} (plan : SiteInlPlan)
    (extSigs : List SigEntry) (exits : List Sym) :
    ∀ (seenSigs : List SigEntry) (cands rest : List Fn),
      CandsWpOk Γ cands →
      CandsCallsOk (seenSigs ++ extSigs) exits cands →
      (∀ pre fn post, rest = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk ((seenSigs ++ pre.map Fn.sig) ++ extSigs) exits ∧
        ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X) →
      ∀ pre' fn' post',
        inlineFnsSitePlan plan cands rest = pre' ++ fn' :: post' →
        fn'.Wf ∧ fn'.callsOk ((seenSigs ++ pre'.map Fn.sig) ++ extSigs) exits ∧
        ∀ xs m Q X, Γ fn'.name fn'.as fn'.rs xs m Q X → Func.wp Γ fn'.body xs m Q X
  | _, _, [], _, _, _, pre', _, _, hsplit => by
      cases pre' <;> (dsimp only [inlineFnsSitePlan] at hsplit; simp at hsplit)
  | seenSigs, cands, fn :: rest, hwp, hcalls, hrest, pre', fn', post', hsplit => by
      have ⟨hfn_wf, hfn_calls, hfn_spec⟩ := hrest [] fn rest rfl
      simp only [List.map_nil, List.append_nil] at hfn_calls
      let ds := sitePlanFor plan fn.name
      let cs := selectSitePlanCands plan cands fn.name
      have hsubFn : ∀ g ∈ cs, g ∈ cands := selectSitePlanCands_mem plan cands fn.name
      have hwpFn : CandsWpOk Γ cs := fun g hg => hwp g (hsubFn g hg)
      have hcallsFn : CandsCallsOk (seenSigs ++ extSigs) exits cs :=
        fun g hg => hcalls g (hsubFn g hg)
      let fn0 := fn.inlineSite cs ds
      have hfn0_wf : fn0.Wf := Func.inlineSite_wf hwpFn.wfOk ds hfn_wf
      have hfn0_calls : fn0.callsOk (seenSigs ++ extSigs) exits :=
        Func.inlineSite_callsOk hcallsFn ds hfn_calls
      have hfn0_spec : ∀ xs m Q X, Γ fn0.name fn0.as fn0.rs xs m Q X →
          Func.wp Γ fn0.body xs m Q X :=
        fun xs m Q X hg => Func.inlineSite_spec hwpFn ds fn.body (hfn_spec xs m Q X hg)
      let fnR := fn0.renorm
      have hfnR_wf : fnR.Wf := Fn.renorm_wf fn0
      have hfnR_calls : fnR.callsOk (seenSigs ++ extSigs) exits :=
        Func.renorm_callsOk hfn0_wf hfn0_calls
      have hfnR_spec : ∀ xs m Q X, Γ fnR.name fnR.as fnR.rs xs m Q X →
          Func.wp Γ fnR.body xs m Q X :=
        fun xs m Q X hg => Fn.renorm_spec hfn0_wf (hfn0_spec xs m Q X hg)
      have hwp' : CandsWpOk Γ (fnR :: cands) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hfnR_wf, hfnR_spec⟩
        · exact hwp g hg
      have hsub : ∀ s ∈ seenSigs ++ extSigs, s ∈ (seenSigs ++ [fn.sig]) ++ extSigs := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hs)
        · exact List.mem_append_right _ hs
      have hcalls' : CandsCallsOk ((seenSigs ++ [fn.sig]) ++ extSigs) exits (fnR :: cands) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hfnR_wf, Fn.callsOk_mono hsub hfnR_calls⟩
        · exact ⟨(hcalls g hg).1, Fn.callsOk_mono hsub (hcalls g hg).2⟩
      have hrest' : ∀ pre fn2 post, rest = pre ++ fn2 :: post →
          fn2.Wf ∧
          fn2.callsOk (((seenSigs ++ [fn.sig]) ++ pre.map Fn.sig) ++ extSigs) exits ∧
          ∀ xs m Q X, Γ fn2.name fn2.as fn2.rs xs m Q X → Func.wp Γ fn2.body xs m Q X := by
        intro pre fn2 post hsp
        have h := hrest (fn :: pre) fn2 post (by simp [hsp])
        simpa [List.append_assoc] using h
      cases pre' with
      | nil =>
          dsimp only [inlineFnsSitePlan] at hsplit
          simp only [List.nil_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, _⟩
          simpa [List.append_nil] using And.intro hfnR_wf (And.intro hfnR_calls hfnR_spec)
      | cons hd tl =>
          dsimp only [inlineFnsSitePlan] at hsplit
          simp only [List.cons_append, List.cons.injEq] at hsplit
          rcases hsplit with ⟨rfl, htl⟩
          have hsig :
              (fn.inlineSite (selectSitePlanCands plan cands fn.name)
                (sitePlanFor plan fn.name)).renorm.sig = fn.sig := rfl
          have ih := inlineFnsSitePlan_ok plan extSigs exits
            (seenSigs ++ [fn.sig]) (fnR :: cands) rest hwp' hcalls' hrest' tl fn' post' htl
          simpa [hsig, List.append_assoc] using ih

/-- Main module correctness theorem: per-site plan-driven inlining preserves `ModuleOk Γ` for ANY
untrusted `SiteInlPlan`. -/
theorem Module.inlineSitePlan_ok {Γ : Env} {M : Module} (plan : SiteInlPlan) :
    ModuleOk Γ M → ModuleOk Γ (M.inlineSitePlan plan) := fun hM => by
  refine ⟨(Module.inlineSitePlan_namesNodup M plan).mpr hM.nodup, fun pre fn post hsplit => ?_⟩
  exact inlineFnsSitePlan_ok plan (M.externs.map Extern.sig) M.exits [] [] M.fns
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun pre0 fn0 post0 hsp0 => by simpa using hM.fnsOk pre0 fn0 post0 hsp0)
    pre fn post hsplit

/-- Hybrid target-aware per-site inlining (`Module.optInlineSiteFor`) preserves `ModuleOk Γ` for
any target profile, `FnInlineAttrs`, `keepOutOfLine`, and `coldCallees`. -/
theorem Module.optInlineSiteFor_ok {Γ : Env} {M : Module} (profile : InlineTargetProfile)
    (fnAttrs : FnInlineAttrs := []) (keepOutOfLine : List Sym := [])
    (coldCallees : List Sym := []) (hM : ModuleOk Γ M) :
    ModuleOk Γ (M.optInlineSiteFor profile fnAttrs keepOutOfLine coldCallees) :=
  Module.inlineSitePlan_ok (siteInlPlanFor profile M fnAttrs keepOutOfLine coldCallees) hM

private theorem siteCheckAcyclic_of_moduleOk {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  exact ⟨listNodup_iff.mpr hM.nodup,
    checkFnsCallsOk_of_forall _ _ [] _ fun p fn q hsp => by simpa using (hM.fnsOk p fn q hsp).2.1⟩

private theorem inlineSitePlan_moduleOk_bot {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    ModuleOk (fun _ _ _ _ _ _ _ => False) (M.inlineSitePlan plan) :=
  Module.inlineSitePlan_ok plan
    (Module.moduleOk_of_checkAcyclic (Γ := fun _ _ _ _ _ _ _ => False) hchk hwf
      (fun _ _ _ _ _ _ => False.elim))

/-- `Module.inlineSitePlan` preserves `Module.checkAcyclic` when all source functions are `Wf`. -/
theorem Module.inlineSitePlan_checkAcyclic {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    (M.inlineSitePlan plan).checkAcyclic = true :=
  siteCheckAcyclic_of_moduleOk (inlineSitePlan_moduleOk_bot plan hchk hwf)

/-- Alias for `Module.inlineSitePlan_checkAcyclic`. -/
theorem Module.inlineSitePlan_acyclic {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    (M.inlineSitePlan plan).checkAcyclic = true :=
  Module.inlineSitePlan_checkAcyclic plan hchk hwf

/-- `Module.inlineSitePlan` preserves `Fn.Wf` for every function in an acyclic module. -/
theorem Module.inlineSitePlan_wf {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    ∀ f ∈ (M.inlineSitePlan plan).fns, f.Wf := fun f hf =>
  let ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
  ((inlineSitePlan_moduleOk_bot plan hchk hwf).fnsOk pre f post hsp).1

/-- `Module.inlineSitePlan` preserves `Fn.callsOk` along the acyclic module function list. -/
theorem Module.inlineSitePlan_callsOk {M : Module} (plan : SiteInlPlan)
    (hchk : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf) :
    ∀ pre fn post, (M.inlineSitePlan plan).fns = pre ++ fn :: post →
      fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits := fun pre fn post hsp =>
  ((inlineSitePlan_moduleOk_bot plan hchk hwf).fnsOk pre fn post hsp).2.1

/-- `Module.inlineSitePlan` preserves `Func.wp` contracts for every function in `M`. -/
theorem Module.inlineSitePlan_spec {Γ : Env} {M : Module} (plan : SiteInlPlan)
    (hM : ModuleOk Γ M) :
    ∀ f ∈ (M.inlineSitePlan plan).fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := fun f hf =>
  let ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
  ((Module.inlineSitePlan_ok plan hM).fnsOk pre f post hsp).2.2

/-! ## 3. `supportsSource` preservation for `Module.inlineSitePlan` -/

private theorem siteBoolAndKeepLeft {a b d : Bool} (h : (a && b) = true)
    (hd : b = true → d = true) : (a && d) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨h.1, hd h.2⟩

private theorem siteBoolAndBoth {a b c d : Bool} (h : (a && b) = true)
    (hc : a = true → c = true) (hd : b = true → d = true) : (c && d) = true := by
  rw [Bool.and_eq_true] at h ⊢; exact ⟨hc h.1, hd h.2⟩

private theorem siteTBlocksSupportsGet (target : LegalTarget) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig) {nv nl : Nat},
      (toTBlocks bs nv nl).supportsSource target = true →
      ∀ {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource
          target = true
  | _, .cons _ _, _, _, hs, _, .here => by
      dsimp only [toTBlocks, TBlocks.supportsSource] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs; exact hs.1
  | _, .cons _ bs, _, _, hs, _, .there i => by
      dsimp only [toTBlocks, TBlocks.supportsSource] at hs
      rw [Bool.and_eq_true] at hs; exact siteTBlocksSupportsGet target bs hs.2 i

private theorem siteTBlocksSupportsOfGet (target : LegalTarget) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks K KL rs sig) (nv nl : Nat),
      (∀ {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl).supportsSource
          target = true) →
      (toTBlocks bs nv nl).supportsSource target = true
  | _, .nil, _, _, _ => rfl
  | _, .cons _ bs, nv, nl, h => by
      dsimp only [toTBlocks, TBlocks.supportsSource]
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨h .here, siteTBlocksSupportsOfGet target bs nv nl fun i => h (.there i)⟩

private theorem siteSpliceNoRetSupports (target : LegalTarget) {calleeRs callerRs : List Ty}
    {G : Ctx (Arg K) K} {D : Ctx KL KL} {e₁ : Expr (Arg K) KL calleeRs}
    {e₂ : Expr K KL calleeRs} (hwf : Wf G D e₁ e₂) :
    ∀ nv₁ nl₁ nv₂ nl₂, (toTFlat e₂ nv₂ nl₂).supportsSource target = true →
      (toTFlat (spliceNoRet (callerRs := callerRs) e₁) nv₁ nl₁).supportsSource
        target = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro _ _ _ _ hs; cases hop
      dsimp only [spliceNoRet, flattenOp, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | roAddr _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact ih _ _ _ _ _ _ hs
  | fnAddr _ _ _ => intro _ _ _ _ hs; cases hs
  | load _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | store _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _)
  | call _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | callTable _ _ _ _ _ =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact hs
  | callInd _ _ _ _ => intro _ _ _ _ hs; cases hs
  | stackalloc _ _ _ _ ihb ihk =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨hs.1.1, ihb (.var _) _ _ _ _ _ _ _ hs.1.2⟩,
        ihk (toArgTup _) _ _ _ _ _ hs.2⟩
  | jnz _ _ _ iht ihe =>
      intro _ _ _ _ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndBoth hs (iht _ _ _ _) (ihe _ _ _ _)
  | jump _ _ | exit _ _ => intro _ _ _ _ hs; exact hs
  | ret _ | hlt => intro _ _ _ _ _; rfl
  | @group _ _ sig _ b₂ _ _ _ _ ihb ihk =>
      intro nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [spliceNoRet, toTFlat, TFlat.supportsSource] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      refine ⟨⟨hs.1.1, siteTBlocksSupportsOfGet target _ nv₁ (nl₁ + sig.length) fun i => ?_⟩,
        ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) nv₁ (nl₁ + sig.length) nv₂
          (nl₂ + sig.length) hs.2⟩
      have hg := siteTBlocksSupportsGet target (b₂ (Tup.levels sig nl₂)) hs.1.2 i
      rw [spliceNoRetB_get]
      exact ⟨hg.1, ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (toArgTup _) (Tup.levels _ nv₂)
        (nv₁ + _) (nl₁ + sig.length) (nv₂ + _) (nl₂ + sig.length) hg.2⟩

private theorem siteSpliceRetSupports (target : LegalTarget) {calleeRs callerRs : List Ty}
    {j₁ : KL calleeRs} {G : Ctx (Arg K) K} {D : Ctx KL KL}
    {e₁ : Expr (Arg K) KL calleeRs} {e₂ : Expr K KL calleeRs} (hwf : Wf G D e₁ e₂) :
    ∀ nv₁ nl₁ nv₂ nl₂, (toTFlat e₂ nv₂ nl₂).supportsSource target = true →
      (toTFlat (spliceRet (callerRs := callerRs) j₁ e₁) nv₁ nl₁).supportsSource
        target = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro _ _ _ _ hs; cases hop
      dsimp only [spliceRet, flattenOp, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | roAddr _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact ih _ _ _ _ _ _ hs
  | fnAddr _ _ _ => intro _ _ _ _ hs; cases hs
  | load _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | store _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _)
  | call _ _ _ ih =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ _ _ _ _)
  | callTable _ _ _ _ _ =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact hs
  | callInd _ _ _ _ => intro _ _ _ _ hs; cases hs
  | stackalloc _ _ hb _ _ ihk =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨hs.1.1, siteSpliceNoRetSupports target (hb (.var _) _ _ _) _ _ _ _ hs.1.2⟩,
        ihk (toArgTup _) _ _ _ _ _ hs.2⟩
  | jnz _ _ _ iht ihe =>
      intro _ _ _ _ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndBoth hs (iht _ _ _ _) (ihe _ _ _ _)
  | jump _ _ | ret _ | exit _ _ => intro _ _ _ _ hs; exact hs
  | hlt => intro _ _ _ _ _; rfl
  | @group _ _ sig _ b₂ _ _ _ _ ihb ihk =>
      intro nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [spliceRet, toTFlat, TFlat.supportsSource] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      refine ⟨⟨hs.1.1, siteTBlocksSupportsOfGet target _ nv₁ (nl₁ + sig.length) fun i => ?_⟩,
        ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) nv₁ (nl₁ + sig.length) nv₂
          (nl₂ + sig.length) hs.2⟩
      have hg := siteTBlocksSupportsGet target (b₂ (Tup.levels sig nl₂)) hs.1.2 i
      rw [spliceRetB_get]
      exact ⟨hg.1, ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (toArgTup _) (Tup.levels _ nv₂)
        (nv₁ + _) (nl₁ + sig.length) (nv₂ + _) (nl₂ + sig.length) hg.2⟩

private theorem inlineExprSiteTree_supportsSource (target : LegalTarget) {cands : List Fn}
    (hcands : ∀ fn ∈ cands, fn.Wf ∧ fn.body.supportsSource target = true) {rs : List Ty}
    {G : Ctx K K} {D : Ctx KL KL} {e₁ e₂ : Expr K KL rs} (hwf : Wf G D e₁ e₂) :
    ∀ t nv₁ nl₁ nv₂ nl₂, (toTFlat e₂ nv₂ nl₂).supportsSource target = true →
      (toTFlat (inlineExprSiteTree cands t e₁) nv₁ nl₁).supportsSource target = true := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
      intro t _ _ _ _ hs; cases hop
      dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ t _ _ _ _)
  | roAddr _ _ ih =>
      intro t _ _ _ _ hs
      dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
      exact ih _ _ t _ _ _ _ hs
  | fnAddr _ _ _ => intro _ _ _ _ _ hs; cases hs
  | load _ _ _ ih =>
      intro t _ _ _ _ hs
      dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih _ _ t _ _ _ _)
  | store _ _ _ ih =>
      intro t _ _ _ _ hs
      dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
      exact siteBoolAndKeepLeft hs (ih t _ _ _ _)
  | callTable _ _ _ _ _ =>
      intro _ _ _ _ _ hs
      dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
      exact hs
  | callInd _ _ _ _ => intro _ _ _ _ _ hs; cases hs
  | stackalloc _ _ _ _ ihb ihk =>
      intro t _ _ _ _ hs
      cases t with
      | stackalloc tb tk =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
          exact ⟨⟨hs.1.1, ihb _ _ _ _ tb _ _ _ _ hs.1.2⟩, ihk _ _ tk _ _ _ _ hs.2⟩
      | empty | call _ _ | jnz _ _ | group _ _ =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
          exact ⟨⟨hs.1.1, ihb _ _ _ _ .empty _ _ _ _ hs.1.2⟩, ihk _ _ .empty _ _ _ _ hs.2⟩
  | @call _ _ f as bs _ args₁ _ _ _ _ _ ih =>
      intro t nv₁ nl₁ nv₂ nl₂ hs
      dsimp only [toTFlat, TFlat.supportsSource] at hs
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs
      rw [inlineExprSiteTree_call]
      cases t with
      | call dec tk =>
          cases dec with
          | none =>
              dsimp only [toTFlat, TFlat.supportsSource]
              rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨hs.1, ih _ _ tk _ _ _ _ hs.2⟩
          | some nm =>
              dsimp only
              split
              · cases hlook : lookupCallee cands f as bs with
                | none =>
                    dsimp only [toTFlat, TFlat.supportsSource]
                    rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨hs.1, ih _ _ tk _ _ _ _ hs.2⟩
                | some _ =>
                    obtain ⟨fn, hfn, _, ha, hr, rfl⟩ := lookupCallee_mem hlook
                    subst ha; subst hr
                    obtain ⟨hwf_fn, hsupp_fn⟩ := hcands fn hfn
                    dsimp only [Func.supportsSource] at hsupp_fn; rw [Bool.and_eq_true] at hsupp_fn
                    dsimp only [toTFlat, toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
                      List.all]
                    simp only [Bool.and_true, Bool.and_eq_true]
                    exact ⟨⟨hs.1.2, ⟨hs.1.2, ih (Tup.levels fn.rs nv₁) (Tup.levels fn.rs nv₂) tk
                      (nv₁ + fn.rs.length) (nl₁ + 1) (nv₂ + fn.rs.length) nl₂ hs.2⟩⟩,
                      siteSpliceRetSupports target
                        (hwf_fn (Arg K) K KL KL args₁ (Tup.levels fn.as 0))
                        nv₁ (nl₁ + 1) fn.as.length 0 hsupp_fn.2⟩
              · dsimp only [toTFlat, TFlat.supportsSource]
                rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨hs.1, ih _ _ tk _ _ _ _ hs.2⟩
      | empty | jnz _ _ | stackalloc _ _ | group _ _ =>
          dsimp only [toTFlat, TFlat.supportsSource]
          rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨hs.1, ih _ _ .empty _ _ _ _ hs.2⟩
  | jnz _ _ _ iht ihe =>
      intro t _ _ _ _ hs
      cases t with
      | jnz tt te =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          exact siteBoolAndBoth hs (iht tt _ _ _ _) (ihe te _ _ _ _)
      | empty | call _ _ | stackalloc _ _ | group _ _ =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          exact siteBoolAndBoth hs (iht .empty _ _ _ _) (ihe .empty _ _ _ _)
  | jump _ _ | ret _ | exit _ _ => intro _ _ _ _ _ hs; exact hs
  | hlt => intro _ _ _ _ _ _; rfl
  | @group _ _ sig _ b₂ _ _ _ _ ihb ihk =>
      intro t nv₁ nl₁ nv₂ nl₂ hs
      cases t with
      | group tbs tk =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
          refine ⟨⟨hs.1.1, siteTBlocksSupportsOfGet target _ nv₁ (nl₁ + sig.length) fun i => ?_⟩,
            ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) tk nv₁ (nl₁ + sig.length) nv₂
              (nl₂ + sig.length) hs.2⟩
          have hg := siteTBlocksSupportsGet target (b₂ (Tup.levels sig nl₂)) hs.1.2 i
          rw [inlineBlocksSiteTree_get]
          exact ⟨hg.1, ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (Tup.levels _ nv₁)
            (Tup.levels _ nv₂) (siteTreeAt tbs i) (nv₁ + _) (nl₁ + sig.length) (nv₂ + _)
            (nl₂ + sig.length) hg.2⟩
      | empty | call _ _ | jnz _ _ | stackalloc _ _ =>
          dsimp only [inlineExprSiteTree, toTFlat, TFlat.supportsSource] at hs ⊢
          rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
          refine ⟨⟨hs.1.1, siteTBlocksSupportsOfGet target _ nv₁ (nl₁ + sig.length) fun i => ?_⟩,
            ihk (Tup.levels sig nl₁) (Tup.levels sig nl₂) .empty nv₁ (nl₁ + sig.length) nv₂
              (nl₂ + sig.length) hs.2⟩
          have hg := siteTBlocksSupportsGet target (b₂ (Tup.levels sig nl₂)) hs.1.2 i
          rw [inlineBlocksSiteTree_get]
          exact ⟨hg.1, ihb (Tup.levels sig nl₁) (Tup.levels sig nl₂) i (Tup.levels _ nv₁)
            (Tup.levels _ nv₂) (siteTreeAt [] i) (nv₁ + _) (nl₁ + sig.length) (nv₂ + _)
            (nl₂ + sig.length) hg.2⟩

private theorem siteToTFlatDenoteSupports (target : LegalTarget) :
    {rs : List Ty} → (tf : TFlat rs) → tf.supportsSource target = true →
    ∀ (vs : List ((t : Ty) × K t)) (ls : List ((ts : List Ty) × KL ts)) (nv nl : Nat),
      (toTFlat (denote K KL tf vs ls) nv nl).supportsSource target = true
  | _, .let_ op k, hs, vs, ls, _, nl => by
      dsimp only [TFlat.supportsSource, denote] at hs ⊢
      cases denoteArgs vs op.args <;> first
        | rfl
        | exact siteBoolAndKeepLeft hs fun h => siteToTFlatDenoteSupports target k h _ ls _ nl
  | _, .roAddr _ k, hs, vs, ls, _, nl => by
      dsimp only [TFlat.supportsSource, denote, toTFlat] at hs ⊢
      exact siteToTFlatDenoteSupports target k hs _ ls _ nl
  | _, .load _ a k, hs, vs, ls, _, nl => by
      dsimp only [TFlat.supportsSource, denote] at hs ⊢
      cases denoteArg vs a <;> first
        | rfl
        | exact siteBoolAndKeepLeft hs fun h => siteToTFlatDenoteSupports target k h _ ls _ nl
  | _, .store v a k, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.supportsSource, denote] at hs ⊢
      cases denoteArg vs v
      · rfl
      · cases denoteArg vs a <;> first
          | rfl
          | exact siteBoolAndKeepLeft hs fun h =>
              siteToTFlatDenoteSupports target k h vs ls nv nl
  | _, .call _ _ args k _, hs, vs, ls, _, nl => by
      dsimp only [TFlat.supportsSource, denote] at hs ⊢
      cases denoteArgs vs args <;> first
        | rfl
        | exact siteBoolAndKeepLeft hs fun h => siteToTFlatDenoteSupports target k h _ ls _ nl
  | _, .stackalloc _ _ _ body k, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.supportsSource, denote, toTFlat] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨hs.1.1, siteToTFlatDenoteSupports target body hs.1.2 (⟨i64, nv⟩ :: vs)
          [⟨_, 0⟩] (nv + 1) 1⟩,
        siteToTFlatDenoteSupports target k hs.2 _ ls _ nl⟩
  | _, .jnz c t e, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.supportsSource, denote] at hs ⊢
      cases denoteArg vs c <;> first
        | rfl
        | exact siteBoolAndBoth hs
            (fun h => siteToTFlatDenoteSupports target t h vs ls nv nl)
            (fun h => siteToTFlatDenoteSupports target e h vs ls nv nl)
  | _, .jump j args, hs, vs, ls, _, _ => by
      dsimp only [denote]
      cases lookupL ls _ j
      · rfl
      · cases denoteArgs vs args <;> first | rfl | exact hs
  | _, .ret vs', hs, vs, _, _, _ => by
      dsimp only [denote]; cases denoteArgs vs vs' <;> first | rfl | exact hs
  | _, .exit _ args, hs, vs, _, _, _ => by
      dsimp only [denote]; cases denoteArgs vs args <;> first | rfl | exact hs
  | _, .hlt, _, _, _, _, _ => rfl
  | _, .group (sig := sig) bodies k, hs, vs, ls, nv, nl => by
      dsimp only [TFlat.supportsSource, denote, toTFlat] at hs ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨hs.1.1, siteTBlocksSupportsOfGet target _ nv (nl + sig.length) fun i =>
        siteToTBlocksDenoteSupports target bodies hs.1.2 vs _ nv (nl + sig.length) i⟩,
        siteToTFlatDenoteSupports target k hs.2 vs _ nv (nl + sig.length)⟩
where
  siteToTBlocksDenoteSupports (target : LegalTarget) {rs : List Ty} :
      {sig : List (List Ty)} → (bs : TBlocks rs sig) → bs.supportsSource target = true →
      ∀ (vs : List ((t : Ty) × K t)) (ls : List ((ts : List Ty) × KL ts)) (nv nl : Nat)
        {ts} (i : Member ts sig),
        ts.all target.supportsTy = true ∧
        (toTFlat ((denoteB K KL bs vs ls).get i (Tup.levels ts nv)) (nv + ts.length)
          nl).supportsSource target = true
    | _, .cons b bs, hs, vs, ls, nv, nl, _, .here => by
        dsimp only [TBlocks.supportsSource] at hs; rw [Bool.and_eq_true, Bool.and_eq_true] at hs
        exact ⟨hs.1.1, siteToTFlatDenoteSupports target b hs.1.2 _ ls _ nl⟩
    | _, .cons _ bs, hs, vs, ls, nv, nl, _, .there i => by
        dsimp only [TBlocks.supportsSource] at hs; rw [Bool.and_eq_true] at hs
        exact siteToTBlocksDenoteSupports target bs hs.2 vs ls nv nl i

private theorem siteFuncRenormSupports (target : LegalTarget) {as rs : List Ty}
    (f : Func as rs) (hsupp : f.supportsSource target = true) :
    (Func.renorm f).supportsSource target = true := by
  dsimp only [Func.supportsSource] at hsupp ⊢
  rw [Bool.and_eq_true] at hsupp ⊢
  exact ⟨hsupp.1, siteToTFlatDenoteSupports target (reifyFunc f) hsupp.2 _ _ _ _⟩

/-- `Module.inlineSitePlan` preserves `Func.supportsSource lt` for every function in `M`. -/
theorem Module.inlineSitePlan_supportsSource (lt : LegalTarget) {M : Module}
    (plan : SiteInlPlan) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, f.body.supportsSource lt = true) :
    ∀ f ∈ (M.inlineSitePlan plan).fns, f.body.supportsSource lt = true := by
  have hP := inlineFnsSitePlan_preserve
    (fun fn => fn.Wf ∧ fn.body.supportsSource lt = true) plan
    (fun cands ds fn hc hfn => by
      refine ⟨Fn.renorm_wf _, siteFuncRenormSupports lt _ ?_⟩
      dsimp only [Fn.inlineSite, Func.inlineSite]
      split
      · exact hfn.2
      · dsimp only [Func.supportsSource] at hfn ⊢
        rw [Bool.and_eq_true] at hfn ⊢
        exact ⟨hfn.2.1, inlineExprSiteTree_supportsSource lt hc
          (hfn.1 K K KL KL (Tup.levels fn.as 0) (Tup.levels fn.as 0)) _
          fn.as.length 0 fn.as.length 0 hfn.2.2⟩)
    [] M.fns (fun _ h => nomatch h) (fun f hf => ⟨hwf f hf, hsupp f hf⟩)
  intro f hf
  exact (hP f hf).2

/-! ## 4. End-to-end compilation soundness & `Compiled.fnSpec_*_inlineSitePlan` -/

private theorem inlineSitePlan_compile_hyps {M : Module} {Γ : Env} (plan : SiteInlPlan)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    (M.inlineSitePlan plan).checkAcyclic = true ∧
    (∀ f ∈ (M.inlineSitePlan plan).fns, f.Wf) ∧
    (∀ f ∈ (M.inlineSitePlan plan).fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) ∧
    (M.inlineSitePlan plan).fns.map Fn.name = M.fns.map Fn.name ∧
    (M.inlineSitePlan plan).fns.map Fn.sig = M.fns.map Fn.sig := by
  have hm' := Module.inlineSitePlan_ok plan (Module.moduleOk_of_checkAcyclic hacyc hwf hwp)
  refine ⟨siteCheckAcyclic_of_moduleOk hm', fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
    exact (hm'.fnsOk pre f post hsp).1
  · obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
    exact (hm'.fnsOk pre f post hsp).2.2
  · exact inlineFnsSitePlan_map_name plan [] M.fns
  · exact inlineFnsSitePlan_map_sig plan [] M.fns

private theorem siteFnSigMemOfMapEq {l₁ l₂ : List Fn} (hsigs : l₁.map Fn.sig = l₂.map Fn.sig)
    {f₁ : Fn} (hf₁ : f₁ ∈ l₁) :
    ∃ f₂ ∈ l₂, f₂.name = f₁.name ∧ f₂.as = f₁.as ∧ f₂.rs = f₁.rs := by
  obtain ⟨f₂, hf₂, h⟩ := List.mem_map.mp (hsigs ▸ List.mem_map_of_mem hf₁)
  simp only [Fn.sig, Prod.mk.injEq] at h
  exact ⟨f₂, hf₂, h.1, h.2.1, h.2.2⟩

/-- End-to-end compilation soundness after verified `Module.inlineSitePlan plan`, exposing source
module hypotheses `M` and source-level specifications under `Env.ofModule M Γ`. -/
theorem compile_sound_inlineSitePlan (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget)
    (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (plan : SiteInlPlan) (hints : List T.toIsa.Hints) (code : List T.Directive)
    (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleInlineSitePlan T.toIsa lt T.frame.raBytes extCallees exits nX M hints
        plan = .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host) :
    InlModHyps lt M (M.inlineSitePlan plan) Γ
      (InlExtHyps T host lt M Γ extCallees exits nX
        (∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧
          InlOutSpec T host lt M Γ p.1 f p.2 nX)) := by
  intro hacyc hwf hsupp hwp hext hext_uniq hexits p hp
  obtain ⟨hacyc', hwf', hwp', hnames, hsigs⟩ := inlineSitePlan_compile_hyps plan hacyc hwf hwp
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compile_sound T host lt (M.inlineSitePlan plan) Γ extCallees exits nX hints code bounds
      k₀ hcm hc hu hacyc' hwf' hsupp hwp'
      (by simpa [Env.ofModule_inlineSitePlan] using hext)
      ⟨hext_uniq.1, by simpa [hnames] using hext_uniq.2⟩ hexits p hp
  obtain ⟨f, hf, hfnm, hfas, hfrs⟩ := siteFnSigMemOfMapEq hsigs hf'
  refine ⟨f, hf, hnm.trans hfnm.symm, hdef, ?_⟩
  rw [Env.ofModule_inlineSitePlan M Γ plan, ← hfas, ← hfrs] at hspec
  exact hspec

namespace Compiled

variable {T : Target} [PostPairOk T] {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX : Nat} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}

/-- `Compiled` linking theorem after verified `Module.inlineSitePlan plan`. -/
theorem fnSpec_inlineSitePlan (M : Compiled T lt extCallees exits nX fs hints maxBound)
    (mod : Module) (plan : SiteInlPlan) (hfs : (mod.inlineSitePlan plan).fns = fs)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h) :
    InlModHyps lt mod (mod.inlineSitePlan plan) Γ
      (InlExtHyps T h lt mod Γ extCallees exits nX
        (∀ {f : Fn} (_hf : f ∈ mod.fns),
          InlOutSpec T h lt mod Γ f.name f (M.bound f.name) nX)) := by
  intro hacyc hwf hsupp hwp hext hext_uniq hexits f hf
  obtain ⟨hacyc', hwf', hwp', hnames, hsigs⟩ := inlineSitePlan_compile_hyps plan hacyc hwf hwp
  obtain ⟨f', hf', hfnm, hfas, hfrs⟩ := siteFnSigMemOfMapEq hsigs.symm hf
  obtain ⟨hdef, hspec⟩ := M.fnSpec (mod.inlineSitePlan plan) hfs h Γ k₀ hc hu
    hacyc' hwf' hsupp hwp' (by simpa [Env.ofModule_inlineSitePlan] using hext)
    ⟨hext_uniq.1, by simpa [hnames] using hext_uniq.2⟩ hexits hf'
  rw [hfnm] at hdef hspec
  rw [hfas, hfrs, Env.ofModule_inlineSitePlan mod Γ plan] at hspec
  exact ⟨hdef, hspec⟩

/-- `Module.inlineSitePlan` specialization of `fnSpec_host` for `M.host` when `extCallees = []`. -/
theorem fnSpec_host_inlineSitePlan (M : Compiled T lt [] exits nX fs hints maxBound)
    (mod : Module) (plan : SiteInlPlan) (hfs : (mod.inlineSitePlan plan).fns = fs) (Γ : Env) :
    InlModHyps lt mod (mod.inlineSitePlan plan) Γ
      (∀ {f : Fn} (_hf : f ∈ mod.fns),
        InlOutSpec T M.host lt mod Γ f.name f (M.bound f.name) nX) :=
  fun hacyc hwf hsupp hwp {_f} hf =>
    M.fnSpec_inlineSitePlan mod plan hfs M.host Γ 0 M.code_infix_host M.labelsUnique hacyc hwf
      hsupp hwp (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      (fun _ hg => M.defined_exit_host hg) hf

/-- `Module.inlineSitePlan` empty-extern, empty-exit `FnSpec` wrapper over any host `h`. -/
theorem fnSpec_noExit_id_inlineSitePlan (M : Compiled T lt [] [] nX fs hints maxBound)
    (mod : Module) (plan : SiteInlPlan) (hfs : (mod.inlineSitePlan plan).fns = fs)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h) :
    InlModHyps lt mod (mod.inlineSitePlan plan) Γ
      (∀ {f : Fn} (_hf : f ∈ mod.fns)
        (_has : lt.legalSig f.as = f.as) (_hrs : lt.legalSig f.rs = f.rs)
        (_hnoex : InlNoExit Γ f),
        T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (M.bound f.name) nX) := by
  intro hacyc hwf hsupp hwp f hf has hrs hnoex
  obtain ⟨hdef, hspec⟩ := M.fnSpec_inlineSitePlan mod plan hfs h Γ k₀ hc hu hacyc hwf hsupp hwp
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ h => nomatch h) hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

end Compiled

/-! ## 5. Exact `InlPlan` / `InlSeg` adapter equivalence -/

private theorem lookupCallee_filterMap_lookupFnByName (cands : List Fn) :
    ∀ (xs : List Sym) (f : Sym) (as bs : List Ty),
      lookupCallee (xs.filterMap (lookupFnByName cands)) f as bs =
        if xs.contains f then
          match lookupFnByName cands f with
          | some g =>
              if g.stackBodiesNoRet then
                match listTyDecEq g.as as, listTyDecEq g.rs bs with
                | isTrue ha, isTrue hr => some (ha ▸ hr ▸ g.body)
                | _, _ => none
              else none
          | none => none
        else none
  | [], _, _, _ => rfl
  | x :: xs, f, as, bs => by
      simp only [List.filterMap_cons, List.contains_cons]
      cases hlook : lookupFnByName cands x with
      | none =>
          dsimp only
          by_cases hfx : (f == x) = true
          · have heq : f = x := eq_of_beq hfx
            subst heq
            rw [hfx, Bool.true_or, hlook]
            rw [lookupCallee_filterMap_lookupFnByName cands xs f as bs]
            split <;> simp [hlook]
          · have hfx' : (f == x) = false := Bool.eq_false_iff.mpr hfx
            rw [hfx', Bool.false_or]
            exact lookupCallee_filterMap_lookupFnByName cands xs f as bs
      | some g =>
          have ⟨_, hgname⟩ := lookupFnByName_mem hlook
          dsimp only [lookupCallee]
          by_cases hfx : (f == x) = true
          · have heq : f = x := eq_of_beq hfx
            subst heq
            have hgf : (g.name == f) = true := by rw [hgname]; exact beq_self_eq_true f
            rw [hgf, hfx, Bool.true_or, hlook]
            dsimp only
            cases hsb : g.stackBodiesNoRet with
            | false =>
                simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [lookupCallee_filterMap_lookupFnByName cands xs f as bs]
                split <;> simp [hlook, hsb]
            | true =>
                simp only [Bool.and_true, ↓reduceIte]
                cases ha_dec : listTyDecEq g.as as with
                | isTrue ha =>
                    cases hr_dec : listTyDecEq g.rs bs with
                    | isTrue hr => rfl
                    | isFalse hr =>
                        rw [lookupCallee_filterMap_lookupFnByName cands xs f as bs]
                        split <;> simp_all <;> contradiction
                | isFalse ha =>
                    rw [lookupCallee_filterMap_lookupFnByName cands xs f as bs]
                    split <;> simp_all <;> contradiction
          · have hfx' : (f == x) = false := Bool.eq_false_iff.mpr hfx
            have hne : x ≠ f := fun h => hfx (h ▸ beq_self_eq_true x)
            have hgf' : (g.name == f) = false := by rw [hgname]; exact beq_false_of_ne hne
            rw [hgf', hfx', Bool.false_or]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact lookupCallee_filterMap_lookupFnByName cands xs f as bs

private noncomputable def siteTreeOfCallHints {rs : List Ty} (g : Sym × InlineHint → Option Sym) :
    Expr (fun _ => Unit) (fun _ => Unit) rs → SiteTree :=
  @Expr.rec (fun _ => Unit) (fun _ => Unit) rs (fun _ => SiteTree) (fun _ _ => List SiteTree)
    (fun _ _ ih => ih (Tup.units _)) (fun _ _ ih => ih ())
    (fun _ _ ih => ih ()) (fun _ _ _ ih => ih ()) (fun _ _ _ ih => ih)
    (fun f _ _ _ _ h ih => .call (g (f, h)) (ih (Tup.units _)))
    (fun _ _ _ _ _ _ ih => ih (Tup.units _))
    (fun _ _ _ _ _ ih => ih (Tup.units _))
    (fun _ _ _ _ _ ihb ihk => .stackalloc (ihb () ()) (ihk (Tup.units _)))
    (fun _ _ _ t e => .jnz t e) (fun _ _ => .empty) (fun _ => .empty)
    (fun _ _ _ => .empty) .empty
    (fun _ _ b k => .group (b (Tup.units _)) (k (Tup.units _)))
    [] (fun _ _ b s => b (Tup.units _) :: s)

private noncomputable def siteTreesOfBlockHints {rs : List Ty}
    (g : Sym × InlineHint → Option Sym) :
    {sig : List (List Ty)} → Blocks (fun _ => Unit) (fun _ => Unit) rs sig → List SiteTree :=
  @Blocks.rec (fun _ => Unit) (fun _ => Unit) rs (fun _ => SiteTree) (fun _ _ => List SiteTree)
    (fun _ _ ih => ih (Tup.units _)) (fun _ _ ih => ih ())
    (fun _ _ ih => ih ()) (fun _ _ _ ih => ih ()) (fun _ _ _ ih => ih)
    (fun f _ _ _ _ h ih => .call (g (f, h)) (ih (Tup.units _)))
    (fun _ _ _ _ _ _ ih => ih (Tup.units _))
    (fun _ _ _ _ _ ih => ih (Tup.units _))
    (fun _ _ _ _ _ ihb ihk => .stackalloc (ihb () ()) (ihk (Tup.units _)))
    (fun _ _ _ t e => .jnz t e) (fun _ _ => .empty) (fun _ => .empty)
    (fun _ _ _ => .empty) .empty
    (fun _ _ b k => .group (b (Tup.units _)) (k (Tup.units _)))
    [] (fun _ _ b s => b (Tup.units _) :: s)

private theorem siteTreeOfCallHints_call {rs as bs : List Ty} (g : Sym × InlineHint → Option Sym)
    (f : Sym) (h : InlineHint) (args : Tup (Arg (fun _ => Unit)) as)
    (k : Tup (fun _ => Unit) bs → Expr (fun _ => Unit) (fun _ => Unit) rs) :
    siteTreeOfCallHints g (.call f (hint := h) args k) =
      .call (g (f, h)) (siteTreeOfCallHints g (k (Tup.units bs))) := rfl

private theorem siteTreeOfCallHints_stackalloc {rs ts : List Ty}
    (g : Sym × InlineHint → Option Sym) (size align : Nat)
    (body : Unit → Unit → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (k : Tup (fun _ => Unit) ts → Expr (fun _ => Unit) (fun _ => Unit) rs) :
    siteTreeOfCallHints g (.stackalloc size align body k) =
      .stackalloc (siteTreeOfCallHints g (body () ()))
        (siteTreeOfCallHints g (k (Tup.units ts))) := rfl

private theorem siteTreeOfCallHints_jnz {rs : List Ty} (g : Sym × InlineHint → Option Sym)
    (c : Arg (fun _ => Unit) .bool) (t e : Expr (fun _ => Unit) (fun _ => Unit) rs) :
    siteTreeOfCallHints g (.jnz c t e) =
      .jnz (siteTreeOfCallHints g t) (siteTreeOfCallHints g e) := rfl

private theorem siteTreeOfCallHints_group {rs : List Ty} {sig : List (List Ty)}
    (g : Sym × InlineHint → Option Sym)
    (bodies : Tup (fun _ => Unit) sig → Blocks (fun _ => Unit) (fun _ => Unit) rs sig)
    (k : Tup (fun _ => Unit) sig → Expr (fun _ => Unit) (fun _ => Unit) rs) :
    siteTreeOfCallHints g (.group bodies k) =
      .group (siteTreesOfBlockHints g (bodies (Tup.units sig)))
        (siteTreeOfCallHints g (k (Tup.units sig))) := rfl

private theorem siteTreesOfBlockHints_cons {rs ts : List Ty} {sig : List (List Ty)}
    (g : Sym × InlineHint → Option Sym)
    (b : Tup (fun _ => Unit) ts → Expr (fun _ => Unit) (fun _ => Unit) rs)
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) :
    siteTreesOfBlockHints g (.cons b bs) =
      siteTreeOfCallHints g (b (Tup.units ts)) :: siteTreesOfBlockHints g bs := rfl

private theorem siteTreeAt_siteTreesOfBlockHints (g : Sym × InlineHint → Option Sym)
    {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    {tys : List Ty} → (i : Member tys sig) →
    siteTreeAt (siteTreesOfBlockHints g bs) i =
      siteTreeOfCallHints g (bs.get i (Tup.units tys))
  | _, .cons _ _, _, .here => rfl
  | _, .cons _ bs, _, .there i => siteTreeAt_siteTreesOfBlockHints g bs i

private theorem splitSiteBlocks_map_callHints (g : Sym × InlineHint → Option Sym) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig),
      (∀ {ts} (i : Member ts sig) tl,
        splitSiteExpr ((exprCallSiteHints (bs.get i (Tup.units ts))).map g ++ tl)
          (bs.get i (Tup.units ts)) =
          (siteTreeOfCallHints g (bs.get i (Tup.units ts)), tl)) →
      ∀ tl, splitSiteBlocks ((blocksCallSiteHints bs).map g ++ tl) bs =
        (siteTreesOfBlockHints g bs, tl)
  | _, .nil, _, _ => rfl
  | _, .cons b bs, hbi, tl => by
      simp only [blocksCallSiteHints, List.map_append, List.append_assoc, splitSiteBlocks,
        siteTreesOfBlockHints_cons]
      have h0 : splitSiteExpr ((exprCallSiteHints (b (Tup.units _))).map g ++
          ((blocksCallSiteHints bs).map g ++ tl)) (b (Tup.units _)) =
          (siteTreeOfCallHints g (b (Tup.units _)), (blocksCallSiteHints bs).map g ++ tl) :=
        hbi .here ((blocksCallSiteHints bs).map g ++ tl)
      rw [h0, splitSiteBlocks_map_callHints g bs (fun i => hbi (.there i)) tl]

private theorem mem_blocksCallSiteHints_of_get {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig)
      {ts} (i : Member ts sig) {p : Sym × InlineHint},
      p ∈ exprCallSiteHints (bs.get i (Tup.units ts)) → p ∈ blocksCallSiteHints bs
  | _, .cons _ _, _, .here, _, hp => List.mem_append_left _ hp
  | _, .cons _ bs, _, .there i', _, hp =>
      List.mem_append_right _ (mem_blocksCallSiteHints_of_get bs i' hp)

private theorem splitSiteExpr_map_callHints (g : Sym × InlineHint → Option Sym) {rs : List Ty}
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) :
    ∀ tail,
      splitSiteExpr ((exprCallSiteHints e).map g ++ tail) e = (siteTreeOfCallHints g e, tail) := by
  induction e using Expr.induct with
  | let_ _ _ ih => intro tail; exact ih (Tup.units _) tail
  | roAddr _ _ ih => intro tail; exact ih () tail
  | fnAddr _ _ ih => intro tail; exact ih () tail
  | load _ _ _ ih => intro tail; exact ih () tail
  | store _ _ _ ih => intro tail; exact ih tail
  | call f args k ih =>
      intro tail
      simp only [exprCallSiteHints, List.map_cons, List.cons_append, splitSiteExpr,
        siteTreeOfCallHints_call]
      rw [ih (Tup.units _) tail]
  | callTable _ _ _ _ ih => intro tail; exact ih (Tup.units _) tail
  | callInd _ _ _ ih => intro tail; exact ih (Tup.units _) tail
  | stackalloc _ _ _ _ ihb ihk =>
      intro tail
      simp only [exprCallSiteHints, List.map_append, List.append_assoc, splitSiteExpr,
        siteTreeOfCallHints_stackalloc]
      rw [ihb () () _, ihk (Tup.units _) tail]
  | jnz c t e iht ihe =>
      intro tail
      simp only [exprCallSiteHints, List.map_append, List.append_assoc, splitSiteExpr,
        siteTreeOfCallHints_jnz]
      rw [iht _, ihe _]
  | jump _ _ | ret _ | exit _ _ | hlt => intro tail; rfl
  | @group sig bodies k ihb ihk =>
      intro tail
      simp only [exprCallSiteHints, List.map_append, List.append_assoc, splitSiteExpr,
        siteTreeOfCallHints_group]
      rw [splitSiteBlocks_map_callHints g (bodies (Tup.units sig))
            (fun i tl => ihb (Tup.units sig) i (Tup.units _) tl) _,
        ihk (Tup.units sig) tail]

private theorem blocks_eq_of_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → {b₁ b₂ : Blocks V L rs sig} →
    (∀ {ts} (i : Member ts sig) (xs : Tup V ts), b₁.get i xs = b₂.get i xs) → b₁ = b₂
  | _, .nil, .nil, _ => rfl
  | _, .cons f₁ bs₁, .cons f₂ bs₂, h => by
      have hf : f₁ = f₂ := funext fun xs => h .here xs
      have hbs : bs₁ = bs₂ := blocks_eq_of_get fun i xs => h (.there i) xs
      rw [hf, hbs]

private theorem inlineExpr_eq_self_of_no_match {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {cands : List Fn} {G : Ctx V (fun _ => Unit)} {D : Ctx L (fun _ => Unit)}
    {e₁ : Expr V L rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂)
    (hno : ∀ p ∈ exprCallSiteHints e₂,
      (p.2 != .noinline) = true → ∀ as bs, lookupCallee cands p.1 as bs = none) :
    inlineExpr cands e₁ = e₁ := by
  induction hwf using Wf.induct with
  | let_ _ _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.let_ _) (funext fun xs => ih xs (Tup.units _) hno)
  | roAddr sym _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.roAddr sym) (funext fun v => ih v () hno)
  | fnAddr sym _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.fnAddr sym) (funext fun v => ih v () hno)
  | load _ _ _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.load _ _) (funext fun v => ih v () hno)
  | store _ _ _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.store _ _) (ih hno)
  | @call _ _ f _ _ hint _ _ _ _ _ _ ih =>
      rw [inlineExpr_call]
      have hk : ∀ xs, inlineExpr cands _ = _ := fun xs =>
        ih xs (Tup.units _) (fun p hp => hno p (List.mem_cons_of_mem _ hp))
      cases hni : (hint == .noinline) with
      | true =>
          simp only [ite_true]
          exact congrArg (Expr.call f _ · hint) (funext hk)
      | false =>
          have hne : (hint != .noinline) = true := by simp [bne, hni]
          simp only [Bool.false_eq_true, ite_false, hno (f, hint) List.mem_cons_self hne]
          exact congrArg (Expr.call f _ · hint) (funext hk)
  | callTable tbl _ _ _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.callTable tbl _ _) (funext fun xs => ih xs (Tup.units _) hno)
  | callInd _ _ _ ih =>
      dsimp only [inlineExpr]
      exact congrArg (Expr.callInd _ _) (funext fun xs => ih xs (Tup.units _) hno)
  | stackalloc size align _ _ ihb ihk =>
      dsimp only [inlineExpr]
      congr 1
      · funext p d
        exact ihb p () d () (fun p hp => hno p (List.mem_append_left _ hp))
      · funext xs
        exact ihk xs (Tup.units _) (fun p hp => hno p (List.mem_append_right _ hp))
  | jnz _ _ _ iht ihe =>
      dsimp only [inlineExpr]
      rw [iht (fun p hp => hno p (List.mem_append_left _ hp)),
        ihe (fun p hp => hno p (List.mem_append_right _ hp))]
  | jump _ _ | ret _ | exit _ _ | hlt => rfl
  | @group _ _ sig b₁ b₂ _ _ _ _ ihb ihk =>
      dsimp only [inlineExpr]
      congr 1
      · funext Js
        exact blocks_eq_of_get fun i xs => by
          rw [inlineBlocks_get]
          exact ihb Js (Tup.units sig) i xs (Tup.units _) fun p hp =>
            hno p (List.mem_append_left _
              (mem_blocksCallSiteHints_of_get (b₂ (Tup.units sig)) i hp))
      · funext Js
        exact ihk Js (Tup.units sig) fun p hp => hno p (List.mem_append_right _ hp)

private theorem inlineExprSiteTree_eq_inlineExpr_of_wf
    {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {cands₁ cands₂ : List Fn} {cs : List Sym}
    {G : Ctx V (fun _ => Unit)} {D : Ctx L (fun _ => Unit)}
    {e₁ : Expr V L rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂)
    (hlook : ∀ p ∈ exprCallSiteHints e₂, (p.2 != .noinline) = true → ∀ as bs,
      (if cs.contains p.1 then lookupCallee cands₁ p.1 as bs else none) =
        lookupCallee cands₂ p.1 as bs) :
    inlineExprSiteTree cands₁
        (siteTreeOfCallHints
          (fun (f, h) => if h != .noinline && cs.contains f then some f else none) e₂) e₁ =
      inlineExpr cands₂ e₁ := by
  induction hwf using Wf.induct with
  | let_ _ _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.let_ _) (funext fun xs => ih xs (Tup.units _) hlook)
  | roAddr sym _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.roAddr sym) (funext fun v => ih v () hlook)
  | fnAddr sym _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.fnAddr sym) (funext fun v => ih v () hlook)
  | load _ _ _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.load _ _) (funext fun v => ih v () hlook)
  | store _ _ _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.store _ _) (ih hlook)
  | callTable tbl _ _ _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.callTable tbl _ _) (funext fun xs => ih xs (Tup.units _) hlook)
  | callInd _ _ _ ih =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      exact congrArg (Expr.callInd _ _) (funext fun xs => ih xs (Tup.units _) hlook)
  | stackalloc size align _ _ ihb ihk =>
      dsimp only [siteTreeOfCallHints, inlineExprSiteTree, inlineExpr]
      congr 1
      · funext p d
        exact ihb p () d () (fun p hp => hlook p (List.mem_append_left _ hp))
      · funext xs
        exact ihk xs (Tup.units _) (fun p hp => hlook p (List.mem_append_right _ hp))
  | @call _ _ f as bs hint _ _ _ _ _ _ ih =>
      dsimp only [siteTreeOfCallHints]
      rw [inlineExprSiteTree_call, inlineExpr_call]
      have hk : ∀ xs,
          inlineExprSiteTree cands₁
              (siteTreeOfCallHints
                (fun (f, h) => if h != .noinline && cs.contains f then some f else none) _) _ =
            inlineExpr cands₂ _ := fun xs =>
        ih xs (Tup.units _) (fun p hp => hlook p (List.mem_cons_of_mem _ hp))
      cases hni : (hint == .noinline) with
      | true =>
          have hne : (hint != .noinline) = false := by simp [bne, hni]
          simp only [hne, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
          exact congrArg (Expr.call f _ · hint) (funext hk)
      | false =>
          have hne : (hint != .noinline) = true := by simp [bne, hni]
          have hf := hlook (f, hint) List.mem_cons_self hne as bs
          simp only [hne, Bool.true_and, Bool.false_eq_true, ite_false]
          cases hc : cs.contains f with
          | false =>
              rw [hc] at hf
              simp only [Bool.false_eq_true, ite_false] at hf ⊢
              rw [← hf]
              exact congrArg (Expr.call f _ · hint) (funext hk)
          | true =>
              rw [hc] at hf
              simp only [ite_true, beq_self_eq_true] at hf ⊢
              rw [hf]
              cases lookupCallee cands₂ f as bs with
              | none => exact congrArg (Expr.call f _ · hint) (funext hk)
              | some callee =>
                  dsimp only
                  congr 1
                  funext _
                  congr 1
                  exact funext hk
  | jnz _ _ _ iht ihe =>
      rw [siteTreeOfCallHints_jnz]
      dsimp only [inlineExprSiteTree, inlineExpr]
      rw [iht (fun p hp => hlook p (List.mem_append_left _ hp)),
        ihe (fun p hp => hlook p (List.mem_append_right _ hp))]
  | jump _ _ | ret _ | exit _ _ | hlt => rfl
  | @group _ _ sig b₁ b₂ _ _ _ _ ihb ihk =>
      rw [siteTreeOfCallHints_group]
      dsimp only [inlineExprSiteTree, inlineExpr]
      congr 1
      · funext Js
        exact blocks_eq_of_get fun i xs => by
          rw [inlineBlocksSiteTree_get, inlineBlocks_get, siteTreeAt_siteTreesOfBlockHints]
          exact ihb Js (Tup.units sig) i xs (Tup.units _) fun p hp =>
            hlook p (List.mem_append_left _
              (mem_blocksCallSiteHints_of_get (b₂ (Tup.units sig)) i hp))
      · funext Js
        exact ihk Js (Tup.units sig) fun p hp => hlook p (List.mem_append_right _ hp)

private theorem sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns (plan : InlPlan) :
    ∀ {fns : List Fn} {nm : Sym},
      nm ∉ fns.map Fn.name → sitePlanFor (inlPlanToSitePlanFns plan fns) nm = []
  | [], _, _ => rfl
  | f :: rest, nm, hnot => by
      rw [List.map_cons, List.mem_cons, not_or] at hnot
      have hne : (f.name == nm) = false := beq_false_of_ne (Ne.symm hnot.1)
      dsimp only [inlPlanToSitePlanFns, List.filterMap_cons]
      cases (planFor plan f.name).isEmpty with
      | true =>
          simp only [ite_true]
          exact sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns plan hnot.2
      | false =>
          cases (fnInlPlanDecisions (planFor plan f.name) f).any Option.isSome with
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              exact sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns plan hnot.2
          | true =>
              simp only [Bool.false_eq_true, ite_false, ite_true, sitePlanFor, hne]
              exact sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns plan hnot.2

private theorem sitePlanFor_inlPlanToSitePlanFns (plan : InlPlan) :
    ∀ {fns : List Fn} {fn : Fn},
      (fns.map Fn.name).Nodup → fn ∈ fns →
      sitePlanFor (inlPlanToSitePlanFns plan fns) fn.name =
        if (planFor plan fn.name).isEmpty ||
            !(fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome then []
        else fnInlPlanDecisions (planFor plan fn.name) fn
  | [], _, _, hmem => nomatch hmem
  | f :: rest, fn, hnd, hmem => by
      rw [List.map_cons, List.nodup_cons] at hnd
      dsimp only [inlPlanToSitePlanFns, List.filterMap_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · cases hempty : (planFor plan fn.name).isEmpty with
        | true =>
            simp only [Bool.true_or, ite_true]
            exact sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns plan hnd.1
        | false =>
            cases hany : (fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome with
            | true =>
                simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false,
                  sitePlanFor, beq_self_eq_true, ite_true]
            | false =>
                simp only [Bool.not_false, Bool.false_or, ite_true]
                exact sitePlanFor_eq_nil_of_not_mem_inlPlanToSitePlanFns plan hnd.1
      · have hne : (f.name == fn.name) = false :=
          beq_false_of_ne fun eq => hnd.1 (eq ▸ List.mem_map_of_mem hrest)
        cases (planFor plan f.name).isEmpty with
        | true =>
            simp only [ite_true]
            exact sitePlanFor_inlPlanToSitePlanFns plan hnd.2 hrest
        | false =>
            cases (fnInlPlanDecisions (planFor plan f.name) f).any Option.isSome with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                exact sitePlanFor_inlPlanToSitePlanFns plan hnd.2 hrest
            | true =>
                simp only [Bool.false_eq_true, ite_false, ite_true, sitePlanFor, hne]
                exact sitePlanFor_inlPlanToSitePlanFns plan hnd.2 hrest

private theorem fn_inlineSite_eq_inline_of_inlPlan (plan : InlPlan) (cands : List Fn)
    {fn : Fn} (hwf : fn.Wf) :
    let ds :=
      if (planFor plan fn.name).isEmpty ||
          !(fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome then []
      else fnInlPlanDecisions (planFor plan fn.name) fn
    fn.inlineSite ((siteDecisionTargets ds).filterMap (lookupFnByName cands)) ds =
      fn.inline (selectPlanCands plan cands fn.name) := by
  intro ds
  dsimp only [Fn.inlineSite, Fn.inline]
  congr 1
  dsimp only [Func.inlineSite, Func.inline]
  have hwf0 := fun V L xs => hwf V (fun _ => Unit) L (fun _ => Unit) xs (Tup.units fn.as)
  cases hskip :
      ((planFor plan fn.name).isEmpty ||
        !(fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome) with
  | true =>
      have hds : ds = [] := by simp [ds, hskip]
      rw [hds]
      simp only [List.any_nil, Bool.not_false, ite_true]
      funext V L xs
      symm
      refine inlineExpr_eq_self_of_no_match (hwf0 V L xs) fun (f, h) hfh hni as bs => ?_
      dsimp only [selectPlanCands]
      rw [lookupCallee_filterMap_lookupFnByName]
      have hnot : (planFor plan fn.name).contains f = false := by
        rcases Bool.or_eq_true _ _ |>.mp hskip with hemp | hno
        · cases hcs : planFor plan fn.name with
          | nil => rfl
          | cons _ _ => rw [hcs] at hemp; cases hemp
        · rw [Bool.not_eq_true'] at hno
          cases hmem : (planFor plan fn.name).contains f with
          | false => rfl
          | true =>
              have hsome : some f ∈ fnInlPlanDecisions (planFor plan fn.name) fn := by
                dsimp only [fnInlPlanDecisions, fnCallSiteHints]
                refine List.mem_map.mpr ⟨(f, h), hfh, ?_⟩
                dsimp only at hni
                simp only [hni, hmem, Bool.and_self, ite_true]
              have htrue :
                  (fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome = true :=
                List.any_eq_true.mpr ⟨some f, hsome, rfl⟩
              rw [htrue] at hno
              cases hno
      rw [hnot]
      rfl
  | false =>
      have hds : ds = fnInlPlanDecisions (planFor plan fn.name) fn := by simp [ds, hskip]
      have hfalse := Bool.or_eq_false_iff.mp hskip
      have hany : (fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome = true := by
        cases h : (fnInlPlanDecisions (planFor plan fn.name) fn).any Option.isSome
        · rw [h] at hfalse; cases hfalse.2
        · rfl
      rw [hds, hany]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      funext V L xs
      have hsplit :
          (splitSiteExpr (fnInlPlanDecisions (planFor plan fn.name) fn)
            (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))).1 =
          siteTreeOfCallHints
            (fun (f, h) =>
              if h != .noinline && (planFor plan fn.name).contains f then some f else none)
            (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) := by
        have h := splitSiteExpr_map_callHints
          (fun (f, h) =>
            if h != .noinline && (planFor plan fn.name).contains f then some f else none)
          (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) []
        simpa [fnInlPlanDecisions, fnCallSiteHints] using congrArg Prod.fst h
      rw [hsplit]
      refine inlineExprSiteTree_eq_inlineExpr_of_wf (hwf0 V L xs)
        fun (f, h) hfh hni as bs => ?_
      dsimp only [selectPlanCands]
      rw [lookupCallee_filterMap_lookupFnByName, lookupCallee_filterMap_lookupFnByName]
      cases hcont : (planFor plan fn.name).contains f with
      | false => rfl
      | true =>
          have hmemTgt :
              f ∈ siteDecisionTargets (fnInlPlanDecisions (planFor plan fn.name) fn) := by
            dsimp only [siteDecisionTargets, fnInlPlanDecisions, fnCallSiteHints]
            refine List.mem_filterMap.mpr ⟨some f, ?_, rfl⟩
            dsimp only at hni
            exact List.mem_map.mpr ⟨(f, h), hfh, by simp only [hni, hcont, Bool.and_self, ite_true]⟩
          have hcontTgt :
              (siteDecisionTargets (fnInlPlanDecisions (planFor plan fn.name) fn)).contains f =
                true := by
            simpa using hmemTgt
          rw [hcontTgt]
          simp only [ite_true]

private theorem inlineFnsSitePlan_inlPlanToSitePlan_aux (plan : InlPlan) (fullFns : List Fn)
    (hnd : (fullFns.map Fn.name).Nodup) :
    ∀ (cands fns : List Fn),
      (∀ fn ∈ fns, fn ∈ fullFns) →
      (∀ fn ∈ fns, fn.Wf) →
      inlineFnsSitePlan (inlPlanToSitePlanFns plan fullFns) cands fns =
        inlineFnsPlan plan cands fns
  | _, [], _, _ => rfl
  | cands, fn :: rest, hsub, hwf => by
      have hmem : fn ∈ fullFns := hsub fn List.mem_cons_self
      have hsp := sitePlanFor_inlPlanToSitePlanFns plan hnd hmem
      have hstep :
          fn.inlineSite (selectSitePlanCands (inlPlanToSitePlanFns plan fullFns) cands fn.name)
              (sitePlanFor (inlPlanToSitePlanFns plan fullFns) fn.name) =
            fn.inline (selectPlanCands plan cands fn.name) := by
        dsimp only [selectSitePlanCands]
        rw [hsp]
        exact fn_inlineSite_eq_inline_of_inlPlan plan cands (hwf fn List.mem_cons_self)
      dsimp only [inlineFnsSitePlan, inlineFnsPlan]
      rw [hstep]
      exact congrArg (_ :: ·)
        (inlineFnsSitePlan_inlPlanToSitePlan_aux plan fullFns hnd _ rest
          (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
          (fun g hg => hwf g (List.mem_cons_of_mem _ hg)))

/-- Exact equivalence of `inlPlanToSitePlanFns`: for any nodup, well-formed function list,
`inlineFnsSitePlan` with the adapted `SiteInlPlan` produces the exact same functions as
`inlineFnsPlan`. -/
theorem inlineFnsSitePlan_inlPlanToSitePlan (plan : InlPlan) (cands fns : List Fn)
    (hnd : (fns.map Fn.name).Nodup) (hwf : ∀ fn ∈ fns, fn.Wf) :
    inlineFnsSitePlan (inlPlanToSitePlanFns plan fns) cands fns =
      inlineFnsPlan plan cands fns :=
  inlineFnsSitePlan_inlPlanToSitePlan_aux plan fns hnd cands fns (fun _ h => h) hwf

/-- Whole-module equivalence of the legacy `InlPlan` adapter `inlPlanToSitePlan`. -/
theorem Module.inlineSitePlan_inlPlanToSitePlan (M : Module) (plan : InlPlan)
    (hnd : (M.fns.map Fn.name).Nodup) (hwf : ∀ fn ∈ M.fns, fn.Wf) :
    M.inlineSitePlan (inlPlanToSitePlan plan M) = M.inlinePlan plan := by
  dsimp only [Module.inlineSitePlan, Module.inlinePlan, inlPlanToSitePlan]
  rw [inlineFnsSitePlan_inlPlanToSitePlan plan [] M.fns hnd hwf]

/-- Lift any legacy `InlSeg` certificate into a `SiteInlSeg` certificate with zero re-inlining. -/
@[expose] def SiteInlSeg.ofInlSeg (s : InlSeg)
    (hnd : (s.srcFns.map Fn.name).Nodup) (hwf : ∀ fn ∈ s.srcFns, fn.Wf) : SiteInlSeg where
  srcFns := s.srcFns
  plan := inlPlanToSitePlanFns s.plan s.srcFns
  depsExports := s.depsExports
  flatFns := s.flatFns
  fns := s.fns
  fns_flat_eq := s.fns_flat_eq
  inl_eq :=
    s.inl_eq.trans
      (inlineFnsSitePlan_inlPlanToSitePlan s.plan s.depsExports s.srcFns hnd hwf).symm

end LeanQbe.T
