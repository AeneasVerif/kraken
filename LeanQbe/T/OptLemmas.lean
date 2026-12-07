module

public import LeanQbe.T.Opt
public import LeanQbe.T.Wf
public import LeanQbe.T.WP
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.GvnLemmas
public import LeanQbe.T.InlineLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CanonLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.OptFlatLoadGatherLemmas1
import LeanQbe.T.PeelLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.CopyWidenLemmas
import LeanQbe.T.AssumeBitsLemmas

/-!
# Correctness of the Staged Typed-IR Mid-End Pipeline

Composes relational well-formedness (`*_wf`) and WP refinement (`*_spec`) across `Func.opt`,
`Func.earlyOpt`, `Func.lateOpt`, `Fn.renorm`, and `Module.optInline`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Verified `FuncPass` Pipeline Composition Helper -/

private structure FuncPass (as rs : List Ty) where
  run : Func as rs → Func as rs
  wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf
  spec : ∀ {f : Func as rs}, f.Wf → ∀ {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost}, Func.spec Γ f xs m Q X → Func.spec Γ (run f) xs m Q X

private def FuncPass.when {as rs : List Ty} (en : Bool) (p : FuncPass as rs) : FuncPass as rs where
  run f := if en then p.run f else f
  wf hf := by
    cases en
    · exact hf
    · exact p.wf hf
  spec := fun {_} hf {_ _ _ _ _} hs => by
    cases en
    · exact hs
    · exact p.spec hf hs

private def FuncPass.whenPred {as rs : List Ty} (en : Bool) (pred : Func as rs → Bool)
    (p : FuncPass as rs) : FuncPass as rs where
  run f := if en && pred f then p.run f else f
  wf {f} hf := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.wf hf
    · exact hf
  spec {f} hf {_ _ _ _ _} hs := by
    by_cases h : (en && pred f) = true <;>
      simp only [h, ↓reduceIte, Bool.false_eq_true]
    · exact p.spec hf hs
    · exact hs

private def FuncPass.runList {as rs : List Ty} (ps : List (FuncPass as rs)) (f : Func as rs) :
    Func as rs :=
  ps.foldl (fun cur p => p.run cur) f

private theorem FuncPass.runList_wf {as rs : List Ty} :
    ∀ (ps : List (FuncPass as rs)) {f : Func as rs}, f.Wf → (FuncPass.runList ps f).Wf
  | [], _, hf => hf
  | p :: ps, _, hf => FuncPass.runList_wf ps (p.wf hf)

private theorem FuncPass.runList_spec {as rs : List Ty} :
    ∀ (ps : List (FuncPass as rs)) {f : Func as rs}, f.Wf → ∀ {Γ : Env}
      {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost},
      Func.spec Γ f xs m Q X → Func.spec Γ (FuncPass.runList ps f) xs m Q X
  | [], _, _, _, _, _, _, _, hs => hs
  | p :: ps, _, hf, _, _, _, _, _, hs => FuncPass.runList_spec ps (p.wf hf) (p.spec hf hs)

private abbrev fpOf {as rs : List Ty} (run : Func as rs → Func as rs)
    (wf : ∀ {f : Func as rs}, f.Wf → (run f).Wf)
    (spec : ∀ {f : Func as rs}, f.Wf → ∀ {Γ xs m Q X},
      Func.spec Γ f xs m Q X → Func.spec Γ (run f) xs m Q X) : FuncPass as rs :=
  ⟨run, wf, spec⟩

private def optPasses (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.gvn Func.gvn_wf Func.gvn_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf (Func.dceP · 0) (fun hf => Func.dceP_wf hf)
      (fun {_} hf {_ _ _ _ _} h => Func.dceP_spec hf h) ]

/-- The legacy mid-end pipeline preserves well-formedness across every pass. -/
theorem Func.opt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.opt f).Wf :=
  FuncPass.runList_wf (optPasses as rs) hf

/-- The legacy mid-end pipeline refines function contracts across every pass. -/
theorem Func.opt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.opt f) xs m Q X :=
  FuncPass.runList_spec (optPasses as rs) hf h

/-- `Func.simplifyGroupFast` preserves well-formedness. -/
theorem Func.simplifyGroupFast_wf {as rs : List Ty} (f : Func as rs) :
    (Func.simplifyGroupFast f).Wf := by
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases h : hasSimpGroup (reifyFunc f) <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> exact Func.renorm_wf _

/-- `Func.simplifyGroupFast` refines function contracts. -/
theorem Func.simplifyGroupFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.simplifyGroupFast f) xs m Q X := by
  have hwf := Func.renorm_wf f
  have hsp := Func.renorm_spec hf h
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases hc : hasSimpGroup (reifyFunc f) <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_spec (Func.simplifyGroupPlan_wf hwf) (Func.simplifyGroupPlan_spec hwf hsp)
  · exact hsp

/-- `Func.peelFastWith` preserves well-formedness. -/
theorem Func.peelFastWith_wf (budget maxSize : Nat) {as rs : List Ty} (f : Func as rs) :
    (Func.peelFastWith budget maxSize f).Wf := by
  rw [Func.peelFastWith_eq budget maxSize]
  dsimp only
  by_cases h : (0 < tflatLoops (reifyFunc f) && tflatLoops (reifyFunc f) ≤ 1 &&
      tflatSize (reifyFunc f) ≤ maxSize) = true <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> exact Func.renorm_wf _

/-- `Func.peelFastWith` refines function contracts. -/
theorem Func.peelFastWith_spec (budget maxSize : Nat) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.peelFastWith budget maxSize f) xs m Q X := by
  have hwf := Func.renorm_wf f
  have hsp := Func.renorm_spec hf h
  rw [Func.peelFastWith_eq budget maxSize]
  dsimp only
  by_cases hc : (0 < tflatLoops (reifyFunc f) && tflatLoops (reifyFunc f) ≤ 1 &&
      tflatSize (reifyFunc f) ≤ maxSize) = true <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_spec (Func.peel_wf hwf budget) (Func.peel_spec hwf budget hsp)
  · exact hsp

/-- `Func.peelFast` preserves well-formedness. -/
theorem Func.peelFast_wf {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) :
    (Func.peelFast f budget).Wf := by
  rw [Func.peelFast_def f budget]
  exact Func.peelFastWith_wf budget 40 f

/-- `Func.peelFast` refines function contracts. -/
theorem Func.peelFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} (budget : Nat := 24)
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.peelFast f budget) xs m Q X := by
  rw [Func.peelFast_def f budget]
  exact Func.peelFastWith_spec budget 40 hf h

theorem tupValBeq_eq_true_iff : {ts : List Ty} → (a b : Tup Val ts) →
    tupValBeq a b = true ↔ a = b
  | [], (), () => ⟨fun _ => rfl, fun _ => rfl⟩
  | t :: _, (a, as), (b, bs) => by
    dsimp only [tupValBeq]
    rw [Bool.and_eq_true, tupValBeq_eq_true_iff as bs]
    cases h : Val.decEq t a b with
    | isTrue hab =>
      subst hab; simp
    | isFalse hne =>
      simp [hne]

theorem vals_tupOfImm : {ts : List Ty} → (cs : Tup Val ts) → vals (tupOfImm (V := Val) cs) = cs
  | [], () => rfl
  | _ :: _, (c, cs) => congrArg (c, ·) (vals_tupOfImm cs)

theorem tupImm?_eq_some_vals : {ts : List Ty} → {vs : Tup (Arg Val) ts} → {cs : Tup Val ts} →
    tupImm? vs = some cs → vals vs = cs
  | [], (), (), _ => rfl
  | _ :: _, (.var _, _), _, h => by cases h
  | _ :: _, (.imm c, rest), (c', cs'), h => by
    dsimp only [tupImm?] at h
    cases hr : tupImm? rest with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg (c, ·) (tupImm?_eq_some_vals hr)

theorem tupImm?_eq_of_trel {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    {ts : List Ty} → {vs₁ : Tup (Arg V₁) ts} → {vs₂ : Tup (Arg V₂) ts} →
    TRel (ArgRel G) vs₁ vs₂ → tupImm? vs₁ = tupImm? vs₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons ha has => by
    cases ha with
    | var _ => rfl
    | imm c => dsimp only [tupImm?]; rw [tupImm?_eq_of_trel has]

theorem TRel.tupOfImm_mem {V₁ V₂ : Ty → Type} {G : Ctx V₁ V₂} :
    {ts : List Ty} → (cs : Tup Val ts) → TRel (ArgRel G) (tupOfImm cs) (tupOfImm cs)
  | [], () => .nil
  | _ :: _, (c, cs) => .cons (.imm c) (TRel.tupOfImm_mem cs)

theorem lookupConstLbl_rel {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {D : Ctx L₁ L₂} :
    (consts : List (Tup Val rs)) →
    {cLbls₁ : Tup L₁ (constRetSig consts)} → {cLbls₂ : Tup L₂ (constRetSig consts)} →
    (∀ p ∈ Tup.zip cLbls₁ cLbls₂, p ∈ D) →
    ∀ v, match lookupConstLbl consts cLbls₁ v, lookupConstLbl consts cLbls₂ v with
      | some l₁, some l₂ => ⟨[], l₁, l₂⟩ ∈ D
      | none, none => True
      | _, _ => False
  | [], (), (), _, _ => trivial
  | c :: cs, (l₁, ls₁), (l₂, ls₂), hsub, v => by
    dsimp only [lookupConstLbl]
    cases tupValBeq c v with
    | true => exact hsub _ List.mem_cons_self
    | false =>
      exact lookupConstLbl_rel cs
        (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) v

theorem mkConstRetBlocks_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {exit₁ : L₁ rs} {exit₂ : L₂ rs}
    (hexit : ⟨rs, exit₁, exit₂⟩ ∈ D) :
    (consts : List (Tup Val rs)) →
    WfB G D (mkConstRetBlocks exit₁ consts) (mkConstRetBlocks exit₂ consts)
  | [] => .nil
  | c :: cs =>
    .cons (fun () () => .jump hexit (TRel.tupOfImm_mem c)) (mkConstRetBlocks_wf hexit cs)

theorem Blocks.mergeRetsWith_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (exit_lbl : L rs) (consts : List (Tup Val rs)) (cLbls : Tup L (constRetSig consts)) :
    {sig : List (List Ty)} → {bs : Blocks V L rs sig} →
    {ts : List Ty} → (i : Member ts sig) → (xs : Tup V ts) →
    (bs.mergeRetsWith exit_lbl consts cLbls).get i xs =
      (bs.get i xs).mergeRetsWith exit_lbl consts cLbls
  | _, .cons _ _, _, .here, _ => rfl
  | _, .cons _ _, _, .there i, xs => Blocks.mergeRetsWith_get exit_lbl consts cLbls i xs

theorem Blocks.mergeRets_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (exit_lbl : L rs) {sig : List (List Ty)} {bs : Blocks V L rs sig}
    {ts : List Ty} (i : Member ts sig) (xs : Tup V ts) :
    (bs.mergeRets exit_lbl).get i xs = (bs.get i xs).mergeRets exit_lbl :=
  Blocks.mergeRetsWith_get exit_lbl [] () i xs

theorem Expr.mergeRetsWith_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {exit₁ : L₁ rs} {exit₂ : L₂ rs}
    (consts : List (Tup Val rs))
    {cLbls₁ : Tup L₁ (constRetSig consts)} {cLbls₂ : Tup L₂ (constRetSig consts)}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (hexit : ⟨rs, exit₁, exit₂⟩ ∈ D)
    (hcLbls : ∀ p ∈ Tup.zip cLbls₁ cLbls₂, p ∈ D)
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    Wf G D (e₁.mergeRetsWith exit₁ consts cLbls₁) (e₂.mergeRetsWith exit₂ consts cLbls₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    exact .let_ hop fun xs₁ xs₂ => ih xs₁ xs₂ hexit hcLbls
  | load t ha _ ih =>
    exact .load t ha fun v₁ v₂ => ih v₁ v₂ hexit hcLbls
  | store hv ha _ ih =>
    exact .store hv ha (ih hexit hcLbls)
  | call f hargs _ ih =>
    exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ hexit hcLbls
  | jnz hc _ _ iht ihe =>
    exact .jnz hc (iht hexit hcLbls) (ihe hexit hcLbls)
  | jump hj hargs =>
    exact .jump hj hargs
  | ret hvs =>
    dsimp only [Expr.mergeRetsWith]
    rw [tupImm?_eq_of_trel hvs]
    cases hv : tupImm? _ with
    | none => exact .jump hexit hvs
    | some v =>
      dsimp only
      have hrel := lookupConstLbl_rel consts hcLbls v
      cases h1 : lookupConstLbl consts cLbls₁ v <;> cases h2 : lookupConstLbl consts cLbls₂ v <;>
        rw [h1, h2] at hrel
      · exact .jump hexit hvs
      · exact False.elim hrel
      · exact False.elim hrel
      · exact .jump hrel .nil
  | exit f hargs =>
    exact .exit f hargs
  | hlt =>
    exact .hlt
  | group _ _ ihb ihk =>
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ?_)
    · simp only [Blocks.mergeRetsWith_get]
      exact ihb Js₁ Js₂ i xs₁ xs₂ (List.mem_append_right _ hexit)
        (fun p hp => List.mem_append_right _ (hcLbls p hp))
    · exact ihk Js₁ Js₂ (List.mem_append_right _ hexit)
        (fun p hp => List.mem_append_right _ (hcLbls p hp))

theorem Expr.mergeRets_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {exit₁ : L₁ rs} {exit₂ : L₂ rs}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (hexit : ⟨rs, exit₁, exit₂⟩ ∈ D)
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    Wf G D (e₁.mergeRets exit₁) (e₂.mergeRets exit₂) :=
  Expr.mergeRetsWith_wf [] hexit (fun _ hp => nomatch hp) hwf

/-- `Func.mergeRets` preserves well-formedness. -/
theorem Func.mergeRets_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.mergeRets f).Wf := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · intro V₁ V₂ L₁ L₂ xs₁ xs₂
    dsimp only
    refine .group (sig := rs :: constRetSig (sharedRetConsts (reifyFunc f)))
      (fun (exit₁, cLbls₁) (exit₂, cLbls₂) =>
        .cons (fun r₁ r₂ => .ret (TRel.toArgTup_mem r₁ r₂))
          (mkConstRetBlocks_wf List.mem_cons_self _))
      (fun (exit₁, cLbls₁) (exit₂, cLbls₂) => ?_)
    have hf_weaken := (hf V₁ V₂ L₁ L₂ xs₁ xs₂).weaken_D
      (D' := ⟨rs, exit₁, exit₂⟩ :: Tup.zip cLbls₁ cLbls₂) (by intro _ hp; nomatch hp)
    simpa only [Tup.zip, List.cons_append, List.append_nil] using
      Expr.mergeRetsWith_wf (sharedRetConsts (reifyFunc f)) List.mem_cons_self
        (fun p hp => List.mem_cons_of_mem _ hp) hf_weaken
  · exact hf

theorem lookupConstLbl_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (hexit : ∀ vs m, Q vs m → exit_lbl vs m) :
    (consts : List (Tup Val rs)) → (cLbls : Tup Cont (constRetSig consts)) →
    Closed Γ Q X (mkConstRetBlocks exit_lbl consts) cLbls →
    ∀ v cl, lookupConstLbl consts cLbls v = some cl → ∀ m, Q v m → cl () m
  | [], _, _, _, _, h, _, _ => by cases h
  | c :: cs, (l, ls), hClosed, v, cl, hlook, m, hq => by
    dsimp only [lookupConstLbl] at hlook
    cases hbeq : tupValBeq c v with
    | true =>
      rw [hbeq] at hlook; injection hlook with hlook; subst hlook
      have hcv : c = v := (tupValBeq_eq_true_iff c v).mp hbeq
      subst hcv
      have h1 := hClosed.1 () m
      change exit_lbl (vals (tupOfImm c)) m → l () m at h1
      rw [vals_tupOfImm] at h1
      exact h1 (hexit c m hq)
    | false =>
      rw [hbeq] at hlook
      exact lookupConstLbl_wp hexit cs ls hClosed.2 v cl hlook m hq

theorem Expr.mergeRetsWith_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (consts : List (Tup Val rs))
    {cLbls : Tup Cont (constRetSig consts)}
    (hexit : ∀ vs m, Q vs m → exit_lbl vs m)
    (hconsts : ∀ v cl, lookupConstLbl consts cLbls v = some cl → ∀ m, Q v m → cl () m)
    (e : Expr Val Cont rs) :
    ∀ m, wp Γ Q X e m → wp Γ Q X (e.mergeRetsWith exit_lbl consts cLbls) m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro m h
    dsimp only [Expr.mergeRetsWith, wp] at h ⊢
    exact Op.wp_mono (fun r => ih r m) h
  | load t a k ih =>
    intro m ⟨v, hv, h⟩
    dsimp only [Expr.mergeRetsWith, wp]
    exact ⟨v, hv, ih v m h⟩
  | store v a k ih =>
    intro m ⟨hok, h⟩
    dsimp only [Expr.mergeRetsWith, wp]
    exact ⟨hok, ih (storeMem m _ a.val v.val) h⟩
  | call f args k ih =>
    intro m ⟨P, E, hG, hP, hE⟩
    dsimp only [Expr.mergeRetsWith, wp]
    exact ⟨P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | jnz c t e iht ihe =>
    intro m h
    dsimp only [Expr.mergeRetsWith, wp]
    exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
  | jump j args =>
    intro m h
    exact h
  | ret vs =>
    intro m h
    dsimp only [Expr.mergeRetsWith, wp] at h ⊢
    cases hv : tupImm? vs with
    | none => exact hexit (vals vs) m h
    | some v =>
      dsimp only
      cases hlook : lookupConstLbl consts cLbls v with
      | none => exact hexit (vals vs) m h
      | some cl =>
        have hveq : vals vs = v := tupImm?_eq_some_vals hv
        exact hconsts v cl hlook m (hveq ▸ h)
  | exit f args =>
    intro m h
    exact h
  | hlt =>
    intro m h
    exact h
  | group bodies k ihb ihk =>
    intro m h Js hc
    dsimp only [Expr.mergeRetsWith, wp]
    refine ihk Js m (h Js ?_)
    rw [closed_iff] at hc ⊢
    intro ts i xs m' hb
    have hc' := hc i xs m'
    dsimp only at hc'
    rw [Blocks.mergeRetsWith_get] at hc'
    exact hc' (ihb Js i xs m' hb)

theorem Expr.mergeRets_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (hexit : ∀ vs m, Q vs m → exit_lbl vs m)
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ Q X (e.mergeRets exit_lbl) m :=
  Expr.mergeRetsWith_wp [] hexit (fun _ _ h => by cases h) e

/-- `Func.mergeRets` refines function contracts. -/
theorem Func.mergeRets_spec {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.mergeRets f) xs m Q X := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · dsimp only [Func.spec, Func.wp, wp]
    intro (exit_lbl, cLbls) hClosed
    dsimp only [Closed] at hClosed
    have hexit : ∀ vs m', Q vs m' → exit_lbl vs m' := by
      intro vs m' hq
      have h1 := hClosed.1 vs m'
      change (Q (vals (toArgTup vs)) m' → exit_lbl vs m') at h1
      rw [toArgTup_vals] at h1
      exact h1 hq
    have hconsts := lookupConstLbl_wp hexit (sharedRetConsts (reifyFunc f)) cLbls hClosed.2
    exact Expr.mergeRetsWith_wp (sharedRetConsts (reifyFunc f)) hexit hconsts (f Val Cont xs) m h
  · exact h

private def earlyCorePasses (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.canon Func.canon_wf Func.canon_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.gvn Func.gvn_wf Func.gvn_spec
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec ]

/-- `Func.earlyCore` preserves well-formedness. -/
theorem Func.earlyCore_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.earlyCore f).Wf := by
  rw [Func.earlyCore_eq]
  exact FuncPass.runList_wf (earlyCorePasses as rs) hf

/-- `Func.earlyCore` refines function contracts. -/
theorem Func.earlyCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyCore f) xs m Q X := by
  rw [Func.earlyCore_eq]
  exact FuncPass.runList_spec (earlyCorePasses as rs) hf h

private def fpDcePCfg {as rs : List Ty} (cfg : OptConfig) : FuncPass as rs where
  run f :=
    if cfg.dceP then
      let rds := if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f) then 0 else cfg.dcePRounds
      Func.dceP f rds
    else f
  wf hf := by
    cases cfg.dceP
    · exact hf
    · exact Func.dceP_wf hf _
  spec := fun {_} hf {_ _ _ _ _} hs => by
    cases cfg.dceP
    · exact hs
    · exact Func.dceP_spec hf hs _

private def fpRenorm {as rs : List Ty} : FuncPass as rs where
  run := Func.renorm
  wf _ := Func.renorm_wf _
  spec := fun {_} hf {_ _ _ _ _} hs => Func.renorm_spec hf hs

private def earlyOptPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.earlyCore Func.earlyCore_wf Func.earlyCore_spec
  , FuncPass.whenPred cfg.ifOpt
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf Func.ifOpt Func.ifOpt_wf Func.ifOpt_spec)
  , FuncPass.when cfg.simplifyGroup
      (fpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_spec)
  , FuncPass.when cfg.peel
      (fpOf (Func.peelFastWith cfg.peelBudget cfg.peelMaxSize)
        (fun {_} _ => Func.peelFastWith_wf _ _ _)
        (Func.peelFastWith_spec _ _))
  , FuncPass.whenPred cfg.zeroPeel
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.zeroPeelWith { peelBudget := cfg.zeroPeelBudget })
        (Func.zeroPeelWith_wf _) (Func.zeroPeelWith_spec _))
  , fpOf Func.copy Func.copy_wf Func.copy_spec
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpDcePCfg cfg
  , fpRenorm ]

/-- Config-parameterized pre-`Legal` mid-end (`Func.earlyOptWith`) preserves well-formedness. -/
theorem Func.earlyOptWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.earlyOptWith cfg f).Wf := by
  rw [Func.earlyOptWith_eq]
  cases !cfg.enableEarly <;> exact Func.renorm_wf _

/-- Config-parameterized pre-`Legal` mid-end (`Func.earlyOptWith`) refines function contracts. -/
theorem Func.earlyOptWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyOptWith cfg f) xs m Q X := by
  rw [Func.earlyOptWith_eq]
  by_cases he : cfg.enableEarly = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact FuncPass.runList_spec (earlyOptPasses cfg as rs) hf h
  · simp only [he, Bool.not_false, ↓reduceIte]
    exact Func.renorm_spec hf h

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) preserves well-formedness. -/
theorem Func.earlyOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.earlyOpt f).Wf := by
  rw [Func.earlyOpt_eq]
  exact Func.earlyOptWith_wf {} hf

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) refines function contracts across every pass. -/
theorem Func.earlyOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyOpt f) xs m Q X := by
  rw [Func.earlyOpt_eq]
  exact Func.earlyOptWith_spec {} hf h

private def lateCorePrePasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpOf Func.canon Func.canon_wf Func.canon_spec
  , FuncPass.when cfg.divConst (fpOf Func.divConst Func.divConst_wf Func.divConst_spec)
  , fpOf Func.copy Func.copy_wf Func.copy_spec ]

/-- `Func.lateCorePreWith` preserves well-formedness. -/
theorem Func.lateCorePreWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePreWith cfg f).Wf := by
  rw [Func.lateCorePreWith_eq]
  exact FuncPass.runList_wf (lateCorePrePasses cfg as rs) hf

/-- `Func.lateCorePreWith` refines function contracts. -/
theorem Func.lateCorePreWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePreWith cfg f) xs m Q X := by
  rw [Func.lateCorePreWith_eq]
  exact FuncPass.runList_spec (lateCorePrePasses cfg as rs) hf h

/-- `Func.lateCorePre` preserves well-formedness. -/
theorem Func.lateCorePre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePre f).Wf := by
  rw [Func.lateCorePre_def]
  exact Func.lateCorePreWith_wf {} hf

/-- `Func.lateCorePre` refines function contracts. -/
theorem Func.lateCorePre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePre f) xs m Q X := by
  rw [Func.lateCorePre_def]
  exact Func.lateCorePreWith_spec {} hf h

private def lateCorePostPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.memLoad (fpOf Func.memLoad Func.memLoad_wf Func.memLoad_spec)
  , FuncPass.when cfg.loadGather
      (fpOf Func.loadGather (fun {_} _ => Func.loadGather_wf _) Func.loadGather_spec)
  , FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec)
  , FuncPass.when cfg.assumeBits (fpOf Func.assumeBits Func.assumeBits_wf Func.assumeBits_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec ]

/-- `Func.lateCorePostWith` preserves well-formedness. -/
theorem Func.lateCorePostWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateCorePostWith cfg f).Wf := by
  rw [Func.lateCorePostWith_eq]
  exact FuncPass.runList_wf (lateCorePostPasses cfg as rs) hf

/-- `Func.lateCorePostWith` refines function contracts. -/
theorem Func.lateCorePostWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePostWith cfg f) xs m Q X := by
  rw [Func.lateCorePostWith_eq]
  exact FuncPass.runList_spec (lateCorePostPasses cfg as rs) hf h

/-- `Func.lateCorePost` preserves well-formedness. -/
theorem Func.lateCorePost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePost f).Wf := by
  rw [Func.lateCorePost_def]
  exact Func.lateCorePostWith_wf {} hf

/-- `Func.lateCorePost` refines function contracts. -/
theorem Func.lateCorePost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePost f) xs m Q X := by
  rw [Func.lateCorePost_def]
  exact Func.lateCorePostWith_spec {} hf h

/-- `Func.lateCore` preserves well-formedness. -/
theorem Func.lateCore_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCore f).Wf := by
  rw [Func.lateCore_eq, ← Func.lateCorePre_eq, ← Func.lateCorePost_eq]
  exact Func.lateCorePost_wf (Func.renorm_wf _)

/-- `Func.lateCore` refines function contracts. -/
theorem Func.lateCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCore f) xs m Q X := by
  rw [Func.lateCore_eq, ← Func.lateCorePre_eq, ← Func.lateCorePost_eq]
  exact FuncPass.runList_spec
    [ fpOf Func.lateCorePre Func.lateCorePre_wf Func.lateCorePre_spec
    , fpRenorm
    , fpOf Func.lateCorePost Func.lateCorePost_wf Func.lateCorePost_spec ] hf h

private def lateCfgPrePasses (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.ifOpt
      (fpOf Func.ifOptBits (fun hf => Func.ifOptBits_wf hf) Func.ifOptBits_spec)
  , FuncPass.when cfg.simplifyGroup
      (fpOf Func.simplifyGroupFast (fun {_} _ => Func.simplifyGroupFast_wf _)
        Func.simplifyGroupFast_spec)
  , FuncPass.when cfg.assumeElim
      (fpOf Func.assumeElim (fun hf => Func.assumeElim_wf hf) Func.assumeElim_spec)
  , FuncPass.when cfg.deadLoadElim
      (fpOf Func.deadLoadElim Func.deadLoadElim_wf Func.deadLoadElim_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , FuncPass.whenPred cfg.copyWiden
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.copyWidenWith { useVec16 })
        (Func.copyWidenWith_wf _) (Func.copyWidenWith_spec _))
  , FuncPass.when cfg.addrRange
      (fpOf (Func.addrRangeOptWith foldAddrDisp)
        (Func.addrRangeOptWith_wf foldAddrDisp) (Func.addrRangeOptWith_spec foldAddrDisp))
  , FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec) ]

/-- `Func.lateCfgPreWithCfg` preserves well-formedness. -/
theorem Func.lateCfgPreWithCfg_wf (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) : (Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f).Wf := by
  rw [Func.lateCfgPreWithCfg_eq]
  exact FuncPass.runList_wf (lateCfgPrePasses cfg foldAddrDisp useVec16 as rs) hf

/-- `Func.lateCfgPreWithCfg` refines function contracts. -/
theorem Func.lateCfgPreWithCfg_spec (cfg : OptConfig) (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty}
    {f : Func as rs} (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCfgPreWithCfg cfg foldAddrDisp useVec16 f) xs m Q X := by
  rw [Func.lateCfgPreWithCfg_eq]
  exact FuncPass.runList_spec (lateCfgPrePasses cfg foldAddrDisp useVec16 as rs) hf h

/-- `Func.lateCfgPreWith` preserves well-formedness. -/
theorem Func.lateCfgPreWith_wf (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateCfgPreWith foldAddrDisp useVec16 f).Wf := by
  rw [Func.lateCfgPreWith_eq]
  exact Func.lateCfgPreWithCfg_wf {} foldAddrDisp useVec16 hf

/-- `Func.lateCfgPreWith` refines function contracts. -/
theorem Func.lateCfgPreWith_spec (foldAddrDisp useVec16 : Bool)
    {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCfgPreWith foldAddrDisp useVec16 f) xs m Q X := by
  rw [Func.lateCfgPreWith_eq]
  exact Func.lateCfgPreWithCfg_spec {} foldAddrDisp useVec16 hf h

/-- `Func.lateCfgPre` preserves well-formedness. -/
theorem Func.lateCfgPre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPre f).Wf := by
  rw [Func.lateCfgPre_eq]
  exact Func.lateCfgPreWith_wf false false hf

/-- `Func.lateCfgPre` refines function contracts. -/
theorem Func.lateCfgPre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPre f) xs m Q X := by
  rw [Func.lateCfgPre_eq]
  exact Func.lateCfgPreWith_spec false false hf h

private def lateCfgPostPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.whenPred cfg.licm
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf Func.licm Func.licm_wf Func.licm_spec)
  , fpDcePCfg cfg ]

/-- `Func.lateCfgPostWith` preserves well-formedness. -/
theorem Func.lateCfgPostWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPostWith cfg f).Wf := by
  rw [Func.lateCfgPostWith_eq]
  exact FuncPass.runList_wf (lateCfgPostPasses cfg as rs) hf

/-- `Func.lateCfgPostWith` refines function contracts. -/
theorem Func.lateCfgPostWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPostWith cfg f) xs m Q X := by
  rw [Func.lateCfgPostWith_eq]
  exact FuncPass.runList_spec (lateCfgPostPasses cfg as rs) hf h

/-- `Func.lateCfgPost` preserves well-formedness. -/
theorem Func.lateCfgPost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPost f).Wf := by
  rw [Func.lateCfgPost_eq]
  exact Func.lateCfgPostWith_wf {} hf

/-- `Func.lateCfgPost` refines function contracts. -/
theorem Func.lateCfgPost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPost f) xs m Q X := by
  rw [Func.lateCfgPost_eq]
  exact Func.lateCfgPostWith_spec {} hf h

private def fpLoopRotate {as rs : List Ty} (cfg : OptConfig) : FuncPass as rs :=
  FuncPass.whenPred cfg.loopRotate
    (fun g => !cfg.skipLeafLoopPasses || 0 < tflatLoops (reifyFunc g))
    (fpOf Func.loopRotate Func.loopRotate_wf
      (fun {_} hf {_ _ _ _ _} h => Func.loopRotate_spec hf _ h))

/-- `Func.lateLoopRotateWith` preserves well-formedness. -/
theorem Func.lateLoopRotateWith_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateLoopRotateWith cfg f).Wf := by
  rw [Func.lateLoopRotateWith_eq]
  exact (fpLoopRotate cfg).wf (Func.lateCfgPostWith_wf cfg hf)

/-- `Func.lateLoopRotateWith` refines function contracts. -/
theorem Func.lateLoopRotateWith_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateLoopRotateWith cfg f) xs m Q X := by
  rw [Func.lateLoopRotateWith_eq]
  exact (fpLoopRotate cfg).spec (Func.lateCfgPostWith_wf cfg hf)
    (Func.lateCfgPostWith_spec cfg hf h)

/-- `Func.lateLoopRotate` preserves well-formedness. -/
theorem Func.lateLoopRotate_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateLoopRotate f).Wf := by
  rw [Func.lateLoopRotate_eq]
  exact Func.lateLoopRotateWith_wf {} hf

/-- `Func.lateLoopRotate` refines function contracts. -/
theorem Func.lateLoopRotate_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateLoopRotate f) xs m Q X := by
  rw [Func.lateLoopRotate_eq]
  exact Func.lateLoopRotateWith_spec {} hf h

/-- `Func.lateCfg` preserves well-formedness. -/
theorem Func.lateCfg_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCfg f).Wf := by
  rw [Func.lateCfg_def]
  exact Func.lateCfgPost_wf (Func.renorm_wf _)

/-- `Func.lateCfg` refines function contracts. -/
theorem Func.lateCfg_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfg f) xs m Q X := by
  rw [Func.lateCfg_def]
  exact FuncPass.runList_spec
    [ fpRenorm
    , fpOf Func.lateCfgPre Func.lateCfgPre_wf Func.lateCfgPre_spec
    , fpRenorm
    , fpOf Func.lateCfgPost Func.lateCfgPost_wf Func.lateCfgPost_spec ] hf h

private def lateTailCleanPasses (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    (loops size : Nat) (hasG : Bool) (as rs : List Ty) : List (FuncPass as rs) :=
  [ FuncPass.when cfg.gvn (fpOf Func.gvn Func.gvn_wf Func.gvn_spec)
  , FuncPass.when cfg.memLoad (fpOf Func.memLoad Func.memLoad_wf Func.memLoad_spec)
  , FuncPass.when (cfg.licm && (!cfg.skipLeafLoopPasses || hasG))
      (fpOf Func.licmPure Func.licmPure_wf Func.licmPure_spec)
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , FuncPass.when (cfg.pathCond && loops > 0 && size ≥ cfg.pathCondMinSize)
      (fpOf (fun g => Func.fold (Func.pathCondOptWith p34? g))
        (fun hf => Func.fold_wf (Func.pathCondOptWith_wf p34? hf))
        (fun {_} hf {_ _ _ _ _} hs => Func.fold_spec (Func.pathCondOptWith_wf p34? hf)
          (Func.pathCondOptWith_spec p34? hf hs)))
  , FuncPass.when cfg.dceP
      (fpOf (Func.dceP · (if cfg.skipLeafLoopPasses && !hasG then 0 else cfg.dcePRounds))
        (fun hf => Func.dceP_wf hf _) (fun {_} hf {_ _ _ _ _} hs => Func.dceP_spec hf hs _))
  , fpRenorm ]

/-- `Func.lateTailCleanWithCfg` preserves well-formedness. -/
theorem Func.lateTailCleanWithCfg_wf (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailCleanWithCfg cfg p34? f).Wf := by
  rw [Func.lateTailCleanWithCfg_eq]
  dsimp only
  split
  · exact Func.renorm_wf _
  · exact Func.wf_of_denote _ rfl

/-- `Func.lateTailCleanWithCfg` refines function contracts. -/
theorem Func.lateTailCleanWithCfg_spec (cfg : OptConfig)
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateTailCleanWithCfg cfg p34? f) xs m Q X := by
  have hdenWf : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote _ rfl
  have hdenSp : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
    Func.renorm_spec hf h
  rw [Func.lateTailCleanWithCfg_eq]
  dsimp only
  by_cases hc :
      (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ cfg.lateTailMinSize) = true
  · simp only [hc, ↓reduceIte]
    exact FuncPass.runList_spec
      (lateTailCleanPasses cfg p34? (tflatLoops (reifyFunc f)) (tflatSize (reifyFunc f))
        (hasAnyGroup (reifyFunc f)) as rs)
      hdenWf hdenSp
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hdenSp

/-- `Func.lateTailCleanWith` preserves well-formedness. -/
theorem Func.lateTailCleanWith_wf
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailCleanWith p34? f).Wf := by
  rw [Func.lateTailCleanWith_eq]
  exact Func.lateTailCleanWithCfg_wf {} p34? f

/-- `Func.lateTailCleanWith` refines function contracts. -/
theorem Func.lateTailCleanWith_spec
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailCleanWith p34? f) xs m Q X := by
  rw [Func.lateTailCleanWith_eq]
  exact Func.lateTailCleanWithCfg_spec {} p34? hf h

/-- `Func.lateTailClean` preserves well-formedness. -/
theorem Func.lateTailClean_wf {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailClean f).Wf := by
  rw [Func.lateTailClean_eq]
  exact Func.lateTailCleanWithCfg_wf {} none f

/-- `Func.lateTailClean` refines function contracts. -/
theorem Func.lateTailClean_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailClean f) xs m Q X := by
  rw [Func.lateTailClean_eq]
  exact Func.lateTailCleanWithCfg_spec {} none hf h

private def lateCondThreadPasses (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (as rs : List Ty) :
    List (FuncPass as rs) :=
  [ FuncPass.when cfg.condThread
      (fpOf (Func.condThreadLateOptWith p12?)
        (fun {_} _ => Func.condThreadLateOptWith_wf p12? _)
        (Func.condThreadLateOptWith_spec p12?))
  , fpOf Func.fold Func.fold_wf Func.fold_spec
  , fpDcePCfg cfg
  , FuncPass.whenPred cfg.tailDup
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.tailDup · {}) (fun hf => Func.tailDup_wf hf {})
        (fun {_} hf {_ _ _ _ _} hs => tailDup_wp hf {} hs))
  , fpOf (Func.lateTailCleanWithCfg cfg p34?)
      (fun {_} _ => Func.lateTailCleanWithCfg_wf cfg p34? _)
      (Func.lateTailCleanWithCfg_spec cfg p34?)
  , FuncPass.when cfg.mergeRets
      (fpOf Func.mergeRets Func.mergeRets_wf Func.mergeRets_spec) ]

/-- `Func.lateCondThreadWithCfg` preserves well-formedness. -/
theorem Func.lateCondThreadWithCfg_wf (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThreadWithCfg cfg p12? p34? f).Wf := by
  rw [Func.lateCondThreadWithCfg_eq]
  exact FuncPass.runList_wf (lateCondThreadPasses cfg p12? p34? as rs) hf

/-- `Func.lateCondThreadWithCfg` refines function contracts. -/
theorem Func.lateCondThreadWithCfg_spec (cfg : OptConfig)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCondThreadWithCfg cfg p12? p34? f) xs m Q X := by
  rw [Func.lateCondThreadWithCfg_eq]
  exact FuncPass.runList_spec (lateCondThreadPasses cfg p12? p34? as rs) hf h

/-- `Func.lateCondThreadWith` preserves well-formedness. -/
theorem Func.lateCondThreadWith_wf
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThreadWith p12? p34? f).Wf := by
  rw [Func.lateCondThreadWith_eq]
  exact Func.lateCondThreadWithCfg_wf {} p12? p34? hf

/-- `Func.lateCondThreadWith` refines function contracts. -/
theorem Func.lateCondThreadWith_spec
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCondThreadWith p12? p34? f) xs m Q X := by
  rw [Func.lateCondThreadWith_eq]
  exact Func.lateCondThreadWithCfg_spec {} p12? p34? hf h

/-- `Func.lateCondThread` preserves well-formedness. -/
theorem Func.lateCondThread_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThread f).Wf := by
  rw [Func.lateCondThread_eq]
  exact Func.lateCondThreadWithCfg_wf {} none none hf

/-- `Func.lateCondThread` refines function contracts. -/
theorem Func.lateCondThread_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCondThread f) xs m Q X := by
  rw [Func.lateCondThread_eq]
  exact Func.lateCondThreadWithCfg_spec {} none none hf h

private def fpRenormStage {as rs : List Ty} (p : FuncPass as rs) : FuncPass as rs where
  run f := Func.renorm (p.run f)
  wf _ := Func.renorm_wf _
  spec := fun {_} hf {_ _ _ _ _} hs => Func.renorm_spec (p.wf hf) (p.spec hf hs)

private def lateOptPasses (cfg : OptConfig) (as rs : List Ty) : List (FuncPass as rs) :=
  [ fpRenormStage (fpOf (Func.lateCorePreWith cfg) (Func.lateCorePreWith_wf cfg)
      (Func.lateCorePreWith_spec cfg))
  , fpRenormStage (fpOf (Func.lateCorePostWith cfg) (Func.lateCorePostWith_wf cfg)
      (Func.lateCorePostWith_spec cfg))
  , fpRenormStage (fpOf (Func.lateCfgPreWithCfg cfg false false)
      (Func.lateCfgPreWithCfg_wf cfg false false) (Func.lateCfgPreWithCfg_spec cfg false false))
  , fpRenormStage (fpOf (Func.lateCfgPostWith cfg) (Func.lateCfgPostWith_wf cfg)
      (Func.lateCfgPostWith_spec cfg))
  , fpRenormStage (fpLoopRotate cfg)
  , fpRenormStage (FuncPass.when cfg.condThread
      (fpOf Func.condThreadLateOpt (fun {_} _ => Func.condThreadLateOpt_wf _)
        Func.condThreadLateOpt_spec))
  , fpRenormStage ⟨fun f =>
      let f6a := Func.fold f
      if cfg.dceP then
        let rds :=
          if cfg.skipLeafLoopPasses && !hasAnyGroup (reifyFunc f6a) then 0 else cfg.dcePRounds
        Func.dceP f6a rds
      else f6a,
      fun hf => (fpDcePCfg cfg).wf (Func.fold_wf hf),
      fun {_} hf {_ _ _ _ _} hs => (fpDcePCfg cfg).spec (Func.fold_wf hf) (Func.fold_spec hf hs)⟩
  , fpRenormStage (FuncPass.whenPred cfg.tailDup
      (fun g => !cfg.skipLeafLoopPasses || hasAnyGroup (reifyFunc g))
      (fpOf (Func.tailDup · {}) (fun hf => Func.tailDup_wf hf {})
        (fun {_} hf {_ _ _ _ _} hs => tailDup_wp hf {} hs)))
  , fpRenormStage (fpOf (Func.lateTailCleanWithCfg cfg none)
      (fun {_} _ => Func.lateTailCleanWithCfg_wf cfg none _)
      (Func.lateTailCleanWithCfg_spec cfg none))
  , fpRenormStage (FuncPass.when cfg.mergeRets
      (fpOf Func.mergeRets Func.mergeRets_wf Func.mergeRets_spec)) ]

/-- Post-`Legal` mid-end (`Func.lateOptWithCfg`) preserves well-formedness. -/
theorem Func.lateOptWithCfg_wf (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (_hf : f.Wf) : (Func.lateOptWithCfg cfg f).Wf := by
  rw [Func.lateOptWithCfg_eq]
  cases !cfg.enableLate <;> exact Func.renorm_wf _

/-- Post-`Legal` mid-end (`Func.lateOptWithCfg`) refines function contracts. -/
theorem Func.lateOptWithCfg_spec (cfg : OptConfig) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateOptWithCfg cfg f) xs m Q X := by
  rw [Func.lateOptWithCfg_eq]
  by_cases hl : cfg.enableLate = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact FuncPass.runList_spec (lateOptPasses cfg as rs) hf h
  · simp only [hl, Bool.not_false, ↓reduceIte]
    exact Func.renorm_spec hf h

/-- Post-`Legal` mid-end (`Func.lateOpt`) preserves well-formedness. -/
theorem Func.lateOpt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateOpt f).Wf := by
  rw [Func.lateOpt_eq]
  exact Func.lateOptWithCfg_wf {} hf

/-- Post-`Legal` mid-end (`Func.lateOpt`) refines function contracts across every pass. -/
theorem Func.lateOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateOpt f) xs m Q X := by
  rw [Func.lateOpt_eq]
  exact Func.lateOptWithCfg_spec {} hf h

/-- `Fn.renorm` unconditionally produces a well-formed function body. -/
theorem Fn.renorm_wf (fn : Fn) : (Fn.renorm fn).Wf :=
  Func.renorm_wf fn.body

/-- `Fn.renorm` refines function contracts for any well-formed function. -/
theorem Fn.renorm_spec {fn : Fn} (hf : fn.Wf) {Γ : Env}
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : Func.spec Γ fn.body xs m Q X) : Func.spec Γ (Fn.renorm fn).body xs m Q X :=
  Func.renorm_spec hf h

private theorem denoteB_toTBlocks_callsOk {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nv nl : Nat) (vs : List ((_t : Ty) × Unit))
    (ls : List ((_ts : List Ty) × Unit)) :
    {sig : List (List Ty)} → {bs : Blocks K KL rs sig} →
    (∀ {ts} (i : Member ts sig),
      (denote (fun _ => Unit) (fun _ => Unit)
        (toTFlat (bs.get i (Tup.levels ts nv)) (nv + ts.length) nl)
        (pushTup (Tup.units ts) vs) ls).callsOk allowed exits) →
    (denoteB (fun _ => Unit) (fun _ => Unit) (toTBlocks bs nv nl) vs ls).callsOk allowed exits
  | _, .nil, _ => trivial
  | _, .cons _ _, h =>
      ⟨h .here, denoteB_toTBlocks_callsOk nv nl vs ls fun i => h (.there i)⟩

/-- Reification-denotation round-trip preserves `Expr.callsOk` unconditionally under `Wf`. -/
theorem denote_toTFlat_callsOk {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {G : Ctx K (fun _ => Unit)} {D : Ctx KL (fun _ => Unit)}
    {e₁ : Expr K KL rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    ∀ (nv nl : Nat) (vs : List ((_t : Ty) × Unit)) (ls : List ((_ts : List Ty) × Unit)),
      e₂.callsOk allowed exits →
      (denote (fun _ => Unit) (fun _ => Unit) (toTFlat e₁ nv nl) vs ls).callsOk allowed exits := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArgs vs (idxArgs nv op₁.args) with
    | none => trivial
    | some _ => exact ih (Tup.levels ts nv) (Tup.units ts) (nv + ts.length) nl _ ls hc
  | load _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs (idxArg nv _) with
    | none => trivial
    | some _ => exact ih nv () (nv + 1) nl _ ls hc
  | store _ _ _ ih =>
    intro nv nl vs ls hc
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ <;> cases denoteArg vs _ <;> first | trivial | exact ih nv nl vs ls hc
  | call _ _ _ ih =>
    intro nv nl vs ls ⟨hf, hc⟩
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ with
    | none => trivial
    | some _ =>
      exact ⟨hf, ih (Tup.levels _ nv) (Tup.units _) (nv + _) nl _ ls hc⟩
  | jnz _ _ _ iht ihe =>
    intro nv nl vs ls ⟨ht, he⟩
    dsimp only [toTFlat, denote]
    cases denoteArg vs _ with
    | none => trivial
    | some _ => exact ⟨iht nv nl vs ls ht, ihe nv nl vs ls he⟩
  | jump _ _ =>
    intro nv nl vs ls _
    dsimp only [toTFlat, denote]
    cases lookupL ls _ _ <;> cases denoteArgs vs _ <;> trivial
  | ret _ =>
    intro nv nl vs ls _
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ <;> trivial
  | exit _ _ =>
    intro nv nl vs ls hf
    dsimp only [toTFlat, denote]
    cases denoteArgs vs _ <;> trivial
  | hlt => intro _ _ _ _ _; trivial
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro nv nl vs ls ⟨hb, hk⟩
    dsimp only [toTFlat, denote, Expr.callsOk]
    refine ⟨denoteB_toTBlocks_callsOk nv (nl + sig.length) vs _ fun i => ?_,
            ihk (Tup.levels sig nl) (Tup.units sig) nv (nl + sig.length) vs _ hk⟩
    exact ihb (Tup.levels sig nl) (Tup.units sig) i (Tup.levels _ nv) (Tup.units _)
      (nv + _) (nl + sig.length) _ _ (Blocks.callsOk_get hb i)

/-- `Func.renorm` preserves `callsOk` when the function body is `Wf`. -/
theorem Func.renorm_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((denoteFunc (reifyFunc f)) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  simpa [denoteFunc, reifyFunc] using
    denote_toTFlat_callsOk
      (hf K (fun _ => Unit) KL (fun _ => Unit) (Tup.levels as 0) (Tup.units as))
      as.length 0 (pushTup (Tup.units as) []) [] hc

private theorem map_eq_append_split {α : Type _} {β : Type _} (f : α → β) :
    ∀ (l : List α) (pre : List β) (a : β) (post : List β),
      l.map f = pre ++ a :: post →
      ∃ pre₀ a₀ post₀, l = pre₀ ++ a₀ :: post₀ ∧
        pre = pre₀.map f ∧ a = f a₀ ∧ post = post₀.map f
  | [], [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, [], a, post, h => by
    simp only [List.map_cons, List.nil_append, List.cons.injEq] at h
    exact ⟨[], x, xs, rfl, rfl, h.1.symm, h.2.symm⟩
  | x :: xs, p :: ps, a, post, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨pre₀, a₀, post₀, hl, hpre, ha, hpost⟩ := map_eq_append_split f xs ps a post h.2
    exact ⟨x :: pre₀, a₀, post₀, by simp [hl], by simp [h.1, hpre], ha, hpost⟩

/-- Module correctness theorem for `Module.optInline`: acyclic inlining followed by AST
renormalization preserves `ModuleOk Γ`. -/
theorem Module.optInline_ok {Γ : Env} {M : Module} (maxSize : Nat := 40) :
    ModuleOk Γ M → ModuleOk Γ (M.optInline maxSize) := fun hM => by
  have hInl : ModuleOk Γ (M.inline maxSize) := Module.inline_ok maxSize hM
  refine ⟨?_, fun pre fn post hsplit => ?_⟩
  · have hnames : (M.optInline maxSize).names = (M.inline maxSize).names := by
      simp [Module.optInline, Module.names, List.map_map, Function.comp_def, Fn.renorm]
    show (M.optInline maxSize).names.Nodup
    exact hnames ▸ hInl.nodup
  · dsimp only [Module.optInline] at hsplit
    obtain ⟨pre₀, fn₀, post₀, hl, hpre, rfl, _⟩ :=
      map_eq_append_split Fn.renorm (M.inline maxSize).fns pre fn post hsplit
    obtain ⟨hwf₀, hcalls₀, hspec₀⟩ := hInl.fnsOk pre₀ fn₀ post₀ hl
    have hsig : pre.map Fn.sig = pre₀.map Fn.sig := by
      rw [hpre, List.map_map]
      congr 1
    refine ⟨Fn.renorm_wf fn₀, ?_, fun xs m Q X hg => Fn.renorm_spec hwf₀ (hspec₀ xs m Q X hg)⟩
    dsimp only [Module.optInline, Module.inline] at hcalls₀ ⊢
    simpa [Fn.callsOk, Fn.renorm, hsig] using Func.renorm_callsOk hwf₀ hcalls₀

end LeanQbe.T
