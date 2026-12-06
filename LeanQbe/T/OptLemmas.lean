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
import LeanQbe.T.PeelLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.AssumeBitsLemmas

/-!
# Correctness of the Staged Typed-IR Mid-End Pipeline

Composes relational well-formedness (`*_wf`) and WP refinement (`*_spec`) across `Func.opt`,
`Func.earlyOpt`, `Func.lateOpt`, `Fn.renorm`, and `Module.optInline`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

private structure OptPass where
  run : ∀ {as rs : List Ty}, Func as rs → Func as rs
  wf : ∀ {as rs : List Ty} {f : Func as rs}, f.Wf → (run f).Wf
  sp : ∀ {as rs : List Ty} {f : Func as rs}, f.Wf → ∀ {Γ : Env} {xs : Tup Val as}
    {m : Mem 64} {Q : Post rs} {X : XPost},
    Func.spec Γ f xs m Q X → Func.spec Γ (run f) xs m Q X

private abbrev OptPass.runList : List OptPass → ∀ {as rs : List Ty}, Func as rs → Func as rs
  | [], _, _, f => f
  | p :: ps, _, _, f => OptPass.runList ps (p.run f)

private theorem OptPass.runList_wf : (ps : List OptPass) → ∀ {as rs : List Ty} {f : Func as rs},
    f.Wf → (OptPass.runList ps f).Wf
  | [], _, _, _, hf => hf
  | p :: ps, _, _, _, hf => OptPass.runList_wf ps (p.wf hf)

private theorem OptPass.runList_spec (ps : List OptPass) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (OptPass.runList ps f) xs m Q X := by
  induction ps generalizing f with
  | nil => exact h
  | cons p ps ih => exact ih (p.wf hf) (p.sp hf h)

private abbrev opRenorm : OptPass :=
  ⟨Func.renorm, fun _ => Func.renorm_wf _, fun {_ _ _} hf {_ _ _ _ _} h => Func.renorm_spec hf h⟩
private abbrev opFold : OptPass := ⟨Func.fold, Func.fold_wf, Func.fold_spec⟩
private abbrev opCopy : OptPass := ⟨Func.copy, Func.copy_wf, Func.copy_spec⟩
private abbrev opCanon : OptPass := ⟨Func.canon, Func.canon_wf, Func.canon_spec⟩
private abbrev opGvn : OptPass := ⟨Func.gvn, Func.gvn_wf, Func.gvn_spec⟩
private abbrev opDceP : OptPass :=
  ⟨(Func.dceP ·), Func.dceP_wf, fun {_ _ _} hf {_ _ _ _ _} h => Func.dceP_spec hf h⟩
private abbrev opDivConst : OptPass := ⟨Func.divConst, Func.divConst_wf, Func.divConst_spec⟩
private abbrev opMemLoad : OptPass := ⟨Func.memLoad, Func.memLoad_wf, Func.memLoad_spec⟩
private abbrev opAssumeBits : OptPass := ⟨Func.assumeBits, Func.assumeBits_wf, Func.assumeBits_spec⟩
private abbrev opAssumeElim : OptPass := ⟨Func.assumeElim, Func.assumeElim_wf, Func.assumeElim_spec⟩
private abbrev opDeadLoadElim : OptPass :=
  ⟨Func.deadLoadElim, Func.deadLoadElim_wf, Func.deadLoadElim_spec⟩
private abbrev opAddrRange (b : Bool) : OptPass :=
  ⟨Func.addrRangeOptWith b, Func.addrRangeOptWith_wf b, Func.addrRangeOptWith_spec b⟩
private abbrev opLicm : OptPass := ⟨Func.licm, Func.licm_wf, Func.licm_spec⟩
private abbrev opLicmPure : OptPass := ⟨Func.licmPure, Func.licmPure_wf, Func.licmPure_spec⟩
private abbrev opIfOpt : OptPass := ⟨Func.ifOpt, Func.ifOpt_wf, Func.ifOpt_spec⟩
private abbrev opIfOptBits : OptPass := ⟨Func.ifOptBits, Func.ifOptBits_wf, Func.ifOptBits_spec⟩
private abbrev opZeroPeel (cfg : ZeroPeelConfig) : OptPass :=
  ⟨(Func.zeroPeelWith cfg ·), Func.zeroPeelWith_wf cfg, Func.zeroPeelWith_spec cfg⟩
private abbrev opLoopRotate (cfg : LoopRotate.RotConfig) : OptPass :=
  ⟨(Func.loopRotate · cfg), (Func.loopRotate_wf · cfg),
    fun {_ _ _} hf {_ _ _ _ _} h => Func.loopRotate_spec hf cfg h⟩
private abbrev opCondThreadLateOpt : OptPass :=
  ⟨Func.condThreadLateOpt, fun _ => Func.condThreadLateOpt_wf _, Func.condThreadLateOpt_spec⟩
private abbrev opCondThreadWith (p? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) :
    OptPass :=
  ⟨Func.condThreadLateOptWith p?, fun _ => Func.condThreadLateOptWith_wf p? _,
    Func.condThreadLateOptWith_spec p?⟩
private abbrev opPathCond : OptPass :=
  ⟨Func.pathCondOpt, Func.pathCondOpt_wf, Func.pathCondOpt_spec⟩
private abbrev opPathCondWith (p? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) :
    OptPass :=
  ⟨Func.pathCondOptWith p?, Func.pathCondOptWith_wf p?, Func.pathCondOptWith_spec p?⟩
private abbrev opTailDup : OptPass :=
  ⟨(Func.tailDup · {}), (Func.tailDup_wf · {}),
    fun {_ _ _} hf {_ _ _ _ _} h => Func.tailDup_spec hf {} h⟩

/-- The legacy mid-end pipeline preserves well-formedness across every pass. -/
theorem Func.opt_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) : (Func.opt f).Wf :=
  OptPass.runList_wf [opFold, opCopy, opGvn, opCopy, opFold, opDceP] hf

/-- The legacy mid-end pipeline refines function contracts across every pass. -/
theorem Func.opt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.opt f) xs m Q X :=
  OptPass.runList_spec [opFold, opCopy, opGvn, opCopy, opFold, opDceP] hf h

/-- `Func.simplifyGroupFast` preserves well-formedness. -/
theorem Func.simplifyGroupFast_wf {as rs : List Ty} (f : Func as rs) :
    (Func.simplifyGroupFast f).Wf := by
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases h : hasSimpGroup (tflatLoops (reifyFunc f) ≤ 1) (reifyFunc f) <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_wf _
  · exact Func.renorm_wf f

/-- `Func.simplifyGroupFast` refines function contracts. -/
theorem Func.simplifyGroupFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.simplifyGroupFast f) xs m Q X := by
  have hwf := Func.renorm_wf f
  have hsp := Func.renorm_spec hf h
  rw [Func.simplifyGroupFast_eq]
  dsimp only
  by_cases hc : hasSimpGroup (tflatLoops (reifyFunc f) ≤ 1) (reifyFunc f) <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_spec (Func.simplifyGroupPlan_wf hwf) (Func.simplifyGroupPlan_spec hwf hsp)
  · exact hsp

/-- `Func.peelFast` preserves well-formedness. -/
theorem Func.peelFast_wf {as rs : List Ty} (f : Func as rs) (budget : Nat := 24) :
    (Func.peelFast f budget).Wf := by
  rw [Func.peelFast_eq f budget]
  dsimp only
  by_cases h : (tflatLoops (reifyFunc f) ≤ 1 && tflatSize (reifyFunc f) ≤ 40) = true <;>
    simp only [h, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_wf _
  · exact Func.renorm_wf f

/-- `Func.peelFast` refines function contracts. -/
theorem Func.peelFast_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} (budget : Nat := 24)
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.peelFast f budget) xs m Q X := by
  have hwf := Func.renorm_wf f
  have hsp := Func.renorm_spec hf h
  rw [Func.peelFast_eq f budget]
  dsimp only
  by_cases hc : (tflatLoops (reifyFunc f) ≤ 1 && tflatSize (reifyFunc f) ≤ 40) = true <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · exact Func.renorm_spec (Func.peel_wf hwf budget) (Func.peel_spec hwf budget hsp)
  · exact hsp

theorem Blocks.mergeRets_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (exit_lbl : L rs) :
    {sig : List (List Ty)} → {bs : Blocks V L rs sig} →
    {ts : List Ty} → (i : Member ts sig) → (xs : Tup V ts) →
    (bs.mergeRets exit_lbl).get i xs = (bs.get i xs).mergeRets exit_lbl
  | _, .cons _ _, _, .here, _ => rfl
  | _, .cons _ _, _, .there i, xs => Blocks.mergeRets_get exit_lbl i xs

theorem Expr.mergeRets_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {exit₁ : L₁ rs} {exit₂ : L₂ rs}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (hexit : ⟨rs, exit₁, exit₂⟩ ∈ D)
    {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) :
    Wf G D (e₁.mergeRets exit₁) (e₂.mergeRets exit₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih =>
    exact .let_ hop fun xs₁ xs₂ => ih xs₁ xs₂ hexit
  | load t ha _ ih =>
    exact .load t ha fun v₁ v₂ => ih v₁ v₂ hexit
  | store hv ha _ ih =>
    exact .store hv ha (ih hexit)
  | call f hargs _ ih =>
    exact .call f hargs fun xs₁ xs₂ => ih xs₁ xs₂ hexit
  | jnz hc _ _ iht ihe =>
    exact .jnz hc (iht hexit) (ihe hexit)
  | jump hj hargs =>
    exact .jump hj hargs
  | ret hvs =>
    exact .jump hexit hvs
  | exit f hargs =>
    exact .exit f hargs
  | hlt =>
    exact .hlt
  | group _ _ ihb ihk =>
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ?_)
    · simp only [Blocks.mergeRets_get]
      exact ihb Js₁ Js₂ i xs₁ xs₂ (List.mem_append_right _ hexit)
    · exact ihk Js₁ Js₂ (List.mem_append_right _ hexit)

/-- `Func.mergeRets` preserves well-formedness. -/
theorem Func.mergeRets_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.mergeRets f).Wf := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · intro V₁ V₂ L₁ L₂ xs₁ xs₂
    dsimp only
    refine .group (sig := [rs])
      (fun (_, ()) (_, ()) => .cons (fun r₁ r₂ => ?_) .nil)
      (fun (exit₁, ()) (exit₂, ()) => ?_)
    · exact .ret (TRel.toArgTup_mem r₁ r₂)
    · have hf_weaken := (hf V₁ V₂ L₁ L₂ xs₁ xs₂).weaken_D
        (D' := [⟨rs, exit₁, exit₂⟩]) (by intro _ hp; nomatch hp)
      exact Expr.mergeRets_wf (List.mem_singleton_self _) hf_weaken
  · exact hf

theorem Expr.mergeRets_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {exit_lbl : Cont rs} (hexit : ∀ vs m, Q vs m → exit_lbl vs m)
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ Q X (e.mergeRets exit_lbl) m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro m h
    dsimp only [Expr.mergeRets, wp] at h ⊢
    exact Op.wp_mono (fun r => ih r m) h
  | load t a k ih =>
    intro m ⟨v, hv, h⟩
    dsimp only [Expr.mergeRets, wp]
    exact ⟨v, hv, ih v m h⟩
  | store v a k ih =>
    intro m ⟨hok, h⟩
    dsimp only [Expr.mergeRets, wp]
    exact ⟨hok, ih (storeMem m _ a.val v.val) h⟩
  | call f args k ih =>
    intro m ⟨P, E, hG, hP, hE⟩
    dsimp only [Expr.mergeRets, wp]
    exact ⟨P, E, hG, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | jnz c t e iht ihe =>
    intro m h
    dsimp only [Expr.mergeRets, wp]
    exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
  | jump j args =>
    intro m h
    exact h
  | ret vs =>
    intro m h
    dsimp only [Expr.mergeRets, wp] at h ⊢
    exact hexit (vals vs) m h
  | exit f args =>
    intro m h
    exact h
  | hlt =>
    intro m h
    exact h
  | group bodies k ihb ihk =>
    intro m h Js hc
    dsimp only [Expr.mergeRets, wp]
    refine ihk Js m (h Js ?_)
    rw [closed_iff] at hc ⊢
    intro ts i xs m' hb
    have hc' := hc i xs m'
    dsimp only at hc'
    rw [Blocks.mergeRets_get] at hc'
    exact hc' (ihb Js i xs m' hb)

/-- `Func.mergeRets` refines function contracts. -/
theorem Func.mergeRets_spec {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.mergeRets f) xs m Q X := by
  rw [Func.mergeRets_eq]
  dsimp only
  by_cases hc : tflatRets (reifyFunc f) ≥ 2 <;> simp only [hc, ↓reduceIte]
  · dsimp only [Func.spec, Func.wp, wp]
    intro (exit_lbl, ()) hClosed
    dsimp only [Closed] at hClosed
    have hexit : ∀ vs m', Q vs m' → exit_lbl vs m' := by
      intro vs m' hq
      have h1 := hClosed.1 vs m'
      change (Q (vals (toArgTup vs)) m' → exit_lbl vs m') at h1
      rw [toArgTup_vals] at h1
      exact h1 hq
    exact Expr.mergeRets_wp hexit (f Val Cont xs) m h
  · exact h

private abbrev opSimplifyGroupFast : OptPass :=
  ⟨Func.simplifyGroupFast, fun _ => Func.simplifyGroupFast_wf _, Func.simplifyGroupFast_spec⟩
private abbrev opPeelFast (b : Nat) : OptPass :=
  ⟨(Func.peelFast · b), fun _ => Func.peelFast_wf _ b,
    fun {_ _ _} hf {_ _ _ _ _} h => Func.peelFast_spec hf b h⟩
private abbrev opMergeRets : OptPass := ⟨Func.mergeRets, Func.mergeRets_wf, Func.mergeRets_spec⟩

/-- `Func.earlyCore` preserves well-formedness. -/
theorem Func.earlyCore_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.earlyCore f).Wf := by
  rw [Func.earlyCore_eq]
  exact OptPass.runList_wf [opFold, opCanon, opCopy, opGvn, opCopy, opFold] hf

/-- `Func.earlyCore` refines function contracts. -/
theorem Func.earlyCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyCore f) xs m Q X := by
  rw [Func.earlyCore_eq]
  exact OptPass.runList_spec [opFold, opCanon, opCopy, opGvn, opCopy, opFold] hf h

private abbrev opEarlyCore : OptPass := ⟨Func.earlyCore, Func.earlyCore_wf, Func.earlyCore_spec⟩

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) preserves well-formedness. -/
theorem Func.earlyOpt_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.earlyOpt f).Wf := by
  rw [Func.earlyOpt_eq]
  exact Func.renorm_wf _

/-- Pre-`Legal` mid-end (`Func.earlyOpt`) refines function contracts across every pass. -/
theorem Func.earlyOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.earlyOpt f) xs m Q X := by
  rw [Func.earlyOpt_eq]
  exact OptPass.runList_spec [opEarlyCore, opIfOpt, opSimplifyGroupFast, opPeelFast 24,
    opZeroPeel { peelBudget := 24 }, opCopy, opFold, opDceP, opRenorm] hf h

/-- `Func.lateCorePre` preserves well-formedness. -/
theorem Func.lateCorePre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePre f).Wf := by
  rw [Func.lateCorePre_eq]
  exact OptPass.runList_wf [opFold, opCanon, opDivConst, opCopy] hf

/-- `Func.lateCorePre` refines function contracts. -/
theorem Func.lateCorePre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePre f) xs m Q X := by
  rw [Func.lateCorePre_eq]
  exact OptPass.runList_spec [opFold, opCanon, opDivConst, opCopy] hf h

/-- `Func.lateCorePost` preserves well-formedness. -/
theorem Func.lateCorePost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCorePost f).Wf := by
  rw [Func.lateCorePost_eq]
  exact OptPass.runList_wf [opMemLoad, opGvn, opAssumeBits, opFold] hf

/-- `Func.lateCorePost` refines function contracts. -/
theorem Func.lateCorePost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCorePost f) xs m Q X := by
  rw [Func.lateCorePost_eq]
  exact OptPass.runList_spec [opMemLoad, opGvn, opAssumeBits, opFold] hf h

private abbrev opLateCorePre : OptPass :=
  ⟨Func.lateCorePre, Func.lateCorePre_wf, Func.lateCorePre_spec⟩
private abbrev opLateCorePost : OptPass :=
  ⟨Func.lateCorePost, Func.lateCorePost_wf, Func.lateCorePost_spec⟩

/-- `Func.lateCore` preserves well-formedness. -/
theorem Func.lateCore_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCore f).Wf := by
  rw [Func.lateCore_eq]
  exact OptPass.runList_wf [opMemLoad, opGvn, opAssumeBits, opFold] (Func.renorm_wf _)

/-- `Func.lateCore` refines function contracts. -/
theorem Func.lateCore_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCore f) xs m Q X := by
  rw [Func.lateCore_eq, ← Func.lateCorePre_eq, ← Func.lateCorePost_eq]
  exact OptPass.runList_spec [opLateCorePre, opRenorm, opLateCorePost] hf h

/-- `Func.lateCfgPreWith` preserves well-formedness. -/
theorem Func.lateCfgPreWith_wf (foldAddrDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (_hf : f.Wf) : (Func.lateCfgPreWith foldAddrDisp f).Wf := by
  rw [Func.lateCfgPreWith_eq]
  exact OptPass.runList_wf
    [opDeadLoadElim, opAssumeElim, opFold, opAddrRange foldAddrDisp, opGvn]
    (Func.simplifyGroupFast_wf (Func.ifOptBits f))

/-- `Func.lateCfgPreWith` refines function contracts. -/
theorem Func.lateCfgPreWith_spec (foldAddrDisp : Bool) {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCfgPreWith foldAddrDisp f) xs m Q X := by
  rw [Func.lateCfgPreWith_eq]
  exact OptPass.runList_spec [opIfOptBits, opSimplifyGroupFast, opDeadLoadElim,
    opAssumeElim, opFold, opAddrRange foldAddrDisp, opGvn] hf h

/-- `Func.lateCfgPre` preserves well-formedness. -/
theorem Func.lateCfgPre_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPre f).Wf := by
  rw [Func.lateCfgPre_eq]
  dsimp only [Func.addrRangeOpt]
  rw [← Func.lateCfgPreWith_eq false]
  exact Func.lateCfgPreWith_wf false hf

/-- `Func.lateCfgPre` refines function contracts. -/
theorem Func.lateCfgPre_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPre f) xs m Q X := by
  rw [Func.lateCfgPre_eq]
  dsimp only [Func.addrRangeOpt]
  rw [← Func.lateCfgPreWith_eq false]
  exact Func.lateCfgPreWith_spec false hf h

/-- `Func.lateCfgPost` preserves well-formedness. -/
theorem Func.lateCfgPost_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCfgPost f).Wf := by
  rw [Func.lateCfgPost_eq]
  exact Func.dceP_wf (Func.licm_wf hf)

/-- `Func.lateCfgPost` refines function contracts. -/
theorem Func.lateCfgPost_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCfgPost f) xs m Q X := by
  rw [Func.lateCfgPost_eq]
  exact OptPass.runList_spec [opLicm, opDceP] hf h

/-- `Func.lateLoopRotate` preserves well-formedness. -/
theorem Func.lateLoopRotate_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateLoopRotate f).Wf := by
  rw [Func.lateLoopRotate_eq]
  exact Func.loopRotate_wf (Func.lateCfgPost_wf hf)

/-- `Func.lateLoopRotate` refines function contracts. -/
theorem Func.lateLoopRotate_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateLoopRotate f) xs m Q X := by
  rw [Func.lateLoopRotate_eq]
  exact OptPass.runList_spec
    [⟨Func.lateCfgPost, Func.lateCfgPost_wf, Func.lateCfgPost_spec⟩,
      opLoopRotate LoopRotate.defaultRotConfig] hf h

private abbrev opLateCfgPre : OptPass := ⟨Func.lateCfgPre, Func.lateCfgPre_wf, Func.lateCfgPre_spec⟩
private abbrev opLateCfgPost : OptPass :=
  ⟨Func.lateCfgPost, Func.lateCfgPost_wf, Func.lateCfgPost_spec⟩
private abbrev opLateLoopRotate : OptPass :=
  ⟨Func.lateLoopRotate, Func.lateLoopRotate_wf, Func.lateLoopRotate_spec⟩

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
  exact OptPass.runList_spec [opRenorm, opLateCfgPre, opRenorm, opLateCfgPost] hf h

/-- `Func.lateTailClean` preserves well-formedness. -/
theorem Func.lateTailClean_wf {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailClean f).Wf := by
  rw [Func.lateTailClean_eq]
  dsimp only
  by_cases h : (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ 32) = true
  · simp [h, Func.renorm_wf]
  · simp [h]
    exact Func.wf_of_denote _ rfl

/-- `Func.lateTailClean` refines function contracts. -/
theorem Func.lateTailClean_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailClean f) xs m Q X := by
  have hdenWf : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote _ rfl
  have hdenSp : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
    Func.renorm_spec hf h
  rw [Func.lateTailClean_eq]; dsimp only
  by_cases hc : (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ 32) = true
  · simp only [hc, ↓reduceIte]
    by_cases hp : (tflatLoops (reifyFunc f) > 0 && tflatSize (reifyFunc f) ≥ 400) = true
    · simp only [hp, ↓reduceIte]
      exact OptPass.runList_spec
        [opGvn, opMemLoad, opLicmPure, opFold, opPathCond, opFold, opDceP, opRenorm]
        hdenWf hdenSp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      with_reducible exact
        (OptPass.runList_spec [opGvn, opMemLoad, opLicmPure, opFold, opDceP, opRenorm]
          hdenWf hdenSp)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact hdenSp

private abbrev opLateTailClean : OptPass :=
  ⟨Func.lateTailClean, fun _ => Func.lateTailClean_wf _, Func.lateTailClean_spec⟩

/-- `Func.lateCondThread` preserves well-formedness. -/
theorem Func.lateCondThread_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateCondThread f).Wf := by
  rw [Func.lateCondThread_eq]
  exact Func.mergeRets_wf (Func.lateTailClean_wf
    (Func.tailDup (Func.dceP (Func.fold (Func.condThreadLateOpt f)))))

/-- `Func.lateCondThread` refines function contracts. -/
theorem Func.lateCondThread_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateCondThread f) xs m Q X := by
  rw [Func.lateCondThread_eq]
  exact OptPass.runList_spec
    [opCondThreadLateOpt, opFold, opDceP, opTailDup, opLateTailClean, opMergeRets] hf h

/-- `Func.lateTailCleanWith` preserves well-formedness. -/
theorem Func.lateTailCleanWith_wf
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} (f : Func as rs) :
    (Func.lateTailCleanWith p34? f).Wf := by
  unfold Func.lateTailCleanWith
  cases p34? with
  | none => exact Func.lateTailClean_wf f
  | some p34 =>
    dsimp only
    split
    · exact Func.renorm_wf _
    · exact Func.wf_of_denote (reifyFunc f) rfl

/-- `Func.lateTailCleanWith` refines function contracts. -/
theorem Func.lateTailCleanWith_spec
    (p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateTailCleanWith p34? f) xs m Q X := by
  unfold Func.lateTailCleanWith
  cases p34? with
  | none => exact Func.lateTailClean_spec hf h
  | some p34 =>
    dsimp only
    have hdenWf : (denoteFunc (as := as) (reifyFunc f)).Wf := Func.wf_of_denote (reifyFunc f) rfl
    have hdenSp : Func.spec Γ (denoteFunc (as := as) (reifyFunc f)) xs m Q X :=
      Func.renorm_spec hf h
    by_cases hc : (tflatLoops (reifyFunc f) > 0 || tflatSize (reifyFunc f) ≥ 32) = true
    · simp only [hc, ↓reduceIte]
      by_cases hp : (tflatLoops (reifyFunc f) > 0 && tflatSize (reifyFunc f) ≥ 400) = true
      · simp only [hp, ↓reduceIte]
        exact OptPass.runList_spec [opGvn, opMemLoad, opLicmPure, opFold,
          opPathCondWith (some p34), opFold, opDceP, opRenorm] hdenWf hdenSp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        with_reducible exact
          (OptPass.runList_spec [opGvn, opMemLoad, opLicmPure, opFold, opDceP, opRenorm]
            hdenWf hdenSp)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hdenSp

private abbrev opLateTailCleanWith
    (p? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) : OptPass :=
  ⟨Func.lateTailCleanWith p?, fun _ => Func.lateTailCleanWith_wf p? _,
    Func.lateTailCleanWith_spec p?⟩

/-- `Func.lateCondThreadWith` preserves well-formedness. -/
theorem Func.lateCondThreadWith_wf
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.lateCondThreadWith p12? p34? f).Wf := by
  unfold Func.lateCondThreadWith
  cases p12? <;> cases p34?
  · exact Func.lateCondThread_wf hf
  all_goals exact Func.mergeRets_wf (Func.lateTailCleanWith_wf _ _)

/-- `Func.lateCondThreadWith` refines function contracts. -/
theorem Func.lateCondThreadWith_spec
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan))
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCondThreadWith p12? p34? f) xs m Q X := by
  unfold Func.lateCondThreadWith
  cases p12? <;> cases p34?
  · exact Func.lateCondThread_spec hf h
  all_goals
    dsimp only
    with_reducible exact
      (OptPass.runList_spec
        [opCondThreadWith _, opFold, opDceP, opTailDup, opLateTailCleanWith _, opMergeRets]
        hf h)

/-- Post-`Legal` mid-end (`Func.lateOpt`) preserves well-formedness. -/
theorem Func.lateOpt_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.lateOpt f).Wf := by
  rw [Func.lateOpt_eq]
  exact Func.renorm_wf _

section LateOptIrred

attribute [local irreducible] Func.renorm Func.tailDup Func.dceP Func.fold Func.condThreadLateOpt

/-- Post-`Legal` mid-end (`Func.lateOpt`) refines function contracts across every pass. -/
theorem Func.lateOpt_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.lateOpt f) xs m Q X := by
  rw [Func.lateOpt_eq]
  exact OptPass.runList_spec [opLateCorePre, opRenorm, opLateCorePost, opRenorm, opLateCfgPre,
    opRenorm, opLateCfgPost, opRenorm, opLateLoopRotate, opRenorm, opCondThreadLateOpt, opRenorm,
    opFold, opDceP, opRenorm, opTailDup, opRenorm, opLateTailClean, opRenorm, opMergeRets,
    opRenorm] hf h

end LateOptIrred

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
