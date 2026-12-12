/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.IrPrepass
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FoldLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.GvnLemmas
import LeanQbe.T.DceLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas2
import LeanQbe.T.CondThreadOptLemmas4
import LeanQbe.T.CondThreadOptLemmas5
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlanSeg
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.OptFlatMemLemmas
import LeanQbe.T.OptFlatLoadGatherFlatLemmas
import LeanQbe.T.OptFlatCfgLemmas0
import LeanQbe.T.OptFlatCfgLemmas
import LeanQbe.T.OptFlatLoopLemmas
import LeanQbe.T.OptFlatBranchLemmas
import LeanQbe.T.OptFlatPathCondLemmas
import LeanQbe.T.OptFlatSimplifyGroupLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.MemLoadLemmas
import LeanQbe.T.AssumeBitsLemmas
import LeanQbe.T.PassFlatKit

/-!
# Soundness Proofs for the FastInterp Native IR Pre-Pass (`IrPrepassLemmas`)

Composes LeanQBE's verified native IR pass theorems (`<= std3`, `0` TCB changes, `0` solver
re-proofs) through a composable `TFlatPass` combinator to lift ANY `ModuleOk` + `Spec6At` contract
through `fiPrepassNoInl`, `fiPrepass plan`, and zero-round-trip `compileFlat` into `Verified6`:

* `Module.mapFns_ok`, `Env.ofModule_mapFns`: generic name/signature-preserving `ModuleOk` lifter.
* `TFlatPass`: composable soundness contract (`wfCheck`, `callsOk`, `Func.wp`) with `id`, `comp`,
  `ofEq`, `ofPhoas`, and `foldl` over arbitrary pass lists (`runFiPasses`).
* `stripPrefetchFlat_{wfCheck,callsOkTF,wp,tflatPass}`: direct `TFlat` soundness proof for
  non-faulting `.prefetch` stripping (no PHOAS round-trip).
* `fiOptFlat_tflatPass`, `fiPrepassFlat_tflatPass`, `fiPrepassFn_{wf,callsOk,spec}`: single-line
  pipeline soundness without any 12-stage PHOAS ladder.
* `compileFlat_fiPrepassNoInlTFlat`, `compileFlat_fiPrepassTFlat`: exact equivalence between
  `compileFlat` on `fiPrepass*TFlat` (`0` `denoteFunc`/`reifyFunc`) and `compile` on `fiPrepass*`.
* `fiPrepassNoInl_ok`, `fiPrepass_ok`: whole-module `ModuleOk` preservation.
* `Spec6At.mapFns`, `Spec6At.inlinePlan`, `Spec6At.fiPrepassNoInl`, `Spec6At.fiPrepass`:
  `Spec6At` transport with identical `Pre`/`Post`.
* `Verified6.ofPrepassNoInlEq`, `Verified6.ofPrepassNoInl`, `Verified6.ofPrepassEq`,
  `Verified6.ofPrepass`, `Verified6.ofPrepassNoInlFlatEq`, `Verified6.ofPrepassNoInlFlat`,
  `Verified6.ofPrepassFlatEq`, `Verified6.ofPrepassFlat`: computable `Verified6` constructors with
  zero kernel unfolding.
-/

set_option autoImplicit false

namespace LeanQbe.T

/-! ## 1. Generic `Module.mapFns` Preservation & `Func.opt_callsOk` -/

private theorem env_cast {Γ : Env} {nm₁ nm₂ : Sym} {as₁ as₂ rs₁ rs₂ : List Ty}
    (hnm : nm₁ = nm₂) (has : as₁ = as₂) (hrs : rs₁ = rs₂)
    {xs : Tup Val as₁} {m : Mem 64} {Q : Post rs₁} {X : XPost}
    (h : Γ nm₁ as₁ rs₁ xs m Q X) :
    Γ nm₂ as₂ rs₂ (has ▸ xs) m (fun r m' => Q (hrs.symm ▸ r) m') X := by
  subst hnm; subst has; subst hrs; exact h

/-- `Module.mapFns` preserves `Module.names` whenever `g` preserves `Fn.name`. -/
public theorem Module.mapFns_names (M : Module) {g : Fn → Fn}
    (hName : ∀ f, (g f).name = f.name) :
    (M.mapFns g).names = M.names := by
  simp only [Module.names, Module.mapFns, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => hName f

/-- `Module.mapFns` preserves `Module.sigs` whenever `g` preserves `name`, `as`, and `rs`. -/
public theorem Module.mapFns_sigs (M : Module) {g : Fn → Fn}
    (hName : ∀ f, (g f).name = f.name) (hAs : ∀ f, (g f).as = f.as)
    (hRs : ∀ f, (g f).rs = f.rs) :
    (M.mapFns g).sigs = M.sigs := by
  simp only [Module.sigs, Module.mapFns, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => by
    simp only [Function.comp_apply, Fn.sig, hName f, hAs f, hRs f]

/-- `Module.mapFns` leaves `Module.externs` unchanged. -/
public theorem Module.mapFns_externs (M : Module) (g : Fn → Fn) :
    (M.mapFns g).externs = M.externs := rfl

/-- `Module.mapFns` leaves `Module.exits` unchanged. -/
public theorem Module.mapFns_exits (M : Module) (g : Fn → Fn) :
    (M.mapFns g).exits = M.exits := rfl

/-- `Module.mapFns` leaves `Env.ofModule M Γ` unchanged whenever `g` preserves signatures. -/
public theorem Env.ofModule_mapFns (M : Module) (Γ : Env) {g : Fn → Fn}
    (hName : ∀ f, (g f).name = f.name) (hAs : ∀ f, (g f).as = f.as)
    (hRs : ∀ f, (g f).rs = f.rs) :
    Env.ofModule (M.mapFns g) Γ = Env.ofModule M Γ := by
  simp [Env.ofModule, Module.mapFns_sigs M hName hAs hRs]

/-- Generic whole-module `ModuleOk` preservation under any name/signature-preserving function
transformation `g` that preserves `Wf`, `callsOk`, and `Func.wp`. -/
public theorem Module.mapFns_ok {Γ : Env} {M : Module} {g : Fn → Fn}
    (hM : ModuleOk Γ M)
    (hName : ∀ f, (g f).name = f.name)
    (hAs : ∀ f, (g f).as = f.as)
    (hRs : ∀ f, (g f).rs = f.rs)
    (hWf : ∀ f, f.Wf → (g f).Wf)
    (hCalls : ∀ allowed exits f, f.Wf → f.callsOk allowed exits → (g f).callsOk allowed exits)
    (hSpec : ∀ f, f.Wf → ∀ xs m Q X,
      Func.wp Γ f.body (hAs f ▸ xs) m (fun r m' => Q ((hRs f).symm ▸ r) m') X →
      Func.wp Γ (g f).body xs m Q X) :
    ModuleOk Γ (M.mapFns g) := by
  refine ⟨?_, ?_⟩
  · show (M.mapFns g).names.Nodup
    rw [Module.mapFns_names M hName]
    exact hM.nodup
  · intro pre fn' post hsplit
    dsimp only [Module.mapFns] at hsplit
    obtain ⟨pre₀, l₂, hMsplit, rfl, hl₂⟩ := PassFlatKit.map_eq_append_split g hsplit
    cases l₂ with
    | nil => cases hl₂
    | cons fn post₀ =>
      simp only [List.map_cons, List.cons.injEq] at hl₂
      obtain ⟨rfl, rfl⟩ := hl₂
      obtain ⟨hWfFn, hCallsFn, hSpecFn⟩ := hM.fnsOk pre₀ fn post₀ hMsplit
      have hSigPre : (pre₀.map g).map Fn.sig = pre₀.map Fn.sig := by
        rw [List.map_map]
        exact List.map_congr_left fun f _ => by
          simp only [Function.comp_apply, Fn.sig, hName f, hAs f, hRs f]
      refine ⟨hWf fn hWfFn, hSigPre ▸ hCalls _ _ fn hWfFn hCallsFn, fun xs m Q X hG => ?_⟩
      exact hSpec fn hWfFn xs m Q X
        (hSpecFn (hAs fn ▸ xs) m (fun r m' => Q ((hRs fn).symm ▸ r) m') X
          (env_cast (hName fn) (hAs fn) (hRs fn) hG))

/-- `Func.opt` (`fold → copy → gvn → copy → fold → dceP`) preserves `Expr.callsOk`. -/
public theorem Func.opt_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.opt f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits := by
  have hf1 := Func.fold_wf hf
  have hc1 := Func.fold_callsOk hf hc
  have hf2 := Func.copy_wf hf1
  have hc2 := Func.copy_callsOk hf1 hc1
  have hf3 := Func.gvn_wf hf2
  have hc3 := Func.gvn_callsOk hf2 hc2
  have hf4 := Func.copy_wf hf3
  have hc4 := Func.copy_callsOk hf3 hc3
  have hf5 := Func.fold_wf hf4
  have hc5 := Func.fold_callsOk hf4 hc4
  exact Func.dceP_callsOk hf5 0 hc5

end LeanQbe.T

namespace LeanQbe.T.FastInterp

open Std.ExtHashMap
open LeanQbe.T

/-! ## 2. Composable `TFlatPass` Combinator & `stripPrefetchFlat` Soundness -/

/-- Composable soundness contract for a polymorphic `TFlat → TFlat` pass: preserves
`TFlat.wfCheck`, `Expr.callsOk` on `denoteFunc`, and `Func.wp` refinement on `denoteFunc`. -/
public structure TFlatPass (run : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs) :
    Prop where
  wfCheck : ∀ {as rs : List Ty} (tf : TFlat rs),
    tf.wfCheck (pushTypes as []) [] = true →
    (run as tf).wfCheck (pushTypes as []) [] = true
  callsOk : ∀ {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} (tf : TFlat rs),
    tf.wfCheck (pushTypes as []) [] = true →
    (denoteFunc (as := as) tf (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits →
    (denoteFunc (as := as) (run as tf) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits
  spec : ∀ {Γ : Env} {as rs : List Ty} (tf : TFlat rs),
    tf.wfCheck (pushTypes as []) [] = true →
    ∀ xs m Q X,
      Func.wp Γ (denoteFunc (as := as) tf) xs m Q X →
      Func.wp Γ (denoteFunc (as := as) (run as tf)) xs m Q X

/-- Identity `TFlatPass`. -/
public theorem TFlatPass.id : TFlatPass (fun _ {_} tf => tf) where
  wfCheck _ h := h
  callsOk _ _ h := h
  spec _ _ _ _ _ _ h := h

/-- Sequential composition of two `TFlatPass` passes (`f` then `g`). -/
public theorem TFlatPass.comp
    {f g : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs}
    (hf : TFlatPass f) (hg : TFlatPass g) :
    TFlatPass (fun as {_} tf => g as (f as tf)) where
  wfCheck tf hwf := hg.wfCheck (f _ tf) (hf.wfCheck tf hwf)
  callsOk tf hwf hc := hg.callsOk (f _ tf) (hf.wfCheck tf hwf) (hf.callsOk tf hwf hc)
  spec tf hwf xs m Q X hwp :=
    hg.spec (f _ tf) (hf.wfCheck tf hwf) xs m Q X (hf.spec tf hwf xs m Q X hwp)

/-- Transport `TFlatPass` across pointwise equality of flat transformations. -/
public theorem TFlatPass.ofEq
    {f g : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs}
    (heq : ∀ as {rs : List Ty} (tf : TFlat rs), f as tf = g as tf)
    (hf : TFlatPass f) : TFlatPass g where
  wfCheck tf hwf := by rw [← heq _ tf]; exact hf.wfCheck tf hwf
  callsOk tf hwf hc := by rw [← heq _ tf]; exact hf.callsOk tf hwf hc
  spec tf hwf xs m Q X hwp := by rw [← heq _ tf]; exact hf.spec tf hwf xs m Q X hwp

/-- Build a `TFlatPass` from any flat pass that simulates a verified PHOAS transformation. -/
public theorem TFlatPass.ofPhoas
    (run : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs)
    (phoas : {as rs : List Ty} → Func as rs → Func as rs)
    (hWfCheck : ∀ {as rs : List Ty} (tf : TFlat rs),
      tf.wfCheck (pushTypes as []) [] = true →
      (run as tf).wfCheck (pushTypes as []) [] = true)
    (hDenote : ∀ {as rs : List Ty} (tf : TFlat rs),
      tf.wfCheck (pushTypes as []) [] = true →
      denoteFunc (as := as) (run as tf) = phoas (denoteFunc (as := as) tf))
    (hCalls : ∀ {allowed : List SigEntry} {exits : List Sym} {as rs : List Ty} {f : Func as rs},
      f.Wf →
      (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits →
      ((phoas f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits)
    (hSpec : ∀ {Γ : Env} {as rs : List Ty} {f : Func as rs}, f.Wf →
      ∀ xs m Q X, Func.wp Γ f xs m Q X → Func.wp Γ (phoas f) xs m Q X) :
    TFlatPass run where
  wfCheck := hWfCheck
  callsOk tf hwf hc := by
    rw [hDenote tf hwf]
    exact hCalls (Func.wf_of_denote tf rfl) hc
  spec tf hwf xs m Q X hwp := by
    rw [hDenote tf hwf]
    exact hSpec (Func.wf_of_denote tf rfl) xs m Q X hwp

/-- Fold a list of verified primitive passes into a single composite `TFlatPass`. -/
public theorem TFlatPass.foldl {α : Type}
    (step : α → (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs)
    (hStep : ∀ a, TFlatPass (step a)) :
    ∀ (ps : List α),
      TFlatPass (fun as {rs} (tf : TFlat rs) => ps.foldl (fun acc a => step a as acc) tf)
  | [] => TFlatPass.id
  | a :: rest => (hStep a).comp (TFlatPass.foldl step hStep rest)

/-- Lift a `TFlatPass` to a `Fn`-level `callsOk` preservation lemma via `reifyFunc`/`denoteFunc`. -/
public theorem TFlatPass.fn_callsOk
    {run : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs}
    (hp : TFlatPass run) {allowed : List SigEntry} {exits : List Sym} {f : Fn}
    (hf : f.Wf) (hc : f.callsOk allowed exits) :
    (⟨f.name, f.as, f.rs, run f.as (reifyFunc f.body)⟩ : TFlatFn).toFn.callsOk allowed exits := by
  have hwf0 := PassFlatKit.reifyFunc_wfCheck hf
  have hren : denoteFunc (as := f.as) (reifyFunc f.body) = f.body := Func.renorm_eq_self hf
  exact hp.callsOk (reifyFunc f.body) hwf0 (hren.symm ▸ hc)

/-- Lift a `TFlatPass` to a `Fn`-level `Func.wp` refinement lemma via `reifyFunc`/`denoteFunc`. -/
public theorem TFlatPass.fn_spec
    {run : (as : List Ty) → {rs : List Ty} → TFlat rs → TFlat rs}
    (hp : TFlatPass run) {Γ : Env} {f : Fn} (hf : f.Wf)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Func.wp Γ f.body xs m Q X) :
    Func.wp Γ (⟨f.name, f.as, f.rs, run f.as (reifyFunc f.body)⟩ : TFlatFn).toFn.body
      xs m Q X := by
  have hwf0 := PassFlatKit.reifyFunc_wfCheck hf
  have hren : denoteFunc (as := f.as) (reifyFunc f.body) = f.body := Func.renorm_eq_self hf
  exact hp.spec (reifyFunc f.body) hwf0 xs m Q X (hren.symm ▸ h)

mutual
/-- `stripPrefetchFlat` preserves `TFlat.wfCheck` in arbitrary value/label contexts. -/
public theorem stripPrefetchFlat_wfCheck {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    tf.wfCheck Γ Δ = true →
    (stripPrefetchFlat tf).wfCheck Γ Δ = true
  | .let_ _ k, _, _, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [stripPrefetchFlat]
    split
    · exact stripPrefetchFlat_wfCheck k hwf.2
    · simp only [TFlat.wfCheck, Bool.and_eq_true]
      exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .roAddr _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck] at hwf ⊢
    exact stripPrefetchFlat_wfCheck k hwf
  | .fnAddr _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck] at hwf ⊢
    exact stripPrefetchFlat_wfCheck k hwf
  | .load _ _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .store _ _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .call _ _ _ k _, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .callTable _ _ _ _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .callInd _ _ _ k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .stackalloc _ _ _ b k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨stripPrefetchFlat_wfCheck b hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩
  | .jnz _ t e, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨hwf.1.1, stripPrefetchFlat_wfCheck t hwf.1.2⟩, stripPrefetchFlat_wfCheck e hwf.2⟩
  | .jump _ _, _, _, hwf => hwf
  | .ret _, _, _, hwf => hwf
  | .exit _ _, _, _, hwf => hwf
  | .hlt, _, _, hwf => hwf
  | .group bs k, _, _, hwf => by
    simp only [stripPrefetchFlat, TFlat.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨stripPrefetchBFlat_wfCheck bs hwf.1, stripPrefetchFlat_wfCheck k hwf.2⟩

/-- `stripPrefetchBFlat` preserves `TBlocks.wfCheck`. -/
public theorem stripPrefetchBFlat_wfCheck {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → {Γ : List Ty} → {Δ : List (List Ty)} →
    bs.wfCheck Γ Δ = true →
    (stripPrefetchBFlat bs).wfCheck Γ Δ = true
  | _, .nil, _, _, _ => rfl
  | _, .cons b bs, _, _, hwf => by
    simp only [stripPrefetchBFlat, TBlocks.wfCheck, Bool.and_eq_true] at hwf ⊢
    exact ⟨stripPrefetchFlat_wfCheck b hwf.1, stripPrefetchBFlat_wfCheck bs hwf.2⟩
end

mutual
private theorem stripPrefetchFlat_callsOkTF {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    (tf : TFlat rs) → PassFlatKit.callsOkTF allowed exits tf →
    PassFlatKit.callsOkTF allowed exits (stripPrefetchFlat tf)
  | .let_ _ k, hc => by
    dsimp only [PassFlatKit.callsOkTF] at hc
    dsimp only [stripPrefetchFlat]
    split <;> exact stripPrefetchFlat_callsOkTF k hc
  | .roAddr _ k, hc => stripPrefetchFlat_callsOkTF k hc
  | .fnAddr _ k, hc => stripPrefetchFlat_callsOkTF k hc
  | .load _ _ k, hc => stripPrefetchFlat_callsOkTF k hc
  | .store _ _ k, hc => stripPrefetchFlat_callsOkTF k hc
  | .call _ _ _ k _, hc => ⟨hc.1, stripPrefetchFlat_callsOkTF k hc.2⟩
  | .callTable _ _ _ _ k, hc => ⟨hc.1, stripPrefetchFlat_callsOkTF k hc.2⟩
  | .callInd _ _ _ k, hc => stripPrefetchFlat_callsOkTF k hc
  | .stackalloc _ _ _ b k, hc => ⟨stripPrefetchFlat_callsOkTF b hc.1,
      stripPrefetchFlat_callsOkTF k hc.2⟩
  | .jnz _ t e, hc => ⟨stripPrefetchFlat_callsOkTF t hc.1, stripPrefetchFlat_callsOkTF e hc.2⟩
  | .jump _ _, hc => hc
  | .ret _, hc => hc
  | .exit _ _, hc => hc
  | .hlt, hc => hc
  | .group bs k, hc => ⟨stripPrefetchBFlat_callsOkBs bs hc.1, stripPrefetchFlat_callsOkTF k hc.2⟩

private theorem stripPrefetchBFlat_callsOkBs {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) →
    PassFlatKit.callsOkBs allowed exits bs →
    PassFlatKit.callsOkBs allowed exits (stripPrefetchBFlat bs)
  | _, .nil, _ => trivial
  | _, .cons b bs, hc => ⟨stripPrefetchFlat_callsOkTF b hc.1, stripPrefetchBFlat_callsOkBs bs hc.2⟩
end

mutual
private theorem stripPrefetchFlat_wp {Γ_env : Env} {rs : List Ty} :
    (tf : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × Val t)} → {ls : List ((ts : List Ty) × Cont ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → tf.wfCheck Γ Δ = true → ∀ m, ∀ {Q : Post rs} {X : XPost},
    wp Γ_env Q X (denote Val Cont (stripPrefetchFlat tf) vs ls) m ↔
      wp Γ_env Q X (denote Val Cont tf vs ls) m
  | .let_ op k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [stripPrefetchFlat]
    split
    · next hint args =>
      dsimp only [denote]
      rw [hda]
      rcases args' with ⟨a, ⟨⟩⟩
      exact stripPrefetchFlat_wp k hΓ hΔ hwf.2 m
    · dsimp only [denote]
      rw [hda]
      dsimp only [wp, Op.wp]
      refine ⟨fun h => OpCode.wp_mono op.code _ (fun r hr =>
          (stripPrefetchFlat_wp k (CtxTypes.push r hΓ) hΔ hwf.2 m).1 hr) h,
        fun h => OpCode.wp_mono op.code _ (fun r hr =>
          (stripPrefetchFlat_wp k (CtxTypes.push r hΓ) hΔ hwf.2 m).2 hr) h⟩
  | .roAddr _ _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .fnAddr _ _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .load t a k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨a', hda⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1)
    dsimp only [stripPrefetchFlat, denote]
    rw [hda]
    dsimp only [wp]
    exact exists_congr fun v =>
      and_congr_right fun _ => stripPrefetchFlat_wp k (CtxTypes.cons hΓ) hΔ hwf.2 m
  | .store v a k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨v', hdv⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨a', hda⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.2)
    dsimp only [stripPrefetchFlat, denote]
    rw [hdv, hda]
    dsimp only [wp]
    exact and_congr_right fun _ => stripPrefetchFlat_wp k hΓ hΔ hwf.2 _
  | .call f bs args k _, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨args', hda⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1)
    dsimp only [stripPrefetchFlat, denote]
    rw [hda]
    dsimp only [wp]
    exact exists_congr fun P => exists_congr fun E =>
      and_congr_right fun _ => and_congr_left fun _ =>
        forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
          stripPrefetchFlat_wp k (CtxTypes.push r hΓ) hΔ hwf.2 m'
  | .callTable tbl bs idx args k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨idx', hdi⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    obtain ⟨args', hda⟩ := Option.isSome_iff_exists.1 (denoteArgs_isSome_of_checkArgs hΓ hwf.1.2)
    dsimp only [stripPrefetchFlat, denote]
    rw [hdi, hda]
    dsimp only [wp]
    exact exists_congr fun f => and_congr_right fun _ =>
      exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
            stripPrefetchFlat_wp k (CtxTypes.push r hΓ) hΔ hwf.2 m'
  | .callInd fn _ args _, _, _, vs, _, _, _, _, _ => by
    dsimp only [stripPrefetchFlat, denote]
    cases denoteArg vs fn <;> cases denoteArgs vs args <;> exact Iff.rfl
  | .stackalloc sz al ts b k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [stripPrefetchFlat, denote, wp]
    refine and_congr_right fun _ =>
      forall_congr' fun p => forall_congr' fun bs =>
        imp_congr_right fun _ => imp_congr_right fun _ =>
          forall_congr' fun m_all => imp_congr_right fun _ =>
            forall_congr' fun done => ?_
    refine imp_congr (forall_congr' fun res => forall_congr' fun m_out =>
      imp_congr_left (exists_congr fun m' => and_congr_right fun _ =>
        stripPrefetchFlat_wp k (CtxTypes.push res hΓ) hΔ hwf.2 m')) ?_
    exact stripPrefetchFlat_wp b (.cons hΓ) (.cons .nil) hwf.1 m_all
  | .jnz c t e, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    obtain ⟨c', hdc⟩ := Option.isSome_iff_exists.1 (denoteArg_isSome_of_checkArg hΓ hwf.1.1)
    dsimp only [stripPrefetchFlat, denote]
    rw [hdc]
    dsimp only [wp]
    exact and_congr
      (imp_congr_right fun _ => stripPrefetchFlat_wp t hΓ hΔ hwf.1.2 m)
      (imp_congr_right fun _ => stripPrefetchFlat_wp e hΓ hΔ hwf.2 m)
  | .jump _ _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .ret _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .exit _ _, _, _, _, _, _, _, _, _ => Iff.rfl
  | .hlt, _, _, _, _, _, _, _, _ => Iff.rfl
  | .group bs k, Γ, Δ, vs, ls, hΓ, hΔ, hwf, m => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [stripPrefetchFlat, denote, wp]
    exact forall_congr' fun Js =>
      imp_congr
        (stripPrefetchBFlat_closed bs hΓ (CtxTypes.push Js hΔ) hwf.1 Js)
        (stripPrefetchFlat_wp k hΓ (CtxTypes.push Js hΔ) hwf.2 m)

private theorem stripPrefetchBFlat_closed {Γ_env : Env} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × Val t)} → {ls : List ((ts : List Ty) × Cont ts)} →
    CtxTypes Γ vs → CtxTypes Δ ls → bs.wfCheck Γ Δ = true → (Js : Tup Cont sig) →
    ∀ {Q : Post rs} {X : XPost},
    Closed Γ_env Q X (denoteB Val Cont (stripPrefetchBFlat bs) vs ls) Js ↔
      Closed Γ_env Q X (denoteB Val Cont bs vs ls) Js
  | _, .nil, _, _, _, _, _, _, _, () => Iff.rfl
  | _, .cons b bs, Γ, Δ, vs, ls, hΓ, hΔ, hwf, Js => by
    simp only [TBlocks.wfCheck, Bool.and_eq_true] at hwf
    dsimp only [stripPrefetchBFlat, denoteB, Closed]
    exact and_congr
      (forall_congr' fun xs => forall_congr' fun m =>
        imp_congr_left (stripPrefetchFlat_wp b (CtxTypes.push xs hΓ) hΔ hwf.1 m))
      (stripPrefetchBFlat_closed bs hΓ hΔ hwf.2 Js.2)
end

/-- `stripPrefetchFlat` is a sound `TFlatPass`. -/
public theorem stripPrefetchFlat_tflatPass : TFlatPass (fun _ {_} tf => stripPrefetchFlat tf) where
  wfCheck tf hwf := stripPrefetchFlat_wfCheck tf hwf
  callsOk tf hwf hc := by
    have hwf' := stripPrefetchFlat_wfCheck tf hwf
    rw [PassFlatKit.denoteFunc_callsOk_iff hwf] at hc
    rw [PassFlatKit.denoteFunc_callsOk_iff hwf']
    exact stripPrefetchFlat_callsOkTF tf hc
  spec tf hwf xs m Q X hwp :=
    (stripPrefetchFlat_wp tf (CtxTypes.push xs .nil) .nil hwf m).2 hwp

private theorem fiLoopRotateFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiLoopRotateFlat as tf).wfCheck (pushTypes as []) [] = true := by
  dsimp only [fiLoopRotateFlat]
  split
  · exact OptFlatLoop.loopRotateFlat_wfCheck tf LoopRotate.defaultRotConfig hwf
  · exact hwf

private theorem denoteFunc_fiLoopRotateFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (fiLoopRotateFlat as tf) =
      fiLoopRotatePhoas (denoteFunc (as := as) tf) := by
  dsimp only [fiLoopRotateFlat, fiLoopRotatePhoas]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split
  · exact OptFlatLoop.denoteFunc_loopRotateFlat tf LoopRotate.defaultRotConfig hwf
  · rfl

private theorem fiLoopRotatePhoas_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((fiLoopRotatePhoas f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [fiLoopRotatePhoas]
  have hren : denoteFunc (as := as) (reifyFunc f) = f := Func.renorm_eq_self hf
  rw [hren]
  split
  · exact Func.loopRotate_callsOk hf LoopRotate.defaultRotConfig hc
  · exact hc

private theorem fiLoopRotatePhoas_spec {Γ : Env} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (fiLoopRotatePhoas f) xs m Q X := by
  dsimp only [fiLoopRotatePhoas]
  have hren : denoteFunc (as := as) (reifyFunc f) = f := Func.renorm_eq_self hf
  rw [hren]
  split
  · exact Func.loopRotate_spec hf LoopRotate.defaultRotConfig h
  · exact h

private theorem fiCondThreadOncePhoas_wf {as rs : List Ty} (splitOnly : Bool) {f : Func as rs} :
    (fiCondThreadOncePhoas splitOnly f).1.Wf := by
  dsimp only [fiCondThreadOncePhoas]
  split
  · exact Func.condThreadWithPlan_wf _ (Func.wf_of_denote (reifyFunc f) rfl)
  · exact Func.wf_of_denote (reifyFunc f) rfl

private theorem fiCondThreadOncePhoas_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} (splitOnly : Bool) {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((fiCondThreadOncePhoas splitOnly f).1 (fun _ => Unit) (fun _ => Unit)
      (Tup.units as)).callsOk allowed exits := by
  dsimp only [fiCondThreadOncePhoas]
  have hren : denoteFunc (as := as) (reifyFunc f) = f := Func.renorm_eq_self hf
  rw [hren]
  split
  · exact Func.condThreadWithPlan_callsOk _ hf hc
  · exact hc

private theorem fiCondThreadOncePhoas_spec {Γ : Env} {as rs : List Ty} (splitOnly : Bool)
    {f : Func as rs} (hf : f.Wf) {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (fiCondThreadOncePhoas splitOnly f).1 xs m Q X := by
  dsimp only [fiCondThreadOncePhoas]
  have hren : denoteFunc (as := as) (reifyFunc f) = f := Func.renorm_eq_self hf
  rw [hren]
  split
  · exact Func.condThreadWithPlan_spec _ hf h
  · exact h

private theorem fiCondThreadPhoas_wf {as rs : List Ty} {f : Func as rs} :
    (fiCondThreadPhoas f).Wf := by
  dsimp only [fiCondThreadPhoas]
  split
  · exact fiCondThreadOncePhoas_wf true
  · exact fiCondThreadOncePhoas_wf false

private theorem fiCondThreadPhoas_callsOk {allowed : List SigEntry} {exits : List Sym}
    {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((fiCondThreadPhoas f) (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk
      allowed exits := by
  dsimp only [fiCondThreadPhoas]
  have hf1 : (fiCondThreadOncePhoas false f).1.Wf := fiCondThreadOncePhoas_wf false
  have hc1 := fiCondThreadOncePhoas_callsOk false hf hc
  split
  · exact fiCondThreadOncePhoas_callsOk true hf1 hc1
  · exact hc1

private theorem fiCondThreadPhoas_spec {Γ : Env} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} (h : Func.spec Γ f xs m Q X) :
    Func.spec Γ (fiCondThreadPhoas f) xs m Q X := by
  dsimp only [fiCondThreadPhoas]
  have hf1 : (fiCondThreadOncePhoas false f).1.Wf := fiCondThreadOncePhoas_wf false
  have hs1 := fiCondThreadOncePhoas_spec false hf h
  split
  · exact fiCondThreadOncePhoas_spec true hf1 hs1
  · exact hs1

private theorem fiCondThreadOnceFlat_eq {as rs : List Ty} (tf : TFlat rs) (splitOnly : Bool)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiCondThreadOnceFlat as splitOnly tf).1 =
        reifyFunc (fiCondThreadOncePhoas splitOnly (denoteFunc (as := as) tf)).1 ∧
      (fiCondThreadOnceFlat as splitOnly tf).2 =
        (fiCondThreadOncePhoas splitOnly (denoteFunc (as := as) tf)).2 := by
  dsimp only [fiCondThreadOnceFlat, fiCondThreadOncePhoas]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  split
  · exact ⟨OptFlatBranch.condThreadWithPlanFlat_eq _ tf hwf, rfl⟩
  · exact ⟨(reifyFunc_denoteFunc_eq tf hwf).symm, rfl⟩

private theorem fiCondThreadFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    fiCondThreadFlat as tf = reifyFunc (fiCondThreadPhoas (denoteFunc (as := as) tf)) := by
  dsimp only [fiCondThreadFlat, fiCondThreadPhoas]
  have h1 := fiCondThreadOnceFlat_eq tf false hwf
  rw [h1.2]
  split
  · have hf1 : (fiCondThreadOncePhoas false (denoteFunc (as := as) tf)).1.Wf :=
      fiCondThreadOncePhoas_wf false
    have hwf1 : (fiCondThreadOnceFlat as false tf).1.wfCheck (pushTypes as []) [] = true := by
      rw [h1.1]; exact PassFlatKit.reifyFunc_wfCheck hf1
    have h2 := fiCondThreadOnceFlat_eq (fiCondThreadOnceFlat as false tf).1 true hwf1
    rw [h2.1, h1.1]
    exact congrArg reifyFunc (congrArg (fun g => (fiCondThreadOncePhoas true g).1)
      (Func.renorm_eq_self hf1))
  · exact h1.1

private theorem fiCondThreadFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiCondThreadFlat as tf).wfCheck (pushTypes as []) [] = true := by
  rw [fiCondThreadFlat_eq tf hwf]
  exact PassFlatKit.reifyFunc_wfCheck fiCondThreadPhoas_wf

private theorem denoteFunc_fiCondThreadFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (fiCondThreadFlat as tf) =
      fiCondThreadPhoas (denoteFunc (as := as) tf) := by
  rw [fiCondThreadFlat_eq tf hwf]
  exact Func.renorm_eq_self fiCondThreadPhoas_wf

/-- Every primitive `FiPassKind` pass is a sound `TFlatPass`. -/
public theorem FiPassKind.apply_tflatPass :
    (p : FiPassKind) → TFlatPass (fun as {_} tf => p.apply as tf)
  | .stripPrefetch => stripPrefetchFlat_tflatPass
  | .fold =>
    TFlatPass.ofPhoas OptFlatValue.foldFlat (fun f => Func.fold f)
      OptFlatValue.foldFlat_wfCheck OptFlatValue.denoteFunc_foldFlat
      Func.fold_callsOk (fun hf _ _ _ _ h => Func.fold_spec hf h)
  | .copy =>
    TFlatPass.ofPhoas OptFlatValue.copyFlat (fun f => Func.copy f)
      OptFlatValue.copyFlat_wfCheck OptFlatValue.denoteFunc_copyFlat
      Func.copy_callsOk (fun hf _ _ _ _ h => Func.copy_spec hf h)
  | .gvn =>
    TFlatPass.ofPhoas OptFlatValue.gvnFlat (fun f => Func.gvn f)
      OptFlatValue.gvnFlat_wfCheck OptFlatValue.denoteFunc_gvnFlat
      Func.gvn_callsOk (fun hf _ _ _ _ h => Func.gvn_spec hf h)
  | .dceP =>
    TFlatPass.ofPhoas OptFlatCfg.dcePFlat (fun f => Func.dceP f)
      OptFlatCfg.dcePFlat_wfCheck OptFlatCfg.denoteFunc_dcePFlat
      (fun hf hc => Func.dceP_callsOk hf 0 hc)
      (fun hf _ _ _ _ h => Func.dceP_spec hf h)
  | .simplifyGroupPlan =>
    TFlatPass.ofPhoas OptFlatSimplifyGroup.simplifyGroupPlanFlat (fun f => Func.simplifyGroupPlan f)
      OptFlatSimplifyGroup.simplifyGroupPlanFlat_wfCheck
      OptFlatSimplifyGroup.denoteFunc_simplifyGroupPlanFlat
      Func.simplifyGroupPlan_callsOk (fun hf _ _ _ _ h => Func.simplifyGroupPlan_spec hf h)
  | .divConst =>
    TFlatPass.ofPhoas OptFlatMem.divConstFlat (fun f => Func.divConst f)
      OptFlatMem.divConstFlat_wfCheck OptFlatMem.denoteFunc_divConstFlat
      Func.divConst_callsOk (fun hf _ _ _ _ h => Func.divConst_spec hf h)
  | .memLoad =>
    TFlatPass.ofPhoas OptFlatMem.memLoadFlat (fun f => Func.memLoad f)
      OptFlatMem.memLoadFlat_wfCheck OptFlatMem.denoteFunc_memLoadFlat
      Func.memLoad_callsOk (fun hf _ _ _ _ h => Func.memLoad_spec hf h)
  | .loadGather =>
    { wfCheck := fun tf hwf => OptFlatLoadGather.loadGatherFlat_wfCheck tf hwf
      callsOk := fun tf hwf hc => OptFlatLoadGather.loadGatherFlat_callsOk tf hwf hc
      spec := fun tf hwf xs m Q X hwp => OptFlatLoadGather.loadGatherFlat_spec tf hwf xs m Q X hwp }
  | .deadLoadElim =>
    TFlatPass.ofPhoas OptFlatCfg.deadLoadElimFlat (fun f => Func.deadLoadElim f)
      OptFlatCfg.deadLoadElimFlat_wfCheck OptFlatCfg.denoteFunc_deadLoadElimFlat
      Func.deadLoadElim_callsOk (fun hf _ _ _ _ h => Func.deadLoadElim_spec hf h)
  | .assumeBits =>
    TFlatPass.ofPhoas OptFlatMem.assumeBitsFlat (fun f => Func.assumeBits f)
      OptFlatMem.assumeBitsFlat_wfCheck OptFlatMem.denoteFunc_assumeBitsFlat
      Func.assumeBits_callsOk (fun hf _ _ _ _ h => Func.assumeBits_spec hf h)
  | .licm =>
    TFlatPass.ofPhoas OptFlatLoop.licmFlat (fun f => Func.licm f)
      OptFlatLoop.licmFlat_wfCheck OptFlatLoop.denoteFunc_licmFlat
      Func.licm_callsOk (fun hf _ _ _ _ h => Func.licm_spec hf h)
  | .loopRotate =>
    TFlatPass.ofPhoas fiLoopRotateFlat fiLoopRotatePhoas
      (fun tf hwf => fiLoopRotateFlat_wfCheck tf hwf)
      (fun tf hwf => denoteFunc_fiLoopRotateFlat tf hwf)
      (fun hf hc => fiLoopRotatePhoas_callsOk hf hc)
      (fun hf _ _ _ _ h => fiLoopRotatePhoas_spec hf h)
  | .pathCond =>
    TFlatPass.ofPhoas OptFlatPathCond.pathCondOptFlat (fun f => Func.pathCondOpt f)
      OptFlatPathCond.pathCondOptFlat_wfCheck OptFlatPathCond.denoteFunc_pathCondOptFlat
      Func.pathCondOpt_callsOk (fun hf _ _ _ _ h => Func.pathCondOpt_spec hf h)
  | .condThread =>
    TFlatPass.ofPhoas fiCondThreadFlat fiCondThreadPhoas
      (fun tf hwf => fiCondThreadFlat_wfCheck tf hwf)
      (fun tf hwf => denoteFunc_fiCondThreadFlat tf hwf)
      (fun hf hc => fiCondThreadPhoas_callsOk hf hc)
      (fun hf _ _ _ _ h => fiCondThreadPhoas_spec hf h)
  | .tailDup =>
    TFlatPass.ofPhoas (fun as {_} tf => OptFlatBranch.tailDupFlat as tf {})
      (fun f => Func.tailDup f {})
      (fun tf hwf => OptFlatBranch.tailDupFlat_wfCheck tf {} hwf)
      (fun tf hwf => OptFlatBranch.denoteFunc_tailDupFlat tf {} hwf)
      (fun hf hc => Func.tailDup_callsOk hf {} hc)
      (fun hf _ _ _ _ h => Func.tailDup_spec hf {} h)
  | .ifOpt =>
    TFlatPass.ofPhoas (OptFlatCfg.ifOptFlat false) (fun f => Func.ifOpt f)
      (OptFlatCfg.ifOptFlat_wfCheck false) (OptFlatCfg.denoteFunc_ifOptFlat_false)
      Func.ifOpt_callsOk (fun hf _ _ _ _ h => Func.ifOpt_spec hf h)
  | .ifOptBits =>
    TFlatPass.ofPhoas (OptFlatCfg.ifOptFlat true) (fun f => Func.ifOptBits f)
      (OptFlatCfg.ifOptFlat_wfCheck true) (OptFlatCfg.denoteFunc_ifOptFlat_true)
      Func.ifOptBits_callsOk (fun hf _ _ _ _ h => Func.ifOptBits_spec hf h)

/-- Any sequential `List FiPassKind` pipeline is a sound `TFlatPass`. -/
public theorem runFiPasses_tflatPass (passes : List FiPassKind) :
    TFlatPass (runFiPasses passes) := by
  unfold runFiPasses
  exact TFlatPass.foldl (fun p as {_} tf => p.apply as tf) FiPassKind.apply_tflatPass passes

/-- `fiOptFlat` is a sound `TFlatPass`. -/
public theorem fiOptFlat_tflatPass : TFlatPass fiOptFlat :=
  TFlatPass.ofEq (fun _ {_} tf => (fiOptFlat_eq _ tf).symm) (runFiPasses_tflatPass fiOptPasses)

/-- `fiPrepassFlat` is a sound `TFlatPass`. -/
public theorem fiPrepassFlat_tflatPass : TFlatPass fiPrepassFlat :=
  TFlatPass.ofEq (fun _ {_} tf => (fiPrepassFlat_eq _ tf).symm)
    (runFiPasses_tflatPass fiPrepassPasses)

/-- `fiOptFlat` preserves `TFlat.wfCheck`. -/
public theorem fiOptFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiOptFlat as tf).wfCheck (pushTypes as []) [] = true :=
  fiOptFlat_tflatPass.wfCheck tf hwf

/-- `fiPrepassFlat` preserves `TFlat.wfCheck`. -/
public theorem fiPrepassFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiPrepassFlat as tf).wfCheck (pushTypes as []) [] = true :=
  fiPrepassFlat_tflatPass.wfCheck tf hwf

/-- `fiPrepassFnTFlat` preserves `TFlatFn.wfCheck` for any well-formed `f : Fn`. -/
public theorem fiPrepassFnTFlat_wfCheck {f : Fn} (hf : f.Wf) :
    (fiPrepassFnTFlat f).wfCheck = true :=
  fiPrepassFlat_wfCheck (reifyFunc f.body) (PassFlatKit.reifyFunc_wfCheck hf)

/-- `fiPrepassFn` unconditionally produces a well-formed function body. -/
public theorem fiPrepassFn_wf (f : Fn) : (fiPrepassFn f).Wf :=
  Func.wf_of_denote (fiPrepassFlat f.as (reifyFunc f.body)) rfl

/-- `fiPrepassFn` preserves `Fn.callsOk` for any well-formed function. -/
public theorem fiPrepassFn_callsOk {allowed : List SigEntry} {exits : List Sym}
    {f : Fn} (hf : f.Wf) (hc : f.callsOk allowed exits) :
    (fiPrepassFn f).callsOk allowed exits :=
  fiPrepassFlat_tflatPass.fn_callsOk hf hc

/-- `fiPrepassFn` refines `Func.wp` for any well-formed function. -/
public theorem fiPrepassFn_spec {Γ : Env} {f : Fn} (hf : f.Wf)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Func.wp Γ f.body xs m Q X) :
    Func.wp Γ (fiPrepassFn f).body xs m Q X :=
  fiPrepassFlat_tflatPass.fn_spec hf h

/-- `fiPrepassNoInl` preserves `ModuleOk Γ`. -/
public theorem fiPrepassNoInl_ok {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ModuleOk Γ (fiPrepassNoInl M) :=
  Module.mapFns_ok hM (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f _ => fiPrepassFn_wf f)
    (fun _ _ _ => fiPrepassFn_callsOk)
    (fun _ => fiPrepassFn_spec)

/-- `fiPrepass plan` preserves `ModuleOk Γ` for ANY `plan : InlPlan`. -/
public theorem fiPrepass_ok {Γ : Env} {M : Module} (plan : InlPlan) (hM : ModuleOk Γ M) :
    ModuleOk Γ (fiPrepass plan M) :=
  fiPrepassNoInl_ok (Module.inlinePlan_ok plan hM)

/-! ## 3. Entry-Function Tracking (`findFnOr`) & `Spec6At` Transport -/

private theorem find?_name_eq_some_of_mem_nodup {fns : List Fn} {f : Fn} {nm : Sym}
    (hnd : (fns.map Fn.name).Nodup) (hf : f ∈ fns) (hnm : f.name = nm) :
    fns.find? (fun g => g.name == nm) = some f := by
  induction fns with
  | nil => nomatch hf
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [List.find?]
    rcases List.mem_cons.mp hf with rfl | htl
    · simp [hnm]
    · have hne : (hd.name == nm) = false :=
        beq_false_of_ne fun heq => hnd.1 (heq ▸ hnm ▸ List.mem_map_of_mem htl)
      simp [hne, ih hnd.2 htl]

/-- Under unique function names, `findFnOr fns fallback` recovers the unique `f ∈ fns` whose
symbol name equals `fallback.name`. -/
public theorem findFnOr_eq_of_mem_nodup {fns : List Fn} {f fallback : Fn}
    (hnd : (fns.map Fn.name).Nodup) (hf : f ∈ fns) (hnm : f.name = fallback.name) :
    findFnOr fns fallback = f := by
  dsimp only [findFnOr]
  rw [find?_name_eq_some_of_mem_nodup hnd hf hnm]

private theorem namesNodup_fns {M : Module} (hnd : M.namesNodup) :
    (M.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp hnd).1

private theorem fn_wf_of_moduleOk {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    {fn : Fn} (hfn : fn ∈ M.fns) : fn.Wf := by
  obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hfn
  exact (hM.fnsOk pre fn post hsp).1

private theorem eqRec_trans_arg {ts₁ ts₂ ts₃ : List Ty}
    (h12 : ts₁ = ts₂) (h23 : ts₂ = ts₃) (x : Tup Val ts₃) :
    h12 ▸ ((h12.trans h23) ▸ x) = h23 ▸ x := by
  subst h12; subst h23; rfl

private theorem eqRec_trans_ret {rs₁ rs₂ rs₃ : List Ty}
    (h12 : rs₁ = rs₂) (h23 : rs₂ = rs₃) (r : Tup Val rs₂) :
    ((h12.trans h23) ▸ (h12.symm ▸ r)) = h23 ▸ r := by
  subst h12; subst h23; rfl

/-- Transport `Spec6At` across any name/signature-preserving `Module.mapFns g` that refines
`Func.wp` under `Env.ofModule M Γ`. -/
public theorem Spec6At.mapFns {Γ : Env} {M : Module} {fn : Fn} {g : Fn → Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hfnWf : fn.Wf)
    (hName : ∀ f, (g f).name = f.name)
    (hAs : ∀ f, (g f).as = f.as)
    (hRs : ∀ f, (g f).rs = f.rs)
    (hSpec : ∀ f, f.Wf → ∀ xs m Q X,
      Func.wp (Env.ofModule M Γ) f.body (hAs f ▸ xs) m
        (fun r m' => Q ((hRs f).symm ▸ r) m') X →
      Func.wp (Env.ofModule M Γ) (g f).body xs m Q X)
    (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (M.mapFns g) (g fn) Pre Post := by
  refine ⟨⟨(hAs fn).trans hspec.sig.1, (hRs fn).trans hspec.sig.2⟩, fun bs1 bs2 n hPre hfit => ?_⟩
  rw [Env.ofModule_mapFns M Γ hName hAs hRs]
  refine hSpec fn hfnWf _ _ _ _ ?_
  rw [eqRec_trans_arg (hAs fn) hspec.sig.1]
  have hret :
      (fun (r : Tup Val fn.rs) m' =>
        Post bs1 bs2 n (((hRs fn).trans hspec.sig.2) ▸ ((hRs fn).symm ▸ r)).1 m') =
      (fun (r : Tup Val fn.rs) m' => Post bs1 bs2 n (hspec.sig.2 ▸ r).1 m') := by
    funext r m'
    rw [eqRec_trans_ret (hRs fn) hspec.sig.2 r]
  rw [hret]
  exact hspec.wp bs1 bs2 n hPre hfit

private theorem inlineFnsPlan_mem_ex {Δ : Env} (plan : InlPlan) :
    ∀ (cands rest : List Fn),
      CandsWpOk Δ cands →
      (∀ f ∈ rest, f.Wf ∧
        ∀ xs m Q X, Δ f.name f.as f.rs xs m Q X → Func.wp Δ f.body xs m Q X) →
      ∀ {fn : Fn}, fn ∈ rest →
        ∃ cs : List Fn, CandsWpOk Δ cs ∧
          (fn.inline cs).renorm ∈ inlineFnsPlan plan cands rest
  | _, [], _, _, _, hfn => nomatch hfn
  | cands, hd :: tl, hcands, hrest, fn, hfn => by
    let cs := selectPlanCands plan cands hd.name
    have hwpCs : CandsWpOk Δ cs :=
      fun g hg => hcands g (selectPlanCands_mem plan cands hd.name g hg)
    rcases List.mem_cons.mp hfn with rfl | htl
    · exact ⟨cs, hwpCs, List.mem_cons_self⟩
    · obtain ⟨hhd_wf, hhd_spec⟩ := hrest hd List.mem_cons_self
      let hd0 := hd.inline cs
      let hd' := hd0.renorm
      have hhd0_wf : hd0.Wf := Func.inline_wf hwpCs.wfOk hhd_wf
      have hhd'_wf : hd'.Wf := Fn.renorm_wf hd0
      have hhd'_spec : ∀ xs m Q X, Δ hd'.name hd'.as hd'.rs xs m Q X →
          Func.wp Δ hd'.body xs m Q X := fun xs m Q X hG =>
        Fn.renorm_spec hhd0_wf (Func.inline_spec hwpCs hd.body (hhd_spec xs m Q X hG))
      have hcands' : CandsWpOk Δ (hd' :: cands) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨hhd'_wf, hhd'_spec⟩
        · exact hcands g hg
      obtain ⟨cs', hwpCs', hmem'⟩ := inlineFnsPlan_mem_ex plan (hd' :: cands) tl hcands'
        (fun f hf => hrest f (List.mem_cons_of_mem _ hf)) htl
      exact ⟨cs', hwpCs', List.mem_cons_of_mem _ hmem'⟩

private theorem inlinePlan_entry_witness {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    ∃ cs : List Fn, CandsWpOk (Env.ofModule M Γ) cs ∧
      (fn.inline cs).renorm ∈ (M.inlinePlan plan).fns ∧
      findFnOr (M.inlinePlan plan).fns fn = (fn.inline cs).renorm := by
  have hMod := hM.ofModule
  have hrest : ∀ f ∈ M.fns, f.Wf ∧
      ∀ xs m Q X, Env.ofModule M Γ f.name f.as f.rs xs m Q X →
        Func.wp (Env.ofModule M Γ) f.body xs m Q X := fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
    have ⟨hwf, _, hsp'⟩ := hMod.fnsOk pre f post hsp
    exact ⟨hwf, hsp'⟩
  obtain ⟨cs, hwpCs, hmem⟩ := inlineFnsPlan_mem_ex plan [] M.fns (fun _ h => nomatch h) hrest hfn
  have hnd : ((M.inlinePlan plan).fns.map Fn.name).Nodup :=
    namesNodup_fns (Module.inlinePlan_ok plan hM).nodup
  exact ⟨cs, hwpCs, hmem, findFnOr_eq_of_mem_nodup (fallback := fn) hnd hmem rfl⟩

/-- Membership witness for the plan-inlined image of `fn ∈ M.fns`. -/
public theorem inlinePlan_entry_mem {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (M.inlinePlan plan).fns fn ∈ (M.inlinePlan plan).fns := by
  obtain ⟨_, _, hmem, heq⟩ := inlinePlan_entry_witness plan hM hfn
  rw [heq]; exact hmem

/-- Transport `Spec6At` across `Module.inlinePlan plan` for ANY `plan : InlPlan`, keeping the
exact same `Pre`/`Post` and locating the transformed entry via `findFnOr`. -/
public theorem Spec6At.inlinePlan {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (M.inlinePlan plan) (findFnOr (M.inlinePlan plan).fns fn) Pre Post := by
  obtain ⟨cs, hwpCs, _, heq⟩ := inlinePlan_entry_witness plan hM hfn
  rw [heq]
  have hfnWf : fn.Wf := fn_wf_of_moduleOk hM hfn
  have h0Wf : (fn.inline cs).Wf := Func.inline_wf hwpCs.wfOk hfnWf
  refine ⟨hspec.sig, fun bs1 bs2 n hPre hfit => ?_⟩
  rw [Env.ofModule_inlinePlan M Γ plan]
  exact Fn.renorm_spec h0Wf (Func.inline_spec hwpCs fn.body (hspec.wp bs1 bs2 n hPre hfit))

/-- `findFnOr` over `fiPrepassNoInl M` recovers `fiPrepassFn fn`. -/
public theorem fiPrepassNoInl_entry_eq {Γ : Env} {M : Module} {fn : Fn}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (fiPrepassNoInl M).fns fn = fiPrepassFn fn := by
  have hnd : ((fiPrepassNoInl M).fns.map Fn.name).Nodup :=
    namesNodup_fns (fiPrepassNoInl_ok hM).nodup
  exact findFnOr_eq_of_mem_nodup (fallback := fn) hnd (List.mem_map_of_mem hfn) rfl

/-- Membership witness for `findFnOr (fiPrepassNoInl M).fns fn`. -/
public theorem fiPrepassNoInl_entry_mem {Γ : Env} {M : Module} {fn : Fn}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (fiPrepassNoInl M).fns fn ∈ (fiPrepassNoInl M).fns := by
  rw [fiPrepassNoInl_entry_eq hM hfn]
  exact List.mem_map_of_mem hfn

/-- Transport `Spec6At` across `fiPrepassNoInl` directly on `fiPrepassFn fn`. -/
public theorem Spec6At.fiPrepassNoInl {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (FastInterp.fiPrepassNoInl M) (fiPrepassFn fn) Pre Post :=
  Spec6At.mapFns (fn_wf_of_moduleOk hM hfn)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => fiPrepassFn_spec) hspec

/-- Transport `Spec6At` across `fiPrepassNoInl` using `findFnOr`. -/
public theorem Spec6At.fiPrepassNoInl_findFnOr {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (FastInterp.fiPrepassNoInl M)
      (findFnOr (FastInterp.fiPrepassNoInl M).fns fn) Pre Post := by
  rw [fiPrepassNoInl_entry_eq hM hfn]
  exact Spec6At.fiPrepassNoInl hM hfn hspec

/-- Name preservation for `findFnOr (M.inlinePlan plan).fns fn`. -/
public theorem inlinePlan_entry_name {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    (findFnOr (M.inlinePlan plan).fns fn).name = fn.name := by
  obtain ⟨_, _, _, heq⟩ := inlinePlan_entry_witness plan hM hfn
  rw [heq]; rfl

/-- `findFnOr` over `fiPrepass plan M` equals `fiPrepassFn` applied to the inlined entry. -/
public theorem fiPrepass_entry_eq {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (fiPrepass plan M).fns fn = fiPrepassFn (findFnOr (M.inlinePlan plan).fns fn) := by
  have hnd : ((fiPrepass plan M).fns.map Fn.name).Nodup :=
    namesNodup_fns (fiPrepass_ok plan hM).nodup
  have hmem : fiPrepassFn (findFnOr (M.inlinePlan plan).fns fn) ∈ (fiPrepass plan M).fns :=
    List.mem_map_of_mem (inlinePlan_entry_mem plan hM hfn)
  exact findFnOr_eq_of_mem_nodup (fallback := fn) hnd hmem (inlinePlan_entry_name plan hM hfn)

/-- Membership witness for `findFnOr (fiPrepass plan M).fns fn`. -/
public theorem fiPrepass_entry_mem {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (fiPrepass plan M).fns fn ∈ (fiPrepass plan M).fns := by
  rw [fiPrepass_entry_eq plan hM hfn]
  exact List.mem_map_of_mem (inlinePlan_entry_mem plan hM hfn)

/-- Name preservation for `findFnOr (fiPrepass plan M).fns fn`. -/
public theorem fiPrepass_entry_name {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    (findFnOr (fiPrepass plan M).fns fn).name = fn.name := by
  rw [fiPrepass_entry_eq plan hM hfn]
  exact inlinePlan_entry_name plan hM hfn

/-- Transport `Spec6At` across the full `fiPrepass plan` pipeline (`inlinePlan` + `fiPrepassFn`),
preserving the exact `Pre`/`Post` with zero kernel evaluation. -/
public theorem Spec6At.fiPrepass {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (FastInterp.fiPrepass plan M)
      (findFnOr (FastInterp.fiPrepass plan M).fns fn) Pre Post := by
  rw [fiPrepass_entry_eq plan hM hfn]
  exact Spec6At.fiPrepassNoInl (Module.inlinePlan_ok plan hM)
    (inlinePlan_entry_mem plan hM hfn) (Spec6At.inlinePlan plan hM hfn hspec)

/-! ## 4. `Verified6` Pre-Pass Constructors -/

/-- Construct a `Verified6` bundle from a pre-bound `M' = fiPrepassNoInl M` and any
`VerifiedModProp M' P` witness (legacy or RB64 frontend, `<= std3`). -/
@[expose] public def Verified6.ofPrepassNoInlEqMod {Γ : Env} {M M' : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hEq : M' = fiPrepassNoInl M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hm : VerifiedModProp M' P) : Verified6 :=
  Verified6.ofVerifiedModProp (fn := findFnOr M'.fns fn)
    (hEq.symm ▸ fiPrepassNoInl_ok hM)
    ((congrArg Module.externs hEq).trans hext)
    (hEq.symm ▸ fiPrepassNoInl_entry_mem hM hfn)
    (hEq.symm ▸ Spec6At.fiPrepassNoInl_findFnOr hM hfn hspec)
    hm

/-- Construct a `Verified6` bundle from a pre-bound `M' = fiPrepass plan M` and any
`VerifiedModProp M' P` witness (legacy or RB64 frontend, `<= std3`). -/
@[expose] public def Verified6.ofPrepassEqMod {Γ : Env} {M M' : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hEq : M' = fiPrepass plan M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hm : VerifiedModProp M' P) : Verified6 :=
  Verified6.ofVerifiedModProp (fn := findFnOr M'.fns fn)
    (hEq.symm ▸ fiPrepass_ok plan hM)
    ((congrArg Module.externs hEq).trans hext)
    (hEq.symm ▸ fiPrepass_entry_mem plan hM hfn)
    (hEq.symm ▸ Spec6At.fiPrepass plan hM hfn hspec)
    hm

/-- Construct a `Verified6` bundle from a pre-bound `M' = fiPrepassNoInl M` without re-evaluating
`fiPrepassNoInl M` at runtime. -/
@[expose] public def Verified6.ofPrepassNoInlEq {Γ : Env} {M M' : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hEq : M' = fiPrepassNoInl M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M' = .ok P) : Verified6 :=
  Verified6.ofSpec (fn := findFnOr M'.fns fn)
    (hEq.symm ▸ fiPrepassNoInl_ok hM)
    ((congrArg Module.externs hEq).trans hext)
    (hEq.symm ▸ fiPrepassNoInl_entry_mem hM hfn)
    (hEq.symm ▸ Spec6At.fiPrepassNoInl_findFnOr hM hfn hspec)
    hc

/-- Construct a `Verified6` bundle directly for `fiPrepassNoInl M` (works for ANY verified solver
module without requiring a custom `InlPlan`). -/
@[expose] public def Verified6.ofPrepassNoInl {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile (fiPrepassNoInl M) = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq rfl hM hext hfn hspec hc

/-- Construct a `Verified6` bundle from a pre-bound `M' = fiPrepass plan M` without re-evaluating
`fiPrepass plan M` at runtime. -/
@[expose] public def Verified6.ofPrepassEq {Γ : Env} {M M' : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hEq : M' = fiPrepass plan M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile M' = .ok P) : Verified6 :=
  Verified6.ofSpec (fn := findFnOr M'.fns fn)
    (hEq.symm ▸ fiPrepass_ok plan hM)
    ((congrArg Module.externs hEq).trans hext)
    (hEq.symm ▸ fiPrepass_entry_mem plan hM hfn)
    (hEq.symm ▸ Spec6At.fiPrepass plan hM hfn hspec)
    hc

/-- Construct a `Verified6` bundle directly for `fiPrepass plan M` with the exact same
`Pre`/`Post` contract (zero TCB change, zero solver re-proof). -/
@[expose] public def Verified6.ofPrepass {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compile (fiPrepass plan M) = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan rfl hM hext hfn hspec hc

/-- Construct a `Verified6` bundle directly from parallel `fiPrepassNoInlPar` and
`compilePar` (`Task.spawn` workers, exact same `Pre`/`Post` contract). -/
@[expose] public def Verified6.ofPrepassNoInlPar {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : compilePar (fiPrepassNoInlPar M workers threshold) workers threshold = .ok P) :
    Verified6 :=
  Verified6.ofPrepassNoInlEq (fiPrepassNoInlPar_eq M workers threshold) hM hext hfn hspec
    ((compilePar_eq (fiPrepassNoInlPar M workers threshold) workers threshold).symm.trans hc)

/-- Construct a `Verified6` bundle directly from parallel `fiPrepassPar` and
`compilePar` (`Task.spawn` workers, exact same `Pre`/`Post` contract). -/
@[expose] public def Verified6.ofPrepassPar {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (workers : Nat := defaultParWorkers) (threshold : Nat := defaultParThreshold)
    (hc : compilePar (fiPrepassPar plan M workers threshold) workers threshold = .ok P) :
    Verified6 :=
  Verified6.ofPrepassEq plan (fiPrepassPar_eq plan M workers threshold) hM hext hfn hspec
    ((compilePar_eq (fiPrepassPar plan M workers threshold) workers threshold).symm.trans hc)

/-! ## 5. Zero-Round-Trip `compileFlat` Bridging for `fiPrepass*TFlat` -/

/-- Every `TFlatFn` in `fiPrepassNoInlTFlat M` passes `TFlatFn.wfCheck` when `ModuleOk Γ M`. -/
public theorem fiPrepassNoInlTFlat_wfCheck {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ fiPrepassNoInlTFlat M, f.wfCheck = true := by
  intro f hf
  rcases List.mem_map.1 hf with ⟨fn, hfn, rfl⟩
  exact fiPrepassFnTFlat_wfCheck (fn_wf_of_moduleOk hM hfn)

/-- Every `TFlatFn` in `fiPrepassTFlat plan M` passes `TFlatFn.wfCheck` when `ModuleOk Γ M`. -/
public theorem fiPrepassTFlat_wfCheck {Γ : Env} {M : Module} (plan : InlPlan)
    (hM : ModuleOk Γ M) :
    ∀ f ∈ fiPrepassTFlat plan M, f.wfCheck = true :=
  fiPrepassNoInlTFlat_wfCheck (Module.inlinePlan_ok plan hM)

private theorem module_of_fiPrepassNoInlTFlat (M : Module) :
    (⟨(fiPrepassNoInlTFlat M).map TFlatFn.toFn, M.externs, M.exits, M.rodata⟩ : Module) =
      fiPrepassNoInl M := by
  cases M
  simp only [fiPrepassNoInl, Module.mapFns, fiPrepassNoInlTFlat, List.map_map]
  rfl

/-- Direct `compileFlat` on `fiPrepassNoInlTFlat M` equals `compile (fiPrepassNoInl M)` with zero
`denoteFunc`/`reifyFunc` round-trips. -/
public theorem compileFlat_fiPrepassNoInlTFlat {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    compileFlat M.externs (fiPrepassNoInlTFlat M) = compile (fiPrepassNoInl M) := by
  rw [← module_of_fiPrepassNoInlTFlat M]
  exact compileFlat_eq M.externs M.exits (fiPrepassNoInlTFlat M) (fiPrepassNoInlTFlat_wfCheck hM)

/-- Direct `compileFlat` on `fiPrepassTFlat plan M` equals `compile (fiPrepass plan M)` with zero
`denoteFunc`/`reifyFunc` round-trips. -/
public theorem compileFlat_fiPrepassTFlat {Γ : Env} {M : Module} (plan : InlPlan)
    (hM : ModuleOk Γ M) :
    compileFlat M.externs (fiPrepassTFlat plan M) = compile (fiPrepass plan M) :=
  compileFlat_fiPrepassNoInlTFlat (Module.inlinePlan_ok plan hM)

/-- Construct a `Verified6` bundle from pre-bound `fns = fiPrepassNoInlTFlat M` compiled directly
via `compileFlat` (`0` `denoteFunc`/`reifyFunc` round-trips and `0` pre-pass recomputation). -/
@[expose] public def Verified6.ofPrepassNoInlFlatEq {Γ : Env} {M : Module}
    {fns : List TFlatFn} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hEq : fns = fiPrepassNoInlTFlat M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compileFlat M.externs fns = .ok P) : Verified6 :=
  let M' : Module := ⟨fns.map TFlatFn.toFn, M.externs, M.exits, M.rodata⟩
  have hMod : M' = fiPrepassNoInl M := by
    subst hEq; exact module_of_fiPrepassNoInlTFlat M
  Verified6.ofPrepassNoInlEq (M' := M') hMod hM hext hfn hspec
    (hMod.symm ▸ (compileFlat_fiPrepassNoInlTFlat hM).symm.trans (hEq ▸ hc))

/-- Construct a `Verified6` bundle directly via `compileFlat` on `fiPrepassNoInlTFlat M`. -/
@[expose] public def Verified6.ofPrepassNoInlFlat {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compileFlat M.externs (fiPrepassNoInlTFlat M) = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlFlatEq rfl hM hext hfn hspec hc

/-- Construct a `Verified6` bundle from pre-bound `fns = fiPrepassTFlat plan M` compiled directly
via `compileFlat` (`0` `denoteFunc`/`reifyFunc` round-trips and `0` pre-pass recomputation). -/
@[expose] public def Verified6.ofPrepassFlatEq {Γ : Env} {M : Module}
    {fns : List TFlatFn} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hEq : fns = fiPrepassTFlat plan M)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compileFlat M.externs fns = .ok P) : Verified6 :=
  let M' : Module := ⟨fns.map TFlatFn.toFn, M.externs, M.exits, M.rodata⟩
  have hMod : M' = fiPrepass plan M := by
    subst hEq; exact module_of_fiPrepassNoInlTFlat (M.inlinePlan plan)
  Verified6.ofPrepassEq plan (M' := M') hMod hM hext hfn hspec
    (hMod.symm ▸ (compileFlat_fiPrepassTFlat plan hM).symm.trans (hEq ▸ hc))

/-- Construct a `Verified6` bundle directly via `compileFlat` on `fiPrepassTFlat plan M`. -/
@[expose] public def Verified6.ofPrepassFlat {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post)
    {P : Prog} (hc : compileFlat M.externs (fiPrepassTFlat plan M) = .ok P) : Verified6 :=
  Verified6.ofPrepassFlatEq plan rfl hM hext hfn hspec hc

end LeanQbe.T.FastInterp
