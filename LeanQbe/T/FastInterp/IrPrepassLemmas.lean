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
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.TailDupLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LoopRotateLemmas
import LeanQbe.T.CondThreadOptLemmas2
import LeanQbe.T.SimplifyGroupPlanLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.InlineLemmas
import LeanQbe.T.InlinePlanSeg
import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.OptFlatValueLemmas
import LeanQbe.T.OptFlatMemLemmas
import LeanQbe.T.OptFlatCfgLemmas0
import LeanQbe.T.OptFlatLoopLemmas
import LeanQbe.T.OptFlatBranchLemmas
import LeanQbe.T.OptFlatSimplifyGroupLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.PassFlatKit

/-!
# Soundness Proofs for the FastInterp Native IR Pre-Pass (`IrPrepassLemmas`)

Composes LeanQBE's existing verified native IR pass theorems (`<= std3`, `0` TCB changes,
`0` solver re-proofs) to lift ANY `ModuleOk` + `Spec6At` contract through `fiPrepassNoInl`
and `fiPrepass plan` into `Verified6`:

* `Module.mapFns_ok`, `Env.ofModule_mapFns`: generic name/signature-preserving `ModuleOk` lifter.
* `Func.opt_callsOk`, `fiPrepassFn_body_eq`, `fiPrepassFn_{wf,callsOk,spec}`: exact flat-to-PHOAS
  equivalence and soundness for `fiPrepassFn`.
* `fiPrepassNoInl_ok`, `fiPrepass_ok`: whole-module `ModuleOk` preservation.
* `Spec6At.mapFns`, `Spec6At.inlinePlan`, `Spec6At.fiPrepassNoInl`, `Spec6At.fiPrepass`:
  `Spec6At` transport with identical `Pre`/`Post`.
* `Verified6.ofPrepassNoInlEq`, `Verified6.ofPrepassNoInl`, `Verified6.ofPrepassEq`,
  `Verified6.ofPrepass`: computable `Verified6` constructors with zero kernel unfolding.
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

/-! ## 2. Flat-to-PHOAS Equivalence & Per-Function Correctness (`fiPrepassFn`) -/

/-- `fiOptFlat` preserves `TFlat.wfCheck`. -/
public theorem fiOptFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiOptFlat as tf).wfCheck (pushTypes as []) [] = true := by
  rw [fiOptFlat_eq]
  have hw1 := OptFlatValue.foldFlat_wfCheck tf hwf
  have hw2 := OptFlatValue.copyFlat_wfCheck _ hw1
  have hw3 := OptFlatValue.gvnFlat_wfCheck _ hw2
  have hw4 := OptFlatValue.copyFlat_wfCheck _ hw3
  have hw5 := OptFlatValue.foldFlat_wfCheck _ hw4
  exact OptFlatCfg.dcePFlat_wfCheck _ hw5

/-- `denoteFunc (fiOptFlat as tf) = Func.opt (denoteFunc tf)` under `wfCheck`. -/
public theorem denoteFunc_fiOptFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (fiOptFlat as tf) = Func.opt (denoteFunc (as := as) tf) := by
  have hw1 := OptFlatValue.foldFlat_wfCheck tf hwf
  have hw2 := OptFlatValue.copyFlat_wfCheck _ hw1
  have hw3 := OptFlatValue.gvnFlat_wfCheck _ hw2
  have hw4 := OptFlatValue.copyFlat_wfCheck _ hw3
  have hw5 := OptFlatValue.foldFlat_wfCheck _ hw4
  rw [fiOptFlat_eq,
    OptFlatCfg.denoteFunc_dcePFlat _ hw5,
    OptFlatValue.denoteFunc_foldFlat _ hw4,
    OptFlatValue.denoteFunc_copyFlat _ hw3,
    OptFlatValue.denoteFunc_gvnFlat _ hw2,
    OptFlatValue.denoteFunc_copyFlat _ hw1,
    OptFlatValue.denoteFunc_foldFlat _ hwf]
  rfl

/-- `fiPrepassFlat` preserves `TFlat.wfCheck`. -/
public theorem fiPrepassFlat_wfCheck {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    (fiPrepassFlat as tf).wfCheck (pushTypes as []) [] = true := by
  rw [fiPrepassFlat_eq]
  have hw1 := fiOptFlat_wfCheck tf hwf
  have hw1b := OptFlatSimplifyGroup.simplifyGroupPlanFlat_wfCheck _ hw1
  have hw2 := OptFlatMem.divConstFlat_wfCheck _ hw1b
  have hw2b := OptFlatLoop.licmFlat_wfCheck _ hw2
  have hw2c := OptFlatLoop.loopRotateFlat_wfCheck _ LoopRotate.defaultRotConfig hw2b
  have hw2d := OptFlatBranch.condThreadPassFlat_wfCheck _ hw2c
  have hw2e := OptFlatValue.foldFlat_wfCheck _ hw2d
  have hw3 := OptFlatBranch.tailDupFlat_wfCheck _ {} hw2e
  have hw4 := OptFlatSimplifyGroup.simplifyGroupPlanFlat_wfCheck _ hw3
  have hw5 := OptFlatValue.gvnFlat_wfCheck _ hw4
  have hw6 := OptFlatValue.foldFlat_wfCheck _ hw5
  exact OptFlatCfg.dcePFlat_wfCheck _ hw6

/-- `denoteFunc (fiPrepassFlat as tf)` equals the PHOAS `fiPrepass` composition on `denoteFunc tf`.
-/
public theorem denoteFunc_fiPrepassFlat {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    denoteFunc (as := as) (fiPrepassFlat as tf) =
      Func.dceP (Func.fold (Func.gvn (Func.simplifyGroupPlan (Func.tailDup (Func.fold
        (Func.condThreadPass (Func.loopRotate (Func.licm (Func.divConst
          (Func.simplifyGroupPlan (Func.opt (denoteFunc (as := as) tf)))))))) {})))) := by
  have hw1 := fiOptFlat_wfCheck tf hwf
  have hw1b := OptFlatSimplifyGroup.simplifyGroupPlanFlat_wfCheck _ hw1
  have hw2 := OptFlatMem.divConstFlat_wfCheck _ hw1b
  have hw2b := OptFlatLoop.licmFlat_wfCheck _ hw2
  have hw2c := OptFlatLoop.loopRotateFlat_wfCheck _ LoopRotate.defaultRotConfig hw2b
  have hw2d := OptFlatBranch.condThreadPassFlat_wfCheck _ hw2c
  have hw2e := OptFlatValue.foldFlat_wfCheck _ hw2d
  have hw3 := OptFlatBranch.tailDupFlat_wfCheck _ {} hw2e
  have hw4 := OptFlatSimplifyGroup.simplifyGroupPlanFlat_wfCheck _ hw3
  have hw5 := OptFlatValue.gvnFlat_wfCheck _ hw4
  have hw6 := OptFlatValue.foldFlat_wfCheck _ hw5
  rw [fiPrepassFlat_eq,
    OptFlatCfg.denoteFunc_dcePFlat _ hw6,
    OptFlatValue.denoteFunc_foldFlat _ hw5,
    OptFlatValue.denoteFunc_gvnFlat _ hw4,
    OptFlatSimplifyGroup.denoteFunc_simplifyGroupPlanFlat _ hw3,
    OptFlatBranch.denoteFunc_tailDupFlat _ {} hw2e,
    OptFlatValue.denoteFunc_foldFlat _ hw2d,
    OptFlatBranch.denoteFunc_condThreadPassFlat _ hw2c,
    OptFlatLoop.denoteFunc_loopRotateFlat _ LoopRotate.defaultRotConfig hw2b,
    OptFlatLoop.denoteFunc_licmFlat _ hw2,
    OptFlatMem.denoteFunc_divConstFlat _ hw1b,
    OptFlatSimplifyGroup.denoteFunc_simplifyGroupPlanFlat _ hw1,
    denoteFunc_fiOptFlat tf hwf]

/-- For any well-formed `f : Fn`, `(fiPrepassFn f).body` equals the PHOAS composition. -/
public theorem fiPrepassFn_body_eq {f : Fn} (hf : f.Wf) :
    (fiPrepassFn f).body =
      Func.dceP (Func.fold (Func.gvn (Func.simplifyGroupPlan (Func.tailDup (Func.fold
        (Func.condThreadPass (Func.loopRotate (Func.licm (Func.divConst
          (Func.simplifyGroupPlan (Func.opt f.body))))))) {})))) := by
  have hwf0 := PassFlatKit.reifyFunc_wfCheck hf
  change denoteFunc (as := f.as) (fiPrepassFlat f.as (reifyFunc f.body)) = _
  rw [denoteFunc_fiPrepassFlat (reifyFunc f.body) hwf0]
  have hren : denoteFunc (as := f.as) (reifyFunc f.body) = f.body := Func.renorm_eq_self hf
  rw [hren]

/-- `fiPrepassFn` unconditionally produces a well-formed function body. -/
public theorem fiPrepassFn_wf (f : Fn) : (fiPrepassFn f).Wf :=
  Func.wf_of_denote (fiPrepassFlat f.as (reifyFunc f.body)) rfl

section FiPrepassCompose

attribute [local irreducible] Func.opt Func.simplifyGroupPlan Func.divConst
  Func.licm Func.loopRotate Func.tailDup Func.fold Func.gvn Func.dceP

/-- `fiPrepassFn` preserves `Fn.callsOk` for any well-formed function. -/
public theorem fiPrepassFn_callsOk {allowed : List SigEntry} {exits : List Sym}
    {f : Fn} (hf : f.Wf) (hc : f.callsOk allowed exits) :
    (fiPrepassFn f).callsOk allowed exits := by
  have h1 := Func.opt_wf hf
  have hc1 := Func.opt_callsOk hf hc
  have h1b := Func.simplifyGroupPlan_wf h1
  have hc1b := Func.simplifyGroupPlan_callsOk h1 hc1
  have h2 := Func.divConst_wf h1b
  have hc2 := Func.divConst_callsOk h1b hc1b
  have h2b := Func.licm_wf h2
  have hc2b := Func.licm_callsOk h2 hc2
  have h2c := Func.loopRotate_wf h2b
  have hc2c := Func.loopRotate_callsOk h2b LoopRotate.defaultRotConfig hc2b
  have h2d := Func.condThreadPass_wf h2c
  have hc2d := Func.condThreadPass_callsOk h2c hc2c
  have h2e := Func.fold_wf h2d
  have hc2e := Func.fold_callsOk h2d hc2d
  have h3 := Func.tailDup_wf h2e {}
  have hc3 := Func.tailDup_callsOk h2e {} hc2e
  have h4 := Func.simplifyGroupPlan_wf h3
  have hc4 := Func.simplifyGroupPlan_callsOk h3 hc3
  have h5 := Func.gvn_wf h4
  have hc5 := Func.gvn_callsOk h4 hc4
  have h6 := Func.fold_wf h5
  have hc6 := Func.fold_callsOk h5 hc5
  have hc7 := Func.dceP_callsOk h6 0 hc6
  exact Eq.mp (congrArg (fun g =>
    (g (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)).callsOk allowed exits)
    (fiPrepassFn_body_eq hf).symm) hc7

/-- `fiPrepassFn` refines `Func.wp` for any well-formed function. -/
public theorem fiPrepassFn_spec {Γ : Env} {f : Fn} (hf : f.Wf)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Func.wp Γ f.body xs m Q X) :
    Func.wp Γ (fiPrepassFn f).body xs m Q X := by
  have h1 := Func.opt_wf hf
  have hs1 := Func.opt_spec hf h
  have h1b := Func.simplifyGroupPlan_wf h1
  have hs1b := Func.simplifyGroupPlan_spec h1 hs1
  have h2 := Func.divConst_wf h1b
  have hs2 := Func.divConst_spec h1b hs1b
  have h2b := Func.licm_wf h2
  have hs2b := Func.licm_spec h2 hs2
  have h2c := Func.loopRotate_wf h2b
  have hs2c := Func.loopRotate_spec h2b LoopRotate.defaultRotConfig hs2b
  have h2d := Func.condThreadPass_wf h2c
  have hs2d := Func.condThreadPass_spec h2c hs2c
  have h2e := Func.fold_wf h2d
  have hs2e := Func.fold_spec h2d hs2d
  have h3 := Func.tailDup_wf h2e {}
  have hs3 := Func.tailDup_spec h2e {} hs2e
  have h4 := Func.simplifyGroupPlan_wf h3
  have hs4 := Func.simplifyGroupPlan_spec h3 hs3
  have h5 := Func.gvn_wf h4
  have hs5 := Func.gvn_spec h4 hs4
  have h6 := Func.fold_wf h5
  have hs6 := Func.fold_spec h5 hs5
  have hs7 := Func.dceP_spec h6 hs6
  exact Eq.mp (congrArg (fun g => Func.wp Γ g xs m Q X) (fiPrepassFn_body_eq hf).symm) hs7

end FiPrepassCompose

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

/-- Membership witness for the plan-inlined image of `fn ∈ M.fns`. -/
public theorem inlinePlan_entry_mem {Γ : Env} {M : Module} {fn : Fn} (plan : InlPlan)
    (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns) :
    findFnOr (M.inlinePlan plan).fns fn ∈ (M.inlinePlan plan).fns := by
  have hMod := hM.ofModule
  have hrest : ∀ f ∈ M.fns, f.Wf ∧
      ∀ xs m Q X, Env.ofModule M Γ f.name f.as f.rs xs m Q X →
        Func.wp (Env.ofModule M Γ) f.body xs m Q X := fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
    have ⟨hwf, _, hsp'⟩ := hMod.fnsOk pre f post hsp
    exact ⟨hwf, hsp'⟩
  obtain ⟨cs, _, hmem⟩ := inlineFnsPlan_mem_ex plan [] M.fns (fun _ h => nomatch h) hrest hfn
  have hnd : ((M.inlinePlan plan).fns.map Fn.name).Nodup :=
    namesNodup_fns (Module.inlinePlan_ok plan hM).nodup
  rw [findFnOr_eq_of_mem_nodup (fallback := fn) hnd hmem rfl]
  exact hmem

/-- Transport `Spec6At` across `Module.inlinePlan plan` for ANY `plan : InlPlan`, keeping the
exact same `Pre`/`Post` and locating the transformed entry via `findFnOr`. -/
public theorem Spec6At.inlinePlan {Γ : Env} {M : Module} {fn : Fn}
    {Pre : List UInt8 → List UInt8 → Nat → Prop}
    {Post : List UInt8 → List UInt8 → Nat → BitVec 64 → Mem 64 → Prop}
    (plan : InlPlan) (hM : ModuleOk Γ M) (hfn : fn ∈ M.fns)
    (hspec : Spec6At Γ M fn Pre Post) :
    Spec6At Γ (M.inlinePlan plan) (findFnOr (M.inlinePlan plan).fns fn) Pre Post := by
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
  rw [findFnOr_eq_of_mem_nodup (fallback := fn) hnd hmem rfl]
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
  have hMod := hM.ofModule
  have hrest : ∀ f ∈ M.fns, f.Wf ∧
      ∀ xs m Q X, Env.ofModule M Γ f.name f.as f.rs xs m Q X →
        Func.wp (Env.ofModule M Γ) f.body xs m Q X := fun f hf => by
    obtain ⟨pre, post, hsp⟩ := List.mem_iff_append.mp hf
    have ⟨hwf, _, hsp'⟩ := hMod.fnsOk pre f post hsp
    exact ⟨hwf, hsp'⟩
  obtain ⟨cs, _, hmem⟩ := inlineFnsPlan_mem_ex plan [] M.fns (fun _ h => nomatch h) hrest hfn
  have hnd : ((M.inlinePlan plan).fns.map Fn.name).Nodup :=
    namesNodup_fns (Module.inlinePlan_ok plan hM).nodup
  rw [findFnOr_eq_of_mem_nodup (fallback := fn) hnd hmem rfl]
  rfl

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

end LeanQbe.T.FastInterp
