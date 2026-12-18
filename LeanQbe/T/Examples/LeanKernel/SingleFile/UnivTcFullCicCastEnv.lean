/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 19-Rule `IsDefEqCastB` Environment Formation, Consistency, & `AddDecl` Bridge
(`SingleFile/UnivTcFullCicCastEnv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-C Track 2 declaration-addition &
consistency bridge closing the gap between `lkTcFullH_*` (19-rule `IsDefEqCastB`) and
`lk_sf_check_arena_native` consistency (`¬ ∃ p, HasTypeCastB ... p False`, `Sort 0..8`,
`allowNested := false` — Phase-2 nested inductives are deferred):

1. **`AddDeclCastB` & `WFStd3CastB` (`budSub`, `bud`, `env`, `oc`)**:
   - Tracks both the 19-rule full budget `bud` (allowing all `HasTypeCastB`-checked `defn`/`thm`
     declarations) and the 13-rule `DefEqSubtermOk` sub-budget `budSub` (`budSub.okConst =
     bud.okConst`, `budSub.okDefEq ≤ bud.okDefEq`) so existing `Spec/ModelIndAdd`,
     `Spec/ModelCastInd`, and `Spec/ModelCast` inductive preservation theorems apply directly with
     zero edits to `Spec/`.
   - Embeds every `WFStd3BOneCtor` and `WFStd3B` directly (`wfStd3BOneCtor_to_wfStd3CastB`,
     `wfStd3B_to_wfStd3CastB`).
2. **Cast-Closed Model Existence & Unconditional `Sort 0..8` Consistency**:
   - `wfStd3CastB_model_exists_cast`, `wfStd3CastB_consistent`, and
     `wfStd3CastB_consistent_bounded` (`Sort 0..8`, `0` `OmegaInaccessible`, `<= std3`).
3. **Sort Inversion, Cumulative-Budget Lifting, & Unconditional `TcCastMeta` Discharge**:
   - `DefEqsSortInvCastB`, `isDefEqCastB_sort_inv_both`, `isDefEqCastB_sort_inv`,
   - `wfStd3CastB_to_cum`, `tcCastMeta_of_wfStd3CastB`, `tcEnvMetaCastB_of_wfStd3CastB`, and
     `tcCastMeta_of_wfStd3B`.
4. **Compiled `lk_env_add_decl` 19-Rule Bridge (`allowNested := false`)**:
   - `TrEnvCastB`, `TcSoundOpsBCast`, `DeclAddOutcomeCastB`, `AddDeclPayloadCastB`,
     `AddDeclStepFaithfulCastB`, `lkLeanCheckConstantValSpec_castB_sound`,
     `lkLeanCheckValHasTypeSpec_castB_sound`, `addDeclStep_castB_sound`, and
     `declSeq_castB_consistent_bounded`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNestedWp2
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicCastEnv leaked arch imports: {arch.toList}"

/-! ## 0. Internal Model & Level Helpers -/

private theorem vLevel_eval_inst_ce (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_ce v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_ce v ls a, vLevel_eval_inst_ce v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem apps_ne_sort_ce {f : VExpr} {as : List VExpr} (hne : as ≠ []) {u : VLevel} :
    VExpr.apps f as ≠ .sort u := by
  induction as generalizing f with
  | nil => exact False.elim (hne rfl)
  | cons _ rs ih => cases rs with | nil => simp [VExpr.apps] | cons _ _ => exact ih (by simp)

private theorem params_map_eval_getD_ce {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]

private theorem inductWFB_mono_budget_ce {InBound : Nat → Prop} {bud bud' : VBudget}
    {env : Spec.VEnv} {decl : VInductDecl} {okInd : List Nat → Prop}
    (hC : ∀ c us, bud.okConst c us → bud'.okConst c us)
    (hD : ∀ df us, bud.okDefEq df us → bud'.okDefEq df us)
    (hwfb : InductWFB InBound bud env decl okInd) :
    InductWFB InBound bud' env decl okInd := by
  have hble : bud.LE bud' := ⟨hC, hD⟩
  have hTele : ∀ {U v Γ tele}, VTelescopeWFB InBound bud env U v Γ tele →
      VTelescopeWFB InBound bud' env U v Γ tele := by
    intro U v Γ tele h; induction h with
    | nil => exact .nil
    | cons hB hA _ ih => exact .cons hB (hA.mono_env hble (Spec.VEnv.le_refl _)) ih
  have hIndLE : (addIndTypesBudget bud decl okInd).LE (addIndTypesBudget bud' decl okInd) := by
    refine ⟨fun c us h => ?_, hD⟩
    simp only [addIndTypesBudget] at h ⊢
    by_cases hm : c ∈ decl.indNames
    · simpa [hm] using h
    · simpa [hm] using hC c us (by simpa [hm] using h)
  have hFields : ∀ {v fi Γ fs ss},
      VCtorFieldsWFB InBound (addIndTypesBudget bud decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss →
      VCtorFieldsWFB InBound (addIndTypesBudget bud' decl okInd) decl (decl.addIndTypes env)
        v fi Γ fs ss := by
    intro v fi Γ fs ss h; induction h with
    | nil => exact .nil
    | cons h1 h2 h3 hF hpos _ ih =>
      exact .cons h1 h2 h3 (hF.mono_env hIndLE (Spec.VEnv.le_refl _)) hpos ih
  have hIdx : ∀ {U P F v Γ prev args Js},
      VIndexArgsWFB InBound (addIndTypesBudget bud decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js →
      VIndexArgsWFB InBound (addIndTypesBudget bud' decl okInd) (decl.addIndTypes env)
        U P F v Γ prev args Js := by
    intro U P F v Γ prev args Js h; induction h with
    | nil => exact .nil
    | cons ha _ ih => exact .cons (ha.mono_env hIndLE (Spec.VEnv.le_refl _)) ih
  refine ⟨hwfb.wf, fun us hlen hok => ?_⟩
  obtain ⟨hL, hP, hI, hCts⟩ := hwfb.ok_valid us hlen hok
  exact ⟨hL, hTele hP, fun it hit => hTele (hI it hit),
    fun it hit c hc => let ⟨hf, hi⟩ := hCts it hit c hc; ⟨hFields hf, hIdx hi⟩⟩

public section

/-! ## 3. Sort Inversion, Cumulative-Budget Lifting, & Unconditional `TcCastMeta` Discharge -/

/-- Bounded `Sort`-inversion invariant on `env.defeqs`. -/
@[expose] def DefEqsSortInvCastB (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv) : Prop :=
  ∀ df us, env.defeqs df → us.length = df.uvars → bud.okDefEq df us →
    let v := fun i => us.getD i 0
    (∀ u, df.lhs = .sort u → InBound (u.eval v + 1)) ∧
    (∀ u, df.rhs = .sort u → InBound (u.eval v + 1))

/-- Bounded both-endpoint `Sort`-inversion across ALL 19 rules of `IsDefEqCastB`! -/
theorem isDefEqCastB_sort_inv_both {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hSort : DefEqsSortInvCastB InBound bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e1 e2 T : VExpr}
    (h : IsDefEqCastB InBound bud env oc U v Γ e1 e2 T) :
    (∀ u, e1 = .sort u → InBound (u.eval v + 1)) ∧
    (∀ u, e2 = .sort u → InBound (u.eval v + 1)) := by
  induction h with
  | bvar _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sortDF _ _ heq hBs =>
    refine ⟨fun u hc => ?_, fun u hc => ?_⟩
    · injection hc with h1; subst h1; exact hBs
    · injection hc with h2; subst h2; rwa [← heq v]
  | constDF _ _ _ _ _ _ _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | appDF _ _ _ _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | lamDF _ _ _ _ _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | forallEDF _ _ _ _ _ _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
    refine ⟨(fun _ hc => nomatch hc), fun u hc => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at hc
        exact iha.1 u hc
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at hc; cases hc
    | sort l =>
      simp only [VExpr.inst] at hc; injection hc with hl; subst hl; exact ihb.1 l rfl
    | const _ _ | app _ _ | lam _ _ | forallE _ _ => cases hc
  | eta _ _ _ ihf _ => exact ⟨(fun _ hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra _ df ls hdf hlen _ hok =>
    have hs := hSort df (ls.map (VLevel.eval v)) hdf (by simp [hlen]) hok
    refine ⟨fun u hc => ?_, fun u hc => ?_⟩
    · cases hL : df.lhs with
      | sort l0 =>
        rw [hL] at hc; simp only [VExpr.instL] at hc; injection hc with hu; subst hu
        rw [vLevel_eval_inst_ce]; exact hs.1 l0 hL
      | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rw [hL] at hc; cases hc
    · cases hR : df.rhs with
      | sort l0 =>
        rw [hR] at hc; simp only [VExpr.instL] at hc; injection hc with hu; subst hu
        rw [vLevel_eval_inst_ce]; exact hs.2 l0 hR
      | bvar _ | const _ _ | app _ _ | lam _ _ | forallE _ _ => rw [hR] at hc; cases hc
  | defeq_cast _ _ ih1 _ => exact ih1
  | ctx_conv _ _ _ _ ihe => exact ihe
  | lam_congr_dom _ _ _ _ _ => exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc)⟩
  | proj_coherence_prop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc),
           fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc)⟩
  | proj_coherence_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ =>
    exact ⟨fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc),
           fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc)⟩
  | proj_coherence_eqTy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ =>
    exact ⟨fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc),
           fun _ hc => False.elim (apps_ne_sort_ce (by simp) hc)⟩

theorem isDefEqCastB_sort_inv {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hSort : DefEqsSortInvCastB InBound bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {u : VLevel} {T : VExpr}
    (h : HasTypeCastB InBound bud env oc U v Γ (.sort u) T) :
    InBound (u.eval v + 1) :=
  (isDefEqCastB_sort_inv_both hSort h).1 u rfl

private theorem defeqs_inv_lift_old_ce {InBound : Nat → Prop} {bud bud' : VBudget}
    {env env' : Spec.VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hoc : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → oc' I np ni nf nrecs curIdx)
    (hPi : DefEqsPiInvCastB InBound bud env oc)
    (hApp : DefEqsAppInvCastB InBound bud env oc)
    (hConst : DefEqsConstInvB bud env)
    (hSort : DefEqsSortInvCastB InBound bud env)
    {df : VDefEq} {us : List Nat}
    (hdf : env.defeqs df) (hlen : us.length = df.uvars) (hok : bud.okDefEq df us) :
    let v := fun i => us.getD i 0
    ((∀ A B, df.lhs = .forallE A B →
        ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [A] B (.sort uB)) ∧
     (∀ A B, df.rhs = .forallE A B →
        ∃ uA uB, InBound (uA.eval v) ∧ InBound (uB.eval v) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] A (.sort uA) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [A] B (.sort uB))) ∧
    ((∀ f a, df.lhs = .app f a →
        ∃ A B, HasTypeCastB InBound bud' env' oc' df.uvars v [] f (.forallE A B) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] a A) ∧
     (∀ f a, df.rhs = .app f a →
        ∃ A B, HasTypeCastB InBound bud' env' oc' df.uvars v [] f (.forallE A B) ∧
          HasTypeCastB InBound bud' env' oc' df.uvars v [] a A)) ∧
    ((∀ c ls0, df.lhs = .const c ls0 →
        ∃ ci, env'.constants c = some ci ∧ ls0.length = ci.uvars ∧
          bud'.okConst c (ls0.map (VLevel.eval v))) ∧
     (∀ c ls0, df.rhs = .const c ls0 →
        ∃ ci, env'.constants c = some ci ∧ ls0.length = ci.uvars ∧
          bud'.okConst c (ls0.map (VLevel.eval v)))) ∧
    ((∀ u, df.lhs = .sort u → InBound (u.eval v + 1)) ∧
     (∀ u, df.rhs = .sort u → InBound (u.eval v + 1))) := by
  obtain ⟨hp1, hp2⟩ := hPi df us hdf hlen hok
  obtain ⟨ha1, ha2⟩ := hApp df us hdf hlen hok
  obtain ⟨hc1, hc2⟩ := hConst df us hdf hlen hok
  obtain ⟨hs1, hs2⟩ := hSort df us hdf hlen hok
  refine ⟨⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := hp1 A B h
      ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hB⟩,
    fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := hp2 A B h
      ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hoc hA,
        isDefEqCastB_mono_env hle hOldC hOldD hoc hB⟩⟩,
    ⟨fun f a h => let ⟨A, B, hf, ha⟩ := ha1 f a h
      ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hoc hf,
        isDefEqCastB_mono_env hle hOldC hOldD hoc ha⟩,
    fun f a h => let ⟨A, B, hf, ha⟩ := ha2 f a h
      ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hoc hf,
        isDefEqCastB_mono_env hle hOldC hOldD hoc ha⟩⟩,
    ⟨fun c ls h => let ⟨ci, hc, hl, ho⟩ := hc1 c ls h
      ⟨ci, hle.1 _ _ hc, hl, hOldC _ _ (by simp [hc]) ho⟩,
    fun c ls h => let ⟨ci, hc, hl, ho⟩ := hc2 c ls h
      ⟨ci, hle.1 _ _ hc, hl, hOldC _ _ (by simp [hc]) ho⟩⟩,
    ⟨hs1, hs2⟩⟩

private theorem wfStd3CastB_to_cum_addConst {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {ci : VConstant}
    (hfresh : env0.constants nm = none)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (hbudC : ∀ c us, c ≠ nm → bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us, budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
      oc1 I np ni nf nrecs curIdx)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0) :
    let budC' : VBudget :=
      { okConst := fun c us => if c = nm then bud1.okConst c us else budC.okConst c us
      , okDefEq := budC.okDefEq }
    let budSubC' : VBudget :=
      { okConst := budC'.okConst, okDefEq := budSubC.okDefEq }
    (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
    (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
    (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
    DefEqsPiInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsAppInvCastB InBound budC' (env0.addConstRaw nm ci) oc1 ∧
    DefEqsConstInvB budC' (env0.addConstRaw nm ci) ∧
    DefEqsSortInvCastB InBound budC' (env0.addConstRaw nm ci) := by
  intro budC' budSubC'
  have hle := Spec.VEnv.le_addConstRaw (ci := ci) hfresh
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok; have hcne : c ≠ nm := fun heq => hne (heq ▸ hfresh)
    simpa [budC', hcne] using hok
  refine ⟨fun c us h => by
      by_cases hc : c = nm
      · subst hc; simpa [budC'] using h
      · simp [budC', hc, hC0 c us (hbudC c us hc h)],
    fun df us h => hD0 df us (hbudD df us h),
    fun df us h => hDsub0 df us (hbudDSub df us h),
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_ce hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_ce hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_ce hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_ce hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.2⟩

/-- **Cumulative-Budget Lifting Theorem for 19-Rule `WFStd3CastB`**:
lifts ANY `WFStd3CastB InBound budSub bud env oc` to sound cumulative super-budgets
`(budSubC, budC)` still satisfying `WFStd3CastB InBound budSubC budC env oc` AND simultaneously
satisfying `DefEqsPiInvCastB`, `DefEqsAppInvCastB`, `DefEqsConstInvB`, AND `DefEqsSortInvCastB`! -/
theorem wfStd3CastB_to_cum {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      EnvUsesOnlyDeclared env ∧
      DefEqsPiInvCastB InBound budC env oc ∧
      DefEqsAppInvCastB InBound budC env oc ∧
      DefEqsConstInvB budC env ∧
      DefEqsSortInvCastB InBound budC env := by
  induction hwf with
  | @empty budSub0 bud0 hC hD =>
    exact ⟨budSub0, bud0, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, .empty hC hD,
      envUsesOnlyDeclared_empty, fun _ _ h => False.elim h, fun _ _ h => False.elim h,
      fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩
  | @decl budSub0 bud0 budSub1 bud1 env0 env1 d oc0 hwf0 hadd ih =>
    obtain ⟨budSubC, budC, hC0, hD0, hDsub0, hwfC, huses0, hPi0, hApp0, hConst0, hSort0⟩ := ih
    obtain ⟨hSubC, hSubD⟩ := hwfC.sub_le
    have hocLift : ∀ {I np ni nf nrecs curIdx}, oc0 I np ni nf nrecs curIdx →
        oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField d I np ni nf nrecs curIdx :=
      fun h => Or.inl h
    cases hadd with
    | axPropext hfresh hEq hIff _ _ hbudC hbudD hbudDSub =>
      have htyU : vPropextType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vPropextType, VExpr.apps, VExpr.hasConst, List.foldl_cons, List.foldl_nil,
          Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameIff with
        | none => exact False.elim (hIff h1)
        | some _ => cases h2 : env0.constants vNameEq with
          | none => exact False.elim (hEq h2) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1⟩ := wfStd3CastB_to_cum_addConst
        (ci := ⟨0, vPropextType⟩) hfresh hC0 hD0 hDsub0 hbudC hbudD hbudDSub
        hocLift hPi0 hApp0 hConst0 hSort0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axPropext hfresh hEq hIff rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1⟩
    | axQuotSound hfresh hEq hQ hQMk _ _ hbudC hbudD hbudDSub hInB =>
      have htyU : vQuotSoundType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, List.foldl_cons,
          List.foldl_nil, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameEq with
        | none => exact False.elim (hEq h1)
        | some _ => cases h2 : env0.constants vNameQuot with
          | none => exact False.elim (hQ h2)
          | some _ => cases h3 : env0.constants vNameQuotMk with
            | none => exact False.elim (hQMk h3) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1⟩ := wfStd3CastB_to_cum_addConst
        (ci := ⟨1, vQuotSoundType⟩) hfresh hC0 hD0 hDsub0 hbudC hbudD hbudDSub
        hocLift hPi0 hApp0 hConst0 hSort0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axQuotSound hfresh hEq hQ hQMk rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1⟩
    | axClassicalChoice hfresh hNE _ _ hbudC hbudD hbudDSub hInB =>
      have htyU : vClassicalChoiceType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameNonempty with
        | none => exact False.elim (hNE h1) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1⟩ := wfStd3CastB_to_cum_addConst
        (ci := ⟨1, vClassicalChoiceType⟩) hfresh hC0 hD0 hDsub0 hbudC hbudD hbudDSub
        hocLift hPi0 hApp0 hConst0 hSort0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axClassicalChoice hfresh hNE rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1⟩
    | thm hfresh hstd htwf hvwf htyU hvalU _hSubC1 _hSubD1 hbudC hbudD hbudDSub hvalTy =>
      rename_i name uvars ty val
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1⟩ := wfStd3CastB_to_cum_addConst
        (ci := ⟨uvars, ty⟩) hfresh hC0 hD0 hDsub0 hbudC hbudD hbudDSub
        hocLift hPi0 hApp0 hConst0 hSort0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.thm hfresh hstd htwf hvwf htyU hvalU rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun us hlen h =>
            isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hC0 c vs ho)
              (fun df vs _ ho => hD0 df vs ho) (fun x => x) (hvalTy us hlen (by simpa using h)))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1⟩
    | defn hfresh hstd htwf hvwf htyU hvalU _hSubC1 hSubD1 hbudC hbudD hbudDSub hvalTy hvalTySub =>
      rename_i name uvars ty val
      let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
      let budC' : VBudget :=
        { okConst := fun c us =>
            if c = name then bud1.okConst name us ∨ bud1.okDefEq dfNew us else budC.okConst c us
        , okDefEq := fun df us =>
            if df = dfNew then bud1.okDefEq dfNew us else budC.okDefEq df us }
      let budSubC' : VBudget :=
        { okConst := budC'.okConst
        , okDefEq := fun df us =>
            if df = dfNew then budSub1.okDefEq dfNew us else budSubC.okDefEq df us }
      have hle1 := Spec.VEnv.le_addConstRaw (ci := ⟨uvars, ty⟩) hfresh
      have hle : env0.LE ((env0.addConstRaw name ⟨uvars, ty⟩).addDefEq dfNew) :=
        ⟨hle1.1, fun df hdf => Or.inl hdf⟩
      have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
        intro c us hne hok; have hcne : c ≠ name := fun heq => hne (heq ▸ hfresh)
        simpa [budC', hcne] using hok
      have hDfNeOld : ∀ df, env0.defeqs df → df ≠ dfNew := fun df hdf heq => by
        have hl := (huses0.2 df hdf).1; rw [heq] at hl
        simp [dfNew, VExpr.hasConst, hfresh] at hl
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
        fun df us hdf hok => by simpa [budC', hDfNeOld df hdf] using hok
      have hSubD' : ∀ df us, budSubC'.okDefEq df us → budC'.okDefEq df us := fun df us h => by
        by_cases hd : df = dfNew
        · subst hd; simp only [budSubC', budC', ↓reduceIte] at h ⊢; exact hSubD1 dfNew us h
        · simp only [budSubC', budC', hd, ↓reduceIte] at h ⊢; exact hSubD df us h
      have hvalC : ∀ us, us.length = uvars →
          (budC'.okConst name us ∨ budC'.okDefEq dfNew us) →
          HasTypeCastB InBound budC env0 oc0 uvars (fun i => us.getD i 0) [] val ty := by
        intro us hlen hok
        have hok1 : bud1.okConst name us ∨ bud1.okDefEq dfNew us := by
          rcases hok with h | h
          · simpa [budC'] using h
          · exact Or.inr (by simpa [budC'] using h)
        exact isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hC0 c vs ho)
          (fun df vs _ ho => hD0 df vs ho) (fun x => x) (hvalTy us hlen hok1)
      have hvalSubC : ∀ us, us.length = uvars → budSubC'.okDefEq dfNew us →
          HasTypeB InBound budSubC env0 uvars (fun i => us.getD i 0) [] val ty := by
        intro us hlen hok
        have hok1 : budSub1.okDefEq dfNew us := by simpa [budSubC'] using hok
        have hCsub0 : ∀ c vs, budSub0.okConst c vs → budSubC.okConst c vs := fun c vs h => by
          rw [hSubC]; exact hC0 c vs (hwf0.sub_le.1 ▸ h)
        exact (hvalTySub us hlen hok1).mono_env ⟨hCsub0, hDsub0⟩ (Spec.VEnv.le_refl _)
      have huses1 := envUsesOnlyDeclared_addConstRaw huses0 hfresh (hasConst_le_env hle1 htyU)
      have huses' := envUsesOnlyDeclared_addDefEq (df := dfNew) huses1
        (by simp [dfNew, VExpr.hasConst, Spec.VEnv.addConstRaw])
        (hasConst_le_env hle1 hvalU) (hasConst_le_env hle1 htyU)
      have hLiftD : ∀ df us, env0.defeqs df → us.length = df.uvars → budC'.okDefEq df us → _ :=
        fun df us hdf hlen hok => defeqs_inv_lift_old_ce hle hOldC hOldD hocLift hPi0 hApp0 hConst0
          hSort0 hdf hlen (by simpa [budC', hDfNeOld df hdf] using hok)
      refine ⟨budSubC', budC',
        fun c us h => by
          by_cases hc : c = name
          · subst hc; simp [budC', h]
          · simp [budC', hc, hC0 c us (hbudC c us hc h)],
        fun df us h => by
          by_cases hd : df = dfNew
          · subst hd; simp [budC', h]
          · simp [budC', hd, hD0 df us (hbudD df us hd h)],
        fun df us h => by
          by_cases hd : df = dfNew
          · subst hd; simp [budSubC', h]
          · simp [budSubC', hd, hDsub0 df us (hbudDSub df us hd h)],
        .decl hwfC (.defn hfresh hstd htwf hvwf htyU hvalU rfl hSubD'
          (fun c us hc h => by simpa [budC', hc] using h)
          (fun df us hd h => by have hd' : df ≠ dfNew := hd; simpa [budC', hd'] using h)
          (fun df us hd h => by have hd' : df ≠ dfNew := hd; simpa [budSubC', hd'] using h)
          hvalC hvalSubC),
        huses',
        fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftD df us ho hlen hok).1) fun heq => by
          subst heq; refine ⟨(fun _ _ hc => nomatch hc), fun A B hc => ?_⟩
          obtain ⟨uA, uB, b1, b2, hA, hB⟩ := (isDefEqCastB_pi_inv_both hwfC.closed hPi0
            hwfC.curIdx_lt (hvalC us hlen (Or.inr hok))).1 A B hc
          exact ⟨uA, uB, b1, b2, isDefEqCastB_mono_env hle hOldC hOldD hocLift hA,
            isDefEqCastB_mono_env hle hOldC hOldD hocLift hB⟩,
        fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.1) fun heq => by
          subst heq; refine ⟨(fun _ _ hc => nomatch hc), fun f a hc => ?_⟩
          obtain ⟨A, B, hf, ha⟩ := (isDefEqCastB_app_inv_both hwfC.closed hApp0
            hwfC.curIdx_lt (hvalC us hlen (Or.inr hok))).1 f a hc
          exact ⟨A, B, isDefEqCastB_mono_env hle hOldC hOldD hocLift hf,
            isDefEqCastB_mono_env hle hOldC hOldD hocLift ha⟩,
        fun df us hdf hlen hok =>
          hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.2.1) fun heq => by
          subst heq; refine ⟨fun c ls hc => ?_, fun c ls hc => ?_⟩
          · injection hc with hceq hleq; subst hceq; subst hleq
            refine ⟨⟨uvars, ty⟩, by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
              by simp [VLevel.params], ?_⟩
            rw [params_map_eval_getD_ce hlen]
            have hok1 : bud1.okDefEq dfNew us := by
              change (if dfNew = dfNew then bud1.okDefEq dfNew us else budC.okDefEq dfNew us) at hok
              simpa using hok
            simp [budC', hok1]
          · obtain ⟨ci, hc0, hl0, ho0⟩ :=
              (isDefEqCastB_const_inv_both hConst0 (hvalC us hlen (Or.inr hok))).1 c ls hc
            exact ⟨ci, hle.1 _ _ hc0, hl0, hOldC _ _ (by simp [hc0]) ho0⟩,
        fun df us hdf hlen hok =>
          hdf.elim (fun ho => (hLiftD df us ho hlen hok).2.2.2) fun heq => by
          subst heq; exact ⟨(fun _ hc => nomatch hc), fun u hc =>
            (isDefEqCastB_sort_inv_both hSort0 (hvalC us hlen (Or.inr hok))).1 u hc⟩⟩
    | quot hp _ hSubD1 hbudC hbudD hbudDSub hbudQ hbudL =>
      let isQConst (c : VName) : Bool :=
        c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
      let isQDefEq (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
      let budC' : VBudget :=
        { okConst := fun c us => if isQConst c then bud1.okConst c us else budC.okConst c us
        , okDefEq := fun df us =>
            @ite _ (isQDefEq df) (Classical.propDecidable _) (bud1.okDefEq df us)
              (budC.okDefEq df us) }
      let budSubC' : VBudget :=
        { okConst := budC'.okConst
        , okDefEq := fun df us =>
            @ite _ (isQDefEq df) (Classical.propDecidable _) (budSub1.okDefEq df us)
              (budSubC.okDefEq df us) }
      have hle := Spec.VEnv.le_addQuot hp
      have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
        intro c us hne hok
        have hnq : isQConst c = false := by
          simp only [isQConst, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨fun h => hne (h ▸ hp.2.2.1), fun h => hne (h ▸ hp.2.2.2.1)⟩,
            fun h => hne (h ▸ hp.2.2.2.2.1)⟩, fun h => hne (h ▸ hp.2.2.2.2.2)⟩
        simp [budC', hnq, hok]
      have hNotQDF : ∀ df, env0.defeqs df → ¬ isQDefEq df := fun df hdf h => by
        have hl := (huses0.2 df hdf).1
        rcases h with rfl | rfl
        · simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.1] at hl
        · simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, hp.2.2.2.2.2] at hl
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
        fun df us hdf hok => by simp [budC', hNotQDF df hdf, hok]
      have hSubD' : ∀ df us, budSubC'.okDefEq df us → budC'.okDefEq df us := fun df us h => by
        by_cases hq : isQDefEq df
        · simp only [budSubC', budC', hq, ↓reduceIte] at h ⊢; exact hSubD1 df us h
        · simp only [budSubC', budC', hq, ↓reduceIte] at h ⊢; exact hSubD df us h
      have hQ1 : isQConst vNameQuot = true := by simp [isQConst]
      have hQ2 : isQConst vNameQuotMk = true := by simp [isQConst]
      have hQ3 : isQConst vNameQuotLift = true := by simp [isQConst]
      have hQ4 : isQConst vNameQuotInd = true := by simp [isQConst]
      have hLiftQ : ∀ df us, env0.defeqs df → us.length = df.uvars → budC'.okDefEq df us → _ :=
        fun df us hdf hlen hok => defeqs_inv_lift_old_ce hle hOldC hOldD hocLift hPi0 hApp0 hConst0
          hSort0 hdf hlen (by simpa [budC', hNotQDF df hdf] using hok)
      refine ⟨budSubC', budC',
        fun c us h => by
          by_cases hq : isQConst c = true
          · simp [budC', hq, h]
          · simp only [isQConst, Bool.or_eq_true, beq_iff_eq, not_or] at hq
            have hnf : isQConst c = false := by
              simp [isQConst, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2]
            simp [budC', hnf, hC0 c us (hbudC c us hq.1.1.1 hq.1.1.2 hq.1.2 hq.2 h)],
        fun df us h => by
          by_cases hq : isQDefEq df
          · simp [budC', hq, h]
          · simp only [isQDefEq, not_or] at hq
            simp [budC', show ¬ isQDefEq df from fun hx => hx.elim hq.1 hq.2,
              hD0 df us (hbudD df us hq.1 hq.2 h)],
        fun df us h => by
          by_cases hq : isQDefEq df
          · simp [budSubC', hq, h]
          · simp only [isQDefEq, not_or] at hq
            simp [budSubC', show ¬ isQDefEq df from fun hx => hx.elim hq.1 hq.2,
              hDsub0 df us (hbudDSub df us hq.1 hq.2 h)],
        .decl hwfC (.quot hp rfl hSubD'
          (fun c us h1 h2 h3 h4 h => by
            have hnf : isQConst c = false := by simp [isQConst, h1, h2, h3, h4]
            simpa [budC', hnf] using h)
          (fun df us h1 h2 h => by
            have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2
            simpa [budC', hnq] using h)
          (fun df us h1 h2 h => by
            have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2
            simpa [budSubC', hnq] using h)
          (fun u h => hbudQ u (by
            rcases h with h | h | h | h
            · exact Or.inl (by simpa [budC', hQ1] using h)
            · exact Or.inr (Or.inl (by simpa [budC', hQ2] using h))
            · exact Or.inr (Or.inr (Or.inl (by simpa [budC', hQ4] using h)))
            · exact Or.inr (Or.inr (Or.inr (by
                have hq : isQDefEq vQuotIndDefEq := Or.inr rfl; simpa [budC', hq] using h)))))
          (fun u w h => hbudL u w (by
            rcases h with h | h
            · exact Or.inl (by simpa [budC', hQ3] using h)
            · exact Or.inr (by
                have hq : isQDefEq vQuotLiftDefEq := Or.inl rfl; simpa [budC', hq] using h)))),
        envUsesOnlyDeclared_addQuot hp huses0,
        fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).1) fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
            exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.1) fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
            exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        fun df us hdf hlen hok =>
          hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.1) fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
            exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
        fun df us hdf hlen hok =>
          hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.2) fun hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;>
            exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
    | induct hwfb hstd =>
      rename_i decl okInd
      let budSubC' := addInductBudget (InBound := InBound) budSubC decl okInd
      let budC' := addInductBudget (InBound := InBound) budC decl okInd
      have hCsub0 : ∀ c us, budSub0.okConst c us → budSubC.okConst c us := fun c us h => by
        rw [hSubC]; exact hC0 c us (hwf0.sub_le.1 ▸ h)
      have hwfbC := inductWFB_mono_budget_ce hCsub0 hDsub0 hwfb
      have hle := VInductDecl.le_addInduct hwfb.wf
      have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
        intro c us hne hok
        have hnotMem : c ∉ decl.allDeclaredNames := fun hmem => hne (hwfb.wf.names_fresh c hmem)
        have h1 : ¬ (c ∈ decl.indNames ∨
            ∃ a, a ∈ decl.types ∧ ∃ b, b ∈ a.ctors ∧ b.name = c) := fun hm =>
          hnotMem (by
            simp only [VInductDecl.allDeclaredNames, VInductDecl.indNames, List.mem_append,
              List.mem_map, List.mem_flatMap] at hm ⊢
            rcases hm with hm | hm
            · exact Or.inl (Or.inl hm)
            · exact Or.inl (Or.inr hm))
        have h2 : ¬ (∃ a, a ∈ decl.types ∧ a.name.mkRec = c) := fun hm =>
          hnotMem (by
            simp only [VInductDecl.allDeclaredNames, List.mem_append, List.mem_map]
            exact Or.inr hm)
        simp [budC', addInductBudget, h1, h2, hok]
      have hNotNewDF : ∀ df, env0.defeqs df →
          ¬ (df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df) ∧
          ¬ (decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
             decl.unitEqDefEq? = some df) := by
        intro df hdf
        have hnf := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).2 df hdf
        simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hnf
        exact ⟨fun h => hnf (Or.inl (Or.inl (Or.inl h))), fun h => by
          rcases h with h | h | h
          · exact hnf (Or.inl (Or.inl (Or.inr h)))
          · exact hnf (Or.inl (Or.inr h))
          · exact hnf (Or.inr h)⟩
      have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
        fun df us hdf hok => by
          obtain ⟨h1, h2⟩ := hNotNewDF df hdf; simp [budC', addInductBudget, h1, h2, hok]
      have hLam := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).1
      have hLiftI := fun (df : VDefEq) (us : List Nat) (hdf : env0.defeqs df)
          (hlen : us.length = df.uvars) (hok : budC'.okDefEq df us) => by
        obtain ⟨hn1, hn2⟩ := hNotNewDF df hdf
        exact defeqs_inv_lift_old_ce hle hOldC hOldD hocLift hPi0 hApp0 hConst0 hSort0
          hdf hlen (by simpa [budC', addInductBudget, hn1, hn2] using hok)
      refine ⟨budSubC', budC',
        fun c us h => by
          dsimp only [budC', addInductBudget] at h ⊢
          split at h
          · next h1 => simp only [h1]; exact h
          · next h1 =>
            simp only [h1]; split at h
            · next h2 => simp only [h2]; exact h
            · next h2 => simp only [h2]; exact hC0 c us h,
        fun df us h => by
          simp only [budC', addInductBudget] at h ⊢
          by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
          · simpa [h1] using h
          · by_cases h2 : decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
                decl.unitEqDefEq? = some df
            · simpa [h1, h2] using h
            · simpa [h1, h2] using hD0 df us (by simpa [h1, h2] using h),
        fun df us h => by
          simp only [budSubC', addInductBudget] at h ⊢
          by_cases h1 : df ∈ decl.iotaDefEqs ∨ decl.kDefEq? = some df
          · simpa [h1] using h
          · by_cases h2 : decl.structEtaDefEq? = some df ∨ df ∈ decl.projRedDefEqs ∨
                decl.unitEqDefEq? = some df
            · simpa [h1, h2] using h
            · simpa [h1, h2] using hDsub0 df us (by simpa [h1, h2] using h),
        .decl hwfC (.induct hwfbC hstd), envUsesOnlyDeclared_addInduct huses0 hwfb.wf,
        fun df us hdf hlen hok => hdf.elim
          (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).1)
          fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
            ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
        fun df us hdf hlen hok => hdf.elim
          (fun ho => (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.1)
          fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
            ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
        fun df us hdf hlen hok => hdf.elim
          (fun ho =>
            (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.2.1)
          fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
            ⟨(fun _ _ h => by rw [hL] at h; cases h), (fun _ _ h => by rw [hR] at h; cases h)⟩,
        fun df us hdf hlen hok => hdf.elim
          (fun ho =>
            (hLiftI df us (by rw [addInduct_prefix_defeqs] at ho; exact ho) hlen hok).2.2.2)
          fun hm => let ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hLam df hm
            ⟨(fun _ h => by rw [hL] at h; cases h), (fun _ h => by rw [hR] at h; cases h)⟩⟩

/-- Construct `TcEnvMetaCastB` directly from `WFStd3CastB` plus its defeq inversion invariants. -/
theorem tcEnvMetaCastB_of_wfStd3CastB_exact {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc)
    (hpi : DefEqsPiInvCastB InBound bud env oc)
    (happ : DefEqsAppInvCastB InBound bud env oc)
    (hconst : DefEqsConstInvB bud env) :
    TcEnvMetaCastB InBound bud env oc lkenv denE where
  closed := hwf.closed
  embed_isDefEqB := fun h => isDefEqB_to_castB h
  defeq_cast := fun hd ht => .defeq_cast hd ht
  ctx_conv := fun hcc h => isDefEqCastB_ctxConv hcc h
  pi_inv := fun h => isDefEqCastB_pi_inv hwf.closed hpi hwf.curIdx_lt h
  pi_inv_cod := fun h => isDefEqCastB_pi_inv_cod hwf.closed hpi hwf.curIdx_lt h
  app_inv := fun h => isDefEqCastB_app_inv hwf.closed happ hwf.curIdx_lt h
  tr_defeq_noProj := fun _ hnp h1 h2 ht => by
    rw [← trExprS_eq_of_noProj hnp h1 h2]; exact ht
  tr_defeq := fun _ hΔ h1 h2 hcoh ht =>
    trExprS_castB_coherent hwf.closed hpi happ hconst hwf.curIdx_lt hΔ h1 h2 hcoh ht
  tr_proj_prop := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2 h1 h2 =>
    .proj_coherence_prop h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 heTy ht1 ht2
      h1 h2
  tr_proj_sort := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2 =>
    proj_coherence_sort_of_hasType hwf.closed happ hconst hwf.curIdx_lt
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hB1 hB2 heTy h1 h2
  tr_proj_eqTy := fun h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2 =>
    proj_coherence_of_hasType hwf.closed happ hconst hwf.curIdx_lt
      h1c hp1 hi1 hp2 hi2 hf1 hir1 hf2 hir2 hm1 hm2 he12 hBu1 hBs heTy hTy h1 h2

/-- **Unconditional `TcCastMeta` Discharge from ANY `WFStd3CastB`** (`0` Church-Rosser,
`0` `OmegaInaccessible`, `0` `hFalse`!). -/
theorem tcCastMeta_of_wfStd3CastB {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    (hIB : InBoundWf InBound) (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcCastMeta InBound budC env oc lkenv := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hpi, happ, hconst, hsort⟩ := wfStd3CastB_to_cum hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC,
    ⟨hIB, tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hpi happ hconst,
     hwfC.curIdx_lt, fun h => isDefEqCastB_sort_inv hsort h⟩⟩

/-- **Unconditional `TcEnvMetaCastB` Discharge from ANY `WFStd3CastB`** (`0` Church-Rosser,
`0` `OmegaInaccessible`). -/
theorem tcEnvMetaCastB_of_wfStd3CastB {InBound : Nat → Prop} {budSub bud : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop}
    (hwf : WFStd3CastB InBound budSub bud env oc) :
    ∃ budSubC budC : VBudget,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      (∀ df us, budSub.okDefEq df us → budSubC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcEnvMetaCastB InBound budC env oc lkenv denE := by
  obtain ⟨budSubC, budC, hC, hD, hDs, hwfC, _, hpi, happ, hconst, _⟩ := wfStd3CastB_to_cum hwf
  exact ⟨budSubC, budC, hC, hD, hDs, hwfC,
    tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hpi happ hconst⟩

/-- **Unconditional `TcCastMeta` Discharge from ANY 13-Rule `WFStd3B`**. -/
theorem tcCastMeta_of_wfStd3B {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} (hIB : InBoundWf InBound) (hwf : WFStd3B InBound bud env) :
    ∃ budSubC budC oc,
      (∀ c us, bud.okConst c us → budC.okConst c us) ∧
      (∀ df us, bud.okDefEq df us → budC.okDefEq df us) ∧
      WFStd3CastB InBound budSubC budC env oc ∧
      TcCastMeta InBound budC env oc lkenv := by
  obtain ⟨oc, hwfCast⟩ := wfStd3B_to_wfStd3CastB hwf
  obtain ⟨budSubC, budC, hC, hD, _, hwfC, hmeta⟩ :=
    tcCastMeta_of_wfStd3CastB (lkenv := lkenv) hIB hwfCast
  exact ⟨budSubC, budC, oc, hC, hD, hwfC, hmeta⟩

/-! ## 4. `TrEnvCastB`, `TcSoundOpsBCast`, & Compiled `addDeclStep_castB_sound` -/

/-- 19-rule environment translation invariant linking runtime `LkEnv` to a `WFStd3CastB`
declarative `Spec.VEnv` (replacing 13-rule `TrEnv'`). -/
structure TrEnvCastB (InBound : Nat → Prop) (budSub bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  wf_cast : WFStd3CastB InBound budSub bud env oc
  consts_tr :
    ∀ (nm : LkName) (ci : LkConstInfo),
      lkenv.find? nm = some ci →
      ∃ vc : VConstant,
        env.constants (lkNameToVName nm) = some vc ∧
        ci.toConstantVal.levelParams.Nodup ∧
        vc.uvars = ci.toConstantVal.levelParams.length ∧
        TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type vc.type
  quot_tr :
    lkenv.quotInit = true → QuotInitialized env
  defns_tr :
    ∀ (nm : LkName) (dv : LkDefinitionVal),
      lkenv.findDefn? nm = some dv →
      dv.safety = .safeDef →
      ∃ (vc : VConstant) (val' : VExpr),
        env.constants (lkNameToVName nm) = some vc ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        env.defeqs ⟨vc.uvars, .const (lkNameToVName nm) (VLevel.params vc.uvars), val', vc.type⟩

theorem trEnvCastB_empty {InBound : Nat → Prop} {budSub bud : VBudget}
    (hC : budSub.okConst = bud.okConst)
    (hD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us) :
    TrEnvCastB InBound budSub bud Spec.VEnv.empty (fun _ _ _ _ _ _ => False) {} where
  wf_cast := .empty hC hD
  consts_tr := fun _ _ hf => by simp [LkEnv.find?] at hf
  quot_tr := fun h => by simp at h
  defns_tr := fun _ _ hf => by simp [LkEnv.findDefn?, LkEnv.find?] at hf

/-- Single-constant extension preserving `TrEnvCastB` (`ax`, `defn`, `thm`, `opaque`). -/
theorem trEnvCastB_addConst_cic {InBound : Nat → Prop} {budSub bud budSub' bud' : VBudget}
    {env env' : Spec.VEnv} {oc oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {ci : LkConstInfo} {ty' : VExpr}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hwf' : WFStd3CastB InBound budSub' bud' env' oc') (hle : env.LE env')
    (hadd : lkenv.addConst ci = some lkenv')
    (hnd : ci.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ci.toConstantVal.levelParams .empty ci.toConstantVal.type ty')
    (hNewC : env'.constants (lkNameToVName ci.name) =
      some ⟨ci.toConstantVal.levelParams.length, ty'⟩)
    (hDefnNew : ∀ dv, ci = .defnInfo dv → dv.safety = .safeDef →
      ∃ val', TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        env'.defeqs ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName ci.name) (VLevel.params dv.toConstantVal.levelParams.length),
          val', ty'⟩) :
    TrEnvCastB InBound budSub' bud' env' oc' lkenv' := by
  obtain ⟨hFresh, hqi, _, _, hPres, _⟩ := lkEnv_addConst_props hadd
  have hadd' : lkenv' = LkEnv.mk ((ci.name, ci) :: lkenv.constants) lkenv.quotInit
      lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    have hcF : lkenv.contains ci.name = false := by unfold LkEnv.contains; simp [hFresh]
    simp only [hcF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd; exact hadd.symm
  refine ⟨hwf', ?_, fun hq => by
    have hq0 := htr.quot_tr (hqi ▸ hq)
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases hEq : ci.name = nm
    · subst hEq; simp at hf; subst hf
      exact ⟨⟨ci.toConstantVal.levelParams.length, ty'⟩, hNewC, hnd, rfl,
        trExprS_mono_env hle hPres htrTy⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0⟩ := htr.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0⟩
  · intro nm dv hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases hEq : ci.name = nm
    · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.map_some] at hfd
      cases ci with
      | defnInfo dv0 =>
        simp only [Option.some.injEq] at hfd; subst hfd
        obtain ⟨val', htrV, hdf'⟩ := hDefnNew dv0 rfl hs
        exact ⟨⟨dv0.toConstantVal.levelParams.length, ty'⟩, val', hNewC,
          trExprS_mono_env hle hPres htrV, hdf'⟩
      | _ => simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
    obtain ⟨vc, val', hvc, htrV, hdf0⟩ := htr.defns_tr nm dv hfd hs
    exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hle.2 _ hdf0⟩

/-- Pure `lkEnvAddQuotPure` soundness directly for 19-rule `TrEnvCastB` (`Sort 0..8`)! -/
theorem lkEnvAddQuotPure_sound_trEnvCastB {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hqi : lkenv.quotInit = false)
    (hReflName : ∀ iv, lkenv.find? (lkStrName1 "Eq") = some (.inductInfo iv) →
      iv.ctors = [lkStrName2 "Eq" "refl"])
    (hFreshEnv : env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
      env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none)
    (hok : lkEnvAddQuotPure lkenv = .ok lkenv') :
    QuotPrecond env ∧
    AddQuot lkenv env lkenv' env.addQuot ∧
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc .quot
      (Env.DeclCicBridge.budQuot8 budSub) (Env.DeclCicBridge.budQuot8 bud) env.addQuot ∧
    TrEnvCastB (fun k => k ≤ 8) (Env.DeclCicBridge.budQuot8 budSub)
      (Env.DeclCicBridge.budQuot8 bud) env.addQuot
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx) lkenv' ∧
    env.LE env.addQuot := by
  unfold lkEnvAddQuotPure at hok; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hok
  cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hok
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
  · simp [hdup] at hok
  simp only [hdup, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
  have hdupF := Bool.eq_false_iff.mpr hdup
  simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hdupF
  obtain ⟨⟨⟨hqFresh, hmkFresh⟩, hliftFresh⟩, hindFresh⟩ := hdupF
  unfold lkQuotCheckEqTypePure at hchk
  cases hEqF : lkenv.find? (lkStrName1 "Eq") with
  | none => simp [hEqF] at hchk
  | some eqCi =>
  cases eqCi with
  | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | ctorInfo _ | recInfo _ =>
    simp [hEqF] at hchk
  | inductInfo iv =>
  simp only [hEqF, hReflName iv hEqF] at hchk
  cases hlps : iv.toConstantVal.levelParams with
  | nil => simp [hlps] at hchk
  | cons uEq tlEq =>
  cases tlEq with | cons _ _ => simp [hlps] at hchk | nil =>
  simp only [hlps] at hchk
  cases heq1 : (lkExpectedEqType uEq).eqv iv.toConstantVal.type; · simp [heq1] at hchk
  simp only [heq1, ↓reduceIte] at hchk
  cases hReflF : lkenv.find? (lkStrName2 "Eq" "refl") with
  | none => simp [hReflF] at hchk
  | some rci =>
  simp only [hReflF] at hchk
  cases hrlps : rci.levelParams with
  | nil => simp [hrlps] at hchk
  | cons uRefl tlRefl =>
  cases tlRefl with | cons _ _ => simp [hrlps] at hchk | nil =>
  simp only [hrlps] at hchk
  obtain ⟨vcEq, hvcEq, _, hEqU, hEqTr⟩ := htr.consts_tr _ _ hEqF
  obtain ⟨vcR, hvcR, _, hRU, hRTr⟩ := htr.consts_tr _ _ hReflF
  dsimp only [LkConstInfo.toConstantVal] at hEqU hEqTr; rw [hlps] at hEqU hEqTr
  have hEqTyEq : vcEq.type = vEqType := trExprS_eq_vEqType heq1 hEqTr
  have hlpR : rci.toConstantVal.levelParams = [uRefl] := hrlps
  rw [hlpR] at hRU hRTr
  have hRTyEq : vcR.type = vEqReflType := trExprS_eq_vEqReflType hchk hRTr
  have hPre : QuotPrecond env :=
    ⟨by cases vcEq; simp only at hEqU hEqTyEq; subst hEqU hEqTyEq; exact hvcEq,
     by cases vcR; simp only at hRU hRTyEq; subst hRU hRTyEq; exact hvcR,
     hFreshEnv.1, hFreshEnv.2.1, hFreshEnv.2.2.1, hFreshEnv.2.2.2⟩
  have hAddV : Spec.VEnv.AddDecl env .quot env.addQuot := .quot hPre
  have hLE : env.LE env.addQuot := hAddV.le
  have hQI : QuotInitialized env.addQuot := Spec.VEnv.quotInitialized_addQuot env
  have hPresLk : ∀ nm ci, lkenv.find? nm = some ci → lkenv'.find? nm = some ci := by
    intro nm ci hf; subst hok
    have hne : ∀ s, lkenv.find? s = none → (s == nm) = false := fun s hs =>
      beq_eq_false_iff_ne.mpr fun h => by subst h; rw [hs] at hf; cases hf
    unfold LkEnv.find? at hf ⊢
    simp only [List.find?_cons, hne _ hindFresh, hne _ hliftFresh, hne _ hmkFresh, hne _ hqFresh]
    exact hf
  have hNd1 : ([lkStrName1 "u"] : List LkName).Nodup := by simp [List.Nodup]
  have hNd2 : ([lkStrName1 "u", lkStrName1 "v"] : List LkName).Nodup := by
    simp only [List.Nodup, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true]
    exact ⟨fun h => VName.mkStr1_ne_of_ne (by decide : "u" ≠ "v")
      (by simpa [lkNameToVName_lkStrName1] using congrArg lkNameToVName h), fun _ h => h.elim⟩
  have hQTr : TrConstVal env.addQuot lkenv' lkQuotVal.toConstantVal ⟨1, vQuotType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotType _ _, vQuotType_isType _⟩
  have hMkTr : TrConstVal env.addQuot lkenv' lkQuotMkVal.toConstantVal ⟨1, vQuotMkType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotMkType _ _, vQuotMkType_isType hQI.1⟩
  have hLiftTr : TrConstVal env.addQuot lkenv' lkQuotLiftVal.toConstantVal ⟨2, vQuotLiftType⟩ :=
    ⟨hNd2, rfl, trExprS_lkQuotLiftType _ _, vQuotLiftType_isType (hLE.1 _ _ hPre.1) hQI.1⟩
  have hIndTr : TrConstVal env.addQuot lkenv' lkQuotIndVal.toConstantVal ⟨1, vQuotIndType⟩ :=
    ⟨hNd1, rfl, trExprS_lkQuotIndType _ _, vQuotIndType_isType hQI.1 hQI.2.1⟩
  have hAddQ : AddQuot lkenv env lkenv' env.addQuot := by
    have h21 : ∀ a b c, (lkStrName2 a b == lkStrName1 c) = false := fun a b c =>
      beq_eq_false_iff_ne.mpr fun h => VName.mkStr2_ne_mkStr1 a b c (congrArg lkNameToVName h)
    have h22 : ∀ b1 b2, b1 ≠ b2 → (lkStrName2 "Quot" b1 == lkStrName2 "Quot" b2) = false :=
      fun _ _ hne => beq_eq_false_iff_ne.mpr fun h =>
        VName.mkStr2_ne_of_snd_ne (a1 := "Quot") (a2 := "Quot") hne (congrArg lkNameToVName h)
    right; refine ⟨hqi, hAddV, by rw [← hok], by rw [← hok], hPresLk,
      ⟨lkQuotVal, ?_, rfl, hQTr⟩, ⟨lkQuotMkVal, ?_, rfl, hMkTr⟩,
      ⟨lkQuotLiftVal, ?_, rfl, hLiftTr⟩, ⟨lkQuotIndVal, ?_, rfl, hIndTr⟩⟩ <;>
    (subst hok; unfold LkEnv.find?
     simp only [List.find?_cons, h21, h22 "ind" "mk" (by decide), h22 "lift" "mk" (by decide),
       h22 "ind" "lift" (by decide), beq_self_eq_true, Option.map_some])
  have hSubLE := htr.wf_cast.sub_le
  have hAddB := addDeclB_quot8 (bud := bud) hPre
  have hAddBSub := addDeclB_quot8 (bud := budSub) hPre
  cases hAddB with
  | quot _ hqC hqD hqQ hqL =>
  cases hAddBSub with
  | quot _ _ hqDSub _ _ =>
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc .quot
      (Env.DeclCicBridge.budQuot8 budSub) (Env.DeclCicBridge.budQuot8 bud) env.addQuot :=
    .quot hPre
      (by funext c us; simp only [Env.DeclCicBridge.budQuot8, hSubLE.1])
      (fun df us h => by
        simp only [Env.DeclCicBridge.budQuot8] at h ⊢
        split at h
        · next h1 => simp only [h1]; exact h
        · next h1 =>
          simp only [h1]
          split at h
          · next h2 => simp only [h2]; exact h
          · next h2 => simp only [h2]; exact hSubLE.2 df us h)
      hqC hqD hqDSub hqQ hqL
  refine ⟨hPre, hAddQ, hstepCast, ⟨.decl htr.wf_cast hstepCast, ?_, fun _ => hQI, ?_⟩, hLE⟩
  · intro nm ci hf; subst hok; unfold LkEnv.find? at hf
    by_cases c1 : lkStrName2 "Quot" "ind" = nm
    · subst c1; simp at hf; subst hf
      exact ⟨⟨1, vQuotIndType⟩, hQI.2.2.2.1, hIndTr.1, hIndTr.2.1, hIndTr.2.2.1⟩
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hf
    by_cases c2 : lkStrName2 "Quot" "lift" = nm
    · subst c2; simp at hf; subst hf
      exact ⟨⟨2, vQuotLiftType⟩, hQI.2.2.1, hLiftTr.1, hLiftTr.2.1, hLiftTr.2.2.1⟩
    simp only [beq_eq_false_iff_ne.mpr c2] at hf
    by_cases c3 : lkStrName2 "Quot" "mk" = nm
    · subst c3; simp at hf; subst hf
      exact ⟨⟨1, vQuotMkType⟩, hQI.2.1, hMkTr.1, hMkTr.2.1, hMkTr.2.2.1⟩
    simp only [beq_eq_false_iff_ne.mpr c3] at hf
    by_cases c4 : lkStrName1 "Quot" = nm
    · subst c4; simp at hf; subst hf
      exact ⟨⟨1, vQuotType⟩, hQI.1, hQTr.1, hQTr.2.1, hQTr.2.2.1⟩
    simp only [beq_eq_false_iff_ne.mpr c4] at hf
    obtain ⟨vc, hvc, hnd, huv, htrE⟩ := htr.consts_tr nm ci hf
    exact ⟨vc, hLE.1 _ _ hvc, hnd, huv, trExprS_mono_env hLE hPresLk htrE⟩
  · intro nm dv hfd hs; unfold LkEnv.findDefn? LkEnv.find? at hfd; subst hok
    by_cases c1 : lkStrName2 "Quot" "ind" = nm; · subst c1; simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr c1] at hfd
    by_cases c2 : lkStrName2 "Quot" "lift" = nm; · subst c2; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c2] at hfd
    by_cases c3 : lkStrName2 "Quot" "mk" = nm; · subst c3; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c3] at hfd
    by_cases c4 : lkStrName1 "Quot" = nm; · subst c4; simp at hfd
    simp only [beq_eq_false_iff_ne.mpr c4] at hfd
    obtain ⟨vc, val', hvc, htrV, hdf0⟩ := htr.defns_tr nm dv hfd hs
    exact ⟨vc, val', hLE.1 _ _ hvc, trExprS_mono_env hLE hPresLk htrV, hLE.2 _ hdf0⟩

/-- `TrEnvCastB` preservation across a domain-closed Phase-1 safe `AddInduct` step! -/
theorem trEnvCastB_addInduct_pres {InBound : Nat → Prop} {budSub bud : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {lps : List LkName} {nparams : Nat} {types : List LkInductiveType}
    {vd : VInductDecl} {okInd : List Nat → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hadd : AddInduct lkenv env lps nparams types false lkenv' env')
    (hdom : AddInductDomainClosed lkenv lkenv' types)
    (hEqEnv : env' = vd.addInduct env)
    (hwfb : InductWFB InBound budSub env vd okInd)
    (hstd : RespectsStdHooks (.induct vd)) :
    AddDeclCastB InBound budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) env' ∧
    TrEnvCastB InBound
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) env'
      (fun I np ni nf nrecs curIdx =>
        oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx)
      lkenv' ∧ env.LE env' := by
  obtain ⟨_, _, vd', _, _, hlen, hdecl, hqi, _, hpres, htypes⟩ := hadd
  have hle : env.LE env' := hdecl.le
  have hstep : AddDeclCastB InBound budSub bud env oc (.induct vd)
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) env' := by
    rw [hEqEnv]; exact .induct hwfb hstd
  have hwf' : WFStd3CastB InBound
      (addInductBudget (InBound := InBound) budSub vd okInd)
      (addInductBudget (InBound := InBound) bud vd okInd) env' _ :=
    .decl htr.wf_cast hstep
  cases hdecl with
  | induct hdwf' =>
    refine ⟨hstep, ⟨hwf', ?_, ?_, ?_⟩, hle⟩
    · intro nm ci hfind
      rcases hdom nm ci hfind with hold | ⟨d, lkIt, hlkIt, hnew⟩
      · obtain ⟨vc, hvc, hnd, huv', htrE⟩ := htr.consts_tr nm ci hold
        exact ⟨vc, hle.1 _ _ hvc, hnd, huv', trExprS_mono_env hle hpres htrE⟩
      · have hdLt : d < vd'.types.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hlkIt).1
        obtain ⟨vIt, hvIt⟩ : ∃ vIt, vd'.types[d]? = some vIt :=
          ⟨vd'.types[d], List.getElem?_eq_getElem hdLt⟩
        obtain ⟨hnmEq, hctLen, _, ⟨iv, hivFind, _, _, _, _, _, _, _, _, _, _, hivTr⟩,
          hctors, ⟨rv, hrvFind, _, _, _, _, _, _, _, _, _, hrvTr⟩⟩ :=
          htypes d lkIt vIt hlkIt hvIt
        rcases hnew with ⟨rfl, iv0, rfl⟩ | ⟨cidx, lkC, hlkC, rfl, cv0, rfl⟩ | ⟨rfl, rv0, rfl⟩
        · rw [hivFind] at hfind; injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vIt.name =
              some ⟨vd'.uvars, vd'.indTypeExpr vIt⟩ := by
            have h0 := (addInduct_const_lookup hdwf').1 d hdLt
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            simpa only [hvEq] using h0
          rw [← hnmEq] at hInEnv
          exact ⟨⟨vd'.uvars, vd'.indTypeExpr vIt⟩, hInEnv, hivTr.1, hivTr.2.1, hivTr.2.2.1⟩
        · have hcLt : cidx < vIt.ctors.length := by
            rw [← hctLen]; exact (List.getElem?_eq_some_iff.mp hlkC).1
          obtain ⟨vC, hvC⟩ : ∃ vC, vIt.ctors[cidx]? = some vC :=
            ⟨vIt.ctors[cidx], List.getElem?_eq_getElem hcLt⟩
          obtain ⟨hcNmEq, _, ⟨cv, hcvFind, _, _, _, _, _, _, _, hcvTr⟩⟩ :=
            hctors cidx lkC vC hlkC hvC
          rw [hcvFind] at hfind; injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vC.name =
              some ⟨vd'.uvars, vd'.ctorTypeExpr vIt vC⟩ := by
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            have hcLt' : cidx < vd'.types[d].ctors.length := by rw [hvEq]; exact hcLt
            have h0 := (addInduct_const_lookup hdwf').2.1 d hdLt cidx hcLt'
            have hcEq : vIt.ctors[cidx] = vC := by
              rw [List.getElem?_eq_getElem hcLt] at hvC; exact Option.some.inj hvC
            simpa only [hvEq, hcEq] using h0
          rw [← hcNmEq] at hInEnv
          exact ⟨⟨vd'.uvars, vd'.ctorTypeExpr vIt vC⟩, hInEnv, hcvTr.1, hcvTr.2.1, hcvTr.2.2.1⟩
        · rw [hnmEq] at hfind; rw [hrvFind] at hfind
          injection hfind with heq; injection heq with heq'; subst heq'
          have hInEnv : (vd'.addInduct env).constants vIt.name.mkRec =
              some ⟨vd'.recUvars, vd'.recTypeExpr d vIt⟩ := by
            have h0 := (addInduct_const_lookup hdwf').2.2 d hdLt
            have hvEq : vd'.types[d] = vIt := by
              rw [List.getElem?_eq_getElem hdLt] at hvIt; exact Option.some.inj hvIt
            simpa only [hvEq] using h0
          rw [lkNameToVName_vNameToLkName, hnmEq]
          exact ⟨⟨vd'.recUvars, vd'.recTypeExpr d vIt⟩, hInEnv, hrvTr.1, hrvTr.2.1, hrvTr.2.2.1⟩
    · intro hq'
      rw [hqi] at hq'; have hq0 := htr.quot_tr hq'
      exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
        hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    · intro nm dv hfd hs
      unfold LkEnv.findDefn? at hfd
      cases hf : lkenv'.find? nm with
      | none => simp [hf] at hfd
      | some ci =>
        rw [hf] at hfd
        cases ci with
        | defnInfo dv0 =>
          simp only [Option.some.injEq] at hfd; subst dv0
          rcases hdom nm (.defnInfo dv) hf with hold | ⟨_, _, _, hnew⟩
          · have hfd0 : lkenv.findDefn? nm = some dv := by unfold LkEnv.findDefn?; simp [hold]
            obtain ⟨vc, val', hvc, htrV, hdf0⟩ := htr.defns_tr nm dv hfd0 hs
            exact ⟨vc, val', hle.1 _ _ hvc, trExprS_mono_env hle hpres htrV, hle.2 _ hdf0⟩
          · rcases hnew with ⟨_, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
        | _ => simp at hfd

/-- Explicit syntactic universe-level & const-budget bound precondition for a declaration's checked
expressions under `(InBound, bud, env)` (vacuous at `InBound := fun _ => True`,
`bud := VBudget.top`). -/
@[expose] def LkDeclLevelsBound (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (okVal : List Nat → Prop) : LkDecl → Prop
  | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
      LkExprLevelsBound InBound bud env av.toConstantVal.levelParams
        (fun i => us.getD i 0) av.toConstantVal.type
  | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      LkExprLevelsBound InBound bud env dv.toConstantVal.levelParams
        (fun i => us.getD i 0) dv.toConstantVal.type ∧
      LkExprLevelsBound InBound bud env dv.toConstantVal.levelParams
        (fun i => us.getD i 0) dv.value
  | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      LkExprLevelsBound InBound bud env tv.toConstantVal.levelParams
        (fun i => us.getD i 0) tv.toConstantVal.type ∧
      LkExprLevelsBound InBound bud env tv.toConstantVal.levelParams
        (fun i => us.getD i 0) tv.value
  | .opaqueDecl ov => ∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      LkExprLevelsBound InBound bud env ov.toConstantVal.levelParams
        (fun i => us.getD i 0) ov.toConstantVal.type ∧
      LkExprLevelsBound InBound bud env ov.toConstantVal.levelParams
        (fun i => us.getD i 0) ov.value
  | .quotDecl | .mutualDefnDecl _ | .inductDecl _ _ _ _ => True

/-- **19-Rule Bounded `TcSoundOpsBCast` Callback Soundness Contract (`LkAddDeclTcOps`)**:
exact 19-rule `IsDefEqCastB` counterpart of `Env/InductiveCicBridge.TcSoundOpsB` discharged
directly by Wave-C `lkTcFullWithLiveH_*` (ZERO 13-rule `env.HasType` / `env.IsDefEq` required!). -/
structure TcSoundOpsBCast (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (okVal : List Nat → Prop)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (Ψ : CodeSpecEnv)
    (lkenv : LkEnv) (envPtr : BitVec 64) : Prop where
  codeSpec_mono : CodeSpecMono Ψ
  check_cast :
    ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      (∀ us, us.length = lps.length → okVal us →
        LkExprLevelsBound InBound bud env lps (fun i => us.getD i 0) eE) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
        (fun (raw, ()) m1 =>
          Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ e' ty',
              TrExprS env lkenv lps .empty eE e' ∧
              den.denVExpr m1 raw ty' ∧
              e'.WF lps.length 0 ∧ ty'.WF lps.length 0 ∧
              e'.hasConst (fun n => (env.constants n).isNone) = false ∧
              ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
              (∀ us, us.length = lps.length → okVal us →
                HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
                ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
                  HasTypeCastB InBound bud env oc lps.length
                    (fun i => us.getD i 0) [] ty' (.sort w)) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  ensure_sort_cast :
    ∀ {lps : List LkName} {eE : LkExpr} {e' sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i64]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      TrExprS env lkenv lps .empty eE e' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] e' sortE' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length
            (fun i => us.getD i 0) [] sortE' (.sort w)) →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
        (fun (raw, ()) m1 =>
          Q (raw, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
            ∃ u', u'.WF lps.length ∧
              (∀ us, us.length = lps.length → okVal us →
                InBound (u'.eval (fun i => us.getD i 0)) ∧
                HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] e'
                  (.sort u')) ∧
              den.denVExpr m1 raw (.sort u') ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv (raw :: os) ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)
  is_prop_cast :
    ∀ {lps : List LkName} {tyE : LkExpr} {ty' : VExpr} {u : VLevel}
      {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      lkExprLC tyE → TrExprS env lkenv lps .empty tyE ty' →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u)) →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
            (∀ us, us.length = lps.length → okVal us →
              HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] ty'
                (.sort .zero)) ∧
            den.denEnv m1 envPtr lkenv ∧
            (∀ p e, den.denExpr m p e → den.denExpr m1 p e)))
        (fun _ _ _ _ => False)
  is_def_eq_cast :
    ∀ {lps : List LkName} {val' t' s' : VExpr} {u : VLevel}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64}
      {os : List (BitVec 64)} {Q : Post [i32]},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] val' t' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' (.sort w)) →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] s' (.sort u)) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
        (fun (r, ()) m1 =>
          Q (r, ()) m1 ∧
          ((∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
            (∀ us, us.length = lps.length → okVal us →
              ∃ u' : VLevel, InBound (u'.eval (fun i => us.getD i 0)) ∧
                IsDefEqCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' s'
                  (.sort u')) ∧
            den.denEnv m1 envPtr lkenv ∧
            den.denOwn m1 envPtr lkenv os ∧
            (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v)))
        (fun _ _ _ _ => False)

/-- Direct CPS-walking soundness of `lean__check_constant_val` under 19-rule `TcSoundOpsBCast`! -/
theorem lkLeanCheckConstantValSpec_castB_sound
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} (okVal : List Nat → Prop)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    (hLvlB : ∀ us, us.length = cv.levelParams.length → okVal us →
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) cv.type)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv)
    (hSpec : lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckConstantValSpec Ψ S_st
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          lkenv.find? cv.name = none ∧
          cv.levelParams.Nodup ∧
          lkExprLC cv.type ∧
          den.denEnv m' envPtr lkenv ∧
          ∃ (ty' : VExpr) (u : VLevel),
            TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
            ty'.WF cv.levelParams.length 0 ∧
            ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = cv.levelParams.length → okVal us →
              u.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
                (fun i => us.getD i 0) [] ty' (.sort u)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧ lkExprLC cv.type ∧
      den.denEnv m' envPtr lkenv ∧
      ∃ (ty' : VExpr) (u : VLevel),
        TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
        ty'.WF cv.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = cv.levelParams.length → okVal us →
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
            (fun i => us.getD i 0) [] ty' (.sort u))
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckConstantValSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩; refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, hChkNm⟩
  have hFields := hfh.cval_fields hEnv hmn0 hml0 hmt0
  refine ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, ?_⟩
  refine lkCps_mono lkCheckNameSpec_mono_cic (hfh.check_name_faithful hEnv hFields.1 hChkNm) ?_
  rintro ⟨e1, ⟨⟩⟩ m1 ⟨h1, hFresh1⟩; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
  by_cases he1 : e1 ≠ 0#32
  · rw [ite_eq_left he1] at h1 ⊢; exact hErr he1 m1 h1
  rw [ite_eq_right he1] at h1 ⊢
  have he10 : e1 = 0#32 := Classical.not_not.mp he1; subst he10
  obtain ⟨hFresh, hEnv1, hLps1Fn, hExpr1Fn⟩ := hFresh1 rfl
  have hLps1 := hLps1Fn lpsP cv.levelParams hFields.2.1
  have hTy1 := hExpr1Fn tyP cv.type hFields.2.2
  dsimp only [lkCheckDupUnivParamsSpec] at h1 ⊢
  by_cases hl0 : lpsP = 0#64
  · rw [ite_eq_left hl0] at h1 ⊢; dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h1 ⊢
    exact hErr (by decide) m1 h1
  rw [ite_eq_right hl0] at h1 ⊢
  rcases h1 with ⟨xs, hxs, h2⟩; refine ⟨xs, hxs, ?_⟩
  have hxsEq : xs = cv.levelParams := hfh.check_dup_faithful hLps1 hxs; subst hxsEq
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
  by_cases hnd : cv.levelParams.Nodup
  · rw [ite_eq_left hnd, ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    refine lkExprFlags_cic_walk hStM hfh hEnv1 hTy1 (fun e m' he hq => hErr he m' hq)
      (fun m2 hEnv2 hTy2 hMvPure hLbPure hLps2Fn hExpr2Fn _ h5 => ?_) h2
    have hLps2 := hLps2Fn lpsP cv.levelParams hLps1
    dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h5 ⊢
    rcases h5 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
    obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm1
    have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm1)
    refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
      fun mw1 hmw1 => ?_⟩
    obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
    obtain ⟨hEnvW1, hOwnW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv2 hmO1 hmw1O
    have hCall1 := htc.check_cast hEnvW1 (hOwnW1 [] (hfh.own_nil hEnv2))
      (hLpsW1 lpsP cv.levelParams hLps2)
      (hExprW1 tyP cv.type hTy2) hnd hMvPure hLbPure hLvlB
      (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
      fun ⟨raw1, ⟨⟩⟩ m3 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
    refine ⟨err1, R2, hm2, ?_⟩
    by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
    · rw [ite_eq_left hb1] at hbr1 ⊢
      have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
        by_cases h1e : err1 ≠ 0#32
        · rwa [ite_eq_left h1e]
        · rw [ite_eq_right h1e]; decide
      by_cases hr1 : raw1 ≠ 0#64
      · rw [ite_eq_left hr1] at hbr1 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m4 hq4 => hErr hec1 m4 hq4
      · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m3 hbr1
    rw [ite_eq_right hb1] at hbr1 ⊢
    have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
    have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
    subst he10'
    obtain ⟨ty', sortE', htrTy, hDenSort, hTyWf, _, hTyUses, _, hHasSort,
      hEnv3, hOwn3, hExpr3Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
    have hTy3 := hExpr3Fn tyP cv.type (hExprW1 tyP cv.type hTy2)
    rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
    obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv3 hm3
    have rflFn2 : fn2 = addrs.ensureSortFn := hfn2s.2.1 rfl; subst rflFn2
    obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm3)
    refine ⟨addrs.ensureSortFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
      fun mw2 hmw2 => ?_⟩
    obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
    obtain ⟨hEnvW2, hOwnW2, hExprW2, hVExprW2, _⟩ := hfh.err_zero_stable hEnv3 hmO3 hmw2O
    have hCall2 := htc.ensure_sort_cast hEnvW2 (hOwnW2 [raw1] hOwn3)
      (hVExprW2 raw1 sortE' hDenSort)
      (hExprW2 tyP cv.type hTy3) htrTy hHasSort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
      fun ⟨raw2, ⟨⟩⟩ m4 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
    refine ⟨err2, R4, hm4, ?_⟩
    by_cases hb2 : err2 ≠ 0#32 ∨ raw2 = 0#64
    · rw [ite_eq_left hb2] at hbr2 ⊢
      have hec2 : (if err2 ≠ 0#32 then err2 else 7#32) ≠ 0#32 := by
        by_cases h2e : err2 ≠ 0#32
        · rwa [ite_eq_left h2e]
        · rw [ite_eq_right h2e]; decide
      by_cases hr2 : raw2 ≠ 0#64
      · rw [ite_eq_left hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ _ h5' =>
          lkCps_mono lkDecCoreSpec_mono h5' fun _ m6 hq6 => hErr hec2 m6 hq6
      · rw [ite_eq_right hr2] at hbr2 ⊢
        exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m5 hq5 => hErr hec2 m5 hq5
    rw [ite_eq_right hb2] at hbr2 ⊢
    have he20' : err2 = 0#32 := Classical.not_not.mp fun hx => hb2 (Or.inl hx)
    have hr2ne : raw2 ≠ 0#64 := fun hx => hb2 (Or.inr hx)
    subst he20'
    obtain ⟨u', _, hHasSortU, _, hEnv4, hOwn4, _, _⟩ := hS2 ⟨R4, hm4⟩ hr2ne
    refine lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv4 hOwn4 hbr2)
      fun _ m5 ⟨h5', hEnv5, hOwn5⟩ => ?_
    exact lkCps_mono lkDecCoreSpec_mono
      (hfh.dec_preserves_env hEnv5 hOwn5 h5')
      fun _ m6 ⟨hq6, hEnv6, _⟩ =>
        ⟨hq6, (fun h => by cases h), fun _ =>
          ⟨hFresh, hnd, lkExprLC_of_checkNoLooseBVarsPure hLbPure, hEnv6,
            ty', u', htrTy, hTyWf, hTyUses, hHasSortU⟩⟩
  · rw [ite_eq_right hnd, ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)] at h2 ⊢
    exact hErr (by decide) m1 h2

/-- Direct CPS-walking soundness of `lean__check_val_has_type` under 19-rule `TcSoundOpsBCast`! -/
theorem lkLeanCheckValHasTypeSpec_castB_sound
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {S_st : Spec [i64, i64] [i32]} (hStM : SpecMono S_st)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr cvalPtr valPtr opsPtr : BitVec 64}
    {cv : LkConstantVal} {valE : LkExpr} {ty' : VExpr} {u : VLevel}
    (okVal : List Nat → Prop)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs Ψ lkenv envPtr)
    (hfh : CValHeapFaithful den addrs S_st rt pool envPtr cvalPtr opsPtr env lkenv cv)
    (hnd : cv.levelParams.Nodup)
    (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : ∀ us, us.length = cv.levelParams.length → okVal us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hValLvlB : ∀ us, us.length = cv.levelParams.length → okVal us →
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) valE)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : den.denEnv m envPtr lkenv) (hVal : den.denExpr m valPtr valE)
    (hSpec : lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkLeanCheckValHasTypeSpec Ψ S_st
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧
        (ok = false → err ≠ 0#32) ∧
        (ok = true →
          den.denEnv m' envPtr lkenv ∧
          ∃ val' : VExpr,
            TrExprS env lkenv cv.levelParams .empty valE val' ∧
            val'.WF cv.levelParams.length 0 ∧
            val'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = cv.levelParams.length → okVal us →
              HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
                (fun i => us.getD i 0) [] val' ty'))
      (fun _ _ _ _ => False) := by
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → den.denEnv m' envPtr lkenv ∧
      ∃ val' : VExpr, TrExprS env lkenv cv.levelParams .empty valE val' ∧
        val'.WF cv.levelParams.length 0 ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = cv.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
            (fun i => us.getD i 0) [] val' ty')
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [lkLeanCheckValHasTypeSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩; refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine lkExprFlags_cic_walk hStM hfh hEnv hVal (fun e m' he hq => hErr he m' hq)
    (fun m1 hEnv1 hVal1 hMvPure hLbPure _ _ _ ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩ => ?_) hbr
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1 hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  dsimp only [lkExpValCps, lkTcExprCallSpec, lkCps] at h4 ⊢
  rcases h4 with ⟨fn1, tc1, oe1, R1, hm1, hk1⟩
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm1)
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
    fun mw1 hmw1 => ?_⟩
  obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
  obtain ⟨hEnvW1, hOwnW1, hExprW1, _, hLpsW1⟩ := hfh.err_zero_stable hEnv1 hmO1 hmw1O
  have hCall1 := htc.check_cast hEnvW1 (hOwnW1 [] (hfh.own_nil hEnv1))
    (hLpsW1 lpsP cv.levelParams hLps1)
    (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure hValLvlB
    (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
    fun ⟨raw1, ⟨⟩⟩ m2 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
  refine ⟨err1, R2, hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
  · rw [ite_eq_left hb1] at hbr1 ⊢
    have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases h1e : err1 ≠ 0#32
      · rwa [ite_eq_left h1e]
      · rw [ite_eq_right h1e]; decide
    by_cases hr1 : raw1 ≠ 0#64
    · rw [ite_eq_left hr1] at hbr1 ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr1 fun _ m3 hq3 => hErr hec1 m3 hq3
    · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m2 hbr1
  rw [ite_eq_right hb1] at hbr1 ⊢
  have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
  have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
  subst he10'
  obtain ⟨val', valTy', htrVal, hDenValTy, hValWf, _, hValUses, _, hHasValTyB,
    hEnv2, hOwn2, hExpr2Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
  have hTy2 := hExpr2Fn tyP cv.type (hExprW1 tyP cv.type hTy1)
  have hDenTy2 : den.denVExpr m2 tyP ty' := hfh.ty_denV hEnv2 hTy2 htrTy
  dsimp only [lkExpBoolCps, lkTcIsDefEqSpec, lkCps] at hbr1 ⊢
  rcases hbr1 with ⟨fn2, tc2, oe2, R3, hm3, hk2⟩
  obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2 hm3
  have rflFn2 : fn2 = addrs.isDefEqFn := hfn2s.2.2.2.1 rfl; subst rflFn2
  obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm3)
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
  obtain ⟨hEnvW2, hOwnW2, _, hVExprW2, _⟩ := hfh.err_zero_stable hEnv2 hmO3 hmw2O
  have hDenRawW2 := hVExprW2 raw1 valTy' hDenValTy
  have hCall2 := htc.is_def_eq_cast hEnvW2 (hOwnW2 [raw1] hOwn2) hDenRawW2
    (hVExprW2 tyP ty' hDenTy2)
    hHasValTyB hTySort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
    fun ⟨r2, ⟨⟩⟩ m3 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
  refine ⟨err2, R4, hm4, ?_⟩
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 => hErr he2 m4 hq4
  rw [ite_eq_right he2] at hbr2 ⊢
  have he20' : err2 = 0#32 := Classical.not_not.mp he2; subst he20'
  by_cases hr2 : r2 = 0#32
  · subst hr2; simp only [ne_eq, not_true_eq_false, decide_false, ↓reduceIte] at hbr2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono hbr2 fun _ m4 hq4 =>
      ⟨hq4, (fun _ => by decide), (fun h => by cases h)⟩
  simp only [ne_eq, hr2, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbr2 ⊢
  obtain ⟨hDeqB, hEnv3, hOwn3, _⟩ := hS2 ⟨R4, hm4⟩ hr2
  have hHasValB : ∀ us, us.length = cv.levelParams.length → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length (fun i => us.getD i 0) []
        val' ty' := fun us hlen hok =>
    let ⟨_, huB, hdeqB⟩ := hDeqB us hlen hok
    .defeq huB hdeqB (hHasValTyB us hlen hok).1
  exact lkCps_mono lkDecCoreSpec_mono
    (hfh.dec_preserves_env hEnv3 hOwn3 hbr2)
    fun _ m4 ⟨hq4, hEnv4, _⟩ =>
      ⟨hq4, (fun h => by cases h),
        fun _ => ⟨hEnv4, val', htrVal, hValWf, hValUses, hHasValB⟩⟩

/-- Bounded (`Sort 0..8`, `allowNested := false`) 19-rule semantic outcome of a single
`lk_env_add_decl`-accepted declaration! -/
@[expose] def DeclAddOutcomeCastB (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (decl : LkDecl)
    (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop :=
  WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
  TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
  EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
  match decl with
  | .axDecl av =>
      av.isUnsafe = false ∧ av.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.axInfo av) = some lkenv' ∧
      ∃ ty', TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
          (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
          budSub' bud' env'
  | .defnDecl dv =>
      dv.safety = .safeDef ∧ dv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.defnInfo dv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty' ∧
        TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
          (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .thmDecl tv =>
      tv.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.thmInfo tv) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty' ∧
        TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
          (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .opaqueDecl ov =>
      ov.isUnsafe = false ∧ ov.toConstantVal.levelParams.Nodup ∧
      lkenv.addConst (.opaqueInfo ov) = some lkenv' ∧
      ∃ ty' val',
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty' ∧
        TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
          (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
          budSub' bud' env'
  | .quotDecl =>
      (lkenv.quotInit = true ∧ lkenv' = lkenv ∧ env' = env) ∨
      (lkenv.quotInit = false ∧ AddQuot lkenv env lkenv' env' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc .quot budSub' bud' env')
  | .mutualDefnDecl _ => False
  | .inductDecl lps np tys _ =>
      ∃ vd : VInductDecl,
        AddInduct lkenv env lps np tys false lkenv' env' ∧
        AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.induct vd) budSub' bud' env'

/-- Pure heap-layout & Phase-1 (`allowNested := false`) inductive staging payload for compiled
`lk_env_add_decl` under 19-rule `WFStd3CastB`. -/
@[expose] def AddDeclPayloadCastB (budSub : VBudget) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop :=
  match decl with
  | .inductDecl lps np tys isU =>
      isTaggedScalar declPtr = false ∧
      (∀ hdr R, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ R) m → hdr.tag = 6#8) ∧
      (∀ indFn Ri, (cell64 (opsPtr + 32#64) indFn ⋆ Ri) m → indFn = addrs.addIndFn) ∧
      (∀ tcCtx oldE R1,
        (cell64 (opsPtr + 40#64) tcCtx ⋆ cell (t := i32) (opsPtr + 48#64) oldE ⋆ R1) m →
        tcCtx = addrs.tcCtx) ∧
      (∀ (mR mw : Mem 64) (oldE : BitVec 32),
        (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mR) m →
        (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mR) mw →
        den.denEnv mw envPtr lkenv) ∧
      ∀ {mw : Mem 64} {Q : Post [i32]},
        den.denEnv mw envPtr lkenv → isU = false →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q
          (fun _ _ _ _ => False) →
        Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
          (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
          (fun (rc, ()) m1 =>
            Q (rc, ()) m1 ∧
            (rc = 0#32 → (∃ R2, (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ R2) m1) →
              ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
                den.denEnv m1 envPtr lkenv' ∧
                AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
                AddInductDomainClosed lkenv lkenv' tys ∧
                InductWFB (fun k => k ≤ 8) budSub env vd okInd ∧
                RespectsStdHooks (.induct vd)))
          (fun _ _ _ _ => False)
  | d => AddDeclPayloadU false Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr d m

/-- Complete per-step contract for compiled `lk_env_add_decl` under 19-rule `WFStd3CastB`
(`allowNested := false`). -/
structure AddDeclStepFaithfulCastB (budSub bud : VBudget)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (Γext : Env)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (den : LkHeapDen) (addrs : LkTcCallbackAddrs)
    (env : Spec.VEnv) (lkenv : LkEnv) (rt pool envPtr declPtr opsPtr : BitVec 64)
    (decl : LkDecl) (m : Mem 64) : Prop where
  tc_sound_cast : ∃ okVal,
    LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl ∧
    TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr
  payload_cast : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr
    declPtr opsPtr decl m

private theorem cSpec_mono_ce {Γ : Env} {f : Sym} {as bs : List Ty} :
    SpecMono (cSpec Γ f as bs) :=
  fun _ _ _ _ _ _ ⟨Q', h', hq'⟩ hi => ⟨Q', h', fun r m' hx => hi r m' (hq' r m' hx)⟩

private theorem addStoreConst_ce_walk {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : LkHeapDen} {rt pool envPtr declPtr : BitVec 64} {lkenv : LkEnv} {ci : LkConstInfo}
    {m1 : Mem 64} {Q2 Q2' : Post [.bool, i32]}
    (hAddF : AddConstFaithful den rt pool envPtr declPtr lkenv ci)
    (hUpdF : CleanUpdFaithful den
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      rt pool envPtr declPtr)
    (hEnv1 : den.denEnv m1 envPtr lkenv) (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ lkenv' m', den.denEnv m' envPtr lkenv' → lkenv.addConst ci = some lkenv' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2 (fun _ _ _ _ => False)) :
    lkEnvStoreConstSpec
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
      (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])
      (rt, pool, envPtr, declPtr, 1#32, ()) m1 Q2' (fun _ _ _ _ => False) := by
  dsimp only [lkEnvStoreConstSpec, lkCps, cSpec, cCall] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨Qb, hAdd, hQb⟩
  obtain ⟨Q3, hIns, hQ3⟩ := lkFullLayer3Base_unwrap_add_const hAdd
  refine ⟨_, lkFullLayer3Base_enter_add_const (hAddF hEnv1 hFresh hIns), ?_⟩
  rintro ⟨rc, ⟨⟩⟩ m2 ⟨hq3, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc]
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc)
      (by simpa only [ite_eq_left hrc] using hQb (rc, ()) m2 (hQ3 (rc, ()) m2 hq3))
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    have hUpd0 : cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32]
        (rt, pool, envPtr, declPtr, ()) m2 (fun _ m3 => Q2 (true, 0#32, ()) m3)
        (fun _ _ _ _ => False) := by
      simpa only [cSpec, cCall,
        ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32),
        ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        using hQb (0#32, ()) m2 (hQ3 (0#32, ()) m2 hq3)
    exact cSpec_mono_ce _ _ _ _ _ (fun _ _ _ _ => False) (hUpdF hDen' hUpd0)
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2

private theorem addDecl_quot_fresh_ce {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    (hal : EnvFreshAligned lkenv env) (hqi : lkenv.quotInit = false)
    (hqOk : lkEnvAddQuotPure lkenv = .ok lkenv') :
    env.constants vNameQuot = none ∧ env.constants vNameQuotMk = none ∧
    env.constants vNameQuotLift = none ∧ env.constants vNameQuotInd = none := by
  unfold lkEnvAddQuotPure at hqOk; simp only [hqi, Bool.false_eq_true, ↓reduceIte] at hqOk
  cases hchk : lkQuotCheckEqTypePure lkenv; · simp [hchk] at hqOk
  simp only [hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hqOk
  by_cases hdup : lkenv.contains (lkStrName1 "Quot") || lkenv.contains (lkStrName2 "Quot" "mk") ||
      lkenv.contains (lkStrName2 "Quot" "lift") || lkenv.contains (lkStrName2 "Quot" "ind")
  · simp [hdup] at hqOk
  have hdupF := Bool.eq_false_iff.mpr hdup
  simp only [Bool.or_eq_false_iff, LkEnv.contains, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at hdupF
  exact ⟨by simpa [vNameQuot, lkNameToVName_lkStrName1] using hal _ hdupF.1.1.1,
         by simpa [vNameQuotMk, lkNameToVName_lkStrName2] using hal _ hdupF.1.1.2,
         by simpa [vNameQuotLift, lkNameToVName_lkStrName2] using hal _ hdupF.1.2,
         by simpa [vNameQuotInd, lkNameToVName_lkStrName2] using hal _ hdupF.2⟩

/-- Sub-budget for a 19-rule `defn`: keeps `budSub'.okConst = bud'.okConst` while keeping
`dfNew` out of 13-rule `budSub'.okDefEq` (so `DefEqSubtermOk` holds unconditionally!). -/
@[expose] def budDefn8Sub (budSub : VBudget) (nm : VName) (uvars : Nat) (ty val : VExpr)
    (okVal : List Nat → Prop) : VBudget :=
  { okConst := fun c us => if c = nm then okVal us else budSub.okConst c us
  , okDefEq := fun df us =>
      df ≠ ⟨uvars, .const nm (VLevel.params uvars), val, ty⟩ ∧ budSub.okDefEq df us }

private abbrev stSpecCE (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :=
  cSpec (lkFullLayer3Base Γext Ψ ro) "lk_expr_check_structural" t2 [i32]

private abbrev storeSpecCE (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) :=
  lkEnvStoreConstSpec (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_add_const" t4 [i32])
    (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_set_const" t4 [i32])
    (cSpec (lkFullLayer3Base Γext Ψ ro) "lk_env_update_clean_single" t4 [i32])

private theorem addDeclCastB_defn8 {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {uv : Nat}
    {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hSubLE : budSub.okConst = bud.okConst ∧ ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hFreshV : env.constants nm = none) (hHooks : RespectsStdHooks (.defn nm uv ty' val'))
    (hTyWf : ty'.WF uv 0) (hValWf : val'.WF uv 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValB : ∀ us, us.length = uv → okVal us →
      HasTypeCastB (fun k => k ≤ 8) bud env oc uv (fun i => us.getD i 0) [] val' ty') :
    AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.defn nm uv ty' val')
      (budDefn8Sub budSub nm uv ty' val' okVal) (budDefn8 bud nm uv ty' val' okVal)
      ((env.addConstRaw nm ⟨uv, ty'⟩).addDefEq ⟨uv, .const nm (VLevel.params uv), val', ty'⟩) :=
  .defn hFreshV hHooks hTyWf hValWf hTyUses hValUses
    (by funext c us; simp only [budDefn8Sub, budDefn8, hSubLE.1])
    (fun d us ⟨hne, hok⟩ => by simp only [budDefn8, ite_eq_right hne]; exact hSubLE.2 d us hok)
    (fun c us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun d us hne hok => by dsimp only [budDefn8] at hok; rwa [ite_eq_right hne] at hok)
    (fun _ _ _ ⟨_, hok⟩ => hok)
    (fun us hlen hok => hValB us hlen (hok.elim
      (fun hc => by dsimp only [budDefn8] at hc; rwa [ite_eq_left rfl] at hc)
      (fun hd => by dsimp only [budDefn8] at hd; rwa [ite_eq_left rfl] at hd)))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))

private theorem addDecl_ax_castB {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {av : LkAxiomVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.axDecl av))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.axDecl av))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.axDecl av) m) (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.axDecl av) budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddAxiomSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddAxiomSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨hsafeFlag, hStd3Ax⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddAxiomSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, iu, Riu, hmiu, hCv⟩
  obtain ⟨hiu0, hfh⟩ := hfields v Rv cv Rcv iu Riu hmv hmcv hmiu
  refine ⟨cv, Rcv, hmcv, iu, Riu, hmiu, ?_⟩
  rw [hiu0 hsafeFlag, ite_eq_right (by decide : ¬ (0#8 : BitVec 8).setWidth 32 ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_ce okVal htc hfh hLvlB hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_ce
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', _, htrTy, _, hTyUses, _⟩ := hres1 rfl
  refine addStoreConst_ce_walk hAddF hUpdF hEnv1 hFresh hErr
    (fun lkenv' m2 hDen' hadd hq2 => ?_) h1
  have hFreshV : env.constants (lkNameToVName av.toConstantVal.name) = none := hal _ hFresh
  have hSafe3 := hStd3Ax ty' htrTy
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
      (budAx8 budSub (lkNameToVName av.toConstantVal.name))
      (budAx8 bud (lkNameToVName av.toConstantVal.name))
      (env.addConstRaw (lkNameToVName av.toConstantVal.name)
        ⟨av.toConstantVal.levelParams.length, ty'⟩) := by
    simp only [VDecl.IsStd3Safe] at hSafe3
    rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axPropext hFreshV
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axQuotSound hFreshV
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
    · rw [hnm] at hFreshV ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axClassicalChoice hFreshV
        (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx8, hSubLE.1]) hSubLE.2
        (fun c us hne hok => by dsimp only [budAx8] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx8] at hok; rw [ite_eq_left rfl] at hok; exact hok u List.mem_cons_self)
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  exact hOk _ _ lkenv' _ _ m2 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
    hsafeFlag, hnd, hadd, ty', htrTy, hstepCast⟩ hq2

private theorem addDecl_defn_castB {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {dv : LkDefinitionVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.defnDecl dv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.defnDecl dv))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.defnDecl dv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.defnDecl dv) budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddDefnSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddDefnSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨hsafeFlag, hHooksDf⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddDefnSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec,
    lkScalarU8GetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 ≠ 1#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, hCv⟩
  obtain ⟨hsaf1, hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
  refine ⟨v, Rv, hmv, cv, Rcv, hmcv, val, Rval, hmval, saf, Rsaf, hmsaf, ?_⟩
  rw [hsaf1 hsafeFlag, ite_eq_right (by decide : ¬ (1#8 : BitVec 8).setWidth 32 = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hCv ⊢
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_ce okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_ce
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound cSpec_mono_ce okVal htc hfh hnd htrTy
    hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (hVal0 m1 hEnv1) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_ce _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_ce_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hstepCast := addDeclCastB_defn8 hSubLE (hal _ hFresh) (hHooksDf ty' val')
    hTyWf hValWf hTyUses hValUses hValB
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal])
    (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val', htrVal, Or.inr rfl⟩)
  exact hOk _ _ lkenv' _ _ m3 hDen' ⟨hwf', htr', envFreshAligned_addDefn hal hadd, hle,
    hsafeFlag, hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq3

private theorem addDecl_thm_castB {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {tv : LkTheoremVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.thmDecl tv))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.thmDecl tv) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.thmDecl tv) budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddThmSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddThmSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddThmSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (2#8 : BitVec 8).setWidth 32 ≠ 2#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hops] at hbr1 ⊢
  rcases hbr1 with ⟨ipFn, Rip, hmip, hbr2⟩; refine ⟨ipFn, Rip, hmip, ?_⟩
  by_cases hip : ipFn = 0#64
  · rw [ite_eq_left hip] at hbr2 ⊢; exact hErr 13#32 m (by decide) hbr2
  rw [ite_eq_right hip] at hbr2 ⊢
  rcases hbr2 with ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, hCv⟩
  obtain ⟨hTy0, hVal0, hfh⟩ := hfields v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
  refine ⟨cv, Rcv, hmcv, ty, Rty, hmty, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_ce okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_ce
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, hLcTy, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hTy1 := hTy0 m1 hEnv1
  have hVal1 := hVal0 m1 hEnv1
  dsimp only [lkExpBoolCps, lkTcIsPropSpec, lkCps] at h1 ⊢
  rcases h1 with ⟨pFn, tcP, oeP, RP, hmP, hkP⟩
  obtain ⟨hpFns, rfl⟩ := ops_slot_fn_ctx hfh hEnv1 hmP
  have rflPFn : pFn = addrs.isPropFn := hpFns.2.2.1 rfl; subst rflPFn
  obtain ⟨mRP, mOP, hmPT, hmOP, hFrameP⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hmP)
  refine ⟨addrs.isPropFn, addrs.tcCtx, oeP, Eq mRP, by simpa only [sep_assoc] using hmPT,
    fun mwP hmwP => ?_⟩
  obtain ⟨hmwPR, hmwPO⟩ := hFrameP mwP (by simpa only [sep_assoc] using hmwP)
  obtain ⟨hEnvW, _, hExprW, _, _⟩ := hfh.err_zero_stable hEnv1 hmOP hmwPO
  have hCallP := htc.is_prop_cast hEnvW (hExprW ty tv.toConstantVal.type hTy1) hLcTy htrTy hHasTy
    (hkP mwP (by simpa only [sep_assoc] using hmwPR))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCallP
    fun ⟨rP, ⟨⟩⟩ m2 ⟨⟨eP, ReP, hmeP, hbrP⟩, hSP⟩ => ?_
  refine ⟨eP, ReP, hmeP, ?_⟩
  by_cases heP : eP ≠ 0#32
  · rw [ite_eq_left heP] at hbrP ⊢; exact hErr eP m2 heP hbrP
  rw [ite_eq_right heP] at hbrP ⊢
  have heP0 : eP = 0#32 := Classical.not_not.mp heP; subst heP0
  by_cases hrP : rP = 0#32
  · subst hrP
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
    exact hErr 12#32 m2 (by decide) hbrP
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte] at hbrP ⊢
  obtain ⟨hPropTy, hEnv2, hExpr2Fn⟩ := hSP ⟨ReP, hmeP⟩ hrP
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound (u := .zero) cSpec_mono_ce okVal htc hfh hnd
    htrTy (fun us hl hok => ⟨Nat.zero_le 8, hPropTy us hl hok⟩)
    (fun us hl hok => (hLvlB us hl hok).2) hEnv2
    (hExpr2Fn val tv.value (hExprW val tv.value hVal1)) hbrP
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_ce _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m3 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m3 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv3, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_ce_walk hAddF hUpdF hEnv3 hFresh hErr
    (fun lkenv' m4 hDen' hadd hq4 => ?_) hq2
  have hFreshV : env.constants (lkNameToVName tv.toConstantVal.name) = none := hal _ hFresh
  let nm := lkNameToVName tv.toConstantVal.name
  let uv := tv.toConstantVal.levelParams.length
  let bud' := budThm8 bud nm okVal
  let budSub' := budThm8 budSub nm okVal
  have hstepCast : AddDeclCastB (fun k => k ≤ 8) budSub bud env oc (.thm nm uv ty' val')
      budSub' bud' (env.addConstRaw nm ⟨uv, ty'⟩) :=
    .thm hFreshV (hpol ty' val') hTyWf hValWf hTyUses hValUses
      (by funext c us; simp only [budSub', bud', budThm8, hSubLE.1]) hSubLE.2
      (fun c us hne hok => by dsimp only [bud', budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us hlen hok => by
        dsimp only [bud', budThm8] at hok; rw [ite_eq_left rfl] at hok; exact hValB us hlen hok)
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [nm, uv, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  exact hOk _ _ lkenv' _ _ m4 hDen' ⟨hwf', htr', envFreshAligned_addConstRaw hal hadd, hle,
    hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq4

private theorem addDecl_opaque_castB {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {ov : LkOpaqueVal} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]} {okVal : List Nat → Prop}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.opaqueDecl ov))
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal den addrs (Ψ ro) lkenv envPtr)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.opaqueDecl ov))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.opaqueDecl ov) m)
    (hDen : den.denEnv m envPtr lkenv)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.opaqueDecl ov) budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkLeanAddOpaqueSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLeanAddOpaqueSpec (Ψ ro) (stSpecCE Γext Ψ ro) (storeSpecCE Γext Ψ ro)
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q2' (fun _ _ _ _ => False) := by
  have hSubLE := htr.wf_cast.sub_le
  obtain ⟨hsafeOp, hHooksOp⟩ := hpol; obtain ⟨hns, htag, hfields, hAddF, hUpdF⟩ := hpay
  dsimp only [lkLeanAddOpaqueSpec, lkCps, lkObjTagSpec, lkFieldGetSpec, lkCtorGetSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64 ∨ isTaggedScalar declPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right h0, hns] at hSpec ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
  rcases hSpec with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
  rw [htag hdr Rh hmH] at hbr ⊢
  rw [ite_eq_right (by decide : ¬ (3#8 : BitVec 8).setWidth 32 ≠ 3#32)] at hbr ⊢
  rcases hbr with ⟨v, Rv, hmv, hbr1⟩; refine ⟨v, Rv, hmv, ?_⟩
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hbr1 ⊢
  rcases hbr1 with ⟨cv, Rcv, hmcv, val, Rval, hmval, hCv⟩
  obtain ⟨hVal0, hfh⟩ := hfields v Rv cv Rcv val Rval hmv hmcv hmval
  refine ⟨cv, Rcv, hmcv, val, Rval, hmval, ?_⟩
  dsimp only [lkExpVoidCps, lkCps] at hCv ⊢
  have hCv' := lkLeanCheckConstantValSpec_castB_sound cSpec_mono_ce okVal htc hfh
    (fun us hl hok => (hLvlB us hl hok).1) hDen hCv
  refine lkLeanCheckConstantValSpec_err_ne_zero htc.codeSpec_mono cSpec_mono_ce
    (fun e m' he ⟨hq, _, _⟩ => by simp only [↓reduceIte] at hq ⊢; exact hErr e m' he hq)
    (fun m1 ⟨h1, _, hres1⟩ => ?_) hCv'
  simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
  obtain ⟨hFresh, hnd, _, hEnv1, ty', u, htrTy, hTyWf, hTyUses, hHasTy⟩ := hres1 rfl
  have hVal' := lkLeanCheckValHasTypeSpec_castB_sound cSpec_mono_ce okVal htc hfh hnd htrTy
    hHasTy (fun us hl hok => (hLvlB us hl hok).2) hEnv1 (hVal0 m1 hEnv1) h1
  refine lkLeanCheckValHasTypeSpec_mono_cic htc.codeSpec_mono cSpec_mono_ce _ _ _ _ _ _ hVal' ?_
  rintro ⟨ok2, e2, ⟨⟩⟩ m2 ⟨hq2, he2, hres2⟩
  cases ok2
  · simp only [↓reduceIte] at hq2 ⊢; exact hErr e2 m2 (he2 rfl) hq2
  simp only [Bool.true_eq_false, ↓reduceIte] at hq2 ⊢
  obtain ⟨hEnv2, val', htrVal, hValWf, hValUses, hValB⟩ := hres2 rfl
  refine addStoreConst_ce_walk hAddF hUpdF hEnv2 hFresh hErr
    (fun lkenv' m3 hDen' hadd hq3 => ?_) hq2
  have hstepCast := addDeclCastB_defn8 hSubLE (hal _ hFresh) (hHooksOp ty' val')
    hTyWf hValWf hTyUses hValUses hValB
  have hwf' := WFStd3CastB.decl htr.wf_cast hstepCast
  have hle := hstepCast.le
  have htr' := trEnvCastB_addConst_cic htr hwf' hle hadd hnd htrTy
    (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal])
    (fun _ hc => by cases hc)
  exact hOk _ _ lkenv' _ _ m3 hDen' ⟨hwf', htr', envFreshAligned_addDefn hal hadd, hle,
    hsafeOp, hnd, hadd, ty', val', htrTy, htrVal, hstepCast⟩ hq3

private theorem addDecl_induct_castB {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} (hΨm : CodeSpecMono (Ψ ro)) {den : LkHeapDen} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    {Q2 Q2' : Post [.bool, i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv) (hal : EnvFreshAligned lkenv env)
    (hpol : Std3DeclPolicy env lkenv (.inductDecl lps np tys isU))
    (hpay : AddDeclPayloadCastB budSub Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr opsPtr
      (.inductDecl lps np tys isU) m)
    (hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m')
    (hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc (.inductDecl lps np tys isU)
        budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m')
    (hSpec : lkTcAddInductiveSpec (Ψ ro) (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2
      (fun _ _ _ _ => False)) :
    lkTcAddInductiveSpec (Ψ ro) (rt, opsPtr, pool, envPtr, declPtr, ()) m Q2'
      (fun _ _ _ _ => False) := by
  obtain ⟨_, _, hSlot, hCtx, hErrZ, hIndStage⟩ := hpay
  dsimp only [lkTcAddInductiveSpec] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr 13#32 m (by decide) hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨indFn, Ri, hmi, hbr1⟩; refine ⟨indFn, Ri, hmi, ?_⟩
  by_cases hi0 : indFn = 0#64
  · rw [ite_eq_left hi0] at hbr1 ⊢; exact hErr 13#32 m (by decide) hbr1
  rw [ite_eq_right hi0] at hbr1 ⊢
  have rflInd : indFn = addrs.addIndFn := hSlot indFn Ri hmi; subst rflInd
  rcases hbr1 with ⟨tcCtx, oldE, R1, hm1, hk1⟩
  have rflTc : tcCtx = addrs.tcCtx := hCtx tcCtx oldE R1 hm1; subst rflTc
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame
    (fun _ _ h1 h2 => h1.symm.trans h2) hm1
  refine ⟨addrs.tcCtx, oldE, Eq mR1, hm1T, fun mw hmw => ?_⟩
  obtain ⟨hmwR, hmwO⟩ := hFrame1 mw hmw
  refine hΨm _ _ _ _ _ _ _ (hIndStage (hErrZ mO1 mw oldE hmO1 hmwO) hpol (hk1 mw hmwR)) ?_
  rintro ⟨rc, ⟨⟩⟩ m1 ⟨h1, hres⟩
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at h1 ⊢; exact hErr rc m1 hrc h1
  rw [ite_eq_right hrc] at h1 ⊢
  have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
  rcases h1 with ⟨eb, R2, hm2, hbr2⟩; refine ⟨eb, R2, hm2, ?_⟩
  by_cases heb : eb ≠ 0#32
  · rw [ite_eq_left heb] at hbr2 ⊢; exact hErr eb m1 heb hbr2
  rw [ite_eq_right heb] at hbr2 ⊢
  have heb0 : eb = 0#32 := Classical.not_not.mp heb; subst heb0
  obtain ⟨lkenv', vd, okInd, hDen', hadd, hdom, hwfb, hsh⟩ := hres rfl ⟨R2, hm2⟩
  obtain ⟨hstepCast, htr', hle⟩ := trEnvCastB_addInduct_pres htr hadd hdom rfl hwfb hsh
  exact hOk _ _ lkenv' (vd.addInduct env) _ m1 hDen'
    ⟨htr'.wf_cast, htr', envFreshAligned_addInduct hal hadd, hle, vd, hadd, hstepCast⟩ hbr2

/-- **Headline Compiled Single-Step 19-Rule Theorem (`addDeclStep_castB_sound`, `Sort 0..8`,
`allowNested := false`)**: unwraps `lkAddDeclIndFullEnv_unwrap_add_decl` and executes compiled
**`lk_env_add_decl.body`** inside `600`-fn **`lkAddDeclIndFullMod`** across ALL `7/7` declaration
kinds using LIVE 19-rule `TcSoundOpsBCast`, preserving `WFStd3CastB` + `TrEnvCastB` +
`EnvFreshAligned`! -/
theorem addDeclStep_castB_sound
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {decl : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hstep : AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr
      declPtr opsPtr decl m)
    (hDen : den.denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            den.denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) := by
  obtain ⟨okVal, hLvlB, htc⟩ := hstep.tc_sound_cast
  obtain ⟨Q2, hDecl, hQ2⟩ := lkAddDeclIndFullEnv_unwrap_add_decl hPre
  refine lk_env_add_decl_full_wpRoInd Γext Ψ hΨm ro hcs (lkAddDeclIndFullEnv_enter_add_decl ?_)
  let Q2' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (if ok then 0#32 else err, ()) m' ∧
    ((if ok then 0#32 else err) = 0#32 →
      ∃ budSub' bud' lkenv' env' oc',
        den.denEnv m' envPtr lkenv' ∧
        DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc')
  have hErr : ∀ e m', e ≠ 0#32 → Q2 (false, e, ()) m' → Q2' (false, e, ()) m' :=
    fun e m' he hq => ⟨hQ2 false e m' hq, fun h => absurd h he⟩
  have hOk : ∀ budSub' bud' lkenv' env' oc' m', den.denEnv m' envPtr lkenv' →
      DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc' →
      Q2 (true, 0#32, ()) m' → Q2' (true, 0#32, ()) m' :=
    fun a b c d e m' hD' ho hq => ⟨hQ2 true 0#32 m' hq, fun _ => ⟨a, b, c, d, e, hD', ho⟩⟩
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec, lkCps, lkObjTagSpec] at hDecl ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
  · rw [ite_eq_left h0] at hDecl ⊢; exact hErr 13#32 m (by decide) hDecl
  rw [ite_eq_right h0] at hDecl ⊢
  cases decl with
  | axDecl av =>
    have hpay := hstep.payload_cast; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_17] at hFold ⊢
    obtain ⟨Q3, hAx, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_17_ni _ _)
      (addDecl_ax_castB htr hal hpol htc hLvlB hpay hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hq => hOk a b c d e m' hD' ho (hQb _ _ (hQ3 _ _ hq)))
        hAx), fun _ _ hx => hx⟩
  | defnDecl dv =>
    have hpay := hstep.payload_cast; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_18] at hFold ⊢
    obtain ⟨Q3, hDf, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_18_ni _ _)
      (addDecl_defn_castB htr hal hpol htc hLvlB hpay hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hq => hOk a b c d e m' hD' ho (hQb _ _ (hQ3 _ _ hq)))
        hDf), fun _ _ hx => hx⟩
  | thmDecl tv =>
    have hpay := hstep.payload_cast; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_19] at hFold ⊢
    obtain ⟨Q3, hTh, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_19_ni _ _)
      (addDecl_thm_castB htr hal hpol htc hLvlB hpay hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hq => hOk a b c d e m' hD' ho (hQb _ _ (hQ3 _ _ hq)))
        hTh), fun _ _ hx => hx⟩
  | opaqueDecl ov =>
    have hpay := hstep.payload_cast; rw [hpay.1] at hDecl ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_20] at hFold ⊢
    obtain ⟨Q3, hOp, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _) hFold
    exact ⟨Q2', envFold_bind_at (lkQuotAddDeclCoreSteps_take22_20_ni _ _)
      (addDecl_opaque_castB htr hal hpol htc hLvlB hpay hDen
        (fun e m' he hq => hErr e m' he (hQb _ _ (hQ3 _ _ hq)))
        (fun a b c d e m' hD' ho hq => hOk a b c d e m' hD' ho (hQb _ _ (hQ3 _ _ hq)))
        hOp), fun _ _ hx => hx⟩
  | quotDecl =>
    obtain ⟨rfl, hqf⟩ := hstep.payload_cast
    rw [ite_eq_left (by decide : isTaggedScalar 9#64 = true),
        ite_eq_left (by decide : (lkUnbox 9#64).setWidth 32 = 4#32),
        ite_eq_right (by decide : ¬ (9#64 : BitVec 64) ≠ 9#64)] at hDecl ⊢
    rcases hDecl with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_7] at hFold ⊢
    obtain ⟨Q3, hQt, hQ3⟩ := envFold_extract_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _) hFold
    refine ⟨fun (rc, ()) m' => Q3 (rc, ()) m' ∧
        (rc = 0#32 → ∃ lkenv', den.denEnv m' envPtr lkenv' ∧ lkEnvAddQuotPure lkenv = .ok lkenv'),
      envFold_bind_at (lkQuotAddDeclCoreSteps_take22_7_ni _ _)
        (lkEnvAddQuotSpec_cic_sound hqf hDen hQt), ?_⟩
    rintro ⟨rc, ⟨⟩⟩ m' ⟨hq3, hres⟩
    have hExp := hQb (rc, ()) m' (hQ3 (rc, ()) m' hq3)
    dsimp only [lkCps, lkExpectOkRcSpec] at hExp ⊢
    by_cases hrc : rc ≠ 0#32
    · rw [ite_eq_left hrc] at hExp ⊢; exact hErr rc m' hrc hExp
    rw [ite_eq_right hrc] at hExp ⊢
    have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    obtain ⟨lkenv', hDen', hqOk⟩ := hres rfl
    cases hqi : lkenv.quotInit with
    | true =>
      have hEqLk : lkenv' = lkenv := by simp [lkEnvAddQuotPure, hqi] at hqOk; exact hqOk.symm
      subst lkenv'
      exact hOk budSub bud lkenv env oc m' hDen'
        ⟨htr.wf_cast, htr, hal, Spec.VEnv.le_refl _, Or.inl ⟨hqi, rfl, rfl⟩⟩ hExp
    | false =>
      obtain ⟨_, hAddQ, hstepCast, htr', hle⟩ :=
        lkEnvAddQuotPure_sound_trEnvCastB htr hqi hpol
          (addDecl_quot_fresh_ce hal hqi hqOk) hqOk
      exact hOk (Env.DeclCicBridge.budQuot8 budSub) (Env.DeclCicBridge.budQuot8 bud) lkenv'
        env.addQuot _ m' hDen'
        ⟨htr'.wf_cast, htr', envFreshAligned_addQuot hal hAddQ, hle,
         Or.inr ⟨hqi, hAddQ, hstepCast⟩⟩ hExp
  | mutualDefnDecl vs =>
    obtain ⟨hns, htag, hmut⟩ := hstep.payload_cast
    rw [hns] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [htag hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hbr ⊢
    have hSafeOrEmpty : ∀ vsP R0 hd R1 saf R2, (cell64 (declPtr + 8#64) vsP ⋆ R0) m →
        (vsP = 0#64 ∨ isTaggedScalar vsP = true) ∨
        ((cell64 (vsP + 8#64) hd ⋆ R1) m →
          (cell (t := i8) (hd + 40#64) saf ⋆ R2) m → saf.setWidth 32 = 1#32) := by
      cases vs with
      | nil => intro vsP R0 _ _ _ _ hm0; exact Or.inl (hmut vsP R0 hm0)
      | cons first _ =>
        intro vsP R0 hd R1 saf R2 hm0
        exact Or.inr fun hm1 hm2 => hmut vsP R0 hd R1 saf R2 hm0 hm1 hm2 hpol
    rcases hbr with ⟨Qb, hFold, hQb⟩; rw [lkQuotAddDeclCoreSteps_take22_21] at hFold ⊢
    obtain ⟨Q3, hMt, hQ3⟩ := envFold_extract_at (by simp) hFold
    refine ⟨_, envFold_bind_at (by simp) (lkLeanAddMutualSpec_rejects_safe hSafeOrEmpty hMt), ?_⟩
    rintro ⟨ok, err, ⟨⟩⟩ m' ⟨hq3, rfl, rfl⟩
    exact hErr 13#32 m' (by decide) (hQb _ _ (hQ3 _ _ hq3))
  | inductDecl lps np tys isU =>
    have hpay := hstep.payload_cast
    rw [hpay.1] at hDecl ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hDecl ⊢
    rcases hDecl with ⟨hdr, Rh, hmH, hbr⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    rw [hpay.2.1 hdr Rh hmH] at hbr ⊢
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide)] at hbr ⊢
    exact addDecl_induct_castB (hΨm ro) htr hal hpol hpay hErr hOk hbr

/-- CPS precondition chain for folding a `WFStd3CastB`-preserving declaration sequence from empty
`({}, Spec.VEnv.empty)` via compiled `lk_env_add_decl` (`Sort 0..8`, `allowNested := false`). -/
@[expose] def LkAddDeclSeqPreCastB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (den : LkHeapDen) (addrs : LkTcCallbackAddrs) (rt pool envPtr opsPtr : BitVec 64)
    (stepQ : BitVec 64 → Post [i32]) (Qfinal : Mem 64 → Prop) :
    List (BitVec 64 × LkDecl) → VBudget → VBudget → LkEnv → Spec.VEnv →
    (VName → Nat → Nat → Nat → Nat → Nat → Prop) → Mem 64 → Prop
  | [], _, _, _, _, _, m => Qfinal m
  | (declPtr, decl) :: rest, budSub, bud, lkenv, env, oc, m =>
      Std3DeclPolicy env lkenv decl ∧
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro den addrs env lkenv rt pool envPtr declPtr
        opsPtr decl m ∧
      lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32]
        (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
        (fun (rc, ()) m' =>
          stepQ declPtr (rc, ()) m' ∧
          (rc = 0#32 →
            ∀ budSub' bud' lkenv' env' oc', den.denEnv m' envPtr lkenv' →
              DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc' →
              LkAddDeclSeqPreCastB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
                rest budSub' bud' lkenv' env' oc' m'))
        (fun _ _ _ _ => False)

private abbrev DeclSeqEndCastB (den : LkHeapDen) (envPtr : BitVec 64)
    (Qfinal : Mem 64 → Prop) (mEnd : Mem 64) : Prop :=
  Qfinal mEnd ∧
  ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
    (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
    den.denEnv mEnd envPtr lkenv' ∧ WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
    EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
    (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
      ¬ ∃ p, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] p
        (.const stdFalseName []))

private theorem declSeq_castB_aux
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    (ds : List (BitVec 64 × LkDecl)) :
    ∀ (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv)
      (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (m : Mem 64),
      den.denEnv m envPtr lkenv → TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env → Spec.VEnv.empty.LE env →
      LkAddDeclSeqPreCastB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
        ds budSub bud lkenv env oc m →
      lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
        (DeclSeqEndCastB den envPtr Qfinal) (ds.map Prod.fst) m := by
  induction ds with
  | nil =>
    intro budSub bud lkenv env oc m hDen htr hal hle hQ
    exact ⟨hQ, budSub, bud, lkenv, env, oc, hDen, htr.wf_cast, htr, hal, hle,
      fun hF => wfStd3CastB_consistent_bounded htr.wf_cast hF⟩
  | cons hd rest ih =>
    rcases hd with ⟨declPtr, decl⟩
    intro budSub bud lkenv env oc m hDen htr hal hle ⟨hpol, hstep, hPre⟩
    have hwp := addDeclStep_castB_sound hΨm hcs htr hal hpol hstep hDen hPre
    refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hwp
    rintro ⟨rc, ⟨⟩⟩ m' ⟨⟨hSq, hNext⟩, hOut⟩
    refine ⟨hSq, fun hrc => ?_⟩
    obtain ⟨budSub', bud', lkenv', env', oc', hDen', hout⟩ := hOut hrc
    exact ih budSub' bud' lkenv' env' oc' m' hDen' hout.2.1 hout.2.2.1
      (Spec.VEnv.le_trans hle hout.2.2.2.1) (hNext hrc budSub' bud' lkenv' env' oc' hDen' hout)

/-- **Master Folded 19-Rule Consistency Theorem (`declSeq_castB_consistent_bounded`, `Sort 0..8`,
`allowNested := false`, `0` extra hypotheses beyond `std3`!)**:
starting from empty `({}, Spec.VEnv.empty)` and folding ANY declaration sequence via compiled
`lk_env_add_decl` inside `600`-fn `lkAddDeclIndFullMod` with 19-rule `TcSoundOpsBCast`, whenever
every declaration succeeds (`rc = 0#32`), the final environment satisfies `WFStd3CastB`,
`TrEnvCastB`, and unconditional bounded consistency
`¬ ∃ p, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] p False`! -/
theorem declSeq_castB_consistent_bounded
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {den : LkHeapDen} {addrs : LkTcCallbackAddrs} {rt pool envPtr opsPtr : BitVec 64}
    {stepQ : BitVec 64 → Post [i32]} {Qfinal : Mem 64 → Prop}
    {ds : List (BitVec 64 × LkDecl)} {m0 : Mem 64}
    (hDen0 : den.denEnv m0 envPtr {})
    (hPre : LkAddDeclSeqPreCastB Γext Ψ ro den addrs rt pool envPtr opsPtr stepQ Qfinal
      ds VBudget.empty VBudget.empty {} Spec.VEnv.empty (fun _ _ _ _ _ _ => False) m0) :
    lkAddDeclSeqWpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) rt pool envPtr opsPtr stepQ
      (fun mEnd =>
        Qfinal mEnd ∧
        ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
          (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
          den.denEnv mEnd envPtr lkenv' ∧
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ p, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] p
              (.const stdFalseName [])))
      (ds.map Prod.fst) m0 :=
  declSeq_castB_aux hΨm hcs ds VBudget.empty VBudget.empty {} Spec.VEnv.empty
    (fun _ _ _ _ _ _ => False) m0 hDen0 (trEnvCastB_empty rfl (fun _ _ x => x))
    envFreshAligned_empty (Spec.VEnv.le_refl _) hPre

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 DefEqsSortInvCastB
#assert_std3 isDefEqCastB_sort_inv_both
#assert_std3 isDefEqCastB_sort_inv
#assert_std3 wfStd3CastB_to_cum
#assert_std3 tcEnvMetaCastB_of_wfStd3CastB_exact
#assert_std3 tcCastMeta_of_wfStd3CastB
#assert_std3 tcEnvMetaCastB_of_wfStd3CastB
#assert_std3 tcCastMeta_of_wfStd3B
#assert_std3 TrEnvCastB
#assert_std3 trEnvCastB_empty
#assert_std3 trEnvCastB_addConst_cic
#assert_std3 lkEnvAddQuotPure_sound_trEnvCastB
#assert_std3 trEnvCastB_addInduct_pres
#assert_std3 LkDeclLevelsBound
#assert_std3 TcSoundOpsBCast
#assert_std3 lkLeanCheckConstantValSpec_castB_sound
#assert_std3 lkLeanCheckValHasTypeSpec_castB_sound
#assert_std3 DeclAddOutcomeCastB
#assert_std3 AddDeclPayloadCastB
#assert_std3 AddDeclStepFaithfulCastB
#assert_std3 budDefn8Sub
#assert_std3 addDeclStep_castB_sound
#assert_std3 LkAddDeclSeqPreCastB
#assert_std3 declSeq_castB_consistent_bounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
