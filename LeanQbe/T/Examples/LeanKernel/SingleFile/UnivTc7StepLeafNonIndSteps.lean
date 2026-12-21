/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Arbitrary-File Non-Inductive Per-Kind Preservation
(`SingleFile/UnivTc7StepLeafNonIndSteps`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) per-declaration
headroom-7 preservation combinators advancing BOTH `SfMetaIndState7` AND
`GEnvIndState boundedHierarchy8` alongside `UnivLoopCastB7Base.DeclAddOutcomeCastB7`:

1. **`sfUnivTc7_step_ax`**: canonical `std3` axioms (`propext`, `Quot.sound`, `Classical.choice`),
   unconditionally discharging `AddDeclCastB7`, `SfMetaIndState7`, `NatOpsEnvSoundCastB`,
   `StdLitPreludeOk`, `hNeQuot`, and `hNotIndTy`.
2. **`sfUnivTc7_step_thm`**: arbitrary fresh well-typed theorems (`AddDeclCastB7.thm`).
3. **`sfUnivTc7_step_defn`**: arbitrary fresh well-typed safe definitions (`AddDeclCastB7.defn` via
   `budDefn8Sub`/`budDefn8`, discharging the `InBound7` sub-budget obligation vacuously).
4. **`sfMetaIndState7_step_opaque`** & **`sfUnivTc7_step_opaque`**: arbitrary fresh well-typed safe
   opaque constants (ZERO `lkExprNoLetProj` requirement!).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonIndSteps

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (trExprS_mono_env)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase (DeclOneCtorField)
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase (lkExprNoLetProj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dEval)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv (SingleDefEqAllInvCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "Kraken.Arm64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError s!"UnivTc7StepLeafNonIndSteps must be arch-free, found ISA imports: {arch}"

private theorem quotInit_back_addConst_u {env : Spec.VEnv} {nm : VName} {ci : VConstant}
    (hUses : EnvUsesOnlyDeclared env) (hFresh : env.constants nm = none)
    (hqi' : QuotInitialized (env.addConstRaw nm ci)) :
    QuotInitialized env ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd := by
  have hL : env.defeqs vQuotLiftDefEq := hqi'.2.2.2.2.1
  have hI : env.defeqs vQuotIndDefEq := hqi'.2.2.2.2.2
  have huL := (hUses.2 _ hL).1
  have huI := (hUses.2 _ hI).1
  have hNotNoneL : env.constants vNameQuotLift ≠ none := by
    intro h0; simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, h0] at huL
  have hNotNoneMk : env.constants vNameQuotMk ≠ none := by
    intro h0; simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, h0] at huL
  have hNotNoneI : env.constants vNameQuotInd ≠ none := by
    intro h0; simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst, h0] at huI
  have hneL : vNameQuotLift ≠ nm := fun h => hNotNoneL (h ▸ hFresh)
  have hneMk : vNameQuotMk ≠ nm := fun h => hNotNoneMk (h ▸ hFresh)
  have hneI : vNameQuotInd ≠ nm := fun h => hNotNoneI (h ▸ hFresh)
  have hLiftEq : env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩ := by
    simpa [Spec.VEnv.addConstRaw, hneL] using hqi'.2.2.1
  have hNotNoneQ : env.constants vNameQuot ≠ none := by
    have huQL := hUses.1 vNameQuotLift ⟨2, vQuotLiftType⟩ hLiftEq
    intro h0; simp [vQuotLiftType, VExpr.apps, VExpr.hasConst, h0] at huQL
  have hneQ : vNameQuot ≠ nm := fun h => hNotNoneQ (h ▸ hFresh)
  refine ⟨⟨?_, ?_, hLiftEq, ?_, hL, hI⟩, Ne.symm hneL, Ne.symm hneI⟩
  · simpa [Spec.VEnv.addConstRaw, hneQ] using hqi'.1
  · simpa [Spec.VEnv.addConstRaw, hneMk] using hqi'.2.1
  · simpa [Spec.VEnv.addConstRaw, hneI] using hqi'.2.2.2.1

private theorem addOpaque_pres_trEnv'_u {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {ov : LkOpaqueVal} {ty' val' : VExpr}
    (htr' : TrEnv' lkenv env) (hadd : lkenv.addConst (.opaqueInfo ov) = some lkenv')
    (hnd : ov.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty')
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩)) :
    TrEnv' lkenv'
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩) := by
  let nmV := lkNameToVName ov.toConstantVal.name
  let uvars := ov.toConstantVal.levelParams.length
  let df : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
  let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq df
  obtain ⟨hFresh, hqi, _, _, hPres, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE env' := haddV.le
  have htyIs : ∃ u, env'.HasType uvars [] ty' (.sort u) := by
    cases haddV with | defn _ hTy _ _ _ => exact ⟨_, hTy.mono_env hle⟩
  have hadd' : lkenv' = LkEnv.mk ((ov.toConstantVal.name, .opaqueInfo ov) :: lkenv.constants)
      lkenv.quotInit lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    change (if lkenv.contains ov.toConstantVal.name then none
      else some (LkEnv.mk ((ov.toConstantVal.name, .opaqueInfo ov) :: lkenv.constants)
        lkenv.quotInit lkenv.trustLevel)) = some lkenv' at hadd
    have hcF : lkenv.contains ov.toConstantVal.name = false := by
      unfold LkEnv.contains; rw [show lkenv.find? ov.toConstantVal.name = none from hFresh]; rfl
    rw [hcF] at hadd; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    exact hadd.symm
  refine ⟨.decl htr'.env_wf haddV, ?_, fun hq => by
    have hq0 := htr'.quot_tr (hqi ▸ hq)
    exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
      hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩, ?_⟩
  · intro nm c hf; rw [hadd'] at hf; unfold LkEnv.find? at hf
    by_cases hEq : ov.toConstantVal.name = nm
    · subst hEq; simp at hf; subst hf
      refine ⟨⟨uvars, ty'⟩, ?_, hnd, rfl, trExprS_mono_env hle hPres htrTy, htyIs⟩
      change ((env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq df).constants nmV = some ⟨uvars, ty'⟩
      simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw]
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
    obtain ⟨vc, hvc, hnd0, huv0, htr0, hty0⟩ := htr'.consts_tr nm c hf
    exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPres htr0,
      let ⟨u, hu⟩ := hty0; ⟨u, hu.mono_env hle⟩⟩
  · intro nm dv hfd hs; rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
    by_cases hEq : ov.toConstantVal.name = nm
    · subst hEq; simp at hfd
    simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
    obtain ⟨vc, val0', hvc, htrV, hdeq⟩ := htr'.defns_tr nm dv hfd hs
    exact ⟨vc, val0', hle.1 _ _ hvc, trExprS_mono_env hle hPres htrV, hdeq.mono_env hle⟩

private theorem budDefn8_props_u {budSub bud : VBudget} {env : Spec.VEnv}
    {nmV : VName} {uv : Nat} {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hSubC : budSub.okConst = bud.okConst)
    (hSubD : ∀ df us, budSub.okDefEq df us → bud.okDefEq df us)
    (hUses : EnvUsesOnlyDeclared env) (hFresh : env.constants nmV = none) :
    let dfNew : VDefEq := ⟨uv, .const nmV (VLevel.params uv), val', ty'⟩
    let budSub' := budDefn8Sub budSub nmV uv ty' val' okVal
    let bud' := budDefn8 bud nmV uv ty' val' okVal
    budSub'.okConst = bud'.okConst ∧
    (∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us) ∧
    (∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us) ∧
    ¬ env.defeqs dfNew ∧
    (∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us) ∧
    (∀ c us, c ≠ nmV → bud'.okConst c us → bud.okConst c us) ∧
    (∀ df us, df ≠ dfNew → bud'.okDefEq df us → bud.okDefEq df us) ∧
    (∀ df us, df ≠ dfNew → budSub'.okDefEq df us → budSub.okDefEq df us) ∧
    (∀ us, bud'.okConst nmV us ↔ bud'.okDefEq dfNew us) ∧
    (∀ us, bud'.okConst nmV us ∨ bud'.okDefEq dfNew us → okVal us) := by
  intro dfNew budSub' bud'
  have hDfFresh : ¬ env.defeqs dfNew := fun hd => by
    have hu := (hUses.2 _ hd).1; simp [dfNew, VExpr.hasConst, hFresh] at hu
  refine ⟨by funext c us; simp only [budSub', bud', budDefn8Sub, budDefn8, hSubC],
    fun df us ⟨hne, hok⟩ => by
      dsimp only [bud', budDefn8]; rw [ite_eq_right hne]; exact hSubD _ _ hok,
    fun c us hne hok => by
      have hne' : c ≠ nmV := fun h => hne (h ▸ hFresh)
      dsimp only [bud', budDefn8]; rwa [ite_eq_right hne'],
    hDfFresh,
    fun df us hd hok => by
      have hne : df ≠ dfNew := fun h => hDfFresh (h ▸ hd)
      dsimp only [bud', budDefn8]; rwa [ite_eq_right hne],
    fun c us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok,
    fun df us hne hok => by dsimp only [bud', budDefn8] at hok; rwa [ite_eq_right hne] at hok,
    fun _ _ _ ⟨_, hok⟩ => hok,
    fun us => by simp [bud', budDefn8, dfNew],
    fun us hor => hor.elim
      (fun h => by dsimp only [bud', budDefn8] at h; rwa [ite_eq_left rfl] at h)
      (fun h => by dsimp only [bud', budDefn8] at h; rwa [ite_eq_left rfl] at h)⟩

public section

/-! ## 1. Canonical `std3` Axiom & Theorem Steps (`sfUnivTc7_step_ax`, `sfUnivTc7_step_thm`) -/

/-- **Canonical `std3` Axiom Step (`sfUnivTc7_step_ax`):**
unconditionally discharges `AddDeclCastB7`, `SfMetaIndState7` (including `NatOpsEnvSoundCastB` and
`StdLitPreludeOk`!), `hNeQuot`, and `hNotIndTy` for `propext`, `Quot.sound`, and `Classical.choice`,
consuming ONLY `haddV` and `hTySort` for `gEnvIndState_addAx`! -/
theorem sfUnivTc7_step_ax
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {av : LkAxiomVal} {ty' : VExpr}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env)
    (hadd : lkenv.addConst (.axInfo av) = some lkenv')
    (hSafeFlag : av.isUnsafe = false) (hnd : av.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv av.toConstantVal.levelParams .empty av.toConstantVal.type ty')
    (hFresh : env.constants (lkNameToVName av.toConstantVal.name) = none)
    (hTyWf : ty'.WF av.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hSafe3 : VDecl.IsStd3Safe
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty'))
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName av.toConstantVal.name) av.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName av.toConstantVal.name)
        ⟨av.toConstantVal.levelParams.length, ty'⟩))
    (hTySort : ∀ (us : List Nat), us.length = av.toConstantVal.levelParams.length →
      (∀ u ∈ us, InBound7 u) →
      ∃ u, u.WF av.toConstantVal.levelParams.length ∧ InBound8 (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env av.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u)) :
    let nmV := lkNameToVName av.toConstantVal.name
    let budSub' := budAx7 budSub nmV
    let bud' := budAx7 bud nmV
    let env' := env.addConstRaw nmV ⟨av.toConstantVal.levelParams.length, ty'⟩
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.axDecl av)
      budSub' bud' lkenv' env' oc ∧
    sfUnivTc7ExtraInv budSub' bud' oc lkenv' env' := by
  intro nmV budSub' bud' env'
  have hSubC' : budSub'.okConst = bud'.okConst := by
    funext c us; simp only [budSub', bud', budAx7, budAddConst, hS7.hSubC]
  have hBackC : ∀ c us, c ≠ nmV → bud'.okConst c us → bud.okConst c us := fun c us hne hok => by
    dsimp only [bud', budAx7, budAddConst] at hok; rwa [ite_eq_right hne] at hok
  have hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us :=
    fun c us hne hok => by
      have hne' : c ≠ nmV := fun h => hne (h ▸ hFresh)
      dsimp only [bud', budAx7, budAddConst]; rwa [ite_eq_right hne']
  have hStep7 : AddDeclCastB7 budSub bud env oc
      (.ax nmV av.toConstantVal.levelParams.length ty') budSub' bud' env' := by
    have hFresh' : env.constants nmV = none := hFresh
    simp only [VDecl.IsStd3Safe] at hSafe3
    rcases hSafe3 with ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩ | ⟨hnm, huv, hty⟩
    · change nmV = vNamePropext at hnm
      dsimp only [budSub', bud', env']; rw [hnm] at hFresh' ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axPropext hFresh'
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vPropextType, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx7, budAddConst, hS7.hSubC]) hS7.hSubD
        (fun c us hne hok => by
          dsimp only [budAx7, budAddConst] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
    · change nmV = vNameQuotSound at hnm
      dsimp only [budSub', bud', env']; rw [hnm] at hFresh' ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axQuotSound hFresh'
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (fun h0 => by simp [vQuotSoundType, vQuotRelTy, VExpr.apps, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx7, budAddConst, hS7.hSubC]) hS7.hSubD
        (fun c us hne hok => by
          dsimp only [budAx7, budAddConst] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx7, budAddConst] at hok; rw [ite_eq_left rfl] at hok
          exact hok u List.mem_cons_self)
    · change nmV = vNameClassicalChoice at hnm
      dsimp only [budSub', bud', env']; rw [hnm] at hFresh' ⊢; rw [hty] at hTyUses ⊢; rw [huv]
      exact .axClassicalChoice hFresh'
        (fun h0 => by simp [vClassicalChoiceType, VExpr.hasConst, h0] at hTyUses)
        (by funext c us; simp only [budAx7, budAddConst, hS7.hSubC]) hS7.hSubD
        (fun c us hne hok => by
          dsimp only [budAx7, budAddConst] at hok; rwa [ite_eq_right hne] at hok)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun u hok => by
          dsimp only [budAx7, budAddConst] at hok; rw [ite_eq_left rfl] at hok
          exact hok u List.mem_cons_self)
  have hNeNat : ∀ s : String, nmV ≠ VName.mkStr2 "Nat" s := by
    intro s; simp only [VDecl.IsStd3Safe] at hSafe3
    rcases hSafe3 with ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩
    · change nmV = vNamePropext at hnm; rw [hnm]; exact VName.mkStr1_ne_mkStr2 "propext" "Nat" s
    · change nmV = vNameQuotSound at hnm; rw [hnm]; exact VName.mkStr2_ne_of_fst_ne (by decide)
    · change nmV = vNameClassicalChoice at hnm; rw [hnm]
      exact VName.mkStr2_ne_of_fst_ne (by decide)
  have hle : env.LE env' := Spec.VEnv.le_addConstRaw hFresh
  have hNatOps' : NatOpsEnvSoundCastB InBound8 bud' env' oc := by
    refine natOpsEnvSoundCastB_mono_fresh hS7.hNatOps hle hOldC (fun _ _ _ h => h)
      fun fnm hMatch hne' => ?_
    have hne := vName_ne_natStr2_of_ne nmV hNeNat hMatch
    have hEqC : env'.constants (lkNameToVName fnm) = env.constants (lkNameToVName fnm) := by
      simp [env', Spec.VEnv.addConstRaw, hne]
    exact ⟨hEqC ▸ hne', fun hok' => hBackC _ _ hne hok'⟩
  have hLit' : StdLitPreludeOk bud' env' := by
    refine stdLitPreludeOk_mono_fresh hS7.hLit hle hOldC fun c hc => ?_
    have hne : c ≠ nmV := by
      simp only [VDecl.IsStd3Safe] at hSafe3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hSafe3 with ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩ | ⟨hnm, _, _⟩
      · change nmV = vNamePropext at hnm; rw [hnm]
        rcases hc with rfl | rfl | rfl | rfl | rfl <;>
          first | exact VName.mkStr1_ne_of_ne (by decide) | exact VName.mkStr2_ne_mkStr1 _ _ _
      · change nmV = vNameQuotSound at hnm; rw [hnm]
        rcases hc with rfl | rfl | rfl | rfl | rfl <;>
          first | exact VName.mkStr1_ne_mkStr2 _ _ _ | exact VName.mkStr2_ne_of_fst_ne (by decide)
      · change nmV = vNameClassicalChoice at hnm; rw [hnm]
        rcases hc with rfl | rfl | rfl | rfl | rfl <;>
          first | exact VName.mkStr1_ne_mkStr2 _ _ _ | exact VName.mkStr2_ne_of_fst_ne (by decide)
    simp [env', Spec.VEnv.addConstRaw, hne]
  have hCore' := sfMetaIndCore_step_const hS7.toSfMetaIndCore hadd hnd htrTy
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) hFresh hTyWf hTyUses haddV hSubC' hS7.hSubD hOldC (fun _ _ _ h => h)
    hBackC (fun _ _ h => h) hNatOps' hLit'
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.ax nmV av.toConstantVal.levelParams.length ty')
          I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  have hS7' : SfMetaIndState7 budSub' bud' env' oc lkenv' _ :=
    ⟨hCore', hocEq ▸ .decl hS7.wf7 hStep7⟩
  obtain ⟨hNeQuot, hNotIndTy⟩ := std3Ax_ne_quot_and_notIndTy hSafe3
  have hG' : GEnvIndState boundedHierarchy8 bud' env' :=
    gEnvIndState_addAx hG hFresh hNeQuot hTyWf hTyUses hNotIndTy
      (fun c ci us hc => ⟨fun hok => hBackC c us (fun h => by rw [h, hFresh] at hc; cases hc) hok,
        fun hok => hOldC c us (by simp [hc]) hok⟩)
      (fun _ _ _ => Iff.rfl)
      (fun us hl hok => by
        dsimp only [bud', budAx7, budAddConst] at hok; rw [ite_eq_left rfl] at hok
        exact hTySort us hl hok)
  exact ⟨⟨hS7'.wf7, sfMetaIndState7_to_trEnvCastB7 hS7', envFreshAligned_addConstRaw hal hadd, hle,
      rfl, hSafeFlag, hnd, hadd, ty', htrTy, hStep7⟩,
    ⟨⟨_, hS7'⟩, hG'⟩⟩

/-- **Theorem Step (`sfUnivTc7_step_thm`):**
advances `AddDeclCastB7.thm`, `SfMetaIndState7`, AND `GEnvIndState boundedHierarchy8` directly at
headroom-7 `(budAddConst budSub nm okVal, budAddConst bud nm okVal)`. -/
theorem sfUnivTc7_step_thm
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {tv : LkTheoremVal} {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env)
    (hadd : lkenv.addConst (.thmInfo tv) = some lkenv')
    (hnd : tv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv tv.toConstantVal.levelParams .empty tv.value val')
    (hFresh : env.constants (lkNameToVName tv.toConstantVal.name) = none)
    (hHooks : RespectsStdHooks
      (.thm (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty' val'))
    (hTyWf : ty'.WF tv.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF tv.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValCast : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (haddV : Spec.VEnv.AddDecl env
      (.ax (lkNameToVName tv.toConstantVal.name) tv.toConstantVal.levelParams.length ty')
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩))
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName tv.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hValTyB : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env tv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hTySort : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      ∃ u, u.WF tv.toConstantVal.levelParams.length ∧ InBound8 (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env tv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u))
    (hNatOps' : NatOpsEnvSoundCastB InBound8
      (budAddConst bud (lkNameToVName tv.toConstantVal.name) okVal)
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩) oc)
    (hLit' : StdLitPreludeOk (budAddConst bud (lkNameToVName tv.toConstantVal.name) okVal)
      (env.addConstRaw (lkNameToVName tv.toConstantVal.name)
        ⟨tv.toConstantVal.levelParams.length, ty'⟩)) :
    let nmV := lkNameToVName tv.toConstantVal.name
    let budSub' := budAddConst budSub nmV okVal
    let bud' := budAddConst bud nmV okVal
    let env' := env.addConstRaw nmV ⟨tv.toConstantVal.levelParams.length, ty'⟩
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.thmDecl tv)
      budSub' bud' lkenv' env' oc ∧
    sfUnivTc7ExtraInv budSub' bud' oc lkenv' env' := by
  intro nmV budSub' bud' env'
  have hSubC' : budSub'.okConst = bud'.okConst := by
    funext c us; simp only [budSub', bud', budAddConst, hS7.hSubC]
  have hBackC : ∀ c us, c ≠ nmV → bud'.okConst c us → bud.okConst c us := fun c us hne hok => by
    dsimp only [bud', budAddConst] at hok; rwa [ite_eq_right hne] at hok
  have hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us :=
    fun c us hne hok => by
      have hne' : c ≠ nmV := fun h => hne (h ▸ hFresh)
      dsimp only [bud', budAddConst]; rwa [ite_eq_right hne']
  have hStep7 : AddDeclCastB7 budSub bud env oc
      (.thm nmV tv.toConstantVal.levelParams.length ty' val') budSub' bud' env' :=
    .thm hFresh hHooks hTyWf hValWf hTyUses hValUses hSubC' hS7.hSubD hBackC
      (fun _ _ h => h) (fun _ _ h => h)
      (fun us hl hok => by
        dsimp only [bud', budAddConst] at hok; rw [ite_eq_left rfl] at hok
        exact hValCast us hl hok)
  have hCore' := sfMetaIndCore_step_const hS7.toSfMetaIndCore hadd hnd htrTy
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) hFresh hTyWf hTyUses haddV hSubC' hS7.hSubD hOldC (fun _ _ _ h => h)
    hBackC (fun _ _ h => h) hNatOps' hLit'
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.thm nmV tv.toConstantVal.levelParams.length ty' val')
          I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  have hS7' : SfMetaIndState7 budSub' bud' env' oc lkenv' _ :=
    ⟨hCore', hocEq ▸ .decl hS7.wf7 hStep7⟩
  have hNeQuot : nmV ≠ vNameQuot :=
    respectsStdHooks_ne_quot hHooks (by simp [declDeclaredNames, nmV]) (by intro h; cases h)
  have hG' : GEnvIndState boundedHierarchy8 bud' env' :=
    gEnvIndState_addThm hG hFresh hNeQuot hTyWf hValWf hTyUses hValUses hNotIndTy
      (fun c ci us hc => ⟨fun hok => hBackC c us (fun h => by rw [h, hFresh] at hc; cases hc) hok,
        fun hok => hOldC c us (by simp [hc]) hok⟩)
      (fun _ _ _ => Iff.rfl)
      (fun us hl hok => by
        dsimp only [bud', budAddConst] at hok; rw [ite_eq_left rfl] at hok
        exact hValTyB us hl hok)
      (fun us hl hok => by
        dsimp only [bud', budAddConst] at hok; rw [ite_eq_left rfl] at hok
        exact hTySort us hl hok)
  exact ⟨⟨hS7'.wf7, sfMetaIndState7_to_trEnvCastB7 hS7', envFreshAligned_addConstRaw hal hadd,
      Spec.VEnv.le_addConstRaw hFresh, rfl, hnd, hadd, ty', val', htrTy, htrVal, hStep7⟩,
    ⟨⟨_, hS7'⟩, hG'⟩⟩

/-! ## 2. Safe Definition & Opaque Steps (`sfUnivTc7_step_defn`, `sfMetaIndState7_step_opaque`,
`sfUnivTc7_step_opaque`) -/

/-- **Safe Definition Step (`sfUnivTc7_step_defn`):**
advances `AddDeclCastB7.defn` (via `budDefn8Sub`/`budDefn8`, discharging the `InBound7` sub-budget
clause vacuously!), `SfMetaIndState7`, AND `GEnvIndState boundedHierarchy8` directly at
headroom-7. -/
theorem sfUnivTc7_step_defn
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {dv : LkDefinitionVal} {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env)
    (hadd : lkenv.addConst (.defnInfo dv) = some lkenv')
    (hSafe : dv.safety = .safeDef) (hnoLP : lkExprNoLetProj dv.value)
    (hnd : dv.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv dv.toConstantVal.levelParams .empty dv.value val')
    (hFresh : env.constants (lkNameToVName dv.toConstantVal.name) = none)
    (hHooks : RespectsStdHooks
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val'))
    (hTyWf : ty'.WF dv.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF dv.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValCast : ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩))
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName dv.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hValTyB : ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env dv.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hTySort : ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      ∃ u, u.WF dv.toConstantVal.levelParams.length ∧ InBound8 (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env dv.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u))
    (hRhsSyn : DefnRhsSynOk InBound8 bud env dv.toConstantVal.levelParams.length okVal val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8
      (budDefn8 bud (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk
      (budDefn8 bud (lkNameToVName dv.toConstantVal.name) dv.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName dv.toConstantVal.name)
          ⟨dv.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨dv.toConstantVal.levelParams.length,
          .const (lkNameToVName dv.toConstantVal.name)
            (VLevel.params dv.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName dv.toConstantVal.name
    let uv := dv.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uv, .const nmV (VLevel.params uv), val', ty'⟩
    let budSub' := budDefn8Sub budSub nmV uv ty' val' okVal
    let bud' := budDefn8 bud nmV uv ty' val' okVal
    let env' := (env.addConstRaw nmV ⟨uv, ty'⟩).addDefEq dfNew
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.defnDecl dv)
      budSub' bud' lkenv' env' oc ∧
    sfUnivTc7ExtraInv budSub' bud' oc lkenv' env' := by
  intro nmV uv dfNew budSub' bud' env'
  obtain ⟨hSubC', hSubD', hOldC, hDfFresh, hOldD, hBackC, hBackD, hBackDSub, hSyncNew, hValOr⟩ :=
    budDefn8_props_u (okVal := okVal) (uv := uv) (ty' := ty') (val' := val')
      hS7.hSubC hS7.hSubD hG.uses_only hFresh
  have hStep7 : AddDeclCastB7 budSub bud env oc (.defn nmV uv ty' val') budSub' bud' env' :=
    .defn hFresh hHooks hTyWf hValWf hTyUses hValUses hSubC' hSubD' hBackC hBackD hBackDSub
      (fun us hl hor => hValCast us hl (hValOr us hor))
      (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))
  have hS7' := sfMetaIndState7_step_defn hS7 hadd hSafe hnoLP hnd htrTy htrVal hFresh hHooks
    hTyWf hValWf hTyUses hValUses haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hBackDSub hSyncNew
    (fun us hl hor => hValCast us hl (hValOr us hor))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl)) hNatOps' hLit'
  have hNeQuot : nmV ≠ vNameQuot :=
    respectsStdHooks_ne_quot hHooks (by simp [declDeclaredNames, nmV]) (by intro h; cases h)
  have hRhsSyn' : DefnRhsSynOk InBound8 bud env uv (fun us => bud'.okDefEq dfNew us) val' ty' :=
    ⟨hRhsSyn.1, hRhsSyn.2.1, hRhsSyn.2.2.1, fun us hl hok =>
      hRhsSyn.2.2.2 us hl (hValOr us (Or.inr hok))⟩
  have hG' : GEnvIndState boundedHierarchy8 bud' env' :=
    gEnvIndState_addDefn hG hFresh hNeQuot hTyWf hValWf hTyUses hValUses hNotIndTy
      (fun c ci us hc => ⟨fun hok => hBackC c us (fun h => by rw [h, hFresh] at hc; cases hc) hok,
        fun hok => hOldC c us (by simp [hc]) hok⟩)
      (fun df us hd => ⟨fun hok => hBackD df us (fun h => hDfFresh (h ▸ hd)) hok,
        fun hok => hOldD df us hd hok⟩)
      (fun us _ hok => (hSyncNew us).mp hok)
      (fun us hl hor => hValTyB us hl (hValOr us hor))
      (fun us hl hor => hTySort us hl (hValOr us hor))
      hRhsSyn'
  exact ⟨⟨hS7'.wf7, sfMetaIndState7_to_trEnvCastB7 hS7', envFreshAligned_addDefn hal hadd,
      hStep7.le, rfl, hSafe, hnd, hadd, ty', val', htrTy, htrVal, hStep7⟩,
    ⟨⟨_, hS7'⟩, hG'⟩⟩

/-- **Regime-A (`SfMetaIndState7`) `opaque` Step (`sfMetaIndState7_step_opaque`):**
preserves `SfMetaIndState7` across `lkenv.addConst (.opaqueInfo ov)` with the delta-extended
`Spec.VEnv` matching `DeclAddOutcomeCastB7`'s `.opaqueDecl` clause (ZERO `lkExprNoLetProj`
requirement since `.opaqueInfo` is not a `.defnInfo`!). -/
theorem sfMetaIndState7_step_opaque
    {budSub bud budSub' bud' : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv lkenv' : LkEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val} {ov : LkOpaqueVal} {ty' val' : VExpr}
    (S : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hadd : lkenv.addConst (.opaqueInfo ov) = some lkenv')
    (hnd : ov.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty')
    (hfresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hstd : RespectsStdHooks (.defn (lkNameToVName ov.toConstantVal.name)
      ov.toConstantVal.levelParams.length ty' val'))
    (htwf : ty'.WF ov.toConstantVal.levelParams.length 0)
    (hvwf : val'.WF ov.toConstantVal.levelParams.length 0)
    (htyU : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hvalU : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩))
    (hSubC' : budSub'.okConst = bud'.okConst)
    (hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us)
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hBackC : ∀ c us, c ≠ lkNameToVName ov.toConstantVal.name →
      bud'.okConst c us → bud.okConst c us)
    (hBackD : ∀ df us,
      df ≠ ⟨ov.toConstantVal.levelParams.length,
        .const (lkNameToVName ov.toConstantVal.name)
          (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩ →
      bud'.okDefEq df us → bud.okDefEq df us)
    (hBackDSub : ∀ df us,
      df ≠ ⟨ov.toConstantVal.levelParams.length,
        .const (lkNameToVName ov.toConstantVal.name)
          (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩ →
      budSub'.okDefEq df us → budSub.okDefEq df us)
    (hSyncNew : ∀ us,
      bud'.okConst (lkNameToVName ov.toConstantVal.name) us ↔
      bud'.okDefEq ⟨ov.toConstantVal.levelParams.length,
        .const (lkNameToVName ov.toConstantVal.name)
          (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩ us)
    (hvalTy : ∀ us, us.length = ov.toConstantVal.levelParams.length →
      (bud'.okConst (lkNameToVName ov.toConstantVal.name) us ∨
        bud'.okDefEq ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩ us) →
      HasTypeCastB InBound8 bud env oc ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hvalSub : ∀ us, us.length = ov.toConstantVal.levelParams.length →
      budSub'.okDefEq ⟨ov.toConstantVal.levelParams.length,
        .const (lkNameToVName ov.toConstantVal.name)
          (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩ us →
      HasTypeB InBound7 budSub env ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8 bud'
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk bud'
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName ov.toConstantVal.name
    let uvars := ov.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uvars, .const nmV (VLevel.params uvars), val', ty'⟩
    let env' := (env.addConstRaw nmV ⟨uvars, ty'⟩).addDefEq dfNew
    let Msem' := fun c us =>
      if c = nmV then dEval boundedHierarchy8 Msem (fun i => us.getD i 0) [] val' else Msem c us
    SfMetaIndState7 budSub' bud' env' oc lkenv' Msem' := by
  intro nmV uvars dfNew env' Msem'
  obtain ⟨hFreshLk, hqiLk, _, _, hPresLk, _⟩ := lkEnv_addConst_props hadd
  have hle : env.LE env' := haddV.le
  have hadd' : lkenv' = LkEnv.mk ((ov.toConstantVal.name, .opaqueInfo ov) :: lkenv.constants)
      lkenv.quotInit lkenv.trustLevel := by
    unfold LkEnv.addConst at hadd
    change (if lkenv.contains ov.toConstantVal.name then none
      else some (LkEnv.mk ((ov.toConstantVal.name, .opaqueInfo ov) :: lkenv.constants)
        lkenv.quotInit lkenv.trustLevel)) = some lkenv' at hadd
    have hcF : lkenv.contains ov.toConstantVal.name = false := by
      unfold LkEnv.contains; rw [show lkenv.find? ov.toConstantVal.name = none from hFreshLk]; rfl
    rw [hcF] at hadd; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hadd
    exact hadd.symm
  have hBackCOld : ∀ c us, env.constants c ≠ none → bud'.okConst c us → bud.okConst c us :=
    fun c us hne hok => hBackC c us (fun h => hne (h ▸ hfresh)) hok
  have hVal13 : env.HasType uvars [] val' ty' := by
    cases haddV with | defn _ _ hv _ _ => exact hv
  have hNoNewInd : ∀ nm iv, lkenv'.find? nm = some (.inductInfo iv) →
      lkenv.find? nm = some (.inductInfo iv) := fun nm iv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ov.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewCtor : ∀ nm cv, lkenv'.find? nm = some (.ctorInfo cv) →
      lkenv.find? nm = some (.ctorInfo cv) := fun nm cv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ov.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hNoNewRec : ∀ nm rv, lkenv'.find? nm = some (.recInfo rv) →
      lkenv.find? nm = some (.recInfo rv) := fun nm rv hf => by
    rw [hadd'] at hf; unfold LkEnv.find? at hf ⊢
    by_cases hEq : ov.toConstantVal.name = nm
    · subst hEq; simp at hf
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact hf
  have hParamsEval : ∀ (us : List Nat), us.length = uvars →
      (VLevel.params uvars).map (VLevel.eval (fun i => us.getD i 0)) = us := fun us hl => by
    apply List.ext_getElem (by simp [VLevel.params, hl])
    intro i _ hi2; simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]
  have hInv : ∀ df us, env'.defeqs df → us.length = df.uvars → bud'.okDefEq df us →
      SingleDefEqAllInvCastB InBound8 bud' env' oc df us := fun df us hd hl hok => by
    rcases hd with hdOld | rfl
    · change env.defeqs df at hdOld
      have hne : df ≠ dfNew := fun h => by
        subst h; have hu := (S.hUses.2 _ hdOld).1
        simp [dfNew, nmV, VExpr.hasConst, hfresh] at hu
      exact defEqs_inv_lift_old_st hle hOldC hOldD (fun h => h) S.hPi S.hApp S.hConst S.hSort
        S.hLam hdOld hl (hBackD df us hne hok)
    · have hvT : HasTypeCastB InBound8 bud env oc uvars (fun i => us.getD i 0) [] val' ty' :=
        hvalTy us hl (Or.inr hok)
      have hLift : ∀ {Γ e1 T}, HasTypeCastB InBound8 bud env oc uvars (fun i => us.getD i 0)
          Γ e1 T → HasTypeCastB InBound8 bud' env' oc uvars (fun i => us.getD i 0) Γ e1 T :=
        fun h => isDefEqCastB_mono_env hle hOldC hOldD (fun x => x) h
      refine ⟨⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A B h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨uA, uB, b1, b2, hA, hB⟩ :=
            (isDefEqCastB_pi_inv_both S.hCl S.hPi S.hCur hvT).1 A B rfl
          exact ⟨uA, uB, b1, b2, hLift hA, hLift hB⟩⟩,
        ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun f a h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨A, B, hf, ha⟩ := isDefEqCastB_app_inv S.hCl S.hApp S.hCur hvT
          exact ⟨A, B, hLift hf, hLift ha⟩⟩,
        ⟨fun c ls h => by
          dsimp only [dfNew] at h; injection h with hc hls; subst hc; subst hls
          exact ⟨⟨uvars, ty'⟩, by simp [env', nmV, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            by simp [VLevel.params], by rw [hParamsEval us hl]; exact (hSyncNew us).mpr hok⟩,
         fun c ls h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨ci, hci, hlen, hokC⟩ := isDefEqCastB_const_inv S.hConst hvT
          exact ⟨ci, hle.1 _ _ hci, hlen, hOldC _ _ (by simp [hci]) hokC⟩⟩,
        ⟨fun _ h => (by dsimp only [dfNew] at h; cases h), fun l h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          exact isDefEqCastB_sort_inv S.hSort hvT⟩,
        ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A b h => by
          dsimp only [dfNew] at h; rw [h] at hvT
          obtain ⟨uA, B, b1, hA, hB⟩ := isDefEqCastB_lam_inv S.hCl S.hLam S.hCur hvT
          exact ⟨uA, B, b1, hLift hA, hLift hB⟩⟩⟩
  have hNeQ : dfNew ≠ vQuotLiftDefEq ∧ dfNew ≠ vQuotIndDefEq :=
    ⟨fun h => (by injection h with _ hL; cases hL),
     fun h => (by injection h with _ hL; cases hL)⟩
  have hCl' : env'.Closed :=
    Spec.VEnv.closed_addDefEq (df := dfNew) (Spec.VEnv.closed_addConstRaw S.hCl htwf)
      ⟨fun l hl => by
          simp only [VLevel.params, List.mem_map, List.mem_range] at hl
          obtain ⟨i, hi, rfl⟩ := hl; exact hi, trivial⟩ hvwf htwf
  have hUses' : EnvUsesOnlyDeclared env' := by
    have hMono : ∀ (e : VExpr), e.hasConst (fun n => (env.constants n).isNone) = false →
        e.hasConst (fun n => ((env.addConstRaw nmV ⟨uvars, ty'⟩).constants n).isNone) = false := by
      intro e
      induction e with
      | bvar _ | sort _ => intro _; rfl
      | const c _ =>
        intro h; simp only [VExpr.hasConst] at h ⊢
        by_cases hEq : c = nmV
        · subst hEq; simp [Spec.VEnv.addConstRaw]
        · simpa [Spec.VEnv.addConstRaw, hEq] using h
      | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
        intro h; simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
        exact ⟨ih1 h.1, ih2 h.2⟩
    have h1 : EnvUsesOnlyDeclared (env.addConstRaw nmV ⟨uvars, ty'⟩) := by
      refine ⟨fun c ci hc => ?_, fun df hd => ?_⟩
      · dsimp only [Spec.VEnv.addConstRaw] at hc
        by_cases hEq : c = nmV
        · subst hEq; simp at hc; subst hc; exact hMono ty' htyU
        · simp only [hEq, ↓reduceIte] at hc; exact hMono _ (S.hUses.1 c ci hc)
      · have hu := S.hUses.2 df hd
        exact ⟨hMono _ hu.1, hMono _ hu.2.1, hMono _ hu.2.2⟩
    refine ⟨h1.1, fun df hd => ?_⟩
    rcases hd with hdOld | rfl
    · exact h1.2 df hdOld
    · exact ⟨by simp [dfNew, env', VExpr.hasConst, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
        hMono val' hvalU, hMono ty' htyU⟩
  have hCore' : SfMetaIndCore InBound8 boundedHierarchy8 budSub' bud' env' oc lkenv' Msem' :=
    { hIB := S.hIB, hSubC := hSubC', hSubD := hSubD', hCl := hCl', hUses := hUses'
    , hCur := S.hCur
    , h1cDecl := fun hoc =>
        let ⟨h1, h2⟩ := S.h1cDecl hoc
        ⟨(by cases hc : env.constants _ with
          | none => exact False.elim (h1 hc) | some c0 => rw [hle.1 _ c0 hc]; simp),
         (by cases hc : env.constants _ with
          | none => exact False.elim (h2 hc) | some c0 => rw [hle.1 _ c0 hc]; simp)⟩
    , hConstsTr := fun nm c hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : ov.toConstantVal.name = nm
        · subst hEq; simp at hf; subst hf
          exact ⟨⟨uvars, ty'⟩, by simp [env', nmV, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
            hnd, rfl, trExprS_mono_env hle hPresLk htrTy⟩
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf
        obtain ⟨vc, hvc, hnd0, huv0, htr0⟩ := S.hConstsTr nm c hf
        exact ⟨vc, hle.1 _ _ hvc, hnd0, huv0, trExprS_mono_env hle hPresLk htr0⟩
    , hQuotTr := fun hq => by
        have hq0 := S.hQuotTr (hqiLk ▸ hq)
        exact ⟨hle.1 _ _ hq0.1, hle.1 _ _ hq0.2.1, hle.1 _ _ hq0.2.2.1, hle.1 _ _ hq0.2.2.2.1,
          hle.2 _ hq0.2.2.2.2.1, hle.2 _ hq0.2.2.2.2.2⟩
    , hDefnsTr := fun nm dv0 hfd hs => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : ov.toConstantVal.name = nm
        · subst hEq; simp at hfd
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd
        obtain ⟨vc, val0', hvc, htrV, hdf0⟩ := S.hDefnsTr nm dv0 hfd hs
        exact ⟨vc, val0', hle.1 _ _ hvc, trExprS_mono_env hle hPresLk htrV, hle.2 _ hdf0⟩
    , hTrEnv' := addOpaque_pres_trEnv'_u S.hTrEnv' hadd hnd htrTy haddV
    , hPi := fun df us hd hl hok => (hInv df us hd hl hok).1
    , hApp := fun df us hd hl hok => (hInv df us hd hl hok).2.1
    , hConst := fun df us hd hl hok => (hInv df us hd hl hok).2.2.1
    , hSort := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.1
    , hLam := fun df us hd hl hok => (hInv df us hd hl hok).2.2.2.2
    , hLam13 := fun df hd => by
        rcases hd with hdOld | rfl
        · obtain ⟨hL, hR⟩ := S.hLam13 df hdOld
          exact ⟨fun A b h => let ⟨B, hB⟩ := hL A b h; ⟨B, hB.mono_env hle⟩,
                 fun A b h => let ⟨B, hB⟩ := hR A b h; ⟨B, hB.mono_env hle⟩⟩
        · exact ⟨fun _ _ h => (by dsimp only [dfNew] at h; cases h), fun A b h => by
            dsimp only [dfNew] at h; rw [h] at hVal13
            obtain ⟨B, hB⟩ := isDefEq13_lam_inv S.hCl S.hLam13 hVal13
            exact ⟨B, hB.mono_env hle⟩⟩
    , hDefnBud := fun nm0 uv0 val0 ty0 us hd hok => by
        rcases hd with hdOld | hEqDf
        · have hne : nm0 ≠ nmV := fun h => by
            subst h; have hu := (S.hUses.2 _ hdOld).1; simp [nmV, VExpr.hasConst, hfresh] at hu
          exact hOldD _ _ hdOld (S.hDefnBud nm0 uv0 val0 ty0 us hdOld (hBackC nm0 us hne hok))
        · have hNmEq : nm0 = nmV := by
            have h1 := congrArg VDefEq.lhs hEqDf; injection h1 with hnm _
          subst hNmEq; rw [hEqDf]; exact (hSyncNew us).mp hok
    , hQSync := fun hqi' => by
        have hLold : env.defeqs vQuotLiftDefEq :=
          hqi'.2.2.2.2.1.elim id (False.elim ∘ hNeQ.1 ∘ Eq.symm)
        have hIold : env.defeqs vQuotIndDefEq :=
          hqi'.2.2.2.2.2.elim id (False.elim ∘ hNeQ.2 ∘ Eq.symm)
        obtain ⟨hqi0, hneL, hneI⟩ := quotInit_back_addConst_u S.hUses hfresh
          ⟨hqi'.1, hqi'.2.1, hqi'.2.2.1, hqi'.2.2.2.1, hLold, hIold⟩
        obtain ⟨hL0, hI0⟩ := S.hQSync hqi0
        exact ⟨fun u w h => hOldD _ _ hLold (hL0 u w (hBackC _ _ (Ne.symm hneL) h)),
               fun u h => hOldD _ _ hIold (hI0 u (hBackC _ _ (Ne.symm hneI) h))⟩
    , hEtaBud := fun decl it df us hts heta hdf' hokC' => by
        rcases hdf' with hdOld | rfl
        · exact budEtaSynced_mono_noNewDefEq_st hOldD hBackCOld (fun _ h => h) S.hUses S.hEtaBud
            decl it df us hts heta hdOld hokC'
        · exfalso; unfold VInductDecl.structEtaDefEq? at heta
          cases hnr : (decl.isNonRecStruct && decl.largeElim) with
          | false => simp [hnr] at heta
          | true =>
            simp only [hnr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hts] at heta
            match hcs : it.ctors with
            | [c] =>
              rw [hcs] at heta; injection heta with heq
              have h1 := congrArg VDefEq.lhs heq
              cases hp : decl.params with
              | nil => simp [hp, VExpr.lams, dfNew] at h1
              | cons _ _ => simp [hp, VExpr.lams, dfNew] at h1
            | [] | _ :: _ :: _ => rw [hcs] at heta; simp at heta
    , hNatOps := hNatOps'
    , hRecWf := lkEnvRecWfStrong_mono_noNewInd hle hPresLk hOldC hOldD hBackCOld
        hNoNewInd hNoNewCtor hNoNewRec S.hRecWf
    , hOneCtorNM := oneCtorNonMutNonRec_mono_noNewInd hle hNoNewInd hNoNewCtor
        (fun nm iv hf => by
          obtain ⟨decl, d, hd, _, hnm, _, _, _, _, _, _, _, _, _, hR, _, _⟩ :=
            S.hRecWf.induct_corr hf
          rw [hnm, hR]; simp) S.hOneCtorNM
    , hLit := hLit'
    , hSafe := fun nm dv0 hfd => by
        rw [hadd'] at hfd; unfold LkEnv.findDefn? LkEnv.find? at hfd
        by_cases hEq : ov.toConstantVal.name = nm
        · subst hEq; simp at hfd
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hfd; exact S.hSafe nm dv0 hfd
    , hNoLP := fun nm dv0 hf => by
        rw [hadd'] at hf; unfold LkEnv.find? at hf
        by_cases hEq : ov.toConstantVal.name = nm
        · subst hEq; simp at hf
        simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hEq] at hf; exact S.hNoLP nm dv0 hf
    , hDModel := dEnvModel_addDefn_oc boundedHierarchy8 S.hCl S.hUses S.hDModel S.hD1c hfresh htyU
        hvalU hBackC hBackD hvalTy
    , hD1c := by
        refine dOneCtorProjSem_mono_M boundedHierarchy8 S.hD1c (fun {I1 _ _ _ _ _} hoc => ?_)
        obtain ⟨h1, h2⟩ := S.h1cDecl hoc
        have hne1 : I1 ≠ nmV := fun h => h1 (by rw [h]; exact hfresh)
        have hne2 : I1.mkRec ≠ nmV := fun h => h2 (by rw [h]; exact hfresh)
        exact ⟨fun _ => by simp only [Msem', hne1, ↓reduceIte],
               fun _ => by simp only [Msem', hne2, ↓reduceIte]⟩ }
  have hstep7 : AddDeclCastB7 budSub bud env oc (.defn nmV uvars ty' val') budSub' bud' env' :=
    .defn hfresh hstd htwf hvwf htyU hvalU hSubC' hSubD' hBackC hBackD hBackDSub hvalTy hvalSub
  have hocEq : (fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn nmV uvars ty' val') I np ni nf nrecs curIdx) = oc := by
    funext I np ni nf nrecs curIdx; simp [DeclOneCtorField]
  exact ⟨hCore', hocEq ▸ .decl S.wf7 hstep7⟩

/-- **Safe Opaque Step (`sfUnivTc7_step_opaque`):**
advances `AddDeclCastB7.defn` (matching `DeclAddOutcomeCastB7`'s `.opaqueDecl` clause),
`SfMetaIndState7` (via `sfMetaIndState7_step_opaque`, ZERO `lkExprNoLetProj` needed!), AND
`GEnvIndState boundedHierarchy8` directly at headroom-7 `(budDefn8Sub, budDefn8)`. -/
theorem sfUnivTc7_step_opaque
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    {ov : LkOpaqueVal} {ty' val' : VExpr} {okVal : List Nat → Prop}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env)
    (hadd : lkenv.addConst (.opaqueInfo ov) = some lkenv')
    (hSafeOp : ov.isUnsafe = false) (hnd : ov.toConstantVal.levelParams.Nodup)
    (htrTy : TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.toConstantVal.type ty')
    (htrVal : TrExprS env lkenv ov.toConstantVal.levelParams .empty ov.value val')
    (hFresh : env.constants (lkNameToVName ov.toConstantVal.name) = none)
    (hHooks : RespectsStdHooks
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val'))
    (hTyWf : ty'.WF ov.toConstantVal.levelParams.length 0)
    (hValWf : val'.WF ov.toConstantVal.levelParams.length 0)
    (hTyUses : ty'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValUses : val'.hasConst (fun n => (env.constants n).isNone) = false)
    (hValCast : ∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      HasTypeCastB InBound8 bud env oc ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (haddV : Spec.VEnv.AddDecl env
      (.defn (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length ty' val')
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩))
    (hNotIndTy : ∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = lkNameToVName ov.toConstantVal.name →
      ty' ≠ decl.indTypeExpr (decl.types[d]'hd))
    (hValTyB : ∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      HasTypeB InBound8 bud env ov.toConstantVal.levelParams.length
        (fun i => us.getD i 0) [] val' ty')
    (hTySort : ∀ us, us.length = ov.toConstantVal.levelParams.length → okVal us →
      ∃ u, u.WF ov.toConstantVal.levelParams.length ∧ InBound8 (u.eval (fun i => us.getD i 0)) ∧
        HasTypeSynB InBound8 bud env ov.toConstantVal.levelParams.length
          (fun i => us.getD i 0) [] ty' (.sort u))
    (hRhsSyn : DefnRhsSynOk InBound8 bud env ov.toConstantVal.levelParams.length okVal val' ty')
    (hNatOps' : NatOpsEnvSoundCastB InBound8
      (budDefn8 bud (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩) oc)
    (hLit' : StdLitPreludeOk
      (budDefn8 bud (lkNameToVName ov.toConstantVal.name) ov.toConstantVal.levelParams.length
        ty' val' okVal)
      ((env.addConstRaw (lkNameToVName ov.toConstantVal.name)
          ⟨ov.toConstantVal.levelParams.length, ty'⟩).addDefEq
        ⟨ov.toConstantVal.levelParams.length,
          .const (lkNameToVName ov.toConstantVal.name)
            (VLevel.params ov.toConstantVal.levelParams.length), val', ty'⟩)) :
    let nmV := lkNameToVName ov.toConstantVal.name
    let uv := ov.toConstantVal.levelParams.length
    let dfNew : VDefEq := ⟨uv, .const nmV (VLevel.params uv), val', ty'⟩
    let budSub' := budDefn8Sub budSub nmV uv ty' val' okVal
    let bud' := budDefn8 bud nmV uv ty' val' okVal
    let env' := (env.addConstRaw nmV ⟨uv, ty'⟩).addDefEq dfNew
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc (.opaqueDecl ov)
      budSub' bud' lkenv' env' oc ∧
    sfUnivTc7ExtraInv budSub' bud' oc lkenv' env' := by
  intro nmV uv dfNew budSub' bud' env'
  obtain ⟨hSubC', hSubD', hOldC, hDfFresh, hOldD, hBackC, hBackD, hBackDSub, hSyncNew, hValOr⟩ :=
    budDefn8_props_u (okVal := okVal) (uv := uv) (ty' := ty') (val' := val')
      hS7.hSubC hS7.hSubD hG.uses_only hFresh
  have hStep7 : AddDeclCastB7 budSub bud env oc (.defn nmV uv ty' val') budSub' bud' env' :=
    .defn hFresh hHooks hTyWf hValWf hTyUses hValUses hSubC' hSubD' hBackC hBackD hBackDSub
      (fun us hl hor => hValCast us hl (hValOr us hor))
      (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl))
  have hS7' := sfMetaIndState7_step_opaque hS7 hadd hnd htrTy hFresh hHooks hTyWf hValWf hTyUses
    hValUses haddV hSubC' hSubD' hOldC hOldD hBackC hBackD hBackDSub hSyncNew
    (fun us hl hor => hValCast us hl (hValOr us hor))
    (fun _ _ ⟨hne, _⟩ => False.elim (hne rfl)) hNatOps' hLit'
  have hNeQuot : nmV ≠ vNameQuot :=
    respectsStdHooks_ne_quot hHooks (by simp [declDeclaredNames, nmV]) (by intro h; cases h)
  have hRhsSyn' : DefnRhsSynOk InBound8 bud env uv (fun us => bud'.okDefEq dfNew us) val' ty' :=
    ⟨hRhsSyn.1, hRhsSyn.2.1, hRhsSyn.2.2.1, fun us hl hok =>
      hRhsSyn.2.2.2 us hl (hValOr us (Or.inr hok))⟩
  have hG' : GEnvIndState boundedHierarchy8 bud' env' :=
    gEnvIndState_addDefn hG hFresh hNeQuot hTyWf hValWf hTyUses hValUses hNotIndTy
      (fun c ci us hc => ⟨fun hok => hBackC c us (fun h => by rw [h, hFresh] at hc; cases hc) hok,
        fun hok => hOldC c us (by simp [hc]) hok⟩)
      (fun df us hd => ⟨fun hok => hBackD df us (fun h => hDfFresh (h ▸ hd)) hok,
        fun hok => hOldD df us hd hok⟩)
      (fun us _ hok => (hSyncNew us).mp hok)
      (fun us hl hor => hValTyB us hl (hValOr us hor))
      (fun us hl hor => hTySort us hl (hValOr us hor))
      hRhsSyn'
  exact ⟨⟨hS7'.wf7, sfMetaIndState7_to_trEnvCastB7 hS7', envFreshAligned_addDefn hal hadd,
      hStep7.le, rfl, hSafeOp, hnd, hadd, ty', val', htrTy, htrVal, hStep7⟩,
    ⟨⟨_, hS7'⟩, hG'⟩⟩

end

/-! ## 3. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfUnivTc7_step_ax
#assert_std3 sfUnivTc7_step_thm
#assert_std3 sfUnivTc7_step_defn
#assert_std3 sfMetaIndState7_step_opaque
#assert_std3 sfUnivTc7_step_opaque

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafNonIndSteps
