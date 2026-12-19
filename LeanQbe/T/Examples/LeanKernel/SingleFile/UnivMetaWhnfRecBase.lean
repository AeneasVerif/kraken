/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.Consistency
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Pure CIC WHNF/Recursor Metatheory Foundation (`SingleFile/UnivMetaWhnfRecBase`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) pure CIC metatheory foundation supporting
`UnivMetaWhnfRec` and `UnivMetaWhnfRecWitness`:

1. **Synchronized Cumulative-Budget Lifting (`wfStd3CastB_to_cum_sync`)**:
   - Lifts ANY `WFStd3CastB InBound budSub bud env oc` to a sound cumulative super-budget
     `(budSubC, budC)` simultaneously satisfying `WFStd3CastB`, `EnvUsesOnlyDeclared`,
     `DefEqs{Pi,App,Const,Sort}InvCastB`, `TcCastMeta`, AND `BudQuotSynced budC env`!
2. **Telescope Peeling, Direct `.beta` Reduction, & `TrExprS` Universe Instantiation**:
   - `TeleTypedCastB`, `isDefEqCastB_apps_of_teleTyped`, `isDefEqCastB_peel_foralls_of_piDom`,
     and `isDefEqCastB_peel_foralls_lt_of_piDom`: peels any `VExpr.foralls tele ret` against
     `VExpr.apps f args` using ONLY `PiDomTransferCastB` + `app_inv` (**0** `TypeUniq`!).
   - `VTelescopeCastB`, `isDefEqCastB_lamDF_tele`, and `isDefEqCastB_beta_lams_tele`: direct
     multi-step `.beta` reduction of `VExpr.apps (VExpr.lams tele body) args` to
     `body.instList args` (**0** `BetaOneSoundCastB`!).
   - `trExprS_stripMData_sort`, `trExprS_noProj_instantiateLParamsRaw`,
     `trExprS_noProjNoLet_of_levelEquiv_ctx`, and `trExprS_noProjNoLet_instantiateLParamsPure`.
3. **Semantic Inductive-vs-Sort Disjointness (`indFamilyX_ne_USetoid`) & `Quot` `lam_inv`**:
   - Proves `indFamilyX H M decl d us ps idxs ≠ H.USetoid k hk` in ANY `SemHierarchy InBound`.
   - Proves explicit typing of `vQuotLiftDefEq` and `vQuotIndDefEq` under `+1` binder headroom
     (`InBound (u + 1) ∧ InBound (w + 1)`, vacuous at `InBound := fun _ => True`).
4. **Minimal Inhabited `LkEnvRecWf`, `NatOpsEnvSoundCastB`, `WhnfRecSpineMetaCastB`, &
   `WhnfRecCicRulesCastBLinked`**:
   - Isolates ONLY the genuine `LkEnv` syntactic/inductive-correspondence invariants not implied
     by `TrEnvCastB` alone, plus the linked 16-field `WhnfRecCicRulesCastBLinked` fixing the
     unlinked-`decl` bug in `k_target_rule` / `eta_struct_rule`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMetaWhnfRecBase leaked arch imports: {arch.toList}"

private theorem params_map_eval_getD_mb {U : Nat} {us : List Nat} (hlen : us.length = U) :
    (VLevel.params U).map (VLevel.eval (fun i => us.getD i 0)) = us := by
  apply List.ext_getElem (by simp [VLevel.params, hlen])
  intro i _ hi2
  simp [VLevel.params, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2]

private theorem inductWFB_mono_budget_mb {InBound : Nat → Prop} {bud bud' : VBudget}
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

private theorem defeqs_inv_lift_old_mb {InBound : Nat → Prop} {bud bud' : VBudget}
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

private def peelLamsMb : VExpr → VExpr
  | .lam _ b => peelLamsMb b
  | e => e

private theorem peelLamsMb_lams (ts : List VExpr) (b : VExpr) (hnb : ∀ A B, b ≠ .lam A B) :
    peelLamsMb (VExpr.lams ts b) = b := by
  induction ts with
  | nil => cases b with | lam A B => exact absurd rfl (hnb A B) | _ => rfl
  | cons _ _ ih => exact ih

private theorem apps_ne_lam_mb (f : VExpr) (as : List VExpr) (A B : VExpr)
    (hnf : ∀ A' B', f ≠ .lam A' B') : VExpr.apps f as ≠ .lam A B := by
  induction as generalizing f with
  | nil => exact hnf A B
  | cons a rs ih => exact ih (.app f a) (fun _ _ h => by cases h)

private theorem apps_getAppFn_mb (f : VExpr) (as : List VExpr)
    (hnf : ∀ f1 a1, f ≠ .app f1 a1) : (VExpr.apps f as).getAppFn = f := by
  induction as generalizing f with
  | nil => cases f with | app f1 a1 => exact absurd rfl (hnf f1 a1) | _ => rfl
  | cons a rs ih =>
    have hstep : ∀ (x y : VExpr) (zs : List VExpr),
        (VExpr.apps (.app x y) zs).getAppFn = (VExpr.app x y).getAppFn := by
      intro x y zs; induction zs generalizing x y with
      | nil => rfl
      | cons b bs ihb => exact ihb (.app x y) b
    rw [VExpr.apps, List.foldl_cons]
    change (VExpr.apps (.app f a) rs).getAppFn = f
    rw [hstep]; simp only [VExpr.getAppFn]

private theorem quotInit_of_addConstRaw_mb {env0 : SpecVEnv} {nm : VName} {ci : VConstant}
    (huses : EnvUsesOnlyDeclared env0) (hfresh : env0.constants nm = none)
    (hqi : QuotInitialized (env0.addConstRaw nm ci)) :
    QuotInitialized env0 ∧ nm ≠ vNameQuotLift ∧ nm ≠ vNameQuotInd := by
  have hL : env0.defeqs vQuotLiftDefEq := hqi.2.2.2.2.1
  have hI : env0.defeqs vQuotIndDefEq := hqi.2.2.2.2.2
  have huL := (huses.2 vQuotLiftDefEq hL).1
  have huI := (huses.2 vQuotIndDefEq hI).1
  have htyI := (huses.2 vQuotIndDefEq hI).2.2
  have hneQ : nm ≠ vNameQuot := fun h => by
    subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps,
      VExpr.hasConst, hfresh] at htyI
  have hneMk : nm ≠ vNameQuotMk := fun h => by
    subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huL
  have hneLift : nm ≠ vNameQuotLift := fun h => by
    subst h; simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huL
  have hneInd : nm ≠ vNameQuotInd := fun h => by
    subst h; simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps,
      VExpr.hasConst, hfresh] at huI
  refine ⟨⟨?_, ?_, ?_, ?_, hL, hI⟩, hneLift, hneInd⟩
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneQ] using hqi.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneMk] using hqi.2.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneLift] using hqi.2.2.1
  · simpa [Spec.VEnv.addConstRaw, Ne.symm hneInd] using hqi.2.2.2.1

private theorem quotDefEq_not_in_allDefEqs_mb (decl : VInductDecl) :
    vQuotLiftDefEq ∉ decl.allDefEqs ∧ vQuotIndDefEq ∉ decl.allDefEqs := by
  have hcheck : ∀ (qdf : VDefEq) (qnm : VName) (qls : List VLevel),
      (peelLamsMb qdf.lhs).getAppFn = .const qnm qls →
      (∀ nm : VName, nm.mkRec ≠ qnm) →
      qdf ∉ decl.allDefEqs := by
    intro qdf qnm qls hQfn hneRec hmem
    simp only [VInductDecl.allDefEqs, List.mem_append, Option.mem_toList] at hmem
    rcases hmem with (((hiota | hk) | heta) | hpr) | hunit
    · have hgo : ∀ (mi : Nat) (cs : List (Nat × VInductCtor)),
          qdf ∈ VInductDecl.iotaDefEqs.go decl mi cs → False := by
        intro mi cs; induction cs generalizing mi with
        | nil => intro h; cases h
        | cons p rs ih =>
          intro h; rcases p with ⟨d, c⟩; simp only [VInductDecl.iotaDefEqs.go] at h
          split at h
          · rename_i it _
            rcases List.mem_cons.mp h with heq | htl
            · have h1 := congrArg (fun d => (peelLamsMb d.lhs).getAppFn) heq
              rw [hQfn] at h1; simp only [VInductDecl.mkIotaDefEq] at h1
              rw [peelLamsMb_lams _ _ (fun A B => apps_ne_lam_mb _ _ A B (fun _ _ h => by cases h)),
                  apps_getAppFn_mb _ _ (fun _ _ h => by cases h)] at h1
              injection h1 with hnm _; exact hneRec it.name hnm.symm
            · exact ih (mi + 1) htl
          · exact ih (mi + 1) h
      exact hgo 0 decl.allCtors hiota
    · unfold VInductDecl.kDefEq? at hk
      cases hK : decl.isK with
      | false => simp [hK] at hk
      | true =>
        simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
        match hts : decl.types with
        | [it] =>
          rw [hts] at hk; dsimp only at hk
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at hk; dsimp only at hk; injection hk with heq
            have h1 := congrArg (fun d => (peelLamsMb d.lhs).getAppFn) heq
            rw [hQfn, peelLamsMb_lams _ _
              (fun A B => apps_ne_lam_mb _ _ A B (fun _ _ h => by cases h)),
              apps_getAppFn_mb _ _ (fun _ _ h => by cases h)] at h1
            injection h1 with hnm _; exact hneRec it.name hnm
          | [] | _ :: _ :: _ => rw [hcs] at hk; cases hk
        | [] | _ :: _ :: _ => rw [hts] at hk; cases hk
    · unfold VInductDecl.structEtaDefEq? at heta
      cases hE : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hE] at heta
      | true =>
        simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heta
        match hts : decl.types with
        | [it] =>
          rw [hts] at heta; dsimp only at heta
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at heta; dsimp only at heta; injection heta with heq
            have h1 := congrArg (fun d => (peelLamsMb d.lhs).getAppFn) heq
            rw [hQfn, peelLamsMb_lams _ _ (fun _ _ h => by cases h)] at h1; cases h1
          | [] | _ :: _ :: _ => rw [hcs] at heta; cases heta
        | [] | _ :: _ :: _ => rw [hts] at heta; cases heta
    · unfold VInductDecl.projRedDefEqs at hpr
      cases hE : (decl.isNonRecStruct && decl.largeElim) with
      | false => simp [hE] at hpr
      | true =>
        simp only [hE, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpr
        match hts : decl.types with
        | [it] =>
          rw [hts] at hpr; dsimp only at hpr
          match hcs : it.ctors with
          | [c] =>
            rw [hcs] at hpr; dsimp only at hpr
            obtain ⟨i, _, heq⟩ := List.mem_map.mp hpr
            have h1 := congrArg (fun d => (peelLamsMb d.lhs).getAppFn) heq
            rw [hQfn] at h1; dsimp only [mkStructProj] at h1
            rw [peelLamsMb_lams _ _
              (fun A B => apps_ne_lam_mb _ _ A B (fun _ _ h => by cases h)),
              apps_getAppFn_mb _ _ (fun _ _ h => by cases h)] at h1
            injection h1 with hnm _; exact hneRec it.name hnm
          | [] | _ :: _ :: _ => rw [hcs] at hpr; cases hpr
        | [] | _ :: _ :: _ => rw [hts] at hpr; cases hpr
    · unfold VInductDecl.unitEqDefEq? at hunit
      cases hU : decl.isUnitStruct with
      | false => simp [hU] at hunit
      | true =>
        simp only [hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunit
        match hts : decl.types with
        | [it] =>
          rw [hts] at hunit; dsimp only at hunit; injection hunit with heq
          have h1 := congrArg (fun d => (peelLamsMb d.lhs).getAppFn) heq
          rw [hQfn, peelLamsMb_lams _ _ (fun _ _ h => by cases h)] at h1; cases h1
        | [] | _ :: _ :: _ => rw [hts] at hunit; cases hunit
  refine ⟨hcheck vQuotLiftDefEq vNameQuotLift [.param 0, .param 1] rfl ?_,
          hcheck vQuotIndDefEq vNameQuotInd [.param 0] rfl ?_⟩
  · intro nm; exact VName.appendStr_ne_of_ne (by decide)
  · intro nm; exact VName.appendStr_ne_of_ne (by decide)

private theorem quotInit_of_addInduct_mb {env0 : SpecVEnv} {decl : VInductDecl}
    (huses0 : EnvUsesOnlyDeclared env0) (hwf : decl.WF env0)
    (hqi : QuotInitialized (decl.addInduct env0)) :
    QuotInitialized env0 ∧
    vNameQuotLift ∉ decl.allDeclaredNames ∧ vNameQuotInd ∉ decl.allDeclaredNames := by
  have hnotQ := quotDefEq_not_in_allDefEqs_mb decl
  have hL0 : env0.defeqs vQuotLiftDefEq := by
    have hL := hqi.2.2.2.2.1
    simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList] at hL
    rcases hL with ho | hm
    · rwa [addInduct_prefix_defeqs] at ho
    · exact False.elim (hnotQ.1 hm)
  have hI0 : env0.defeqs vQuotIndDefEq := by
    have hI := hqi.2.2.2.2.2
    simp only [VInductDecl.addInduct, Spec.VEnv.addDefEqList] at hI
    rcases hI with ho | hm
    · rwa [addInduct_prefix_defeqs] at ho
    · exact False.elim (hnotQ.2 hm)
  have huL := (huses0.2 vQuotLiftDefEq hL0).1
  have huI := (huses0.2 vQuotIndDefEq hI0).1
  have htyI := (huses0.2 vQuotIndDefEq hI0).2.2
  have hnotMem : ∀ nm, env0.constants nm ≠ none → nm ∉ decl.allDeclaredNames :=
    fun nm hne hm => hne (hwf.names_fresh nm hm)
  have hneQ : env0.constants vNameQuot ≠ none := fun h => by
    simp [vQuotIndDefEq, vQuotRelTy, VExpr.foralls, VExpr.apps, VExpr.hasConst, h] at htyI
  have hneMk : env0.constants vNameQuotMk ≠ none := fun h => by
    simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, h] at huL
  have hneLift : env0.constants vNameQuotLift ≠ none := fun h => by
    simp [vQuotLiftDefEq, vQuotRelTy, vQuotLiftSanity, VExpr.lams, VExpr.apps,
      VExpr.hasConst, h] at huL
  have hneInd : env0.constants vNameQuotInd ≠ none := fun h => by
    simp [vQuotIndDefEq, vQuotRelTy, VExpr.lams, VExpr.apps, VExpr.hasConst, h] at huI
  have hmQ := hnotMem _ hneQ; have hmMk := hnotMem _ hneMk
  have hmL := hnotMem _ hneLift; have hmI := hnotMem _ hneInd
  refine ⟨⟨?_, ?_, ?_, ?_, hL0, hI0⟩, hmL, hmI⟩
  · have h1 := hqi.1; rwa [addInduct_lookup_old hmQ] at h1
  · have h1 := hqi.2.1; rwa [addInduct_lookup_old hmMk] at h1
  · have h1 := hqi.2.2.1; rwa [addInduct_lookup_old hmL] at h1
  · have h1 := hqi.2.2.2.1; rwa [addInduct_lookup_old hmI] at h1

public section

/-! ## 1. Synchronized Cumulative-Budget Lifting (`wfStd3CastB_to_cum_sync`) -/

/-- Budget synchronization invariant for `Quot`: whenever `QuotInitialized env` holds and
`Quot.lift` / `Quot.ind` is budgeted as a constant, its corresponding computation `VDefEq` is also
budgeted. -/
@[expose] def BudQuotSynced (bud : VBudget) (env : SpecVEnv) : Prop :=
  QuotInitialized env →
    (∀ u w, bud.okConst vNameQuotLift [u, w] → bud.okDefEq vQuotLiftDefEq [u, w]) ∧
    (∀ u, bud.okConst vNameQuotInd [u] → bud.okDefEq vQuotIndDefEq [u])

/-- Budget synchronization invariant for an inductive declaration `decl`: constant budgets on
inductive types, constructors, and recursors imply matching `InductWFB` validity and synthesized
`VDefEq` budgets. -/
@[expose] def IndBudSyncedFor (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (decl : VInductDecl) : Prop :=
  (∀ it ∈ decl.types, ∀ c ∈ it.ctors, ∀ us,
    bud.okConst it.name us → bud.okConst c.name us) ∧
  (∀ it ∈ decl.types,
    ∀ df ∈ decl.structEtaDefEq?.toList ++ decl.projRedDefEqs ++ decl.unitEqDefEq?.toList,
    ∀ us, bud.okConst it.name us → bud.okDefEq df us) ∧
  (∀ it ∈ decl.types, ∀ df ∈ decl.iotaDefEqs ++ decl.kDefEq?.toList, ∀ us_rec,
    bud.okConst it.name.mkRec us_rec → bud.okDefEq df us_rec) ∧
  (∀ it ∈ decl.types, ∀ us_rec,
    bud.okConst it.name.mkRec us_rec →
    InBound (elimUnivOfRec decl us_rec) ∧ bud.okConst it.name (usIndOfRec decl us_rec)) ∧
  (∀ it ∈ decl.types, ∀ us, us.length = decl.uvars → bud.okConst it.name us →
    ∃ bud0 env0 okInd,
      env0.LE env ∧
      (∀ c vs, env0.constants c ≠ none → bud0.okConst c vs → bud.okConst c vs) ∧
      (∀ df vs, env0.defeqs df → bud0.okDefEq df vs → bud.okDefEq df vs) ∧
      InductWFB InBound bud0 env0 decl okInd ∧ okInd us)

theorem budQuotSynced_top (env : SpecVEnv) : BudQuotSynced VBudget.top env :=
  fun _ => ⟨fun _ _ _ => trivial, fun _ _ => trivial⟩

theorem indBudSyncedFor_top {env : SpecVEnv} {decl : VInductDecl}
    (hwf : ∃ env0, env0.LE env ∧ decl.WF env0) :
    IndBudSyncedFor (fun _ => True) VBudget.top env decl := by
  obtain ⟨env0, hle, hdwf⟩ := hwf
  refine ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, trivial⟩,
    fun _ _ _ _ _ => ⟨VBudget.top, env0, fun _ => True, hle,
      fun _ _ _ h => h, fun _ _ _ h => h, vInductDecl_wf_to_wfb_top hdwf, trivial⟩⟩

private theorem wfStd3CastB_to_cum_sync_addConst {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop} {nm : VName} {ci : VConstant}
    (huses0 : EnvUsesOnlyDeclared env0)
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
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hQSync0 : BudQuotSynced budC env0) :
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
    DefEqsSortInvCastB InBound budC' (env0.addConstRaw nm ci) ∧
    BudQuotSynced budC' (env0.addConstRaw nm ci) := by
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
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.1,
    fun df us hdf hlen hok =>
      (defeqs_inv_lift_old_mb hle hOldC (fun _ _ _ h => h) hocLift hPi0 hApp0 hConst0 hSort0
        hdf hlen hok).2.2.2,
    fun hqi => by
      obtain ⟨hqi0, hneL, hneI⟩ := quotInit_of_addConstRaw_mb huses0 hfresh hqi
      refine ⟨fun u w hok => (hQSync0 hqi0).1 u w (by simpa [budC', Ne.symm hneL] using hok),
              fun u hok => (hQSync0 hqi0).2 u (by simpa [budC', Ne.symm hneI] using hok)⟩⟩

private theorem wfStd3CastB_to_cum_sync_defn_mb {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {name : VName} {uvars : Nat} {ty val : VExpr}
    (hwf0 : WFStd3CastB InBound budSub0 bud0 env0 oc0)
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hQSync0 : BudQuotSynced budC env0)
    (hfresh : env0.constants name = none) (hstd : RespectsStdHooks (.defn name uvars ty val))
    (htwf : ty.WF uvars 0) (hvwf : val.WF uvars 0)
    (htyU : ty.hasConst (fun n => (env0.constants n).isNone) = false)
    (hvalU : val.hasConst (fun n => (env0.constants n).isNone) = false)
    (hSubD1 : ∀ df us, budSub1.okDefEq df us → bud1.okDefEq df us)
    (hbudC : ∀ c us, c ≠ name → bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us,
      df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us,
      df ≠ ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ →
      budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hvalTy : ∀ us, us.length = uvars →
      (bud1.okConst name us ∨
        bud1.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us) →
      HasTypeCastB InBound bud0 env0 oc0 uvars (fun i => us.getD i 0) [] val ty)
    (hvalTySub : ∀ us, us.length = uvars →
      budSub1.okDefEq ⟨uvars, .const name (VLevel.params uvars), val, ty⟩ us →
      HasTypeB InBound budSub0 env0 uvars (fun i => us.getD i 0) [] val ty) :
    let dfNew : VDefEq := ⟨uvars, .const name (VLevel.params uvars), val, ty⟩
    let env1 := (env0.addConstRaw name ⟨uvars, ty⟩).addDefEq dfNew
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨
        DeclOneCtorField (.defn name uvars ty val) I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env1 oc1 ∧
      EnvUsesOnlyDeclared env1 ∧
      DefEqsPiInvCastB InBound budC' env1 oc1 ∧
      DefEqsAppInvCastB InBound budC' env1 oc1 ∧
      DefEqsConstInvB budC' env1 ∧
      DefEqsSortInvCastB InBound budC' env1 ∧
      BudQuotSynced budC' env1 := by
  intro dfNew env1 oc1
  obtain ⟨hSubC, hSubD⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx},
      oc0 I np ni nf nrecs curIdx → oc1 I np ni nf nrecs curIdx :=
    fun h => Or.inl h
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
  have hle : env0.LE env1 := ⟨hle1.1, fun df hdf => Or.inl hdf⟩
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us := by
    intro c us hne hok; have hcne : c ≠ name := fun heq => hne (heq ▸ hfresh)
    simpa [budC', hcne] using hok
  have hDfNeOld : ∀ df, env0.defeqs df → df ≠ dfNew := fun df hdf heq => by
    have hl := (huses0.2 df hdf).1; rw [heq] at hl; simp [dfNew, VExpr.hasConst, hfresh] at hl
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
  have hLiftD := fun (df : VDefEq) (us : List Nat) (hdf : env0.defeqs df)
      (hlen : us.length = df.uvars) (hok : budC'.okDefEq df us) =>
    defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0 hSort0
      hdf hlen (by simpa [budC', hDfNeOld df hdf] using hok)
  have hNeQL : vQuotLiftDefEq ≠ dfNew := fun h => by
    have h1 := congrArg VDefEq.lhs h; simp [dfNew, vQuotLiftDefEq, VExpr.lams] at h1
  have hNeQI : vQuotIndDefEq ≠ dfNew := fun h => by
    have h1 := congrArg VDefEq.lhs h; simp [dfNew, vQuotIndDefEq, VExpr.lams] at h1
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
        refine ⟨⟨uvars, ty⟩, by simp [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw],
          by simp [VLevel.params], ?_⟩
        rw [params_map_eval_getD_mb hlen]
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
        (isDefEqCastB_sort_inv_both hSort0 (hvalC us hlen (Or.inr hok))).1 u hc⟩,
    fun hqi => by
      have hqi1 : QuotInitialized (env0.addConstRaw name ⟨uvars, ty⟩) :=
        ⟨hqi.1, hqi.2.1, hqi.2.2.1, hqi.2.2.2.1,
          hqi.2.2.2.2.1.elim id (fun h => absurd h hNeQL),
          hqi.2.2.2.2.2.elim id (fun h => absurd h hNeQI)⟩
      obtain ⟨hqi0, hneL, hneI⟩ := quotInit_of_addConstRaw_mb huses0 hfresh hqi1
      refine ⟨fun u w hok => ?_, fun u hok => ?_⟩
      · simp only [budC', hNeQL, ↓reduceIte]
        exact (hQSync0 hqi0).1 u w (by simpa [budC', Ne.symm hneL] using hok)
      · simp only [budC', hNeQI, ↓reduceIte]
        exact (hQSync0 hqi0).2 u (by simpa [budC', Ne.symm hneI] using hok)⟩

private theorem wfStd3CastB_to_cum_sync_quot_mb {InBound : Nat → Prop}
    {budSub0 bud0 budSub1 bud1 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hp : QuotPrecond env0)
    (hSubD1 : ∀ df us, budSub1.okDefEq df us → bud1.okDefEq df us)
    (hbudC : ∀ c us, c ≠ vNameQuot → c ≠ vNameQuotMk → c ≠ vNameQuotLift → c ≠ vNameQuotInd →
      bud1.okConst c us → bud0.okConst c us)
    (hbudD : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      bud1.okDefEq df us → bud0.okDefEq df us)
    (hbudDSub : ∀ df us, df ≠ vQuotLiftDefEq → df ≠ vQuotIndDefEq →
      budSub1.okDefEq df us → budSub0.okDefEq df us)
    (hbudQ : ∀ u, (bud1.okConst vNameQuot [u] ∨ bud1.okConst vNameQuotMk [u] ∨
        bud1.okConst vNameQuotInd [u] ∨ bud1.okDefEq vQuotIndDefEq [u]) → InBound u)
    (hbudL : ∀ u w, (bud1.okConst vNameQuotLift [u, w] ∨
        bud1.okDefEq vQuotLiftDefEq [u, w]) → InBound u ∧ InBound w) :
    let env1 := env0.addQuot
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField .quot I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env1 oc1 ∧
      EnvUsesOnlyDeclared env1 ∧
      DefEqsPiInvCastB InBound budC' env1 oc1 ∧
      DefEqsAppInvCastB InBound budC' env1 oc1 ∧
      DefEqsConstInvB budC' env1 ∧
      DefEqsSortInvCastB InBound budC' env1 ∧
      BudQuotSynced budC' env1 := by
  intro env1 oc1
  obtain ⟨_, hSubD⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx},
      oc0 I np ni nf nrecs curIdx → oc1 I np ni nf nrecs curIdx :=
    fun h => Or.inl h
  let isQConst (c : VName) : Bool :=
    c == vNameQuot || c == vNameQuotMk || c == vNameQuotLift || c == vNameQuotInd
  let isQDefEq (df : VDefEq) : Prop := df = vQuotLiftDefEq ∨ df = vQuotIndDefEq
  let budC' : VBudget :=
    { okConst := fun c us => if isQConst c then bud1.okConst c us else budC.okConst c us
    , okDefEq := fun df us =>
        @ite _ (df = vQuotLiftDefEq) (Classical.propDecidable _)
          (bud1.okDefEq vQuotLiftDefEq us ∨ bud1.okConst vNameQuotLift us)
          (@ite _ (df = vQuotIndDefEq) (Classical.propDecidable _)
            (bud1.okDefEq vQuotIndDefEq us ∨ bud1.okConst vNameQuotInd us)
            (budC.okDefEq df us)) }
  let budSubC' : VBudget :=
    { okConst := budC'.okConst
    , okDefEq := fun df us =>
        @ite _ (isQDefEq df) (Classical.propDecidable _) (budSub1.okDefEq df us)
          (budSubC.okDefEq df us) }
  have hDfNe : vQuotIndDefEq ≠ vQuotLiftDefEq := fun h => by injection h with hu; cases hu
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
  have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us := by
    intro df us hdf hok; have hn := hNotQDF df hdf
    have h1 : df ≠ vQuotLiftDefEq := fun h => hn (Or.inl h)
    have h2 : df ≠ vQuotIndDefEq := fun h => hn (Or.inr h)
    simp [budC', h1, h2, hok]
  have hSubD' : ∀ df us, budSubC'.okDefEq df us → budC'.okDefEq df us := fun df us h => by
    by_cases h1 : df = vQuotLiftDefEq
    · subst h1; have hq : isQDefEq vQuotLiftDefEq := Or.inl rfl
      simp only [budSubC', hq, ↓reduceIte] at h
      simp only [budC', ↓reduceIte]; exact Or.inl (hSubD1 _ _ h)
    · by_cases h2 : df = vQuotIndDefEq
      · subst h2; have hq : isQDefEq vQuotIndDefEq := Or.inr rfl
        simp only [budSubC', hq, ↓reduceIte] at h
        simp only [budC', hDfNe, ↓reduceIte]; exact Or.inl (hSubD1 _ _ h)
      · have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2
        simp only [budSubC', hnq, ↓reduceIte] at h
        simp only [budC', h1, h2, ↓reduceIte]; exact hSubD df us h
  have hQ1 : isQConst vNameQuot = true := by simp [isQConst]
  have hQ2 : isQConst vNameQuotMk = true := by simp [isQConst]
  have hQ3 : isQConst vNameQuotLift = true := by simp [isQConst]
  have hQ4 : isQConst vNameQuotInd = true := by simp [isQConst]
  have hLiftQ := fun (df : VDefEq) (us : List Nat) (hdf : env0.defeqs df)
      (hlen : us.length = df.uvars) (hok : budC'.okDefEq df us) =>
    have hn := hNotQDF df hdf
    defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0 hSort0 hdf hlen (by
      have h1 : df ≠ vQuotLiftDefEq := fun h => hn (Or.inl h)
      have h2 : df ≠ vQuotIndDefEq := fun h => hn (Or.inr h)
      simpa [budC', h1, h2] using hok)
  refine ⟨budSubC', budC',
    fun c us h => by
      by_cases hq : isQConst c = true
      · simp [budC', hq, h]
      · simp only [isQConst, Bool.or_eq_true, beq_iff_eq, not_or] at hq
        have hnf : isQConst c = false := by
          simp [isQConst, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2]
        simp [budC', hnf, hC0 c us (hbudC c us hq.1.1.1 hq.1.1.2 hq.1.2 hq.2 h)],
    fun df us h => by
      by_cases h1 : df = vQuotLiftDefEq
      · subst h1; simp [budC', h]
      · by_cases h2 : df = vQuotIndDefEq
        · subst h2; simp [budC', hDfNe, h]
        · simp [budC', h1, h2, hD0 df us (hbudD df us h1 h2 h)],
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
      (fun df us h1 h2 h => by simpa [budC', h1, h2] using h)
      (fun df us h1 h2 h => by
        have hnq : ¬ isQDefEq df := fun hx => hx.elim h1 h2
        simpa [budSubC', hnq] using h)
      (fun u h => hbudQ u (by
        rcases h with h | h | h | h
        · exact Or.inl (by simpa [budC', hQ1] using h)
        · exact Or.inr (Or.inl (by simpa [budC', hQ2] using h))
        · exact Or.inr (Or.inr (Or.inl (by simpa [budC', hQ4] using h)))
        · simp only [budC', hDfNe, ↓reduceIte] at h
          rcases h with h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))))
      (fun u w h => hbudL u w (by
        rcases h with h | h
        · exact Or.inl (by simpa [budC', hQ3] using h)
        · simp only [budC', ↓reduceIte] at h
          rcases h with h | h
          · exact Or.inr h
          · exact Or.inl h))),
    envUsesOnlyDeclared_addQuot hp huses0,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.1) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩,
    fun df us hdf hlen hok => hdf.elim (fun ho => (hLiftQ df us ho hlen hok).2.2.2) fun hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
    fun _ =>
      ⟨fun u w hok => by
          simp only [budC', hQ3, ↓reduceIte] at hok
          simp only [budC', ↓reduceIte]; exact Or.inr hok,
       fun u hok => by
          simp only [budC', hQ4, ↓reduceIte] at hok
          simp only [budC', hDfNe, ↓reduceIte]; exact Or.inr hok⟩⟩

private theorem wfStd3CastB_to_cum_sync_induct_mb {InBound : Nat → Prop}
    {budSub0 bud0 budSubC budC : VBudget} {env0 : Spec.VEnv}
    {oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {okInd : List Nat → Prop}
    (hwf0 : WFStd3CastB InBound budSub0 bud0 env0 oc0)
    (hwfC : WFStd3CastB InBound budSubC budC env0 oc0)
    (hC0 : ∀ c us, bud0.okConst c us → budC.okConst c us)
    (hD0 : ∀ df us, bud0.okDefEq df us → budC.okDefEq df us)
    (hDsub0 : ∀ df us, budSub0.okDefEq df us → budSubC.okDefEq df us)
    (huses0 : EnvUsesOnlyDeclared env0)
    (hPi0 : DefEqsPiInvCastB InBound budC env0 oc0)
    (hApp0 : DefEqsAppInvCastB InBound budC env0 oc0)
    (hConst0 : DefEqsConstInvB budC env0)
    (hSort0 : DefEqsSortInvCastB InBound budC env0)
    (hQSync0 : BudQuotSynced budC env0)
    (hwfb : InductWFB InBound budSub0 env0 decl okInd)
    (hstd : RespectsStdHooks (.induct decl)) :
    let budSub1 := addInductBudget (InBound := InBound) budSub0 decl okInd
    let bud1 := addInductBudget (InBound := InBound) bud0 decl okInd
    let env1 := decl.addInduct env0
    let oc1 := fun I np ni nf nrecs curIdx =>
      oc0 I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx
    ∃ budSubC' budC' : VBudget,
      (∀ c us, bud1.okConst c us → budC'.okConst c us) ∧
      (∀ df us, bud1.okDefEq df us → budC'.okDefEq df us) ∧
      (∀ df us, budSub1.okDefEq df us → budSubC'.okDefEq df us) ∧
      WFStd3CastB InBound budSubC' budC' env1 oc1 ∧
      EnvUsesOnlyDeclared env1 ∧
      DefEqsPiInvCastB InBound budC' env1 oc1 ∧
      DefEqsAppInvCastB InBound budC' env1 oc1 ∧
      DefEqsConstInvB budC' env1 ∧
      DefEqsSortInvCastB InBound budC' env1 ∧
      BudQuotSynced budC' env1 := by
  intro budSub1 bud1 env1 oc1
  obtain ⟨hSubC, _⟩ := hwfC.sub_le
  have hocLift : ∀ {I np ni nf nrecs curIdx},
      oc0 I np ni nf nrecs curIdx → oc1 I np ni nf nrecs curIdx :=
    fun h => Or.inl h
  let budSubC' := addInductBudget (InBound := InBound) budSubC decl okInd
  let budC' := addInductBudget (InBound := InBound) budC decl okInd
  have hCsub0 : ∀ c us, budSub0.okConst c us → budSubC.okConst c us := fun c us h => by
    rw [hSubC]; exact hC0 c us (hwf0.sub_le.1 ▸ h)
  have hwfbC := inductWFB_mono_budget_mb hCsub0 hDsub0 hwfb
  have hle := VInductDecl.le_addInduct hwfb.wf
  have hNotDeclC : ∀ c, c ∉ decl.allDeclaredNames →
      ∀ us, budC'.okConst c us ↔ budC.okConst c us := by
    intro c hnotMem us
    have h1 : (decl.indNames.contains c ||
        (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c) = false := by
      simp only [Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · cases h : decl.indNames.contains c with
        | false => rfl
        | true => exact False.elim (hnotMem (by
            simp only [VInductDecl.allDeclaredNames, List.mem_append]
            exact Or.inl (Or.inl (List.elem_iff.mp h))))
      · cases h : (decl.types.flatMap fun it => it.ctors.map VInductCtor.name).contains c with
        | false => rfl
        | true => exact False.elim (hnotMem (by
            simp only [VInductDecl.allDeclaredNames, List.mem_append]
            exact Or.inl (Or.inr (List.elem_iff.mp h))))
    have h2 : (decl.types.map fun it => it.name.mkRec).contains c = false := by
      cases h : (decl.types.map fun it => it.name.mkRec).contains c with
      | false => rfl
      | true => exact False.elim (hnotMem (by
          simp only [VInductDecl.allDeclaredNames, List.mem_append]
          exact Or.inr (List.elem_iff.mp h)))
    dsimp only [budC', addInductBudget]
    rw [h1, h2]; simp
  have hOldC : ∀ c us, env0.constants c ≠ none → budC.okConst c us → budC'.okConst c us :=
    fun c us hne hok =>
      (hNotDeclC c (fun hm => hne (hwfb.wf.names_fresh c hm)) us).mpr hok
  have hNotNewDF : ∀ df, env0.defeqs df →
      ¬ (df ∈ decl.iotaDefEqs ∨ df ∈ decl.kDefEq?.toList) ∧
      ¬ (df ∈ decl.structEtaDefEq?.toList ∨ df ∈ decl.projRedDefEqs ∨
         df ∈ decl.unitEqDefEq?.toList) := by
    intro df hdf
    have hnf := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).2 df hdf
    simp only [VInductDecl.allDefEqs, List.mem_append] at hnf
    exact ⟨fun h => hnf (Or.inl (Or.inl (Or.inl h))), fun h => by
      rcases h with h | h | h
      · exact hnf (Or.inl (Or.inl (Or.inr h)))
      · exact hnf (Or.inl (Or.inr h))
      · exact hnf (Or.inr h)⟩
  have hOldD : ∀ df us, env0.defeqs df → budC.okDefEq df us → budC'.okDefEq df us :=
    fun df us hdf hok => by
      obtain ⟨h1, h2⟩ := hNotNewDF df hdf
      dsimp only [budC', addInductBudget]
      rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hLam := (allDefEqs_lam_headed_and_fresh huses0 hwfb.wf).1
  have hLiftI := fun (df : VDefEq) (us : List Nat) (hdf : env0.defeqs df)
      (hlen : us.length = df.uvars) (hok : budC'.okDefEq df us) => by
    obtain ⟨hn1, hn2⟩ := hNotNewDF df hdf
    dsimp only [budC', addInductBudget] at hok
    rw [ite_eq_right hn1, ite_eq_right hn2] at hok
    exact defeqs_inv_lift_old_mb hle hOldC hOldD hocLift hPi0 hApp0 hConst0 hSort0 hdf hlen hok
  refine ⟨budSubC', budC',
    fun c us h => by
      dsimp only [bud1, budC', addInductBudget] at h ⊢
      split at h
      · next h1 => simp only [h1]; exact h
      · next h1 =>
        simp only [h1]; split at h
        · next h2 => simp only [h2]; exact h
        · next h2 => simp only [h2]; exact hC0 c us h,
    fun df us h => by
      dsimp only [bud1, budC', addInductBudget] at h ⊢
      split at h
      · next h1 => rw [ite_eq_left h1]; exact h
      · next h1 =>
        rw [ite_eq_right h1]; split at h
        · next h2 => rw [ite_eq_left h2]; exact h
        · next h2 => rw [ite_eq_right h2]; exact hD0 df us h,
    fun df us h => by
      dsimp only [budSub1, budSubC', addInductBudget] at h ⊢
      split at h
      · next h1 => rw [ite_eq_left h1]; exact h
      · next h1 =>
        rw [ite_eq_right h1]; split at h
        · next h2 => rw [ite_eq_left h2]; exact h
        · next h2 => rw [ite_eq_right h2]; exact hDsub0 df us h,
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
        ⟨(fun _ h => by rw [hL] at h; cases h), (fun _ h => by rw [hR] at h; cases h)⟩,
    fun hqi => by
      obtain ⟨hqi0, hmL, hmI⟩ := quotInit_of_addInduct_mb huses0 hwfb.wf hqi
      refine ⟨fun u w hok =>
          hOldD _ _ hqi0.2.2.2.2.1 ((hQSync0 hqi0).1 u w ((hNotDeclC _ hmL _).mp hok)),
        fun u hok =>
          hOldD _ _ hqi0.2.2.2.2.2 ((hQSync0 hqi0).2 u ((hNotDeclC _ hmI _).mp hok))⟩⟩

/-- **Synchronized Cumulative-Budget Lifting Theorem (`wfStd3CastB_to_cum_sync`)**:
lifts ANY `WFStd3CastB InBound budSub bud env oc` to sound cumulative super-budgets
`(budSubC, budC)` still satisfying `WFStd3CastB`, `EnvUsesOnlyDeclared`, all 4 defeq inversion
invariants (`Pi`, `App`, `Const`, `Sort`), AND `BudQuotSynced budC env`! -/
theorem wfStd3CastB_to_cum_sync {InBound : Nat → Prop} {budSub bud : VBudget} {env : Spec.VEnv}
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
      DefEqsSortInvCastB InBound budC env ∧
      BudQuotSynced budC env := by
  induction hwf with
  | @empty budSub0 bud0 hC hD =>
    exact ⟨budSub0, bud0, fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, .empty hC hD,
      envUsesOnlyDeclared_empty, fun _ _ h => False.elim h, fun _ _ h => False.elim h,
      fun _ _ h => False.elim h, fun _ _ h => False.elim h,
      fun hqi => by have := hqi.1; cases this⟩
  | @decl budSub0 bud0 budSub1 bud1 env0 env1 d oc0 hwf0 hadd ih =>
    obtain ⟨budSubC, budC, hC0, hD0, hDsub0, hwfC, huses0, hPi0, hApp0, hConst0, hSort0,
      hQSync0⟩ := ih
    obtain ⟨_, hSubD⟩ := hwfC.sub_le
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
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hQS1⟩ :=
        wfStd3CastB_to_cum_sync_addConst (ci := ⟨0, vPropextType⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hQSync0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axPropext hfresh hEq hIff rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hQS1⟩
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
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hQS1⟩ :=
        wfStd3CastB_to_cum_sync_addConst (ci := ⟨1, vQuotSoundType⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hQSync0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axQuotSound hfresh hEq hQ hQMk rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hQS1⟩
    | axClassicalChoice hfresh hNE _ _ hbudC hbudD hbudDSub hInB =>
      have htyU : vClassicalChoiceType.hasConst (fun n => (env0.constants n).isNone) = false := by
        simp only [vClassicalChoiceType, VExpr.hasConst, Bool.or_false, Bool.false_or]
        cases h1 : env0.constants vNameNonempty with
        | none => exact False.elim (hNE h1) | some _ => rfl
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hQS1⟩ :=
        wfStd3CastB_to_cum_sync_addConst (ci := ⟨1, vClassicalChoiceType⟩) huses0 hfresh hC0 hD0
          hDsub0 hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hQSync0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.axClassicalChoice hfresh hNE rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun u h => hInB u (by simpa using h))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hQS1⟩
    | thm hfresh hstd htwf hvwf htyU hvalU _hSubC1 _hSubD1 hbudC hbudD hbudDSub hvalTy =>
      rename_i name uvars ty val
      obtain ⟨hC1, hD1, hDs1, hPi1, hApp1, hConst1, hSort1, hQS1⟩ :=
        wfStd3CastB_to_cum_sync_addConst (ci := ⟨uvars, ty⟩) huses0 hfresh hC0 hD0 hDsub0
          hbudC hbudD hbudDSub hocLift hPi0 hApp0 hConst0 hSort0 hQSync0
      exact ⟨_, _, hC1, hD1, hDs1,
        .decl hwfC (.thm hfresh hstd htwf hvwf htyU hvalU rfl hSubD
          (fun c us hc h => by simpa [hc] using h) (fun _ _ h => h) (fun _ _ h => h)
          (fun us hlen h =>
            isDefEqCastB_mono_env (Spec.VEnv.le_refl _) (fun c vs _ ho => hC0 c vs ho)
              (fun df vs _ ho => hD0 df vs ho) (fun x => x) (hvalTy us hlen (by simpa using h)))),
        envUsesOnlyDeclared_addConstRaw huses0 hfresh
          (hasConst_le_env (Spec.VEnv.le_addConstRaw hfresh) htyU),
        hPi1, hApp1, hConst1, hSort1, hQS1⟩
    | defn hfresh hstd htwf hvwf htyU hvalU _hSubC1 hSubD1 hbudC hbudD hbudDSub hvalTy hvalTySub =>
      exact wfStd3CastB_to_cum_sync_defn_mb hwf0 hwfC hC0 hD0 hDsub0 huses0 hPi0 hApp0 hConst0
        hSort0 hQSync0 hfresh hstd htwf hvwf htyU hvalU hSubD1 hbudC hbudD hbudDSub hvalTy
        hvalTySub
    | quot hp _hSubC1 hSubD1 hbudC hbudD hbudDSub hbudQ hbudL =>
      exact wfStd3CastB_to_cum_sync_quot_mb hwfC hC0 hD0 hDsub0 huses0 hPi0 hApp0 hConst0 hSort0
        hp hSubD1 hbudC hbudD hbudDSub hbudQ hbudL
    | induct hwfb hstd =>
      exact wfStd3CastB_to_cum_sync_induct_mb hwf0 hwfC hC0 hD0 hDsub0 huses0 hPi0 hApp0 hConst0
        hSort0 hQSync0 hwfb hstd

/-! ## 2. Telescope Peeling, Direct `.beta` Reduction, & `TrExprS` Universe Instantiation -/

theorem vExpr_foralls_inst (e0 : VExpr) :
    ∀ (ds : List VExpr) (body : VExpr) (k : Nat),
      (VExpr.foralls ds body).inst e0 k =
        VExpr.foralls (ds.mapIdx fun i d => d.inst e0 (k + i)) (body.inst e0 (k + ds.length))
  | [], _, _ => by simp [VExpr.foralls]
  | d :: ds, body, k => by
    rw [List.mapIdx_cons]
    change VExpr.forallE (d.inst e0 k) ((VExpr.foralls ds body).inst e0 (k + 1)) =
      VExpr.forallE (d.inst e0 (k + 0))
        (VExpr.foralls (ds.mapIdx fun i d => d.inst e0 (k + (i + 1)))
          (body.inst e0 (k + (ds.length + 1))))
    rw [Nat.add_zero, vExpr_foralls_inst e0 ds body (k + 1)]
    congr 1; congr 1
    · rw [List.mapIdx_eq_mapIdx_iff]; intro i _; congr 1; omega
    · congr 1; omega

theorem vExpr_lams_inst (e0 : VExpr) :
    ∀ (ds : List VExpr) (body : VExpr) (k : Nat),
      (VExpr.lams ds body).inst e0 k =
        VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + i)) (body.inst e0 (k + ds.length))
  | [], _, _ => by simp [VExpr.lams]
  | d :: ds, body, k => by
    rw [List.mapIdx_cons]
    change VExpr.lam (d.inst e0 k) ((VExpr.lams ds body).inst e0 (k + 1)) =
      VExpr.lam (d.inst e0 (k + 0))
        (VExpr.lams (ds.mapIdx fun i d => d.inst e0 (k + (i + 1)))
          (body.inst e0 (k + (ds.length + 1))))
    rw [Nat.add_zero, vExpr_lams_inst e0 ds body (k + 1)]
    congr 1; congr 1
    · rw [List.mapIdx_eq_mapIdx_iff]; intro i _; congr 1; omega
    · congr 1; omega

theorem vExpr_foralls_instL (ls : List VLevel) :
    ∀ (ds : List VExpr) (body : VExpr),
      (VExpr.foralls ds body).instL ls = VExpr.foralls (ds.map (·.instL ls)) (body.instL ls)
  | [], _ => rfl
  | _ :: rs, body => congrArg (VExpr.forallE _) (vExpr_foralls_instL ls rs body)

theorem vExpr_lams_instL (ls : List VLevel) :
    ∀ (ds : List VExpr) (body : VExpr),
      (VExpr.lams ds body).instL ls = VExpr.lams (ds.map (·.instL ls)) (body.instL ls)
  | [], _ => rfl
  | _ :: rs, body => congrArg (VExpr.lam _) (vExpr_lams_instL ls rs body)

theorem vExpr_inst_liftN_succ (a b : VExpr) :
    ∀ (n c : Nat), (a.liftN (n + 1) c).inst b (c + n) = a.liftN n c := by
  induction a with
  | bvar i =>
    intro n c; simp only [VExpr.liftN]
    by_cases hci : c ≤ i
    · rw [ite_eq_left hci, ite_eq_left hci]
      simp only [VExpr.inst]
      have h1 : ¬ (i + (n + 1) < c + n) := by omega
      have h2 : ¬ (i + (n + 1) = c + n) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      rfl
    · rw [ite_eq_right hci, ite_eq_right hci]
      simp only [VExpr.inst, show i < c + n by omega, ↓reduceIte]
  | sort _ | const _ _ => intro _ _; rfl
  | app _ _ ihf iha => intro n c; simp [VExpr.liftN, VExpr.inst, ihf n c, iha n c]
  | lam _ _ ihA ihb =>
    intro n c; simp only [VExpr.liftN, VExpr.inst, ihA n c]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ihb n (c + 1)
  | forallE _ _ ihA ihb =>
    intro n c; simp only [VExpr.liftN, VExpr.inst, ihA n c]
    congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ihb n (c + 1)

theorem vExpr_instList_liftN_len (a : VExpr) :
    ∀ (vals : List VExpr), (a.liftN vals.length 0).instList vals = a
  | [] => VExpr.liftN_zero a 0
  | b :: bs => by
    simp only [List.length_cons, VExpr.instList]
    have h1 := vExpr_inst_liftN_succ a b bs.length 0
    rw [Nat.zero_add] at h1
    rw [h1]; exact vExpr_instList_liftN_len a bs

theorem vExpr_instList_bvar_lt :
    ∀ (vals : List VExpr) (k : Nat) (hk : k < vals.length),
      (VExpr.bvar k).instList vals = vals[vals.length - 1 - k]'(by omega)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: rest, k, hk => by
    simp only [VExpr.instList, VExpr.inst]
    by_cases hlt : k < rest.length
    · rw [ite_eq_left hlt, vExpr_instList_bvar_lt rest k hlt]
      have hidx : (a :: rest).length - 1 - k = (rest.length - 1 - k) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    · have heq : k = rest.length := by simp at hk; omega
      rw [ite_eq_right hlt, ite_eq_left heq, vExpr_instList_liftN_len a rest]
      have hidx : (a :: rest).length - 1 - k = 0 := by simp; omega
      simp only [hidx, List.getElem_cons_zero]

theorem vExpr_instList_apps (f : VExpr) (args vals : List VExpr) :
    (VExpr.apps f args).instList vals =
      VExpr.apps (f.instList vals) (args.map (·.instList vals)) := by
  have h1 : ∀ (a : VExpr) (k : Nat) (f0 : VExpr) (as0 : List VExpr),
      (VExpr.apps f0 as0).inst a k = VExpr.apps (f0.inst a k) (as0.map (·.inst a k)) := by
    intro a k f0 as0; induction as0 generalizing f0 with
    | nil => rfl
    | cons x xs ih => simp only [VExpr.apps, List.foldl_cons, List.map_cons]; exact ih (.app f0 x)
  induction vals generalizing f args with
  | nil => simp [VExpr.instList]
  | cons v vs ih =>
    simp only [VExpr.instList, h1]
    rw [ih, List.map_map]; rfl

theorem vExpr_instList_const (c : VName) (ls : List VLevel) :
    ∀ (vals : List VExpr), (VExpr.const c ls).instList vals = .const c ls
  | [] => rfl
  | _ :: vs => vExpr_instList_const c ls vs

theorem vExpr_instList_sort (u : VLevel) :
    ∀ (vals : List VExpr), (VExpr.sort u).instList vals = .sort u
  | [] => rfl
  | _ :: vs => vExpr_instList_sort u vs

theorem vExpr_instList_app (f a : VExpr) :
    ∀ (vals : List VExpr), (VExpr.app f a).instList vals = .app (f.instList vals) (a.instList vals)
  | [] => rfl
  | _ :: vs => vExpr_instList_app _ _ vs

theorem vExpr_instList_forallE_exists :
    ∀ (vs : List VExpr) (x y : VExpr),
      ∃ x' y', (VExpr.forallE x y).instList vs = .forallE x' y'
  | [], x, y => ⟨x, y, rfl⟩
  | a :: rs, x, y =>
    vExpr_instList_forallE_exists rs (x.inst a rs.length) (y.inst a (rs.length + 1))

theorem vExpr_bvars_map_instList :
    ∀ (n off : Nat) (vals : List VExpr), off + n ≤ vals.length →
      (VExpr.bvars n off).map (·.instList vals) = (vals.drop (vals.length - off - n)).take n
  | 0, _, _, _ => by simp [VExpr.bvars]
  | n + 1, off, vals, hle => by
    simp only [VExpr.bvars, List.map_cons]
    have hk : off + n < vals.length := by omega
    rw [vExpr_instList_bvar_lt vals (off + n) hk, vExpr_bvars_map_instList n off vals (by omega)]
    have hlt : vals.length - off - (n + 1) < vals.length := by omega
    have hget : vals[vals.length - 1 - (off + n)]'(by omega) =
        vals[vals.length - off - (n + 1)]'hlt := by congr 1; omega
    have hdrop : vals.drop (vals.length - off - (n + 1)) =
        vals[vals.length - off - (n + 1)]'hlt :: vals.drop (vals.length - off - n) := by
      have hsucc : vals.length - off - n = (vals.length - off - (n + 1)) + 1 := by omega
      rw [hsucc]; exact List.drop_eq_getElem_cons hlt
    rw [hget, hdrop, List.take_succ_cons]

/-- Inductive well-typedness of an argument list `args` against a dependent telescope `tele`
under 19-rule `HasTypeCastB`. -/
inductive TeleTypedCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat)
    (Γ : List VExpr) : List VExpr → List VExpr → Prop where
  | nil : TeleTypedCastB InBound bud env oc U v Γ [] []
  | cons {D a : VExpr} {restT restA : List VExpr} :
      HasTypeCastB InBound bud env oc U v Γ a D →
      TeleTypedCastB InBound bud env oc U v Γ
        (restT.mapIdx fun i d => d.inst a i) restA →
      TeleTypedCastB InBound bud env oc U v Γ (D :: restT) (a :: restA)

theorem TeleTypedCastB.length_eq {InBound bud env oc U v Γ tele args}
    (h : TeleTypedCastB InBound bud env oc U v Γ tele args) : args.length = tele.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Apply a `VExpr.foralls tele ret`-typed equality `f1 ≡ f2` across a `TeleTypedCastB` spine. -/
theorem isDefEqCastB_apps_of_teleTyped {InBound bud env oc U v Γ}
    {tele args : List VExpr} (ht : TeleTypedCastB InBound bud env oc U v Γ tele args) :
    ∀ {f1 f2 ret : VExpr},
      IsDefEqCastB InBound bud env oc U v Γ f1 f2 (VExpr.foralls tele ret) →
      IsDefEqCastB InBound bud env oc U v Γ (VExpr.apps f1 args) (VExpr.apps f2 args)
        (ret.instList args) := by
  induction ht with
  | nil => intro f1 f2 ret hf; exact hf
  | @cons D a restT restA ha hrest ih =>
    intro f1 f2 ret hf
    have happ : IsDefEqCastB InBound bud env oc U v Γ (.app f1 a) (.app f2 a)
        ((VExpr.foralls restT ret).inst a 0) := .appDF hf ha
    rw [vExpr_foralls_inst a restT ret 0] at happ
    simp only [Nat.zero_add] at happ
    have hres := ih happ
    have hlen : restT.length = restA.length := by simpa using hrest.length_eq.symm
    simpa [VExpr.apps, VExpr.instList, hlen] using hres

/-- Non-vacuous Π-domain transfer property replacing `PiDomEqCastB` (which is `→ False` on every
`env.Closed` via `IsDefEqCastB.bvar` on ill-formed `Γ := [.forallE (.bvar 0) (.sort .zero)]`,
see `obstruct_piDomEqCastB_unsat` in `UnivMetaWhnfRecObs`): transfers any well-typed argument
`a : A2` across two Π-types of the same function `e` (trivially `id` when `A1 = A2`, completely
immune to ill-formed contexts!). -/
@[expose] def PiDomTransferCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {U Γ e A1 B1 A2 B2 a},
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A1 B1) →
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A2 B2) →
    HasTypeCastB InBound bud env oc U v Γ a A2 →
    HasTypeCastB InBound bud env oc U v Γ a A1

/-- Peel an arbitrary `VExpr.foralls tele ret` against `VExpr.apps f args` (for
`args.length = tele.length`) using ONLY non-vacuous `PiDomTransferCastB` + `app_inv`
(**0** `PiDomEqCastB`, **0** `TypeUniq`!). -/
theorem isDefEqCastB_peel_foralls_of_piDom {InBound bud env oc} {v : Nat → Nat}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hPiTr : PiDomTransferCastB InBound bud env oc v) {U : Nat} {Γ : List VExpr} :
    ∀ {tele args : List VExpr} {f ret A : VExpr},
      args.length = tele.length →
      HasTypeCastB InBound bud env oc U v Γ f (VExpr.foralls tele ret) →
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) A →
      TeleTypedCastB InBound bud env oc U v Γ tele args ∧
      HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) (ret.instList args)
  | [], [], _, _, _, _, hf, _ => ⟨.nil, hf⟩
  | [], _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by cases hlen
  | D :: restT, a :: restA, f, ret, A, hlen, hf, happs => by
    have hlen' : restA.length = restT.length := Nat.succ.inj hlen
    obtain ⟨B, C, hfBC, haB⟩ :=
      isDefEqCastB_apps_prefix_inv hcl happ hcur (pre := []) (a := a) (rest := restA) happs
    have haD : HasTypeCastB InBound bud env oc U v Γ a D := hPiTr hf hfBC haB
    have hfa : HasTypeCastB InBound bud env oc U v Γ (.app f a)
        ((VExpr.foralls restT ret).inst a 0) := .appDF hf haD
    rw [vExpr_foralls_inst a restT ret 0] at hfa
    simp only [Nat.zero_add] at hfa
    have hlenM : restA.length = (restT.mapIdx fun i d => d.inst a i).length := by simp [hlen']
    obtain ⟨hrest, hres⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hPiTr hlenM hfa happs
    exact ⟨.cons haD hrest, by simpa [VExpr.apps, VExpr.instList, hlen'] using hres⟩

/-- Prefix peeling of `VExpr.foralls tele ret` when `args.length < tele.length`, exhibiting a
remaining Π-type on `VExpr.apps f args`. -/
theorem isDefEqCastB_peel_foralls_lt_of_piDom {InBound bud env oc} {v : Nat → Nat}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hPiTr : PiDomTransferCastB InBound bud env oc v) {U : Nat} {Γ : List VExpr}
    {tele args : List VExpr} {f ret A : VExpr}
    (hlt : args.length < tele.length)
    (hf : HasTypeCastB InBound bud env oc U v Γ f (VExpr.foralls tele ret))
    (happs : HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) A) :
    ∃ D' R', HasTypeCastB InBound bud env oc U v Γ (VExpr.apps f args) (.forallE D' R') := by
  have hsp : tele = tele.take args.length ++ tele.drop args.length :=
    (List.take_append_drop _ _).symm
  rw [hsp, VExpr.foralls_append] at hf
  have hlen : args.length = (tele.take args.length).length := by simp [Nat.le_of_lt hlt]
  obtain ⟨_, hres⟩ := isDefEqCastB_peel_foralls_of_piDom hcl happ hcur hPiTr hlen hf happs
  cases hd : tele.drop args.length with
  | nil => have := congrArg List.length hd; simp at this; omega
  | cons d0 rest0 =>
    rw [hd] at hres
    obtain ⟨x', y', heq⟩ := vExpr_instList_forallE_exists args d0 (VExpr.foralls rest0 ret)
    exact ⟨x', y', heq ▸ hres⟩

/-- Well-formedness of a dependent binder telescope under 19-rule `HasTypeCastB`. -/
inductive VTelescopeCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (U : Nat) (v : Nat → Nat) :
    List VExpr → List VExpr → Prop where
  | nil {Γ : List VExpr} : VTelescopeCastB InBound bud env oc U v Γ []
  | cons {Γ : List VExpr} {A : VExpr} {rest : List VExpr} {u : VLevel} :
      InBound (u.eval v) →
      HasTypeCastB InBound bud env oc U v Γ A (.sort u) →
      VTelescopeCastB InBound bud env oc U v (A :: Γ) rest →
      VTelescopeCastB InBound bud env oc U v Γ (A :: rest)

theorem vTelescopeWFB_to_castB {InBound bud env oc U v} :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U v Γ tele →
      VTelescopeCastB InBound bud env oc U v Γ tele
  | _, _, .nil => .nil
  | _, _, .cons hB hA hrest => .cons hB (isDefEqB_to_castB hA) (vTelescopeWFB_to_castB hrest)

theorem vTelescopeCastB_subst {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {e0 A0 : VExpr} :
    ∀ {tele : List VExpr} {k : Nat} {Γ Γ' : List VExpr},
      CtxSubstCastB InBound bud env oc U v e0 A0 k Γ Γ' →
      VTelescopeCastB InBound bud env oc U v Γ tele →
      VTelescopeCastB InBound bud env oc U v Γ' (tele.mapIdx fun i d => d.inst e0 (k + i)) ∧
      CtxSubstCastB InBound bud env oc U v e0 A0 (k + tele.length)
        (tele.reverse ++ Γ) ((tele.mapIdx fun i d => d.inst e0 (k + i)).reverse ++ Γ')
  | [], k, Γ, Γ', hs, .nil => ⟨.nil, by simpa using hs⟩
  | A :: rest, k, Γ, Γ', hs, @VTelescopeCastB.cons _ _ _ _ _ _ _ _ _ u hBu hA hrest => by
    have hA' : HasTypeCastB InBound bud env oc U v Γ' (A.inst e0 k) (.sort u) := by
      simpa [HasTypeCastB, VExpr.inst] using hA.subst hcl hcur hs
    have hs1 : CtxSubstCastB InBound bud env oc U v e0 A0 (k + 1) (A :: Γ) (A.inst e0 k :: Γ') :=
      .succ hs
    obtain ⟨hrest', hsEnd⟩ := vTelescopeCastB_subst hcl hcur hs1 hrest
    have hmapEq : (rest.mapIdx fun i d => d.inst e0 (k + 1 + i)) =
        (rest.mapIdx fun i d => d.inst e0 (k + (i + 1))) := by
      rw [List.mapIdx_eq_mapIdx_iff]; intro i _; congr 1; omega
    rw [hmapEq] at hrest' hsEnd
    refine ⟨by rw [List.mapIdx_cons, Nat.add_zero]; exact .cons hBu hA' hrest', ?_⟩
    rw [List.mapIdx_cons, Nat.add_zero, List.reverse_cons, List.reverse_cons,
      List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append]
    simpa [Nat.add_assoc, Nat.add_comm 1] using hsEnd

/-- Wrap a `tele.reverse ++ Γ`-typed body in `VExpr.lams tele body` via `IsDefEqCastB.lamDF`. -/
theorem isDefEqCastB_lamDF_tele {InBound bud env oc U v} :
    ∀ {Γ tele : List VExpr} {body ret : VExpr},
      VTelescopeCastB InBound bud env oc U v Γ tele →
      HasTypeCastB InBound bud env oc U v (tele.reverse ++ Γ) body ret →
      HasTypeCastB InBound bud env oc U v Γ (VExpr.lams tele body) (VExpr.foralls tele ret)
  | _, [], _, _, .nil, hb => hb
  | Γ, A :: rest, body, ret, .cons hBu hA hrest, hb => by
    have hb' : HasTypeCastB InBound bud env oc U v (rest.reverse ++ (A :: Γ)) body ret := by
      simpa [List.reverse_cons, List.append_assoc] using hb
    exact .lamDF hBu hA (isDefEqCastB_lamDF_tele hrest hb')

/-- **Direct Multi-Step `.beta` Reduction Along a Well-Formed Telescope (`0` `BetaOneSoundCastB`,
`0` `PiDomEqCastB`!)**: reduces `VExpr.apps (VExpr.lams tele body) args` directly to
`body.instList args` at `ret.instList args`! -/
theorem isDefEqCastB_beta_lams_tele {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {Γ : List VExpr} :
    ∀ {tele args : List VExpr} {body ret : VExpr},
      VTelescopeCastB InBound bud env oc U v Γ tele →
      HasTypeCastB InBound bud env oc U v (tele.reverse ++ Γ) body ret →
      TeleTypedCastB InBound bud env oc U v Γ tele args →
      IsDefEqCastB InBound bud env oc U v Γ
        (VExpr.apps (VExpr.lams tele body) args) (body.instList args) (ret.instList args)
  | [], [], _, _, .nil, hb, .nil => hb
  | D :: restT, a :: restA, body, ret, .cons hBu hD hrestT, hb, .cons ha hrestA => by
    have hb1 : HasTypeCastB InBound bud env oc U v (restT.reverse ++ (D :: Γ)) body ret := by
      simpa [List.reverse_cons, List.append_assoc] using hb
    have hlamRest : HasTypeCastB InBound bud env oc U v (D :: Γ)
        (VExpr.lams restT body) (VExpr.foralls restT ret) :=
      isDefEqCastB_lamDF_tele hrestT hb1
    have hbeta1 : IsDefEqCastB InBound bud env oc U v Γ
        (.app (.lam D (VExpr.lams restT body)) a)
        ((VExpr.lams restT body).inst a 0)
        ((VExpr.foralls restT ret).inst a 0) :=
      .beta hBu hD hlamRest ha
    rw [vExpr_lams_inst a restT body 0, vExpr_foralls_inst a restT ret 0] at hbeta1
    simp only [Nat.zero_add] at hbeta1
    have hstep1 := isDefEqCastB_apps_of_teleTyped hrestA hbeta1
    obtain ⟨hrestT', hsEnd⟩ := vTelescopeCastB_subst hcl hcur (.zero ha) hrestT
    simp only [Nat.zero_add] at hrestT' hsEnd
    have hbSub := hb1.subst hcl hcur hsEnd
    have hih := isDefEqCastB_beta_lams_tele hcl hcur hrestT' hbSub hrestA
    have hlen : restT.length = restA.length := by simpa using hrestA.length_eq.symm
    have htr := IsDefEqCastB.trans hstep1 hih
    simpa [VExpr.apps, VExpr.lams, VExpr.instList, hlen] using htr

/-- `lkStripMData e = .sort uE` and `TrExprS ... e e'` force `e' = .sort u'`. -/
theorem trExprS_stripMData_sort {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName} {Δ : VLCtx} :
    ∀ {e : LkExpr} {e' : VExpr} {uE : LkLevel} {u' : VLevel},
      TrExprS env lkenv lps Δ e e' →
      lkStripMData e = .sort uE →
      lkLevelToVLevel lps uE = some u' →
      e' = .sort u'
  | .mdata _ ch, e', uE, u', .mdata hch, hst, hl =>
      trExprS_stripMData_sort hch hst hl
  | .sort u, _, uE, u', .sort hu, hst, hl => by
      injection hst with hEq; subst hEq; rw [hu] at hl
      injection hl with hEq'; exact congrArg VExpr.sort hEq'
  | .bvar _, _, _, _, _, hst, _ | .fvar _, _, _, _, _, hst, _
  | .mvar _, _, _, _, _, hst, _ | .const _ _, _, _, _, _, hst, _
  | .app _ _, _, _, _, _, hst, _ | .lam _ _ _ _, _, _, _, _, hst, _
  | .forallE _ _ _ _, _, _, _, _, hst, _ | .letE _ _ _ _ _, _, _, _, _, hst, _
  | .lit _, _, _, _, _, hst, _ | .proj _ _ _, _, _, _, _, hst, _ => by cases hst

/-- Syntactic predicate asserting that a kernel `LkExpr` contains neither `.proj` nor `.letE`
(satisfied by every synthesized recursor rule RHS in `inductive.cpp`). -/
@[expose] def lkExprNoProjNoLet : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => lkExprNoProjNoLet f ∧ lkExprNoProjNoLet a
  | .lam _ t b _ => lkExprNoProjNoLet t ∧ lkExprNoProjNoLet b
  | .forallE _ t b _ => lkExprNoProjNoLet t ∧ lkExprNoProjNoLet b
  | .mdata _ c => lkExprNoProjNoLet c
  | .letE _ _ _ _ _ | .proj _ _ _ => False

theorem lkExprNoProj_of_noProjNoLet : ∀ {e : LkExpr}, lkExprNoProjNoLet e → lkExprNoProj e := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; trivial
  | app _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => intro h; exact ih h
  | letE _ _ _ _ _ _ _ _ | proj _ _ _ _ => intro h; exact False.elim h

theorem lkExprNoProjNoLet_instL_raw (ps : List LkName) (us : List LkLevel) :
    ∀ {e : LkExpr}, lkExprNoProjNoLet e →
      lkExprNoProjNoLet (lkExprInstantiateLParamsRaw e ps us) := by
  intro e; induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _; simp only [lkExprInstantiateLParamsRaw]; trivial
  | app _ _ ih1 ih2 =>
    intro h; simp only [lkExprInstantiateLParamsRaw]; exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
    intro h; simp only [lkExprInstantiateLParamsRaw]; exact ⟨ih1 h.1, ih2 h.2⟩
  | mdata _ _ ih => intro h; simp only [lkExprInstantiateLParamsRaw]; exact ih h
  | letE _ _ _ _ _ _ _ _ | proj _ _ _ _ => intro h; exact False.elim h

private def vLCtxMapInstL_mb (us' : List VLevel) :
    List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl)
  | [] => []
  | (fv?, .vlam ty) :: rs => (fv?, .vlam (ty.instL us')) :: vLCtxMapInstL_mb us' rs
  | (fv?, .vlet ty val) :: rs =>
    (fv?, .vlet (ty.instL us') (val.instL us')) :: vLCtxMapInstL_mb us' rs

private theorem vLCtxLookupBVar_mapInstL_append_mb (us' : List VLevel)
    (es tail : List (Option LkName × VLocalDecl)) :
    ∀ i e', vLCtxLookupBVar es i = some e' →
      vLCtxLookupBVar (vLCtxMapInstL_mb us' es ++ tail) i = some (e'.instL us') := by
  induction es with
  | nil => intro _ _ h; cases h
  | cons p rs ih =>
    rcases p with ⟨fv?, d⟩; cases d with
    | vlam ty =>
      intro i e' h; cases i with
      | zero => simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h; rfl
      | succ j =>
        simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h
        obtain ⟨e0, he0, rfl⟩ := h
        simp only [vLCtxMapInstL_mb, List.cons_append, vLCtxLookupBVar, ih j e0 he0,
          Option.map_some, VExpr.instL_liftN]
    | vlet ty val =>
      intro i e' h; cases i with
      | zero => simp only [vLCtxLookupBVar, Option.some.injEq] at h; subst h; rfl
      | succ j => exact ih j e' h

private theorem vExpr_instL_trLit_mb (us' : List VLevel) :
    ∀ l : LkLiteral, (trLit l).instL us' = trLit l
  | .natVal n => by
    induction n with
    | zero => rfl
    | succ m ih => exact congrArg (VExpr.app vNatSucc) ih
  | .strVal bs => by
    unfold trLit trStrLit
    have hNat : ∀ m, (trNatLit m).instL us' = trNatLit m := fun m => by
      induction m with | zero => rfl | succ k ih => exact congrArg (VExpr.app vNatSucc) ih
    simp only [VExpr.instL, List.map_nil]
    congr 1; generalize lkUtf8CodePoints bs = cps
    induction cps with
    | nil => rfl
    | cons cp rs ih => simp only [List.foldr_cons, VExpr.instL, List.map_nil, List.map_cons,
        VLevel.inst, hNat, ih]

private theorem trExprS_noProjNoLet_instL_raw_aux {env : SpecVEnv} {lkenv : LkEnv}
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel} {Δtail : VLCtx}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us') :
    ∀ {Δ0 : VLCtx} {e : LkExpr} {e' : VExpr},
      lkExprNoProjNoLet e →
      TrExprS env lkenv ps Δ0 e e' →
      Δ0.NoFVars →
      TrExprS env lkenv lps ⟨vLCtxMapInstL_mb us' Δ0.entries ++ Δtail.entries⟩
        (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  intro Δ0 e e' hnp htr hnf
  induction htr with
  | bvar hlu => exact .bvar (vLCtxLookupBVar_mapInstL_append_mb us' _ Δtail.entries _ _ hlu)
  | @fvar _ id _ hlu =>
    have hnone := vLCtxLookupFVar_none_of_noFVars (id := id) hnf
    rw [VLCtx.lookupFVar, hnone] at hlu; cases hlu
  | sort hu => exact .sort (lkLevelToVLevel_substParamsRaw hlen hus hu)
  | const hlv => exact .const (lkLevelsToVLevels_map_substParamsRaw hlen hus hlv)
  | app _ _ ihf iha => exact .app (ihf hnp.1 hnf) (iha hnp.2 hnf)
  | lam _ _ iht ihb =>
    exact .lam (iht hnp.1 hnf)
      (ihb hnp.2 fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hnf x))
  | forallE _ _ iht ihb =>
    exact .forallE (iht hnp.1 hnf)
      (ihb hnp.2 fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ rfl) (hnf x))
  | letE _ _ _ _ _ _ _ _ => exact False.elim hnp
  | lit => rw [vExpr_instL_trLit_mb]; exact .lit
  | mdata _ ih => exact .mdata (ih hnp hnf)
  | proj _ _ _ _ => exact False.elim hnp

/-- Exact `lkExprInstantiateLParamsRaw` translation for `.proj`- and `.letE`-free closed `LkExpr`s
(zero `TrProjInstLSafe` needed!). -/
theorem trExprS_noProjNoLet_instantiateLParamsRaw {env : SpecVEnv} {lkenv : LkEnv}
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel} {Δ : VLCtx}
    {e : LkExpr} {e' : VExpr}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hnp : lkExprNoProjNoLet e) (htr : TrExprS env lkenv ps .empty e e') :
    TrExprS env lkenv lps Δ (lkExprInstantiateLParamsRaw e ps us) (e'.instL us') := by
  have h := trExprS_noProjNoLet_instL_raw_aux (Δtail := Δ) hlen hus hnp htr (fun _ hm => nomatch hm)
  simpa [VLCtx.empty, vLCtxMapInstL_mb] using h

private theorem listRel_levelEquiv_to_vlevels_mb {lps : List LkName} :
    ∀ {us1 us2 : List LkLevel} {us2' : List VLevel},
      ListRel (LkLevelEquivIn lps) us1 us2 → lkLevelsToVLevels lps us2 = some us2' →
      ∃ us1', lkLevelsToVLevels lps us1 = some us1' ∧ VLevel.ListEquiv us2' us1'
  | [], [], _, .nil, h => by cases h; exact ⟨[], rfl, .nil⟩
  | u1 :: r1, u2 :: r2, us2', .cons h1 hr, h => by
    simp only [lkLevelsToVLevels] at h
    cases hu2 : lkLevelToVLevel lps u2 with
    | none => rw [hu2] at h; cases h
    | some u2' =>
      cases hr2 : lkLevelsToVLevels lps r2 with
      | none => rw [hu2, hr2] at h; cases h
      | some rest2' =>
        rw [hu2, hr2] at h; cases h
        obtain ⟨rest1', hrest1, hreq⟩ := listRel_levelEquiv_to_vlevels_mb hr hr2
        rcases h1 with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
        · exact ⟨u2' :: rest1', by simp [lkLevelsToVLevels, hu2, hrest1],
            .cons (VLevel.equiv_refl _) hreq⟩
        · exact ⟨u1' :: rest1', by simp [lkLevelsToVLevels, hu1, hrest1],
            .cons (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hreq⟩

private theorem vLCtxEntries_lookupBVar_defeq_mb {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {i : Nat} {e1 : VExpr}, vLCtxLookupBVar r1 i = some e1 →
      ∃ e2, vLCtxLookupBVar r2 i = some e2 ∧
        (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0) := by
  induction h with
  | nil => intro _ _ h1; cases h1
  | @vlamEq _ ty _ _ _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv _ ty1 _ _ _ _ _ _ _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j =>
      simp only [vLCtxLookupBVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupBVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | vletEq _ ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1; exact ⟨_, rfl, Or.inl rfl⟩
    | succ j => exact ih h1
  | vletConv _ hval ih =>
    intro i e1 h1; cases i with
    | zero =>
      simp only [vLCtxLookupBVar, Option.some.injEq] at h1; subst h1
      exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
    | succ j => exact ih h1

private theorem vLCtxEntries_lookupFVar_defeq_mb {InBound bud env oc U v}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    {r1 r2 : List (Option LkName × VLocalDecl)}
    (h : VLCtxEntriesDefEqCastB InBound bud env oc U v r1 r2) :
    ∀ {id : LkName} {e1 : VExpr}, vLCtxLookupFVar r1 id = some e1 →
      ∃ e2, vLCtxLookupFVar r2 id = some e2 ∧
        (e1 = e2 ∨ ∃ T0, IsDefEqCastB InBound bud env oc U v (vLCtxToVCtx r1) e1 e2 T0) := by
  induction h with
  | nil => intro _ _ h1; cases h1
  | @vlamEq fv? ty _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢
        obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty]) rfl)⟩
  | @vlamConv fv? ty1 _ _ _ _ _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none =>
      simp only [vLCtxLookupFVar, Option.map_eq_some_iff] at h1
      obtain ⟨e1', he1', rfl⟩ := h1; obtain ⟨e2', he2', hrel⟩ := ih he1'
      refine ⟨e2'.liftN 1 0, by simp [vLCtxLookupFVar, he2'], ?_⟩
      rcases hrel with rfl | ⟨T0, hd0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢
        obtain ⟨e1', he1', rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨e2', he2', hrel⟩ := ih he1'
        refine ⟨e2'.liftN 1 0, by simp [he2'], ?_⟩
        rcases hrel with rfl | ⟨T0, hd0⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨T0.liftN 1 0, hd0.liftN hcl hcur (CtxLift.zero (Δ := [ty1]) rfl)⟩
  | @vletEq fv? _ _ _ _ _ _ ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inl rfl⟩
      · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1
  | @vletConv fv? _ _ _ _ _ _ _ hval ih =>
    intro id e1 h1; cases fv? with
    | none => exact ih h1
    | some fv =>
      simp only [vLCtxLookupFVar] at h1 ⊢
      by_cases hfe : (fv == id) = true
      · rw [ite_eq_left hfe] at h1 ⊢; cases h1; exact ⟨_, rfl, Or.inr ⟨_, hval⟩⟩
      · rw [ite_eq_right hfe] at h1 ⊢; exact ih h1

/-- `.proj`-free, `.letE`-free `LkExprLevelEquiv` bridge directly on `TrExprS` + 19-rule
`IsDefEqCastB`! -/
theorem trExprS_noProjNoLet_of_levelEquiv_ctx {InBound bud env oc lkenv} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hconst : DefEqsConstInvB bud env)
    (hlam : ∀ {U Γ A b T}, HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    {lps : List LkName} :
    ∀ {Δ2 Δ1 : VLCtx} {e1 e2 : LkExpr} {e2' T : VExpr},
      VLCtxDefEqCastB InBound bud env oc lps.length v Δ2 Δ1 →
      lkExprNoProjNoLet e2 →
      LkExprLevelEquiv lps e1 e2 →
      TrExprS env lkenv lps Δ2 e2 e2' →
      HasTypeCastB InBound bud env oc lps.length v Δ2.toVCtx e2' T →
      ∃ e1', TrExprS env lkenv lps Δ1 e1 e1' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx e2' e1' T := by
  intro Δ2 Δ1 e1 e2 e2' T hΔ hnp hEq htr2 hT2
  induction hEq generalizing Δ2 Δ1 e2' T with
  | bvar _ =>
    cases htr2 with | bvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ :=
      vLCtxEntries_lookupBVar_defeq_mb hmE.metaCast.closed hmE.curIdx_lt hΔ hlu2
    refine ⟨e1', .bvar hlu1, ?_⟩
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT2
    · exact .defeq_cast hd hT2
  | fvar _ =>
    cases htr2 with | fvar hlu2 =>
    obtain ⟨e1', hlu1, hrel⟩ :=
      vLCtxEntries_lookupFVar_defeq_mb hmE.metaCast.closed hmE.curIdx_lt hΔ hlu2
    refine ⟨e1', .fvar hlu1, ?_⟩
    rcases hrel with rfl | ⟨_, hd⟩
    · exact hT2
    · exact .defeq_cast hd hT2
  | mvar _ => cases htr2
  | sort hlu =>
    cases htr2 with | sort hu2 =>
    rcases hlu with rfl | ⟨heval, ⟨u1', hu1⟩, _⟩
    · exact ⟨_, .sort hu2, hT2⟩
    · have hB := hmE.sort_inv hT2
      have hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx (.sort _) (.sort u1')
          (.sort (.succ _)) :=
        .sortDF (lkLevelToVLevel_wf hu2) (lkLevelToVLevel_wf hu1)
          (lkLevelToVLevel_eval_equiv hu2 hu1 fun ρ => (heval ρ).symm) hB
      exact ⟨.sort u1', .sort hu1, .defeq_cast hdeq hT2⟩
  | const nm hrel =>
    cases htr2 with | const hus2 =>
    obtain ⟨us1', hus1, hleq⟩ := listRel_levelEquiv_to_vlevels_mb hrel hus2
    obtain ⟨ci, hc, hlen2, hok2⟩ := isDefEqCastB_const_inv hconst hT2
    have hlen1 : us1'.length = ci.uvars := (VLevel.listEquiv_length hleq).symm.trans hlen2
    have hdeq : IsDefEqCastB InBound bud env oc lps.length v Δ2.toVCtx
        (.const (lkNameToVName nm) _) (.const (lkNameToVName nm) us1') (ci.type.instL _) :=
      .constDF hc hlen2 hlen1 (lkLevelsToVLevels_wf hus2).2 (lkLevelsToVLevels_wf hus1).2 hleq hok2
    exact ⟨.const (lkNameToVName nm) us1', .const hus1, .defeq_cast hdeq hT2⟩
  | app _ _ ihf iha =>
    cases htr2 with | app hf2 ha2 =>
    obtain ⟨A, B, hTf2, hTa2⟩ := hmE.metaCast.app_inv hT2
    obtain ⟨f1', htrF1, hdeqF⟩ := ihf hΔ hnp.1 hf2 hTf2
    obtain ⟨a1', htrA1, hdeqA⟩ := iha hΔ hnp.2 ha2 hTa2
    exact ⟨.app f1' a1', .app htrF1 htrA1, .defeq_cast (.appDF hdeqF hdeqA) hT2⟩
  | lam _ _ _ _ iht ihb =>
    cases htr2 with | lam ht2 hb2 =>
    obtain ⟨uA, B, hBuA, hAT, hBT⟩ := hlam hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hΔ hnp.1 ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb (.vlamConv hΔ hBuA hdeqT) hnp.2 hb2 hBT
    exact ⟨.lam t1' b1', .lam htrT1 htrB1, .defeq_cast (.lamDF hBuA hdeqT hdeqB) hT2⟩
  | forallE _ _ _ _ iht ihb =>
    cases htr2 with | forallE ht2 hb2 =>
    obtain ⟨uA, hBuA, hAT⟩ := hmE.metaCast.pi_inv hT2
    obtain ⟨uB, hBuB, hBT⟩ := hmE.metaCast.pi_inv_cod hT2
    obtain ⟨t1', htrT1, hdeqT⟩ := iht hΔ hnp.1 ht2 hAT
    obtain ⟨b1', htrB1, hdeqB⟩ := ihb (.vlamConv hΔ hBuA hdeqT) hnp.2 hb2 hBT
    exact ⟨.forallE t1' b1', .forallE htrT1 htrB1,
      .defeq_cast (.forallEDF hBuA hBuB hdeqT hdeqB) hT2⟩
  | letE _ _ _ _ _ _ _ _ => exact False.elim hnp
  | lit _ => cases htr2; exact ⟨_, .lit, hT2⟩
  | mdata _ _ ih =>
    cases htr2 with | mdata h2 =>
    obtain ⟨e1', htr1, hdeq⟩ := ih hΔ hnp h2 hT2
    exact ⟨e1', .mdata htr1, hdeq⟩
  | proj _ _ _ _ => exact False.elim hnp

private theorem lkExprLevelsValid_of_trExprS {env : SpecVEnv} {lkenv : LkEnv}
    {ps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e' : VExpr},
      TrExprS env lkenv ps Δ e e' → LkExprLevelsValid ps e := by
  intro Δ e e' htr; induction htr with
  | bvar _ | fvar _ | lit => trivial
  | sort hu => exact ⟨_, hu⟩
  | const hus => exact ⟨_, hus⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | mdata _ ih | proj _ _ _ ih => exact ih

/-- Direct universe-instantiation theorem for `LkExpr.instantiateLParamsPure` on closed
`.proj`-free, `.letE`-free kernel expressions (`rule.rhs` of recursors!). -/
theorem trExprS_noProjNoLet_instantiateLParamsPure {InBound bud env oc lkenv} {v : Nat → Nat}
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hconst : DefEqsConstInvB bud env)
    (hlam : ∀ {U Γ A b T}, HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
      ∃ uA B, InBound (uA.eval v) ∧ HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env oc U v (A :: Γ) b B)
    {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel}
    {Δ : VLCtx} {e : LkExpr} {e0 T : VExpr}
    (hlen : us.length = ps.length) (hus : lkLevelsToVLevels lps us = some us')
    (hnp : lkExprNoProjNoLet e) (htr0 : TrExprS env lkenv ps .empty e e0)
    (hT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (e0.instL us') T) :
    ∃ rhs',
      TrExprS env lkenv lps Δ (e.instantiateLParamsPure ps us) rhs' ∧
      IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (e0.instL us') rhs' T := by
  have htrRaw := trExprS_noProjNoLet_instantiateLParamsRaw (Δ := Δ) hlen hus hnp htr0
  have heqv := lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus
    (lkExprLevelsValid_of_trExprS htr0)
  exact trExprS_noProjNoLet_of_levelEquiv_ctx hmE hconst hlam (VLCtxDefEqCastB.refl Δ)
    (lkExprNoProjNoLet_instL_raw ps us hnp) heqv htrRaw hT

/-! ## 3. Semantic Inductive-vs-Sort Disjointness & `Quot` `lam_inv` -/

/-- **Unconditional Semantic Inductive-vs-Sort Disjointness (`indFamilyX_ne_USetoid`)**:
in ANY `SemHierarchy InBound`, an inductive type family `indFamilyX H M decl d us psRev idxsRev`
is NEVER equal to any universe setoid `H.USetoid k hk`! -/
theorem indFamilyX_ne_USetoid {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (M : ConstInterp H) (decl : VInductDecl) (d : Nat) (us : List Nat)
    (psRev idxsRev : List H.Val) (k : Nat) (hk : InBound k) :
    indFamilyX H M decl d us psRev idxsRev ≠ H.USetoid k hk := by
  intro hEq
  have hPFmem : H.mem H.propFalse (H.car (H.USetoid k hk)) :=
    H.mem_USetoid_of_le (Nat.zero_le k) (hk1 := H.inBound_zero) (hk2 := hk)
      (H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inl rfl)))
  have hPTmem : H.mem H.propTrue (H.car (H.USetoid k hk)) :=
    H.mem_USetoid_of_le (Nat.zero_le k) (hk1 := H.inBound_zero) (hk2 := hk)
      (H.mem_USetoid_zero.mpr (H.mem_propSet.mpr (Or.inr rfl)))
  rw [← hEq] at hPFmem hPTmem
  unfold indFamilyX at hPFmem hPTmem
  by_cases hz : decl.level.eval (fun i => us.getD i 0) = 0
  · rw [ite_eq_left hz] at hPFmem hPTmem
    unfold propOfPred at hPFmem hPTmem
    by_cases hp : Nonempty (PropNode H M decl (fun i => us.getD i 0)
        (canonTele H M (fun i => us.getD i 0) [] decl.params psRev.reverse).reverse d
        (canonTele H M (fun i => us.getD i 0) psRev
          (decl.types.getD d ⟨.anonymous, [], []⟩).indices idxsRev.reverse))
    · rw [dite_eq_left hp] at hPFmem hPTmem
      rw [SemHierarchy.propTrue, SemHierarchy.sDisc, H.car_mkSetoid,
        H.mem_singleton] at hPFmem hPTmem
      exact H.propFalse_ne_propTrue (hPFmem.trans hPTmem.symm)
    · rw [dite_eq_right hp] at hPFmem
      rw [SemHierarchy.propFalse, SemHierarchy.sDisc, H.car_mkSetoid] at hPFmem
      exact H.not_mem_empty _ hPFmem
  · rw [ite_eq_right hz] at hPFmem
    rw [SemHierarchy.sDisc, H.car_mkSetoid, H.mem_sep] at hPFmem
    have hfstNe : ∀ {w d' idxs'},
        ValidNode H M decl (fun i => us.getD i 0)
          (canonTele H M (fun i => us.getD i 0) [] decl.params psRev.reverse).reverse w d' idxs' →
        H.fst w ≠ H.empty := by
      intro w d' idxs' hvn; cases hvn with
      | mk _ _ _ _ _ => rw [H.fst_pair]; exact H.pair_ne_empty _ _
    have hFst : H.fst H.propFalse = H.empty := by
      rw [SemHierarchy.propFalse, SemHierarchy.sDisc, SemHierarchy.mkSetoid, H.fst_pair]
    exact hfstNe hPFmem.2 hFst

/-- Helper: `TypeCompat H T (H.USetoid k hk)` forces `∃ k' hk', T = H.USetoid k' hk'`. -/
theorem typeCompat_eq_USetoid_left {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {T : H.Val} {k : Nat} {hk : InBound k}
    (hc : TypeCompat H T (H.USetoid k hk)) :
    ∃ k' hk', T = H.USetoid k' hk' := by
  generalize hU : H.USetoid k hk = U at hc
  cases hc with
  | refl => exact ⟨k, hk, hU.symm⟩
  | sort => exact ⟨_, _, rfl⟩
  | sPi _ hRb _ _ _ _ _ => exact False.elim (sPi_ne_USetoid hRb hU.symm)

private theorem inBound_max_mb {InBound : Nat → Prop} (_hIB : InBoundWf InBound)
    {a b : Nat} (ha : InBound a) (hb : InBound b) : InBound (max a b) := by
  by_cases h : a ≤ b
  · rwa [Nat.max_eq_right h]
  · rwa [Nat.max_eq_left (by omega)]

/-- Explicit typing of `vQuotLiftDefEq`'s outer lambda domain and body under `+1` headroom
(`InBound (u + 1) ∧ InBound (w + 1)`), proving `DefEqsLamInvCastB` for `vQuotLiftDefEq`! -/
theorem vQuotLiftDefEq_lam_inv {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hqi : QuotInitialized env)
    {u w : Nat}
    (hBu1 : InBound (u + 1)) (hBw1 : InBound (w + 1))
    (hOkEq : bud.okConst vNameEq [w])
    (hOkQMk : bud.okConst vNameQuotMk [u])
    (hOkQL : bud.okConst vNameQuotLift [u, w])
    (hEqC : env.constants vNameEq = some ⟨1, vEqType⟩) :
    let v := fun i => ([u, w] : List Nat).getD i 0
    (∀ A b, vQuotLiftDefEq.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc 2 v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc 2 v [A] b B) ∧
    (∀ A b, vQuotLiftDefEq.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc 2 v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc 2 v [A] b B) := by
  intro v
  have hBu : InBound u := hIB.2.2 (Nat.le_succ u) hBu1
  have hBw : InBound w := hIB.2.2 (Nat.le_succ w) hBw1
  have hBu1M : InBound (max u 1) := inBound_max_mb hIB hBu hIB.2.1
  have hBuu1M : InBound (max u (max u 1)) := inBound_max_mb hIB hBu hBu1M
  have hBimaxUW : InBound ((VLevel.imax (.param 0) (.param 1)).eval v) := by
    simp only [v, VLevel.eval, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hw0 : w = 0
    · simp [hw0, hIB.1]
    · simp only [hw0, ↓reduceIte]; exact inBound_max_mb hIB hBu hBw
  have hwf0 : (VLevel.param 0).WF 2 := by change 0 < 2; omega
  have hwf1 : (VLevel.param 1).WF 2 := by change 1 < 2; omega
  have hS0 : HasTypeCastB InBound bud env oc 2 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF hwf0 hwf0 (fun _ => rfl) (by simpa [v, VLevel.eval] using hBu1)
  have hRelTy : HasTypeCastB InBound bud env oc 2 v [.sort (.param 0)] vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) := by
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu)
      (by simpa [v, VLevel.eval] using hBu1M) (.bvar .zero) ?_
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu) hIB.2.1 (.bvar (.succ .zero)) ?_
    exact .sortDF trivial trivial (fun _ => rfl) hIB.2.1
  have hBRel : InBound ((VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))).eval v) := by
    simpa [v, VLevel.eval] using hBuu1M
  have hS1 : HasTypeCastB InBound bud env oc 2 v [vQuotRelTy, .sort (.param 0)]
      (.sort (.param 1)) (.sort (.succ (.param 1))) :=
    .sortDF hwf1 hwf1 (fun _ => rfl) (by simpa [v, VLevel.eval] using hBw1)
  have hFTy : HasTypeCastB InBound bud env oc 2 v
      [.sort (.param 1), vQuotRelTy, .sort (.param 0)]
      (.forallE (.bvar 2) (.bvar 1)) (.sort (.imax (.param 0) (.param 1))) :=
    .forallEDF (by simpa [v, VLevel.eval] using hBu) (by simpa [v, VLevel.eval] using hBw)
      (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hSanTy : HasTypeCastB InBound bud env oc 2 v
      [.forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
      vQuotLiftSanity (.sort (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))) := by
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu) hIB.1
      (.bvar (.succ (.succ (.succ .zero)))) ?_
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu) hIB.1
      (.bvar (.succ (.succ (.succ (.succ .zero))))) ?_
    have hrab : HasTypeCastB InBound bud env oc 2 v
        [.bvar 4, .bvar 3, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
          .sort (.param 0)]
        (VExpr.apps (.bvar 4) [.bvar 1, .bvar 0]) (.sort .zero) := by
      have hr : HasTypeCastB InBound bud env oc 2 v
          [.bvar 4, .bvar 3, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
            .sort (.param 0)]
          (.bvar 4) (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
        .bvar (.succ (.succ (.succ (.succ .zero))))
      have hra := IsDefEqCastB.appDF hr (.bvar (.succ .zero))
      exact .appDF hra (.bvar .zero)
    refine .forallEDF hIB.1 hIB.1 hrab ?_
    let Γ7 : List VExpr :=
      [VExpr.apps (.bvar 4) [.bvar 1, .bvar 0], .bvar 4, .bvar 3,
        .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
    have hEqConst : HasTypeCastB InBound bud env oc 2 v Γ7
        (.const vNameEq [.param 1]) (vEqType.instL [.param 1]) :=
      .constDF hEqC rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf1)
        (fun l hl => by simp at hl; subst hl; exact hwf1) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkEq)
    have hf7 : HasTypeCastB InBound bud env oc 2 v Γ7
        (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) :=
      .bvar (.succ (.succ (.succ .zero)))
    have hfa : HasTypeCastB InBound bud env oc 2 v Γ7
        (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
      simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hf7 (.bvar (.succ (.succ .zero)))
    have hfb : HasTypeCastB InBound bud env oc 2 v Γ7
        (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
      simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hf7 (.bvar (.succ .zero))
    have h1 := IsDefEqCastB.appDF hEqConst (.bvar (.succ (.succ (.succ (.succ .zero)))))
    have h2 := IsDefEqCastB.appDF h1 hfa
    exact .appDF h2 hfb
  have hATy : HasTypeCastB InBound bud env oc 2 v
      [vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
        .sort (.param 0)]
      (.bvar 4) (.sort (.param 0)) :=
    .bvar (.succ (.succ (.succ (.succ .zero))))
  let Γ6 : List VExpr :=
    [.bvar 4, vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
      .sort (.param 0)]
  have hRhsBody : HasTypeCastB InBound bud env oc 2 v Γ6 (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    have hf6 : HasTypeCastB InBound bud env oc 2 v Γ6
        (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) :=
      .bvar (.succ (.succ .zero))
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.appDF hf6 (.bvar .zero)
  have hLhsBody : HasTypeCastB InBound bud env oc 2 v Γ6
      (VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]])
      (.bvar 3) := by
    have hQLC : HasTypeCastB InBound bud env oc 2 v Γ6
        (.const vNameQuotLift [.param 0, .param 1]) (vQuotLiftType.instL [.param 0, .param 1]) :=
      .constDF hqi.2.2.1 rfl rfl
        (fun l hl => by simp at hl; rcases hl with rfl | rfl; exact hwf0; exact hwf1)
        (fun l hl => by simp at hl; rcases hl with rfl | rfl; exact hwf0; exact hwf1)
        (VLevel.listEquiv_refl _) (by simpa [v, VLevel.eval] using hOkQL)
    have hMkC : HasTypeCastB InBound bud env oc 2 v Γ6
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .constDF hqi.2.1 rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (fun l hl => by simp at hl; subst hl; exact hwf0) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkQMk)
    have hMk1 := IsDefEqCastB.appDF hMkC (.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
    have hMk2 := IsDefEqCastB.appDF hMk1 (.bvar (.succ (.succ (.succ (.succ .zero)))))
    have hMk3 := IsDefEqCastB.appDF hMk2 (.bvar .zero)
    have hL1 := IsDefEqCastB.appDF hQLC (.bvar (.succ (.succ (.succ (.succ (.succ .zero))))))
    have hL2 := IsDefEqCastB.appDF hL1 (.bvar (.succ (.succ (.succ (.succ .zero)))))
    have hL3 := IsDefEqCastB.appDF hL2 (.bvar (.succ (.succ (.succ .zero))))
    have hL4 := IsDefEqCastB.appDF hL3 (.bvar (.succ (.succ .zero)))
    have hL5 := IsDefEqCastB.appDF hL4 (.bvar (.succ .zero))
    exact .appDF hL5 hMk3
  refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
  · simp only [vQuotLiftDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil] at hc
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    exact ⟨.succ (.param 0), _, by simpa [v, VLevel.eval] using hBu1, hS0,
      .lamDF hBRel hRelTy (.lamDF (by simpa [v, VLevel.eval] using hBw1) hS1
        (.lamDF hBimaxUW hFTy
          (.lamDF (by simpa [v, VLevel.eval] using hIB.1) hSanTy
            (.lamDF (by simpa [v, VLevel.eval] using hBu) hATy hLhsBody))))⟩
  · simp only [vQuotLiftDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil] at hc
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    exact ⟨.succ (.param 0), _, by simpa [v, VLevel.eval] using hBu1, hS0,
      .lamDF hBRel hRelTy (.lamDF (by simpa [v, VLevel.eval] using hBw1) hS1
        (.lamDF hBimaxUW hFTy
          (.lamDF (by simpa [v, VLevel.eval] using hIB.1) hSanTy
            (.lamDF (by simpa [v, VLevel.eval] using hBu) hATy hRhsBody))))⟩

/-- Explicit typing of `vQuotIndDefEq`'s outer lambda domain and body under `+1` headroom
(`InBound (u + 1)`), proving `DefEqsLamInvCastB` for `vQuotIndDefEq`! -/
theorem vQuotIndDefEq_lam_inv {InBound : Nat → Prop} {bud : VBudget} {env : SpecVEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hIB : InBoundWf InBound) (hqi : QuotInitialized env)
    {u : Nat}
    (hBu1 : InBound (u + 1))
    (hOkQ : bud.okConst vNameQuot [u])
    (hOkQMk : bud.okConst vNameQuotMk [u])
    (hOkQI : bud.okConst vNameQuotInd [u]) :
    let v := fun i => ([u] : List Nat).getD i 0
    (∀ A b, vQuotIndDefEq.lhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc 1 v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc 1 v [A] b B) ∧
    (∀ A b, vQuotIndDefEq.rhs = .lam A b →
      ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env oc 1 v [] A (.sort uA) ∧
        HasTypeCastB InBound bud env oc 1 v [A] b B) := by
  intro v
  have hBu : InBound u := hIB.2.2 (Nat.le_succ u) hBu1
  have hB1u : InBound (max 1 u) := inBound_max_mb hIB hIB.2.1 hBu
  have hBu1M : InBound (max u 1) := inBound_max_mb hIB hBu hIB.2.1
  have hBuu1M : InBound (max u (max u 1)) := inBound_max_mb hIB hBu hBu1M
  have hB1u1M : InBound (max (max 1 u) 1) := inBound_max_mb hIB hB1u hIB.2.1
  have hwf0 : (VLevel.param 0).WF 1 := by change 0 < 1; omega
  have hS0 : HasTypeCastB InBound bud env oc 1 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF hwf0 hwf0 (fun _ => rfl) (by simpa [v, VLevel.eval] using hBu1)
  have hRelTy : HasTypeCastB InBound bud env oc 1 v [.sort (.param 0)] vQuotRelTy
      (.sort (.imax (.param 0) (.imax (.param 0) (.succ .zero)))) := by
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu)
      (by simpa [v, VLevel.eval] using hBu1M) (.bvar .zero) ?_
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu) hIB.2.1 (.bvar (.succ .zero)) ?_
    exact .sortDF trivial trivial (fun _ => rfl) hIB.2.1
  have hBRel : InBound ((VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))).eval v) := by
    simpa [v, VLevel.eval] using hBuu1M
  let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  let betaTy := VExpr.forallE quotApp2 (.sort .zero)
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  have hQuotApp2 : HasTypeCastB InBound bud env oc 1 v [vQuotRelTy, .sort (.param 0)]
      quotApp2 (.sort (.max (.succ .zero) (.param 0))) := by
    have hQC : HasTypeCastB InBound bud env oc 1 v [vQuotRelTy, .sort (.param 0)]
        (.const vNameQuot [.param 0]) (vQuotType.instL [.param 0]) :=
      .constDF hqi.1 rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (fun l hl => by simp at hl; subst hl; exact hwf0) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkQ)
    exact .appDF (.appDF hQC (.bvar (.succ .zero))) (.bvar .zero)
  have hBetaTy : HasTypeCastB InBound bud env oc 1 v [vQuotRelTy, .sort (.param 0)]
      betaTy (.sort (.imax (.max (.succ .zero) (.param 0)) (.succ .zero))) :=
    .forallEDF (by simpa [v, VLevel.eval] using hB1u) hIB.2.1 hQuotApp2
      (.sortDF trivial trivial (fun _ => rfl) hIB.2.1)
  have hBBeta : InBound ((VLevel.imax (.max (.succ .zero) (.param 0)) (.succ .zero)).eval v) := by
    simpa [v, VLevel.eval] using hB1u1M
  have hAllQuot : HasTypeCastB InBound bud env oc 1 v [betaTy, vQuotRelTy, .sort (.param 0)]
      allQuot (.sort (.imax (.param 0) .zero)) := by
    refine .forallEDF (by simpa [v, VLevel.eval] using hBu) hIB.1 (.bvar (.succ (.succ .zero))) ?_
    have hMkC : HasTypeCastB InBound bud env oc 1 v
        [.bvar 2, betaTy, vQuotRelTy, .sort (.param 0)]
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .constDF hqi.2.1 rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (fun l hl => by simp at hl; subst hl; exact hwf0) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkQMk)
    have hMk3 := IsDefEqCastB.appDF
      (.appDF (.appDF hMkC (.bvar (.succ (.succ (.succ .zero))))) (.bvar (.succ (.succ .zero))))
      (.bvar .zero)
    exact .appDF (.bvar (.succ .zero)) hMk3
  have hATy : HasTypeCastB InBound bud env oc 1 v [allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
      (.bvar 3) (.sort (.param 0)) :=
    .bvar (.succ (.succ (.succ .zero)))
  let Γ5 : List VExpr := [.bvar 3, allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
  have hRhsBody : HasTypeCastB InBound bud env oc 1 v Γ5 (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 2)
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0])) := by
    have hh5 : HasTypeCastB InBound bud env oc 1 v Γ5 (.bvar 1)
        (.forallE (.bvar 4) (.app (.bvar 3)
          (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]))) :=
      .bvar (.succ .zero)
    simpa [HasTypeCastB, VExpr.inst, VExpr.apps, VExpr.liftN] using
      IsDefEqCastB.appDF hh5 (.bvar .zero)
  have hLhsBody : HasTypeCastB InBound bud env oc 1 v Γ5
      (VExpr.apps (.const vNameQuotInd [.param 0])
        [.bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]])
      (.app (.bvar 2)
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0])) := by
    have hQIC : HasTypeCastB InBound bud env oc 1 v Γ5
        (.const vNameQuotInd [.param 0]) (vQuotIndType.instL [.param 0]) :=
      .constDF hqi.2.2.2.1 rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (fun l hl => by simp at hl; subst hl; exact hwf0) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkQI)
    have hMkC : HasTypeCastB InBound bud env oc 1 v Γ5
        (.const vNameQuotMk [.param 0]) (vQuotMkType.instL [.param 0]) :=
      .constDF hqi.2.1 rfl rfl (fun l hl => by simp at hl; subst hl; exact hwf0)
        (fun l hl => by simp at hl; subst hl; exact hwf0) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hOkQMk)
    have hMk3 := IsDefEqCastB.appDF
      (.appDF (.appDF hMkC (.bvar (.succ (.succ (.succ (.succ .zero))))))
        (.bvar (.succ (.succ (.succ .zero))))) (.bvar .zero)
    have hI1 := IsDefEqCastB.appDF hQIC (.bvar (.succ (.succ (.succ (.succ .zero)))))
    have hI2 := IsDefEqCastB.appDF hI1 (.bvar (.succ (.succ (.succ .zero))))
    have hI3 := IsDefEqCastB.appDF hI2 (.bvar (.succ (.succ .zero)))
    have hI4 := IsDefEqCastB.appDF hI3 (.bvar (.succ .zero))
    exact .appDF hI4 hMk3
  refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
  · simp only [vQuotIndDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil] at hc
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    exact ⟨.succ (.param 0), _, by simpa [v, VLevel.eval] using hBu1, hS0,
      .lamDF hBRel hRelTy (.lamDF hBBeta hBetaTy
        (.lamDF (by simpa [v, VLevel.eval] using hIB.1) hAllQuot
          (.lamDF (by simpa [v, VLevel.eval] using hBu) hATy hLhsBody)))⟩
  · simp only [vQuotIndDefEq, VExpr.lams, List.foldr_cons, List.foldr_nil] at hc
    injection hc with hAeq hbeq; subst hAeq; subst hbeq
    exact ⟨.succ (.param 0), _, by simpa [v, VLevel.eval] using hBu1, hS0,
      .lamDF hBRel hRelTy (.lamDF hBBeta hBetaTy
        (.lamDF (by simpa [v, VLevel.eval] using hIB.1) hAllQuot
          (.lamDF (by simpa [v, VLevel.eval] using hBu) hATy hRhsBody)))⟩

/-! ## 4. Minimal `LkEnvRecWf`, `NatOpsEnvSoundCastB`, `WhnfRecSpineMetaCastB`, &
`WhnfRecCicRulesCastBLinked` -/

/-- Minimal closed-0 `Nat.*` reduction soundness predicate guarded per-operation by declaration
presence (`env.constants fnm ≠ none`). Automatically `True` for every undeclared `Nat.*` op,
while `Nat.succ` needs ZERO assumptions! -/
structure NatOpsEnvSoundCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) : Prop where
  nat_binop_closed0 :
    ∀ {op : BitVec 32} {fnm : LkName} (a b : Nat),
      (LkNatBinOpMatch op fnm ∨
        (op = 8#32 ∧ fnm = lkStrName2 "Nat" "pow") ∨
        (op = 14#32 ∧ fnm = lkStrName2 "Nat" "shiftLeft")) →
      env.constants (lkNameToVName fnm) ≠ none →
      bud.okConst (lkNameToVName fnm) [] →
      IsDefEqCastB InBound bud env oc 0 (fun _ => 0) []
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
        (trNatLit (UnivTcWhnfDeepWpBase.lkNatBinOpEval op a b))
        (.const vNameNat [])
  nat_pred_closed0 :
    ∀ {op : BitVec 32} {fnm : LkName} (a b : Nat),
      LkNatPredMatch op fnm →
      env.constants (lkNameToVName fnm) ≠ none →
      bud.okConst (lkNameToVName fnm) [] →
      IsDefEqCastB InBound bud env oc 0 (fun _ => 0) []
        (.app (.app (.const (lkNameToVName fnm) []) (trNatLit a)) (trNatLit b))
        (vBoolCtor (UnivTcWhnfDeepWpBase.lkNatPredEval op a b))
        (.const vNameBool [])

/-- Clean, minimal, inhabited `LkEnv` decoder & inductive-correspondence invariant isolating ONLY
the syntactic representation bounds and `AddInduct` correspondence genuinely NOT implied by
`TrEnvCastB` alone (see `obstruct_trEnvCastB_not_recWf`). -/
structure LkEnvRecWf (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) : Prop where
  rec_idx_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 - 1
  rec_lparams_len_lt :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      rv.toConstantVal.levelParams.length < 2 ^ 64
  rec_rule_rhs_reduced :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprLevelsReduced rule.rhs
  rec_rule_rhs_noProjNoLet :
    ∀ {recNm : LkName} {rv : LkRecursorVal} {rule : LkRecursorRule},
      lkenv.find? recNm = some (.recInfo rv) →
      rule ∈ rv.rules → lkExprNoProjNoLet rule.rhs
  ctor_nfields_lt :
    ∀ {ctorNm : LkName} {cv : LkConstructorVal},
      lkenv.find? ctorNm = some (.ctorInfo cv) →
      cv.numFields < 2 ^ 63
  induct_corr :
    ∀ {indNm : LkName} {iv : LkInductiveVal},
      lkenv.find? indNm = some (.inductInfo iv) →
      ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        let it := decl.types[d]'hd
        iv.toConstantVal.name = indNm ∧
        lkNameToVName indNm = it.name ∧
        iv.numParams = decl.numParams ∧
        iv.numIndices = it.indices.length ∧
        iv.isRec = decl.isRec ∧
        iv.ctors.length = it.ctors.length ∧
        (iv.hasEta = true → decl.isNonRecStruct = true ∧ decl.largeElim = true) ∧
        (∃ env0, env0.LE env ∧ decl.WF env0) ∧
        (∀ df ∈ decl.allDefEqs, env.defeqs df) ∧
        env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ ∧
        env.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr d it⟩ ∧
        IndBudSyncedFor InBound bud env decl ∧
        (∀ (ci : Nat) (hci : ci < it.ctors.length) (hci' : ci < iv.ctors.length),
          let cNm := iv.ctors[ci]'hci'
          ∃ cv : LkConstructorVal,
            lkenv.find? cNm = some (.ctorInfo cv) ∧
            lkNameToVName cNm = (it.ctors[ci]'hci).name ∧
            cv.induct = indNm ∧
            cv.numParams = decl.numParams ∧
            cv.numFields = (it.ctors[ci]'hci).fields.length ∧
            env.constants (it.ctors[ci]'hci).name =
              some ⟨decl.uvars, decl.ctorTypeExpr it (it.ctors[ci]'hci)⟩)
  ctor_in_induct :
    ∀ {mkNm : LkName} {cv : LkConstructorVal} {iv : LkInductiveVal},
      lkenv.find? mkNm = some (.ctorInfo cv) →
      lkenv.find? cv.induct = some (.inductInfo iv) →
      mkNm ∈ iv.ctors
  rec_corr :
    ∀ {recNm : LkName} {rv : LkRecursorVal},
      lkenv.find? recNm = some (.recInfo rv) →
      ∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
        let it := decl.types[d]'hd
        lkNameToVName recNm = it.name.mkRec ∧
        lkNameToVName (UnivTcWhnfDeepWpBase.lkRecMajorInductName rv) = it.name ∧
        rv.numParams = decl.numParams ∧
        rv.numMotives = decl.types.length ∧
        rv.numMinors = decl.allCtors.length ∧
        rv.numIndices = it.indices.length ∧
        rv.k = decl.isK ∧
        (∃ env0, env0.LE env ∧ decl.WF env0) ∧
        (∀ df ∈ decl.allDefEqs, env.defeqs df) ∧
        env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ ∧
        env.constants it.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr d it⟩ ∧
        IndBudSyncedFor InBound bud env decl ∧
        ∀ rule ∈ rv.rules,
          ∃ (ci : Nat) (hci : ci < it.ctors.length) (rhs0 : VExpr),
            let vC := it.ctors[ci]'hci
            let vRule := decl.mkRecRule (decl.minorIdxOf d ci) vC
            lkNameToVName rule.ctor = vC.name ∧
            rule.nfields = vC.fields.length ∧
            env.constants vC.name = some ⟨decl.uvars, decl.ctorTypeExpr it vC⟩ ∧
            TrExprS env lkenv rv.toConstantVal.levelParams .empty rule.rhs rhs0 ∧
            (∀ (lps : List LkName) (v : Nat → Nat) (Γ : List VExpr) (recUs' : List VLevel)
                (T : VExpr),
              recUs'.length = decl.recUvars → (∀ l ∈ recUs', l.WF lps.length) →
              HasTypeCastB InBound bud env oc lps.length v Γ (vRule.rhs.instL recUs') T →
              IsDefEqCastB InBound bud env oc lps.length v Γ
                (vRule.rhs.instL recUs') (rhs0.instL recUs') T)

theorem lkEnvRecWf_empty {InBound : Nat → Prop} {bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
    LkEnvRecWf InBound bud Spec.VEnv.empty oc {} where
  rec_idx_lt := fun h => by cases h
  rec_lparams_len_lt := fun h => by cases h
  rec_rule_rhs_reduced := fun h => by cases h
  rec_rule_rhs_noProjNoLet := fun h => by cases h
  ctor_nfields_lt := fun h => by cases h
  induct_corr := fun h => by cases h
  ctor_in_induct := fun h => by cases h
  rec_corr := fun h => by cases h

/-- Clean minimal, non-vacuous pure CIC spine/injectivity metatheory bundle over 19-rule
`IsDefEqCastB` isolating the exact 8 Church-Rosser-dependent properties needed by the semantic
WHNF/Recursor reduction rules (ALL guarded against `IsDefEqCastB.bvar` on ill-formed contexts `Γ`,
with ZERO `PiDomEqCastB`!). -/
structure WhnfRecSpineMetaCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop where
  pi_dom_transfer : PiDomTransferCastB InBound bud env oc v
  lam_inv : ∀ {U Γ A b T},
    HasTypeCastB InBound bud env oc U v Γ (.lam A b) T →
    ∃ uA B, InBound (uA.eval v) ∧
      HasTypeCastB InBound bud env oc U v Γ A (.sort uA) ∧
      HasTypeCastB InBound bud env oc U v (A :: Γ) b B
  pi_sort_disj : ∀ {U Γ e A B w},
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
    HasTypeCastB InBound bud env oc U v Γ e (.sort w) → False
  pi_ind_disj : ∀ {U Γ e A B I ls args},
    (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
    HasTypeCastB InBound bud env oc U v Γ e (.forallE A B) →
    HasTypeCastB InBound bud env oc U v Γ e (VExpr.apps (.const I ls) args) → False
  sort_ind_disj : ∀ {U Γ u' I ls args},
    (∃ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = I ∧
      env.constants I = some ⟨decl.uvars, decl.indTypeExpr (decl.types[d]'hd)⟩) →
    HasTypeCastB InBound bud env oc U v Γ (.sort u') (VExpr.apps (.const I ls) args) → False
  quot_inj : ∀ {U Γ x u1 u2 α1 α2 r1 r2},
    QuotInitialized env →
    HasTypeCastB InBound bud env oc U v Γ α1 (.sort u1) →
    HasTypeCastB InBound bud env oc U v Γ r1
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero))) →
    HasTypeCastB InBound bud env oc U v Γ α2 (.sort u2) →
    HasTypeCastB InBound bud env oc U v Γ r2
      (.forallE α2 (.forallE (α2.liftN 1 0) (.sort .zero))) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u1]) [α1, r1]) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const vNameQuot [u2]) [α2, r2]) →
    u1.Equiv u2 ∧
    IsDefEqCastB InBound bud env oc U v Γ α1 α2 (.sort u1) ∧
    IsDefEqCastB InBound bud env oc U v Γ r1 r2
      (.forallE α1 (.forallE (α1.liftN 1 0) (.sort .zero)))
  ind_inj : ∀ {U Γ x} {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length}
      {us1 us2 ps1 ps2 idxs1 idxs2},
    let it := decl.types[d]'hd
    (∀ df ∈ decl.allDefEqs, env.defeqs df) →
    env.constants it.name = some ⟨decl.uvars, decl.indTypeExpr it⟩ →
    (hP1 : ps1.length = decl.numParams) → (hI1 : idxs1.length = it.indices.length) →
    (hP2 : ps2.length = decl.numParams) → (hI2 : idxs2.length = it.indices.length) →
    (∀ (i : Nat) (hi : i < ps1.length), ∃ T, HasTypeCastB InBound bud env oc U v Γ (ps1[i]'hi) T) →
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, HasTypeCastB InBound bud env oc U v Γ (idxs1[j]'hj) T) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us1) (ps1 ++ idxs1)) →
    HasTypeCastB InBound bud env oc U v Γ x (VExpr.apps (.const it.name us2) (ps2 ++ idxs2)) →
    VLevel.ListEquiv us1 us2 ∧
    (∀ (i : Nat) (hi : i < ps1.length),
      ∃ T, IsDefEqCastB InBound bud env oc U v Γ (ps1[i]'hi) (ps2[i]'(by omega)) T) ∧
    (∀ (j : Nat) (hj : j < idxs1.length),
      ∃ T, IsDefEqCastB InBound bud env oc U v Γ (idxs1[j]'hj) (idxs2[j]'(by omega)) T)
  eta_trProj_bridge : ∀ {lps Δ} {ivVal : LkInductiveVal} {decl : VInductDecl} {it : VInductType}
      {c : VInductCtor} {ctorNm : LkName} {cv : LkConstructorVal} {us us' argVs eE e'},
    lkenv.find? ivVal.toConstantVal.name = some (.inductInfo ivVal) →
    decl.types = [it] → it.name = lkNameToVName ivVal.toConstantVal.name →
    it.ctors = [c] → decl.isNonRecStruct = true → decl.largeElim = true →
    ivVal.ctors = [ctorNm] → lkenv.find? ctorNm = some (.ctorInfo cv) →
    lkLevelsToVLevels lps us = some us' →
    argVs.length = cv.numParams →
    TrExprCohSub InBound bud env oc lkenv lps v Δ eE →
    TrExprS env lkenv lps Δ eE e' →
    (∃ w, InBound (w.eval v) ∧ HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
      (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) (.sort w)) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e'
      (VExpr.apps (.const (lkNameToVName ivVal.toConstantVal.name) us') argVs) →
    let fieldVs := mkStructProjs it.name c.fields c.fieldSorts argVs us' e' c.fields.length
    ∀ (i : Nat) (hi : i < c.fields.length),
      TrExprS env lkenv lps Δ (.proj ivVal.toConstantVal.name i eE)
        (fieldVs[i]'(by
          have hlen : ∀ n,
              (mkStructProjs it.name c.fields c.fieldSorts argVs us' e' n).length = n := by
            intro n; induction n with | zero => rfl | succ m ih => simp [mkStructProjs, ih]
          rw [hlen]; exact hi)) ∧
      ∀ e1' e2' eTy1 eTy2 p1 p2 pTy1 pTy2,
        TrExprS env lkenv lps Δ eE e1' → TrExprS env lkenv lps Δ eE e2' →
        TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e1' eTy1 p1 pTy1 →
        TrProj env lkenv lps.length Δ.toVCtx ivVal.toConstantVal.name i e2' eTy2 p2 pTy2 →
        TrProjCohB InBound bud env oc lps.length v Δ.toVCtx Δ.toVCtx
          ivVal.toConstantVal.name i e1' e2' eTy1 p1 p2 pTy1 pTy2

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 BudQuotSynced
#assert_std3 IndBudSyncedFor
#assert_std3 budQuotSynced_top
#assert_std3 indBudSyncedFor_top
#assert_std3 wfStd3CastB_to_cum_sync
#assert_std3 vExpr_foralls_inst
#assert_std3 vExpr_lams_inst
#assert_std3 vExpr_foralls_instL
#assert_std3 vExpr_lams_instL
#assert_std3 vExpr_inst_liftN_succ
#assert_std3 vExpr_instList_liftN_len
#assert_std3 vExpr_instList_bvar_lt
#assert_std3 vExpr_instList_apps
#assert_std3 vExpr_instList_const
#assert_std3 vExpr_instList_sort
#assert_std3 vExpr_instList_app
#assert_std3 vExpr_instList_forallE_exists
#assert_std3 vExpr_bvars_map_instList
#assert_std3 TeleTypedCastB
#assert_std3 TeleTypedCastB.length_eq
#assert_std3 isDefEqCastB_apps_of_teleTyped
#assert_std3 PiDomTransferCastB
#assert_std3 isDefEqCastB_peel_foralls_of_piDom
#assert_std3 isDefEqCastB_peel_foralls_lt_of_piDom
#assert_std3 VTelescopeCastB
#assert_std3 vTelescopeWFB_to_castB
#assert_std3 vTelescopeCastB_subst
#assert_std3 isDefEqCastB_lamDF_tele
#assert_std3 isDefEqCastB_beta_lams_tele
#assert_std3 trExprS_stripMData_sort
#assert_std3 lkExprNoProjNoLet
#assert_std3 lkExprNoProj_of_noProjNoLet
#assert_std3 lkExprNoProjNoLet_instL_raw
#assert_std3 trExprS_noProjNoLet_instantiateLParamsRaw
#assert_std3 trExprS_noProjNoLet_of_levelEquiv_ctx
#assert_std3 trExprS_noProjNoLet_instantiateLParamsPure
#assert_std3 indFamilyX_ne_USetoid
#assert_std3 typeCompat_eq_USetoid_left
#assert_std3 vQuotLiftDefEq_lam_inv
#assert_std3 vQuotIndDefEq_lam_inv
#assert_std3 NatOpsEnvSoundCastB
#assert_std3 LkEnvRecWf
#assert_std3 lkEnvRecWf_empty
#assert_std3 WhnfRecSpineMetaCastB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
