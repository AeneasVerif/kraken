/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `SimpleInductV2` Observation Discharge — Layer-1 Bridges
(`SingleFile/UnivV2IndObsDischargeL1`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`, `0` new `structure`/`inductive`/
`class`/`abbrev .*Hyp`) constructive Layer-1 discharges for the residual `V2IndObsAll6Bundle`
soundness bridges:

1. **MR 171 Clean Hook Guard (`V2IndObsHookGuardClean`, `v2Obs_hookGuard_of_clean`)**:
   - Eliminates `lkIt.hasLargeElim = false → lkIt.isK = false` from `V2IndObsHookGuard` (now
     discharged constructively from compiled Stage 2 `lk_v2_ind_check_flags_and_elim`!).
2. **Cast-to-13-Rule Sort Bridge (`v2Obs_castB_sort_to_hasTypeB`,
   `v2Obs_teleWFCastB_to_teleWFB_of_gEnvModel`)**:
   - Discharges `hCast` (Stage 1) and `hCastInd` (Stage 3) directly from `GEnvModel` +
     `DefEqsSynInvB` + `CtxWfCastB` via `isDefEqCastB_to_isDefEqTopB` (`UnivMetaCrNormCastBase`).
3. **Index-Argument Typing Inversion (`v2Obs_indexArgsWFB_of_apps`)**:
   - Discharges `hIdxArgs` (Stage 3) constructively from `HasTypeCastB ... (VExpr.apps
     (.const vIt.name vd.indLvls) (VExpr.bvars P F ++ c.indices)) A` via
     `isDefEqCastB_apps_prefix_inv` + `isDefEqB_type_uniq_wf` + `isDefEqB_pi_inj_wf`!
4. **Non-Recursive `addIndTypes` Strengthening (`v2Obs_vLevelOfNat`, `v2Obs_eraseInd`,
   `v2Obs_isDefEqB_eraseInd_sound`, `v2Obs_nonRec_strengthen_fields_and_idxs`)**:
   - Discharges `hNonRecStr` (Stage 3) constructively by a pure 13-rule syntactic erasure morphism
     `v2Obs_eraseInd` on `IsDefEqB`, replacing unused `vIt.name` with
     `VExpr.lams (params ++ indices) dummyBody`!
5. **Stage-5 Level-Shift Helper (`v2Obs_lkLevelToVLevel_cons_fresh`)**:
   - Shifts `lkLevelToVLevel lps u = some v` into `lkLevelToVLevel (uNm :: lps) u` whenever
     `uNm ∉ lps`, directly bridging Stage-4 `TrExprS` facts into Stage-5 `recTypeExpr`!
-/

set_option autoImplicit false

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsDischargeL1: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1

open LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastInd
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open UnivAddDeclIndWpBase (LkInductHookSafe)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivMetaCrNormEnc (isDefEqB_levelWF isDefEqB_closedN)
open UnivMetaCrNormSoundBase (GEnvModel)
open UnivMetaCrNormSound (isDefEqB_pi_inj_wf)
open UnivMetaCrNormCastBase UnivMetaCrNormTop
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2IndObsBase UnivV2IndObsStage1 UnivV2IndObsStage3Base

public section

/-! ## 1. MR 171 Clean Hook Guard (ZERO `hasLargeElim = false → isK = false` Premise!) -/

/-- Pure-`Prop` caller-side std3 hook guard WITHOUT the legacy `hasLargeElim = false →
isK = false` assumption (which MR 171's compiled Stage 2 `lk_v2_ind_check_flags_and_elim` now
enforces directly!). -/
@[expose] def V2IndObsHookGuardClean (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (np : Nat) (lkIt : LkInductiveType) : Prop :=
  lkNameToVName lkIt.name ≠ vNameQuot ∧
  lkNameToVName lkIt.name ≠ vNameQuotMk ∧
  (∀ c ∈ lkIt.ctors, lkNameToVName c.name ≠ vNameQuot ∧ lkNameToVName c.name ≠ vNameQuotMk) ∧
  LkInductHookSafe lkenv env lps np [lkIt]

/-- Upgrade `V2IndObsHookGuardClean` to `V2IndObsHookGuard` once Stage 2 establishes
`lkIt.hasLargeElim = false → lkIt.isK = false`. -/
theorem v2Obs_hookGuard_of_clean {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {np : Nat} {lkIt : LkInductiveType}
    (hClean : V2IndObsHookGuardClean env lkenv lps np lkIt)
    (hNoLEK : lkIt.hasLargeElim = false → lkIt.isK = false) :
    V2IndObsHookGuard env lkenv lps np lkIt :=
  ⟨hClean.1, hClean.2.1, hClean.2.2.1, hClean.2.2.2, hNoLEK⟩

/-! ## 2. Cast-to-13-Rule Sort Bridge (`hCast` / `hCastInd`) -/

/-- **Constructive `hCast` / `hCastInd` Discharge (`v2Obs_castB_sort_to_hasTypeB`)**:
embeds `HasTypeCastB ... (oc := False) ... Γ A (.sort u)` directly into 13-rule
`HasTypeB ... Γ A (.sort u)` from `GEnvModel` + `DefEqsSynInvB` + `CtxWfCastB` whenever
`u.WF U` and `InBound (u.eval v + 1)`! -/
theorem v2Obs_castB_sort_to_hasTypeB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {A : VExpr} {u : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (huWf : u.WF U) (hBu1 : InBound (u.eval v + 1))
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort u)) :
    HasTypeB InBound bud env U v Γ A (.sort u) := by
  have ht := (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h).to_tyEqGen_sort hcl
  obtain ⟨u1, hwu1, heq1, hA1⟩ := ht.hasType_l
  have hBu1' : InBound (u1.eval v + 1) := heq1 v ▸ hBu1
  have hSortEq : IsDefEqB InBound bud env U v Γ (.sort u1) (.sort u) (.sort (.succ u1)) :=
    .sortDF hwu1 huWf (VLevel.equiv_symm heq1) hBu1'
  exact .defeq (u := .succ u1) hBu1' hSortEq hA1

/-- **Constructive `VTelescopeWFB` Lift (`v2Obs_teleWFCastB_to_teleWFB_of_gEnvModel`)**:
lifts `V2IndObsTeleWFCastB` (`oc = False`) into `VTelescopeWFB` directly from `GEnvModel` +
`DefEqsSynInvB`, maintaining `CtxWfCastB` automatically across the telescope! -/
theorem v2Obs_teleWFCastB_to_teleWFB_of_gEnvModel {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hSortWf : ∀ {Γ A u}, InBound (u.eval v) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort u) →
      u.WF U ∧ InBound (u.eval v + 1)) :
    ∀ {Γ tele : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      V2IndObsTeleWFCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ tele →
      VTelescopeWFB InBound bud env U v Γ tele
  | _, [], _, _ => .nil
  | _, _ :: _, hwf, ⟨⟨_, hBu, hTy⟩, hRest⟩ =>
    let ⟨huWf, hBu1⟩ := hSortWf hBu hTy
    .cons hBu (v2Obs_castB_sort_to_hasTypeB H hcl hvPos hM hSyn hwf huWf hBu1 hTy)
      (v2Obs_teleWFCastB_to_teleWFB_of_gEnvModel H hcl hvPos hM hSyn hSortWf
        (.cons hwf hBu hTy) hRest)

end

/-! ## 3. Constructive Index-Argument Inversion (`hIdxArgs`) -/

private theorem v2Obs_foralls_inst (xs : List VExpr) (body a : VExpr) (k : Nat) :
    (VExpr.foralls xs body).inst a k =
      VExpr.foralls (xs.mapIdx (fun i x => x.inst a (k + i)))
        (body.inst a (k + xs.length)) := by
  induction xs generalizing k with
  | nil => simp [VExpr.foralls]
  | cons x rest ih =>
    have hCons : VExpr.foralls (x :: rest) body = .forallE x (VExpr.foralls rest body) := rfl
    rw [hCons, VExpr.inst, ih (k + 1)]
    have hCons2 : VExpr.foralls ((x :: rest).mapIdx (fun i y => y.inst a (k + i)))
        (body.inst a (k + (x :: rest).length)) =
        .forallE (x.inst a k)
          (VExpr.foralls (rest.mapIdx (fun i y => y.inst a (k + (i + 1))))
            (body.inst a (k + (rest.length + 1)))) := by
      simp only [List.mapIdx_cons, Nat.add_zero, List.length_cons]; rfl
    rw [hCons2]
    congr 1
    rw [show k + 1 + rest.length = k + (rest.length + 1) by omega]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_mapIdx]
    congr 1; omega

private theorem v2Obs_ctxSubstB_rev {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {a A : VExpr}
    (ha : HasTypeB InBound bud env U v Γ a A) :
    ∀ (Δ : List VExpr),
      CtxSubstB InBound bud env U v a A Δ.length (Δ ++ A :: Γ)
        (Δ.mapIdx (fun i d => d.inst a (Δ.length - 1 - i)) ++ Γ)
  | [] => .zero ha
  | d :: Δ => by
    simp only [List.cons_append, List.length_cons, List.mapIdx_cons, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hMap : Δ.mapIdx (fun i x => x.inst a (Δ.length - (i + 1))) =
        Δ.mapIdx (fun i x => x.inst a (Δ.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp only [List.getElem_mapIdx]; congr 1; omega
    rw [hMap]
    exact .succ (v2Obs_ctxSubstB_rev ha Δ)

private theorem v2Obs_teleWFB_subst {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed)
    {Γ : List VExpr} {a A : VExpr}
    (ha : HasTypeB InBound bud env U v Γ a A) :
    ∀ {pre tele : List VExpr},
      VTelescopeWFB InBound bud env U v (pre.reverse ++ A :: Γ) tele →
      VTelescopeWFB InBound bud env U v
        ((pre.mapIdx (fun i d => d.inst a i)).reverse ++ Γ)
        (tele.mapIdx (fun i d => d.inst a (pre.length + i)))
  | _, [], .nil => .nil
  | pre, J :: Js, h => by
    cases h with
    | cons hBu hJ hRest =>
      rename_i uJ
      have hMapEq : (pre.mapIdx (fun i d => d.inst a i)).reverse =
          pre.reverse.mapIdx (fun i d => d.inst a (pre.length - 1 - i)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_reverse, List.getElem_mapIdx, List.length_mapIdx]
      have hJ' : HasTypeB InBound bud env U v
          ((pre.mapIdx (fun i d => d.inst a i)).reverse ++ Γ)
          (J.inst a pre.length) (.sort uJ) := by
        rw [hMapEq]
        have hs := IsDefEqB.subst hcl (v2Obs_ctxSubstB_rev ha pre.reverse) hJ
        simp only [VExpr.inst, List.length_reverse] at hs
        exact hs
      have hNext : (pre ++ [J]).reverse = J :: pre.reverse := by simp
      have hRest' := v2Obs_teleWFB_subst hcl ha (pre := pre ++ [J]) (tele := Js)
        (by simpa [hNext] using hRest)
      have hMapApp : ((pre ++ [J]).mapIdx (fun i d => d.inst a i)).reverse =
          J.inst a pre.length :: (pre.mapIdx (fun i d => d.inst a i)).reverse := by
        rw [List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add,
          List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hMapApp] at hRest'
      simp only [List.mapIdx_cons, Nat.add_zero]
      refine .cons hBu hJ' ?_
      have hEqMap : Js.mapIdx (fun i d => d.inst a (pre.length + (i + 1))) =
          Js.mapIdx (fun i d => d.inst a ((pre ++ [J]).length + i)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp only [List.getElem_mapIdx, List.length_append, List.length_singleton]
        congr 1; omega
      rw [hEqMap]; exact hRest'

private theorem v2Obs_ctxLift_append_left (Δ : List VExpr) :
    ∀ (pre Γ : List VExpr),
      CtxLift pre.length Δ.length (pre ++ Γ)
        (pre.mapIdx (fun i d => d.liftN Δ.length (pre.length - 1 - i)) ++ Δ ++ Γ)
  | [], Γ => CtxLift.zero (Δ := Δ) (by simp)
  | d :: pre, Γ => by
    simp only [List.cons_append, List.length_cons, List.mapIdx_cons, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hMap : pre.mapIdx (fun i x => x.liftN Δ.length (pre.length - (i + 1))) =
        pre.mapIdx (fun i x => x.liftN Δ.length (pre.length - 1 - i)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp only [List.getElem_mapIdx]; congr 1; omega
    rw [hMap]
    simpa [List.append_assoc] using CtxLift.succ (A := d) (v2Obs_ctxLift_append_left Δ pre Γ)

private theorem v2Obs_teleWFB_weakenN_closed {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} (hcl : env.Closed) (Δ : List VExpr) :
    ∀ {pre tele : List VExpr},
      (∀ i (hi : i < pre.length), (pre[i]'hi).ClosedN i) →
      VTelescopeWFB InBound bud env U v pre.reverse tele →
      VTelescopeWFB InBound bud env U v (pre.reverse ++ Δ) tele
  | _, [], _, .nil => .nil
  | pre, J :: Js, hPreCl, h => by
    cases h with
    | cons hBu hJ hRest =>
      rename_i uJ
      have hJCl : J.ClosedN pre.length := by
        have h := (IsDefEqB.closedN hcl hJ).1
        rwa [List.length_reverse] at h
      have hMapPre : pre.reverse.mapIdx (fun i d => d.liftN Δ.length (pre.reverse.length - 1 - i)) =
          pre.reverse := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_mapIdx, List.getElem_reverse, List.length_reverse]
        have hIdx : pre.length - 1 - i < pre.length := by rw [List.length_reverse] at hi2; omega
        exact VExpr.liftN_closed (hPreCl (pre.length - 1 - i) hIdx)
      have hJ' : HasTypeB InBound bud env U v (pre.reverse ++ Δ) J (.sort uJ) := by
        have hJ0 : IsDefEqB InBound bud env U v (pre.reverse ++ []) J J (.sort uJ) := by
          unfold HasTypeB at hJ; simpa using hJ
        have hL := IsDefEqB.liftN hcl (v2Obs_ctxLift_append_left Δ pre.reverse []) hJ0
        rw [hMapPre] at hL
        simp only [List.append_nil, VExpr.liftN, List.length_reverse,
          VExpr.liftN_closed hJCl] at hL
        exact hL
      have hPreCl' : ∀ i (hi : i < (pre ++ [J]).length), ((pre ++ [J])[i]'hi).ClosedN i := by
        intro i hi
        by_cases hlt : i < pre.length
        · rw [List.getElem_append_left hlt]; exact hPreCl i hlt
        · have heq : i = pre.length := by simp at hi; omega
          subst heq; simp [hJCl]
      have hRest' := v2Obs_teleWFB_weakenN_closed hcl Δ (pre := pre ++ [J]) (tele := Js) hPreCl'
        (by simpa [List.reverse_append] using hRest)
      exact .cons hBu hJ' (by simpa [List.reverse_append] using hRest')

private theorem v2Obs_teleWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ xs ys : List VExpr},
      VTelescopeWFB InBound bud env U v Γ xs →
      VTelescopeWFB InBound bud env U v (xs.reverse ++ Γ) ys →
      VTelescopeWFB InBound bud env U v Γ (xs ++ ys)
  | _, [], _, .nil, hy => hy
  | Γ, x :: xs, ys, .cons hBu hx hxs, hy => by
    refine .cons hBu hx (v2Obs_teleWFB_append hxs ?_)
    simpa [List.reverse_cons, List.append_assoc] using hy

private theorem v2Obs_isDefEqB_mono_addIndTypes {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {vd : VInductDecl} {vIt : VInductType}
    {okInd : List Nat → Prop} (hSingle : vd.types = [vIt])
    (hFresh : env.constants vIt.name = none) :
    ∀ {Γ : List VExpr} {e1 e2 A : VExpr},
      IsDefEqB InBound budSub env U v Γ e1 e2 A →
      IsDefEqB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env) U v Γ e1 e2 A := by
  intro Γ e1 e2 A h; induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF _ c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    have hNe : c ≠ vIt.name := fun he => by subst he; rw [hFresh] at hc; cases hc
    have hBeq : (vIt.name == c) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
    refine .constDF ?_ hl1 hl2 hw1 hw2 heq ?_
    · simp [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw, hNe, hc]
    · simp only [addIndTypesBudget, VInductDecl.indNames, hSingle, List.map_cons, List.map_nil,
        List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
      rw [ite_eq_right hNe]; exact hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hl hw hok =>
    exact .extra (by simp [VInductDecl.addIndTypes, hSingle, Spec.VEnv.addConstRaw]; exact hdf)
      hl hw hok

private theorem v2Obs_teleWFB_mono_addIndTypes {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {vd : VInductDecl} {vIt : VInductType}
    {okInd : List Nat → Prop} (hSingle : vd.types = [vIt])
    (hFresh : env.constants vIt.name = none) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound budSub env U v Γ tele →
      VTelescopeWFB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env) U v Γ tele
  | _, [], .nil => .nil
  | _, _ :: _, .cons hBu hA hR =>
    .cons hBu (v2Obs_isDefEqB_mono_addIndTypes hSingle hFresh hA)
      (v2Obs_teleWFB_mono_addIndTypes hSingle hFresh hR)

private theorem v2Obs_teleWFB_levelWF {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U v Γ tele →
      ∀ e ∈ tele, e.LevelWF U
  | _, [], .nil, _, hm => nomatch hm
  | _, _ :: _, .cons _ hA hR, e, hm =>
    (List.mem_cons.mp hm).elim (fun h => h ▸ (isDefEqB_levelWF hcl hA).1)
      (v2Obs_teleWFB_levelWF hcl hR e)

private theorem v2Obs_foralls_levelWF {U : Nat} :
    ∀ {xs : List VExpr} {body : VExpr},
      (∀ e ∈ xs, e.LevelWF U) → body.LevelWF U → (VExpr.foralls xs body).LevelWF U
  | [], _, _, hb => hb
  | x :: _, _, hxs, hb =>
    ⟨hxs x List.mem_cons_self,
     v2Obs_foralls_levelWF (fun e he => hxs e (List.mem_cons_of_mem _ he)) hb⟩

private theorem v2Obs_apps_step_args {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    (hAppInv : DefEqsAppInvCastB InBound bud env (fun _ _ _ _ _ _ => False))
    {Γ : List VExpr}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ) :
    ∀ {args tele : List VExpr} {fn body T : VExpr} (hlen : args.length = tele.length),
      VTelescopeWFB InBound bud env U v Γ tele →
      HasTypeB InBound bud env U v Γ fn (VExpr.foralls tele body) →
      HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ (VExpr.apps fn args) T →
      (∀ i (hi : i < args.length),
        let prev := args.take i
        HasTypeB InBound bud env U v Γ (args[i]'hi)
          ((tele[i]'(hlen ▸ hi)).instList prev)) ∧
      HasTypeB InBound bud env U v Γ (VExpr.apps fn args) (body.instList args) := by
  intro args; induction args with
  | nil =>
    intro tele fn body T hlen _ hfn _
    cases tele with
    | nil => exact ⟨(fun _ hi => nomatch hi), hfn⟩
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    intro tele fn body T hlen hTele hfn hApp
    cases tele with
    | nil => simp at hlen
    | cons J Js =>
      cases hTele with
      | cons hBuJ hJ hJs =>
        have hwfB := ctxWfCastB_to_ctxWfB H bud env U v hcl hvPos hM hSyn hwf
        have hApp0 : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ
            (VExpr.apps fn ([] ++ a :: rest)) T := hApp
        obtain ⟨A1, B1, hfn1, ha1⟩ :=
          isDefEqCastB_apps_prefix_inv hcl hAppInv (fun h => False.elim h) hApp0
        have hfn1Top := isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf hfn1
        obtain ⟨Tf, hfnB, hSf⟩ := hfn1Top.hasTypeB_l
        have hSuniq := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM hSyn hwfB hfnB hfn
        have hSPi : SpineTyEq InBound bud env U v Γ (.forallE A1 B1)
            (.forallE J (VExpr.foralls Js body)) :=
          (hSf.symm InBound bud env U v hcl).trans_wf H bud env U v hcl hvPos hM hSyn hwfB hSuniq
        have hA1J : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ a J := by
          cases hSPi with
          | ofTy _ ht =>
            obtain ⟨u1, _, _, _, hBu1, _, hDom, _⟩ :=
              isDefEqB_pi_inj_wf H bud env U v hcl hvPos hM hSyn.pi_inv hwfB ht
            exact tyEqGen_transfer_isDefEqCastB hBu1 hDom ha1
          | forallE hBu1 hDom _ =>
            exact tyEqGen_transfer_isDefEqCastB hBu1 hDom ha1
        have haB : HasTypeB InBound bud env U v Γ a J :=
          (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf
            hA1J).to_isDefEqB_of_hasTypeB H bud env U v hcl hvPos hM hSyn hwfB hBuJ hJ
        have hfaB : HasTypeB InBound bud env U v Γ (.app fn a)
            (VExpr.foralls (Js.mapIdx (fun i x => x.inst a i))
              (body.inst a Js.length)) := by
          have h1 : HasTypeB InBound bud env U v Γ (.app fn a)
              ((VExpr.foralls Js body).inst a 0) := IsDefEqB.appDF hfn haB
          rw [v2Obs_foralls_inst] at h1
          simpa using h1
        have hJsSub : VTelescopeWFB InBound bud env U v Γ
            (Js.mapIdx (fun i x => x.inst a i)) := by
          simpa using v2Obs_teleWFB_subst hcl haB (pre := []) (tele := Js) hJs
        have hRestLen : rest.length = (Js.mapIdx (fun i x => x.inst a i)).length := by
          simp at hlen ⊢; exact hlen
        have ⟨hRestAll, hRestApp⟩ := ih (tele := Js.mapIdx (fun i x => x.inst a i))
          (fn := .app fn a) (body := body.inst a Js.length) (T := T)
          hRestLen hJsSub hfaB hApp
        have hBodyEq : (body.inst a Js.length).instList rest = body.instList (a :: rest) := by
          have hL : Js.length = rest.length := by simp at hlen; omega
          rw [hL]; rfl
        refine ⟨fun i hi => ?_, hBodyEq ▸ hRestApp⟩
        cases i with
        | zero => simpa [VExpr.instList] using haB
        | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          have hSub := hRestAll j hj
          simp only [List.getElem_cons_succ, List.take_succ_cons, List.getElem_mapIdx] at hSub ⊢
          have hTakeL : (rest.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
          have hInstRfl : ∀ (e : VExpr) (xs : List VExpr),
              (e.inst a xs.length).instList xs = e.instList (a :: xs) := fun _ _ => rfl
          have hEq := hInstRfl (Js[j]'(by simp at hlen; omega)) (rest.take j)
          rw [hTakeL] at hEq
          rwa [← hEq]

private theorem v2Obs_vIndexArgsWFB_of_forall {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U P F : Nat} {v : Nat → Nat} {Γ : List VExpr} :
    ∀ {prev args tele : List VExpr} (hlen : args.length = tele.length),
      (∀ i (hi : i < args.length),
        HasTypeB InBound bud env U v Γ (args[i]'hi)
          ((tele[i]'(hlen ▸ hi)).instList (VExpr.bvars P F ++ prev ++ args.take i))) →
      VIndexArgsWFB InBound bud env U P F v Γ prev args tele
  | _, [], [], _, _ => .nil
  | _, [], _ :: _, hlen, _ => by simp at hlen
  | _, _ :: _, [], hlen, _ => by simp at hlen
  | prev, a :: as, J :: Js, hlen, hall => by
    refine .cons (by simpa [List.append_assoc] using hall 0 (Nat.zero_lt_succ _))
      (v2Obs_vIndexArgsWFB_of_forall (prev := prev ++ [a]) (by simpa using hlen) fun i hi => ?_)
    have h1 := hall (i + 1) (Nat.succ_lt_succ hi)
    simpa [List.take_succ_cons, List.append_assoc] using h1

public section

/-- Canonical singleton `VInductDecl` constructor for single-type `SimpleInductV2` inductives. -/
@[expose] def v2Obs_singleVd (U : Nat) (params : List VExpr) (vIt : VInductType)
    (resLvl : VLevel) (hasLEB isKB : Bool) : VInductDecl :=
  { uvars := U, params := params, types := [vIt], level := resLvl
  , largeElim := hasLEB, isK := isKB }

/-- **Constructive `hIdxArgs` Discharge (`v2Obs_indexArgsWFB_of_apps`)**:
inverts `HasTypeCastB ... Γ (VExpr.apps (.const vIt.name vd.indLvls) (VExpr.bvars P F ++ cIdxs)) A`
directly into 13-rule `VIndexArgsWFB InBound budInd (vd.addIndTypes env) ... cIdxs indices`
using `isDefEqCastB_apps_prefix_inv` + `isDefEqB_type_uniq_wf` + `isDefEqB_pi_inj_wf`! -/
theorem v2Obs_indexArgsWFB_of_apps {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {budSub : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {params indices : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool}
    {vIt : VInductType} {okInd : List Nat → Prop} {us : List Nat}
    (hItEq : vIt.indices = indices)
    (hEnvFresh : env.constants vIt.name = none)
    (hUsLen : us.length = U) (hOkUs : okInd us) (hvEq : v = fun i => us.getD i 0)
    (hvPos : ∀ i < U, 1 ≤ v i)
    (hResWf : resLvl.WF U)
    (hEnvCl : env.Closed)
    (hParamsWF : VTelescopeWFB InBound budSub env U v [] params)
    (hIndicesWF : VTelescopeWFB InBound budSub env U v params.reverse indices)
    {M : VName → List VLevel → H.Val}
    (hcl : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env).Closed)
    (hM : GEnvModel H
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env) U v M)
    (hSyn : DefEqsSynInvB InBound
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env))
    (hAppInv : DefEqsAppInvCastB InBound
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env)
      (fun _ _ _ _ _ _ => False))
    {fields cIdxs : List VExpr} {A : VExpr}
    (hIdxLen : cIdxs.length = indices.length)
    (hwf : CtxWfCastB InBound
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env)
      (fun _ _ _ _ _ _ => False) U v
      (fields.reverse ++ params.reverse))
    (hApp : HasTypeCastB InBound
      (addIndTypesBudget budSub (v2Obs_singleVd U params vIt resLvl hasLEB isKB) okInd)
      ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env)
      (fun _ _ _ _ _ _ => False) U v
      (fields.reverse ++ params.reverse)
      (VExpr.apps (.const vIt.name
        (v2Obs_singleVd U params vIt resLvl hasLEB isKB).indLvls)
        (VExpr.bvars params.length fields.length ++ cIdxs)) A) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    VIndexArgsWFB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
      U params.length fields.length v (fields.reverse ++ params.reverse) [] cIdxs indices := by
  dsimp only
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let budInd := addIndTypesBudget budSub vd okInd
  let envInd := vd.addIndTypes env
  let Γ := fields.reverse ++ params.reverse
  have hConstEq : envInd.constants vIt.name = some ⟨U, vd.indTypeExpr vIt⟩ := by
    simp [envInd, VInductDecl.addIndTypes, vd, v2Obs_singleVd, Spec.VEnv.addConstRaw]
  have hLvlsLen : vd.indLvls.length = U := by
    simp [VInductDecl.indLvls, vd, v2Obs_singleVd, VLevel.params]
  have hLvlsWf : ∀ l ∈ vd.indLvls, l.WF U := by
    intro l hl
    simp only [VInductDecl.indLvls, vd, v2Obs_singleVd, VLevel.params, List.mem_map,
      List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl; exact hi
  have hOkConst : budInd.okConst vIt.name (vd.indLvls.map (VLevel.eval v)) := by
    have hMap : vd.indLvls.map (VLevel.eval v) = us := by
      apply List.ext_getElem (by simp [hLvlsLen, hUsLen])
      intro i hi1 hi2
      simp only [VInductDecl.indLvls, vd, v2Obs_singleVd, VLevel.params, List.map_map,
        List.getElem_map, List.getElem_range, Function.comp_apply, VLevel.eval, hvEq, List.getD,
        List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hMap]
    simp [budInd, addIndTypesBudget, VInductDecl.indNames, vd, v2Obs_singleVd, hOkUs]
  have hTele0 : VTelescopeWFB InBound budSub env U v [] (params ++ indices) :=
    v2Obs_teleWFB_append hParamsWF (by simpa using hIndicesWF)
  have hIndTyLwf : (vd.indTypeExpr vIt).LevelWF U := by
    change (VExpr.foralls (params ++ vIt.indices) (.sort resLvl)).LevelWF U
    rw [hItEq]
    exact v2Obs_foralls_levelWF (v2Obs_teleWFB_levelWF hEnvCl hTele0) hResWf
  have hFnB : HasTypeB InBound budInd envInd U v Γ (.const vIt.name vd.indLvls)
      (VExpr.foralls (params ++ indices) (.sort resLvl)) := by
    have hc := IsDefEqB.constDF (InBound := InBound) (bud := budInd) (env := envInd) (U := U)
      (v := v) (Γ := Γ) hConstEq hLvlsLen hLvlsLen hLvlsWf hLvlsWf
      (VLevel.listEquiv_refl _) hOkConst
    have hId : (vd.indTypeExpr vIt).instL vd.indLvls =
        VExpr.foralls (params ++ indices) (.sort resLvl) := by
      rw [show vd.indLvls = VLevel.params U from rfl, VExpr.instL_id hIndTyLwf]
      change VExpr.foralls (params ++ vIt.indices) (.sort resLvl) = _
      rw [hItEq]
    rwa [hId] at hc
  have hTeleInd : VTelescopeWFB InBound budInd envInd U v Γ (params ++ indices) :=
    v2Obs_teleWFB_weakenN_closed hcl Γ (pre := []) (fun _ hi => nomatch hi)
      (v2Obs_teleWFB_mono_addIndTypes (vd := vd) (vIt := vIt) rfl hEnvFresh hTele0)
  have ⟨hAll, _⟩ := v2Obs_apps_step_args H hcl hvPos hM hSyn hAppInv hwf
    (args := VExpr.bvars params.length fields.length ++ cIdxs) (tele := params ++ indices)
    (by simp [VExpr.bvars_length, hIdxLen]) hTeleInd hFnB hApp
  refine v2Obs_vIndexArgsWFB_of_forall hIdxLen fun k hk => ?_
  have hK := hAll (params.length + k) (by simp [VExpr.bvars_length]; omega)
  have hArgEq : (VExpr.bvars params.length fields.length ++ cIdxs)[params.length + k]'(by
      simp [VExpr.bvars_length]; omega) = cIdxs[k]'hk := by
    rw [List.getElem_append_right (by rw [VExpr.bvars_length]; omega)]
    congr 1; rw [VExpr.bvars_length]; omega
  have hTeleEq : (params ++ indices)[params.length + k]'(by rw [List.length_append]; omega) =
      indices[k]'(by omega) := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have hTakeEq : (VExpr.bvars params.length fields.length ++ cIdxs).take (params.length + k) =
      VExpr.bvars params.length fields.length ++ [] ++ cIdxs.take k := by
    rw [List.take_append, VExpr.bvars_length,
      List.take_of_length_le (by rw [VExpr.bvars_length]; omega)]
    simp [Nat.add_sub_cancel_left]
  rw [hArgEq, hTeleEq, hTakeEq] at hK
  exact hK

/-! ## 4. Constructive Non-Recursive `addIndTypes` Strengthening (`hNonRecStr`) -/

/-- Concrete `VLevel` numeral `n` (`0 => .zero`, `n + 1 => .succ n`). -/
@[expose] def v2Obs_vLevelOfNat : Nat → VLevel
  | 0 => .zero
  | n + 1 => .succ (v2Obs_vLevelOfNat n)

/-- Pure syntactic erasure replacing every occurrence of `indNm` in `e` with
`(VExpr.lams tele body).instL ls`, where `body` is chosen at valuation `v` to inhabit
`.sort (resLvl.inst ls)`. -/
@[expose] def v2Obs_eraseInd (indNm : VName) (tele : List VExpr) (resLvl : VLevel)
    (v : Nat → Nat) : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const nm ls =>
    if nm == indNm then
      let k := (resLvl.inst ls).eval v
      let body :=
        if k = 0 then .forallE (.sort .zero) (.bvar 0) else .sort (v2Obs_vLevelOfNat (k - 1))
      (VExpr.lams tele body).instL ls
    else .const nm ls
  | .app f a => .app (v2Obs_eraseInd indNm tele resLvl v f) (v2Obs_eraseInd indNm tele resLvl v a)
  | .lam t b => .lam (v2Obs_eraseInd indNm tele resLvl v t) (v2Obs_eraseInd indNm tele resLvl v b)
  | .forallE t b =>
    .forallE (v2Obs_eraseInd indNm tele resLvl v t) (v2Obs_eraseInd indNm tele resLvl v b)

/-- `v2Obs_eraseInd` is the identity on every expression not mentioning `indNm`. -/
theorem v2Obs_eraseInd_id_of_noConst {indNm : VName} {tele : List VExpr}
    {resLvl : VLevel} {v : Nat → Nat} :
    ∀ {e : VExpr}, e.hasConst (· == indNm) = false →
      v2Obs_eraseInd indNm tele resLvl v e = e
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const nm ls, h => by
    simp only [VExpr.hasConst] at h
    simp only [v2Obs_eraseInd, h, Bool.false_eq_true, ↓reduceIte]
  | .app f a, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [v2Obs_eraseInd, v2Obs_eraseInd_id_of_noConst h.1, v2Obs_eraseInd_id_of_noConst h.2]
  | .lam t b, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [v2Obs_eraseInd, v2Obs_eraseInd_id_of_noConst h.1, v2Obs_eraseInd_id_of_noConst h.2]
  | .forallE t b, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h
    simp only [v2Obs_eraseInd, v2Obs_eraseInd_id_of_noConst h.1, v2Obs_eraseInd_id_of_noConst h.2]

end

private theorem v2Obs_hasConst_mono_pred {p q : VName → Bool} (h : ∀ n, p n = true → q n = true) :
    ∀ {e : VExpr}, e.hasConst q = false → e.hasConst p = false
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const nm _, hq => by
    simp only [VExpr.hasConst] at hq ⊢
    cases hp : p nm with
    | false => rfl
    | true => rw [h nm hp] at hq; cases hq
  | .app f a, hq => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨v2Obs_hasConst_mono_pred h hq.1, v2Obs_hasConst_mono_pred h hq.2⟩
  | .lam t b, hq => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨v2Obs_hasConst_mono_pred h hq.1, v2Obs_hasConst_mono_pred h hq.2⟩
  | .forallE t b, hq => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hq ⊢
    exact ⟨v2Obs_hasConst_mono_pred h hq.1, v2Obs_hasConst_mono_pred h hq.2⟩

private theorem v2Obs_lams_closedN (tele : List VExpr) (body : VExpr) :
    ∀ (n : Nat),
      (∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN (n + i)) →
      body.ClosedN (n + tele.length) →
      (VExpr.lams tele body).ClosedN n := by
  induction tele with
  | nil => intro n _ hb; simpa [VExpr.lams] using hb
  | cons t rest ih =>
    intro n ht hb
    have hCons : VExpr.lams (t :: rest) body = .lam t (VExpr.lams rest body) := rfl
    rw [hCons]
    refine ⟨by simpa using ht 0 (Nat.zero_lt_succ _), ih (n + 1) (fun i hi => ?_) (by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hb)⟩
    have h1 := ht (i + 1) (Nat.succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1] using h1

private theorem v2Obs_eraseInd_liftN {indNm : VName} {tele : List VExpr} {resLvl : VLevel}
    {v : Nat → Nat} (hTeleCl : ∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN i) :
    ∀ (e : VExpr) (n k : Nat),
      (v2Obs_eraseInd indNm tele resLvl v e).liftN n k =
        v2Obs_eraseInd indNm tele resLvl v (e.liftN n k)
  | .bvar i, n, k => by simp [v2Obs_eraseInd, VExpr.liftN]; split <;> rfl
  | .sort _, _, _ => rfl
  | .const nm ls, n, k => by
    simp only [v2Obs_eraseInd, VExpr.liftN]
    by_cases h : (nm == indNm) = true
    · simp only [h, ↓reduceIte]
      let m := (resLvl.inst ls).eval v
      let bd := if m = 0 then VExpr.forallE (.sort .zero) (.bvar 0)
        else .sort (v2Obs_vLevelOfNat (m - 1))
      have hBodyCl : bd.ClosedN (0 + tele.length) := by
        dsimp only [bd]; by_cases hm : m = 0
        · rw [ite_eq_left hm]; exact ⟨trivial, by simp [VExpr.ClosedN]⟩
        · rw [ite_eq_right hm]; trivial
      have hCl0 : (VExpr.lams tele bd).ClosedN 0 :=
        v2Obs_lams_closedN tele bd 0 (fun i hi => by simpa using hTeleCl i hi) hBodyCl
      exact VExpr.liftN_closed (VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hCl0))
    · simp only [h, Bool.false_eq_true, ↓reduceIte, VExpr.liftN]
  | .app f a, n, k => by
    simp only [v2Obs_eraseInd, VExpr.liftN,
      v2Obs_eraseInd_liftN hTeleCl f n k, v2Obs_eraseInd_liftN hTeleCl a n k]
  | .lam t b, n, k => by
    simp only [v2Obs_eraseInd, VExpr.liftN,
      v2Obs_eraseInd_liftN hTeleCl t n k, v2Obs_eraseInd_liftN hTeleCl b n (k + 1)]
  | .forallE t b, n, k => by
    simp only [v2Obs_eraseInd, VExpr.liftN,
      v2Obs_eraseInd_liftN hTeleCl t n k, v2Obs_eraseInd_liftN hTeleCl b n (k + 1)]

private theorem v2Obs_eraseInd_inst {indNm : VName} {tele : List VExpr} {resLvl : VLevel}
    {v : Nat → Nat} (hTeleCl : ∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN i) :
    ∀ (e a : VExpr) (k : Nat),
      (v2Obs_eraseInd indNm tele resLvl v e).inst (v2Obs_eraseInd indNm tele resLvl v a) k =
        v2Obs_eraseInd indNm tele resLvl v (e.inst a k)
  | .bvar i, a, k => by
    simp only [v2Obs_eraseInd, VExpr.inst]
    by_cases h1 : i < k
    · simp [h1, v2Obs_eraseInd]
    · by_cases h2 : i = k
      · simp [h2, v2Obs_eraseInd_liftN hTeleCl]
      · simp [h1, h2, v2Obs_eraseInd]
  | .sort _, _, _ => rfl
  | .const nm ls, a, k => by
    simp only [v2Obs_eraseInd, VExpr.inst]
    by_cases h : (nm == indNm) = true
    · simp only [h, ↓reduceIte]
      let m := (resLvl.inst ls).eval v
      let bd := if m = 0 then VExpr.forallE (.sort .zero) (.bvar 0)
        else .sort (v2Obs_vLevelOfNat (m - 1))
      have hBodyCl : bd.ClosedN (0 + tele.length) := by
        dsimp only [bd]; by_cases hm : m = 0
        · rw [ite_eq_left hm]; exact ⟨trivial, by simp [VExpr.ClosedN]⟩
        · rw [ite_eq_right hm]; trivial
      have hCl0 : (VExpr.lams tele bd).ClosedN 0 :=
        v2Obs_lams_closedN tele bd 0 (fun i hi => by simpa using hTeleCl i hi) hBodyCl
      exact VExpr.inst_closed (VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL hCl0))
    · simp only [h, Bool.false_eq_true, ↓reduceIte, VExpr.inst]
  | .app f x, a, k => by
    simp only [v2Obs_eraseInd, VExpr.inst,
      v2Obs_eraseInd_inst hTeleCl f a k, v2Obs_eraseInd_inst hTeleCl x a k]
  | .lam t b, a, k => by
    simp only [v2Obs_eraseInd, VExpr.inst,
      v2Obs_eraseInd_inst hTeleCl t a k, v2Obs_eraseInd_inst hTeleCl b a (k + 1)]
  | .forallE t b, a, k => by
    simp only [v2Obs_eraseInd, VExpr.inst,
      v2Obs_eraseInd_inst hTeleCl t a k, v2Obs_eraseInd_inst hTeleCl b a (k + 1)]

private theorem v2Obs_vLookup_eraseInd {indNm : VName} {tele : List VExpr} {resLvl : VLevel}
    {v : Nat → Nat} (hTeleCl : ∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN i) :
    ∀ {Γ : List VExpr} {i : Nat} {A : VExpr},
      VLookup Γ i A →
      VLookup (Γ.map (v2Obs_eraseInd indNm tele resLvl v)) i
        (v2Obs_eraseInd indNm tele resLvl v A)
  | _, _, _, .zero => by
    rw [List.map_cons, ← v2Obs_eraseInd_liftN hTeleCl]
    exact VLookup.zero
  | _, _, _, .succ hl => by
    rw [List.map_cons, ← v2Obs_eraseInd_liftN hTeleCl]
    exact VLookup.succ (v2Obs_vLookup_eraseInd hTeleCl hl)

public section

/-- **Pure 13-Rule Syntactic Erasure Morphism (`v2Obs_isDefEqB_eraseInd_sound`)**:
maps EVERY 13-rule `IsDefEqB InBound budInd (vd.addIndTypes env)` derivation back into
`IsDefEqB InBound budSub env` via `v2Obs_eraseInd`, with ZERO model assumptions beyond the
single `constDF` inhabitant witness `hDummy` for `vIt.name`! -/
theorem v2Obs_isDefEqB_eraseInd_sound {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {U U' : Nat} {v : Nat → Nat}
    {params indices : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool}
    {vIt : VInductType} {okInd : List Nat → Prop}
    (hItEq : vIt.indices = indices)
    (hFresh : env.constants vIt.name = none)
    (hUses : EnvUsesOnlyDeclared env)
    (hTeleCl : ∀ i (hi : i < (params ++ indices).length),
      ((params ++ indices)[i]'hi).ClosedN i)
    (hTeleNo : ∀ e ∈ params ++ indices, e.hasConst (· == vIt.name) = false)
    (hDummy : ∀ (Γ : List VExpr) (ls1 ls2 : List VLevel),
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      IsDefEqB InBound budSub env U' v Γ
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v (.const vIt.name ls1))
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v (.const vIt.name ls2))
        (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1)) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    ∀ {Γ : List VExpr} {e1 e2 T : VExpr},
      IsDefEqB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
        U' v Γ e1 e2 T →
      IsDefEqB InBound budSub env U' v
        (Γ.map (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v))
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v e1)
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v e2)
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v T) := by
  dsimp only
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let er := v2Obs_eraseInd vIt.name (params ++ indices) resLvl v
  have hNoOfEnv : ∀ {e : VExpr}, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (· == vIt.name) = false := fun h =>
    v2Obs_hasConst_mono_pred (fun n hn => by
      have heq : n = vIt.name := eq_of_beq hn; subst heq; simp [hFresh]) h
  have hIndTyNo : (vd.indTypeExpr vIt).hasConst (· == vIt.name) = false := by
    have hF : ∀ (xs : List VExpr) (b : VExpr),
        (∀ x ∈ xs, x.hasConst (· == vIt.name) = false) → b.hasConst (· == vIt.name) = false →
        (VExpr.foralls xs b).hasConst (· == vIt.name) = false := by
      intro xs; induction xs with
      | nil => intro _ _ hb; exact hb
      | cons x xs ih =>
        intro b hxs hb
        change (x.hasConst (· == vIt.name) || (VExpr.foralls xs b).hasConst (· == vIt.name)) = false
        rw [hxs x List.mem_cons_self, ih b (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hb]
        rfl
    change (VExpr.foralls (params ++ vIt.indices) (.sort resLvl)).hasConst (· == vIt.name) = false
    rw [hItEq]
    exact hF (params ++ indices) (.sort resLvl) hTeleNo rfl
  intro Γ e1 e2 T h; induction h with
  | bvar hl => exact .bvar (v2Obs_vLookup_eraseInd hTeleCl hl)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | @constDF Γ' c ci ls1 ls2 hc hl1 hl2 hw1 hw2 heq hok =>
    by_cases hcn : c = vIt.name
    · subst hcn
      have hciEq : ci = ⟨U, vd.indTypeExpr vIt⟩ := by
        simp [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw] at hc
        exact hc.symm
      subst hciEq
      have hok' : okInd (ls1.map (VLevel.eval v)) := by
        simpa [addIndTypesBudget, VInductDecl.indNames, v2Obs_singleVd] using hok
      have hTyEr : er ((vd.indTypeExpr vIt).instL ls1) = (vd.indTypeExpr vIt).instL ls1 :=
        v2Obs_eraseInd_id_of_noConst (by rw [hasConst_instL]; exact hIndTyNo)
      change IsDefEqB InBound budSub env U' v (Γ'.map er)
        (er (.const vIt.name ls1)) (er (.const vIt.name ls2)) (er ((vd.indTypeExpr vIt).instL ls1))
      rw [hTyEr]
      exact hDummy (Γ'.map er) ls1 ls2 hl1 hl2 hw1 hw2 heq hok'
    · have hBeqF : (c == vIt.name) = false := beq_eq_false_iff_ne.mpr hcn
      have hcEnv : env.constants c = some ci := by
        simpa [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw, hcn] using hc
      have hokEnv : budSub.okConst c (ls1.map (VLevel.eval v)) := by
        simp only [addIndTypesBudget, VInductDecl.indNames, v2Obs_singleVd, List.map_cons,
          List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hok
        rwa [ite_eq_right hcn] at hok
      have hTyEr : er (ci.type.instL ls1) = ci.type.instL ls1 :=
        v2Obs_eraseInd_id_of_noConst (by
          rw [hasConst_instL]; exact hNoOfEnv (hUses.1 c ci hcEnv))
      change IsDefEqB InBound budSub env U' v (Γ'.map er) (er (.const c ls1))
        (er (.const c ls2)) (er (ci.type.instL ls1))
      rw [hTyEr]
      simp only [er, v2Obs_eraseInd, hBeqF, Bool.false_eq_true, ↓reduceIte]
      exact .constDF hcEnv hl1 hl2 hw1 hw2 heq hokEnv
  | appDF _ _ ihf iha =>
    rw [← v2Obs_eraseInd_inst hTeleCl]
    exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha =>
    rw [← v2Obs_eraseInd_inst hTeleCl, ← v2Obs_eraseInd_inst hTeleCl]
    exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA =>
    have h1 := IsDefEqB.eta hB ihf ihA
    simpa [v2Obs_eraseInd, v2Obs_eraseInd_liftN hTeleCl] using h1
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | @extra Γ' df ls hdf hlen hw hok =>
    have hD := hUses.2 df hdf
    have hL : er (df.lhs.instL ls) = df.lhs.instL ls :=
      v2Obs_eraseInd_id_of_noConst (by rw [hasConst_instL]; exact hNoOfEnv hD.1)
    have hR : er (df.rhs.instL ls) = df.rhs.instL ls :=
      v2Obs_eraseInd_id_of_noConst (by rw [hasConst_instL]; exact hNoOfEnv hD.2.1)
    have hT : er (df.type.instL ls) = df.type.instL ls :=
      v2Obs_eraseInd_id_of_noConst (by rw [hasConst_instL]; exact hNoOfEnv hD.2.2)
    change IsDefEqB InBound budSub env U' v (Γ'.map er)
      (er (df.lhs.instL ls)) (er (df.rhs.instL ls)) (er (df.type.instL ls))
    rw [hL, hR, hT]
    exact .extra hdf hlen hw hok

/-- **Constructive `hNonRecStr` Discharge (`v2Obs_nonRec_strengthen_fields_and_idxs`)**:
strengthens BOTH `VCtorFieldsWFB` AND `VIndexArgsWFB` from `(budInd, vd.addIndTypes env)` back to
`(budSub, env)` whenever `vd.isRec = false`, directly from `v2Obs_isDefEqB_eraseInd_sound`! -/
theorem v2Obs_nonRec_strengthen_fields_and_idxs {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {params indices : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool}
    {vIt : VInductType} {okInd : List Nat → Prop}
    (hItEq : vIt.indices = indices)
    (hFresh : env.constants vIt.name = none)
    (hUses : EnvUsesOnlyDeclared env)
    (hTeleCl : ∀ i (hi : i < (params ++ indices).length),
      ((params ++ indices)[i]'hi).ClosedN i)
    (hTeleNo : ∀ e ∈ params ++ indices, e.hasConst (· == vIt.name) = false)
    (hDummy : ∀ (Γ : List VExpr) (ls1 ls2 : List VLevel),
      ls1.length = U → ls2.length = U →
      (∀ l ∈ ls1, l.WF U) → (∀ l ∈ ls2, l.WF U) →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v)) →
      IsDefEqB InBound budSub env U v Γ
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v (.const vIt.name ls1))
        (v2Obs_eraseInd vIt.name (params ++ indices) resLvl v (.const vIt.name ls2))
        (((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).instL ls1))
    {c : VInductCtor}
    (hFieldsNo : ∀ f ∈ c.fields, f.hasConst (· == vIt.name) = false)
    (hIdxsNo : ∀ idx ∈ c.indices, idx.hasConst (· == vIt.name) = false)
    (hFields :
      let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
      VCtorFieldsWFB InBound (addIndTypesBudget budSub vd okInd) vd
        (vd.addIndTypes env) v 0 params.reverse c.fields c.fieldSorts)
    (hIdxs :
      let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
      VIndexArgsWFB InBound (addIndTypesBudget budSub vd okInd)
        (vd.addIndTypes env) U params.length c.fields.length v
        (c.fields.reverse ++ params.reverse) [] c.indices indices) :
    let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
    VCtorFieldsWFB InBound budSub vd env v 0 params.reverse c.fields c.fieldSorts ∧
    VIndexArgsWFB InBound budSub env U params.length c.fields.length v
      (c.fields.reverse ++ params.reverse) [] c.indices indices := by
  dsimp only at hFields hIdxs ⊢
  let vd := v2Obs_singleVd U params vIt resLvl hasLEB isKB
  let er := v2Obs_eraseInd vIt.name (params ++ indices) resLvl v
  have hStr : ∀ {Γ e T},
      (∀ g ∈ Γ, g.hasConst (· == vIt.name) = false) →
      e.hasConst (· == vIt.name) = false → T.hasConst (· == vIt.name) = false →
      HasTypeB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env) U v Γ e T →
      HasTypeB InBound budSub env U v Γ e T := fun {Γ e T} hΓ he hT h => by
    have h1 := v2Obs_isDefEqB_eraseInd_sound hItEq hFresh hUses hTeleCl hTeleNo hDummy h
    have hΓEq : Γ.map er = Γ := by
      clear h h1 he hT
      induction Γ with
      | nil => rfl
      | cons g gs ih =>
        have hgEq : er g = g := v2Obs_eraseInd_id_of_noConst (hΓ g List.mem_cons_self)
        rw [List.map_cons, hgEq, ih (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))]
    rw [hΓEq, v2Obs_eraseInd_id_of_noConst he, v2Obs_eraseInd_id_of_noConst hT] at h1
    exact h1
  have hParNo : ∀ p ∈ params, p.hasConst (· == vIt.name) = false :=
    fun p hp => hTeleNo p (List.mem_append_left _ hp)
  have hIndNo : ∀ idx ∈ indices, idx.hasConst (· == vIt.name) = false :=
    fun idx hidx => hTeleNo idx (List.mem_append_right _ hidx)
  have hStrF : ∀ {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      (∀ g ∈ Γ, g.hasConst (· == vIt.name) = false) →
      (∀ f ∈ fs, f.hasConst (· == vIt.name) = false) →
      VCtorFieldsWFB InBound (addIndTypesBudget budSub vd okInd) vd
        (vd.addIndTypes env) v fi Γ fs ss →
      VCtorFieldsWFB InBound budSub vd env v fi Γ fs ss := by
    intro fi Γ fs ss hΓ hfs h
    induction h with
    | nil => exact .nil
    | cons h1 h2 h3 hF hpos _ ih =>
      have hFNo := hfs _ List.mem_cons_self
      exact .cons h1 h2 h3 (hStr hΓ hFNo rfl hF) hpos
        (ih (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hFNo) (hΓ g))
            (fun f hf => hfs f (List.mem_cons_of_mem _ hf)))
  have hStrI : ∀ {prev args tele : List VExpr},
      (∀ p ∈ prev, p.hasConst (· == vIt.name) = false) →
      (∀ a ∈ args, a.hasConst (· == vIt.name) = false) →
      (∀ t ∈ tele, t.hasConst (· == vIt.name) = false) →
      VIndexArgsWFB InBound (addIndTypesBudget budSub vd okInd) (vd.addIndTypes env)
        U params.length c.fields.length v (c.fields.reverse ++ params.reverse) prev args tele →
      VIndexArgsWFB InBound budSub env U params.length c.fields.length v
        (c.fields.reverse ++ params.reverse) prev args tele := by
    intro prev args tele hpr ha ht h
    have hΓNo : ∀ g ∈ c.fields.reverse ++ params.reverse, g.hasConst (· == vIt.name) = false := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hFieldsNo g (List.mem_reverse.mp h1)
      · exact hParNo g (List.mem_reverse.mp h2)
    have hBvarsNo : ∀ x ∈ VExpr.bvars params.length c.fields.length,
        x.hasConst (· == vIt.name) = false := by
      have hBv : ∀ n off x, x ∈ VExpr.bvars n off → x.hasConst (· == vIt.name) = false := by
        intro n; induction n with
        | zero => intro _ _ hx; cases hx
        | succ n ihn =>
          intro off x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · rfl
          · exact ihn off x htl
      exact hBv _ _
    induction h with
    | nil => exact .nil
    | @cons prev' a' as' J' Js' hA _ ih =>
      have hANo := ha a' List.mem_cons_self
      have hJNo := ht J' List.mem_cons_self
      have hInstNo : (J'.instList (VExpr.bvars params.length c.fields.length ++ prev')).hasConst
          (· == vIt.name) = false :=
        hasConst_instList_false hJNo fun x hx =>
          (List.mem_append.mp hx).elim (hBvarsNo x) (hpr x)
      exact .cons (hStr hΓNo hANo hInstNo hA)
        (ih (fun p hp => (List.mem_append.mp hp).elim (hpr p) (fun hm =>
              by simp only [List.mem_singleton] at hm; exact hm ▸ hANo))
            (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
            (fun t ht' => ht t (List.mem_cons_of_mem _ ht')))
  exact ⟨hStrF (fun g hg => hParNo g (List.mem_reverse.mp hg)) hFieldsNo hFields,
    hStrI (fun _ h => nomatch h) hIdxsNo hIndNo hIdxs⟩

/-! ## 5. Stage-5 Level-Shift Helper (`v2Obs_lkLevelToVLevel_cons_fresh`) -/

/-- Lift `lkLevelToVLevel lps u = some v` to `lkLevelToVLevel (uNm :: lps) u` whenever
`uNm ∉ lps` (shifting every `.param i` to `.param (i + 1)`!). -/
theorem v2Obs_lkLevelToVLevel_cons_fresh {lps : List LkName} {uNm : LkName}
    (hFresh : uNm ∉ lps) :
    ∀ {u : LkLevel} {v : VLevel},
      lkLevelToVLevel lps u = some v →
      lkLevelToVLevel (uNm :: lps) u =
        some (v.inst ((List.range lps.length).map (fun i => VLevel.param (i + 1)))) := by
  intro u; induction u with
  | zero => intro v hv; cases hv; rfl
  | succ u ih =>
    intro v hv; simp only [lkLevelToVLevel] at hv ⊢
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at hv; cases hv
    | some v0 =>
      rw [hu] at hv; cases hv
      rw [ih hu]; rfl
  | max a b iha ihb =>
    intro v hv; simp only [lkLevelToVLevel] at hv ⊢
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at hv; cases hv
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at hv; cases hv
      | some vb =>
        rw [ha, hb] at hv; cases hv
        rw [iha ha, ihb hb]; rfl
  | imax a b iha ihb =>
    intro v hv; simp only [lkLevelToVLevel] at hv ⊢
    cases ha : lkLevelToVLevel lps a with
    | none => rw [ha] at hv; cases hv
    | some va =>
      cases hb : lkLevelToVLevel lps b with
      | none => rw [ha, hb] at hv; cases hv
      | some vb =>
        rw [ha, hb] at hv; cases hv
        rw [iha ha, ihb hb]; rfl
  | mvar _ => intro v hv; cases hv
  | param nm =>
    intro v hv; simp only [lkLevelToVLevel] at hv ⊢
    cases hlu : lkLookupParamIdx lps nm with
    | none => rw [hlu] at hv; cases hv
    | some i =>
      rw [hlu] at hv; cases hv
      have hMem : nm ∈ lps := by
        have go : ∀ (xs : List LkName) (j : Nat), lkLookupParamIdx xs nm = some j → nm ∈ xs := by
          intro xs; induction xs with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro j h; simp only [lkLookupParamIdx] at h
            by_cases hx : (x == nm) = true
            · rw [eq_of_beq hx]; exact List.mem_cons_self ..
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
              cases h2 : lkLookupParamIdx xs nm with
              | none => rw [h2] at h; cases h
              | some j' => exact List.mem_cons_of_mem _ (ih j' h2)
        exact go lps i hlu
      have hNe : (uNm == nm) = false := beq_eq_false_iff_ne.mpr fun h => hFresh (h ▸ hMem)
      have hLt : i < lps.length := by
        have go : ∀ (xs : List LkName) (j : Nat),
            lkLookupParamIdx xs nm = some j → j < xs.length := by
          intro xs; induction xs with
          | nil => intro _ h; cases h
          | cons x xs ih =>
            intro j h; simp only [lkLookupParamIdx] at h
            by_cases hx : (x == nm) = true
            · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h; exact Nat.zero_lt_succ _
            · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
              cases h2 : lkLookupParamIdx xs nm with
              | none => rw [h2] at h; cases h
              | some j' =>
                rw [h2] at h; injection h with hj; subst hj
                exact Nat.succ_lt_succ (ih j' h2)
        exact go lps i hlu
      simp [lkLookupParamIdx, hNe, hlu, VLevel.inst, List.getElem?_map,
        List.getElem?_range hLt]

/-- **Ceiling-Free Sort Cast Elimination (`v2Obs_castB_sort_to_hasTypeB_ex`)**:
eliminates `HasTypeCastB ... (oc := False) ... Γ A (.sort u)` into 13-rule
`HasTypeB ... Γ A (.sort u1)` with `u1.WF U`, `VLevel.Equiv u u1`, and `InBound (u1.eval v)`
— requires ZERO `huWf` and ZERO `InBound (u.eval v + 1)`, working even at the `Sort 8` ceiling! -/
theorem v2Obs_castB_sort_to_hasTypeB_ex {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env)
    {Γ : List VExpr} {A : VExpr} {u : VLevel}
    (hwf : CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ)
    (hBu : InBound (u.eval v))
    (h : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort u)) :
    ∃ u1 : VLevel, u1.WF U ∧ VLevel.Equiv u u1 ∧ InBound (u1.eval v) ∧
      HasTypeB InBound bud env U v Γ A (.sort u1) := by
  have ht := (isDefEqCastB_to_isDefEqTopB H bud env U v hcl hvPos hM hSyn hwf h).to_tyEqGen_sort hcl
  obtain ⟨u1, hwu1, heq1, hA1⟩ := ht.hasType_l
  exact ⟨u1, hwu1, heq1, heq1 v ▸ hBu, hA1⟩

/-- **Ceiling-Free `VTelescopeWFB` Lift (`v2Obs_teleWFCastB_to_teleWFB_ex`)**:
lifts `V2IndObsTeleWFCastB` (`oc = False`) into `VTelescopeWFB` directly from `GEnvModel` +
`DefEqsSynInvB` with ZERO `InBound (u.eval v + 1)` side condition! -/
theorem v2Obs_teleWFCastB_to_teleWFB_ex {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat}
    {M : VName → List VLevel → H.Val}
    (hcl : env.Closed) (hvPos : ∀ i < U, 1 ≤ v i) (hM : GEnvModel H bud env U v M)
    (hSyn : DefEqsSynInvB InBound bud env) :
    ∀ {Γ tele : List VExpr},
      CtxWfCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ →
      V2IndObsTeleWFCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ tele →
      VTelescopeWFB InBound bud env U v Γ tele
  | _, [], _, _ => .nil
  | _, _ :: _, hwf, ⟨⟨_, hBu, hTy⟩, hRest⟩ =>
    let ⟨_, _, _, hBu1, hA1⟩ := v2Obs_castB_sort_to_hasTypeB_ex H hcl hvPos hM hSyn hwf hBu hTy
    .cons hBu1 hA1 (v2Obs_teleWFCastB_to_teleWFB_ex H hcl hvPos hM hSyn (.cons hwf hBu hTy) hRest)

/-- Lift `V2IndObsTeleWFCastB` across `tele` into `CtxWfCastB` on `tele.reverse ++ Γ`. -/
theorem v2Obs_teleWFCastB_to_ctxWfCastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr},
      CtxWfCastB InBound bud env oc U v Γ →
      V2IndObsTeleWFCastB InBound bud env oc U v Γ tele →
      CtxWfCastB InBound bud env oc U v (tele.reverse ++ Γ)
  | _, [], hwf, _ => hwf
  | Γ, A :: rest, hwf, ⟨⟨_, hBu, hTy⟩, hRest⟩ => by
    simpa [List.reverse_cons, List.append_assoc] using
      v2Obs_teleWFCastB_to_ctxWfCastB (.cons hwf hBu hTy) hRest

/-- Constructively lift `v2Stage1CheckOkCastB` (`oc = False`) into `v2Stage1CheckOk` from a
minimal semantic model (ZERO `InBound (u.eval v + 1)`, works even at the `Sort 8` ceiling!). -/
theorem v2Obs_stage1_checkOkCastB_to_checkOk_of_model.{u} {InBound : Nat → Prop}
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop}
    (hcl : env.Closed)
    (hMod : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      (∀ i < lps.length, 1 ≤ v i) ∧
      ∃ (H : SemHierarchy.{u} InBound) (M : VName → List VLevel → H.Val),
        GEnvModel H budSub env lps.length v M ∧
        DefEqsSynInvB InBound budSub env)
    (h1 : v2Stage1CheckOkCastB InBound budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
      params indices resLvl okInd) :
    v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd := by
  obtain ⟨hNe, hResWf, hFr1, hFr2, hNQ, hAll⟩ := h1
  refine ⟨hNe, hResWf, hFr1, hFr2, hNQ, fun us hlen hok => ?_⟩
  obtain ⟨hBu, hParC, hIdxC⟩ := hAll us hlen hok
  obtain ⟨hvPos, H, M, hM, hSyn⟩ := hMod us hlen hok
  have hParWf : CtxWfCastB InBound budSub env (fun _ _ _ _ _ _ => False) lps.length
      (fun i => us.getD i 0) params.reverse := by
    simpa using v2Obs_teleWFCastB_to_ctxWfCastB .nil hParC
  exact ⟨hBu, v2Obs_teleWFCastB_to_teleWFB_ex H hcl hvPos hM hSyn .nil hParC,
    v2Obs_teleWFCastB_to_teleWFB_ex H hcl hvPos hM hSyn hParWf hIdxC⟩

end

private theorem v2Obs_isDefEqB_to_castB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    {Γ : List VExpr} {e1 e2 A : VExpr} (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    IsDefEqCastB InBound bud env oc U v Γ e1 e2 A := by
  induction h with
  | bvar hl => exact .bvar hl
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 heq hB => exact .sortDF h1 h2 heq hB
  | constDF hc hl1 hl2 hw1 hw2 heq hok => exact .constDF hc hl1 hl2 hw1 hw2 heq hok
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF hB _ _ ihA ihb => exact .lamDF hB ihA ihb
  | forallEDF hB1 hB2 _ _ ihA ihB => exact .forallEDF hB1 hB2 ihA ihB
  | defeq hB _ _ ihAB ihe => exact .defeq hB ihAB ihe
  | beta hB _ _ _ ihA ihb iha => exact .beta hB ihA ihb iha
  | eta hB _ _ ihf ihA => exact .eta hB ihf ihA
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | extra hdf hl hw hok => exact .extra hdf hl hw hok

private theorem v2Obs_isDefEqB_noConst {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {nm : VName}
    (hFresh : env.constants nm = none) (hUses : EnvUsesOnlyDeclared env)
    {Γ : List VExpr} {e1 e2 A : VExpr}
    (hΓ : ∀ g ∈ Γ, g.hasConst (· == nm) = false)
    (h : IsDefEqB InBound bud env U v Γ e1 e2 A) :
    e1.hasConst (· == nm) = false ∧ e2.hasConst (· == nm) = false ∧
      A.hasConst (· == nm) = false := by
  have hNo : ∀ {e : VExpr}, e.hasConst (fun n => (env.constants n).isNone) = false →
      e.hasConst (· == nm) = false := fun h =>
    v2Obs_hasConst_mono_pred (fun n hn => by
      have heq : n = nm := eq_of_beq hn; subst heq; simp [hFresh]) h
  induction h with
  | bvar hl =>
    have hA := vLookup_hasConst_false (p := (· == nm)) hl hΓ
    exact ⟨rfl, rfl, hA⟩
  | symm _ ih => exact ⟨(ih hΓ).2.1, (ih hΓ).1, (ih hΓ).2.2⟩
  | trans _ _ ih1 ih2 => exact ⟨(ih1 hΓ).1, (ih2 hΓ).2.1, (ih1 hΓ).2.2⟩
  | sortDF _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | @constDF _ c ci ls1 _ hc _ _ _ _ _ _ =>
    have hne : c ≠ nm := fun heq => by subst heq; rw [hFresh] at hc; cases hc
    have hb : (c == nm) = false := beq_eq_false_iff_ne.mpr hne
    exact ⟨hb, hb, by rw [hasConst_instL]; exact hNo (hUses.1 c ci hc)⟩
  | appDF _ _ ihf iha =>
    obtain ⟨hf1, hf2, hPi⟩ := ihf hΓ
    obtain ⟨ha1, ha2, _⟩ := iha hΓ
    have hB := (Bool.or_eq_false_iff.mp hPi).2
    exact ⟨by simp [VExpr.hasConst, hf1, ha1], by simp [VExpr.hasConst, hf2, ha2],
      hasConst_inst_false hB ha1⟩
  | lamDF _ _ _ ihA ihb =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hb1, hb2, hB⟩ := ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA1) (hΓ g))
    exact ⟨by simp [VExpr.hasConst, hA1, hb1], by simp [VExpr.hasConst, hA2, hb2],
      by simp [VExpr.hasConst, hA1, hB]⟩
  | forallEDF _ _ _ _ ihA ihB =>
    obtain ⟨hA1, hA2, _⟩ := ihA hΓ
    obtain ⟨hB1, hB2, _⟩ := ihB (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA1) (hΓ g))
    exact ⟨by simp [VExpr.hasConst, hA1, hB1], by simp [VExpr.hasConst, hA2, hB2], rfl⟩
  | defeq _ _ _ ihAB ihe =>
    obtain ⟨_, hB, _⟩ := ihAB hΓ
    obtain ⟨he1, he2, _⟩ := ihe hΓ
    exact ⟨he1, he2, hB⟩
  | beta _ _ _ _ ihA ihb iha =>
    obtain ⟨hA, _, _⟩ := ihA hΓ
    obtain ⟨hb, _, hB⟩ := ihb (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hA) (hΓ g))
    obtain ⟨ha, _, _⟩ := iha hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hb, ha], hasConst_inst_false hb ha,
      hasConst_inst_false hB ha⟩
  | eta _ _ _ ihf ihA =>
    obtain ⟨hf, _, hPi⟩ := ihf hΓ
    obtain ⟨hA, _, _⟩ := ihA hΓ
    exact ⟨by simp [VExpr.hasConst, hA, hasConst_liftN, hf], hf, hPi⟩
  | proofIrrel _ _ _ _ ih1 ih2 =>
    obtain ⟨h1, _, hp⟩ := ih1 hΓ
    obtain ⟨h2, _, _⟩ := ih2 hΓ
    exact ⟨h1, h2, hp⟩
  | extra hdf _ _ _ =>
    have hD := hUses.2 _ hdf
    exact ⟨by rw [hasConst_instL]; exact hNo hD.1, by rw [hasConst_instL]; exact hNo hD.2.1,
      by rw [hasConst_instL]; exact hNo hD.2.2⟩

public section

/-- Constructively lift `VTelescopeWFB` to `CtxWfCastB` on `tele.reverse ++ Γ`. -/
theorem v2Obs_teleWFB_to_ctxWfCastB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat} :
    ∀ {Γ tele : List VExpr},
      CtxWfCastB InBound bud env oc U v Γ →
      VTelescopeWFB InBound bud env U v Γ tele →
      CtxWfCastB InBound bud env oc U v (tele.reverse ++ Γ)
  | _, [], hwf, _ => hwf
  | _, _ :: _, hwf, .cons hBu hA hRest => by
    simpa [List.reverse_cons, List.append_assoc] using
      v2Obs_teleWFB_to_ctxWfCastB (.cons hwf hBu (v2Obs_isDefEqB_to_castB hA)) hRest

/-- Constructively lift `V2IndObsCtorFieldsWFCastB` to `CtxWfCastB` on `fs.reverse ++ Γ`. -/
theorem v2Obs_ctorFieldsWFCastB_to_ctxWfCastB {InBound : Nat → Prop} {bud : VBudget}
    {decl : VInductDecl} {envInd : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      CtxWfCastB InBound bud envInd oc decl.uvars v Γ →
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd oc v fi Γ fs us →
      CtxWfCastB InBound bud envInd oc decl.uvars v (fs.reverse ++ Γ)
  | _, _, [], [], hwf, _ => hwf
  | _, _, [], _ :: _, _, h => False.elim h
  | _, _, _ :: _, [], _, h => False.elim h
  | _, _, _ :: _, _ :: _, hwf, ⟨_, _, hBu, hTy, _, hRest⟩ => by
    simpa [List.reverse_cons, List.append_assoc] using
      v2Obs_ctorFieldsWFCastB_to_ctxWfCastB (.cons hwf hBu hTy) hRest

/-- Constructively lift `V2IndObsCtorFieldsWFCastB` to 13-rule `VCtorFieldsWFB` from `GEnvModel` +
`DefEqsSynInvB` + `CtxWfCastB`, maintaining `CtxWfCastB` automatically across the fields! -/
theorem v2Obs_ctorFieldsWFCastB_to_wfb_of_model {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {decl : VInductDecl} {envInd : Spec.VEnv}
    {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : envInd.Closed) (hvPos : ∀ i < decl.uvars, 1 ≤ v i)
    (hM : GEnvModel H bud envInd decl.uvars v M) (hSyn : DefEqsSynInvB InBound bud envInd) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      CtxWfCastB InBound bud envInd (fun _ _ _ _ _ _ => False) decl.uvars v Γ →
      (∀ u ∈ us, InBound (u.eval v + 1)) →
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd (fun _ _ _ _ _ _ => False) v fi Γ fs us →
      VCtorFieldsWFB InBound bud decl envInd v fi Γ fs us
  | _, _, [], [], _, _, _ => .nil
  | _, _, [], _ :: _, _, _, h => False.elim h
  | _, _, _ :: _, [], _, _, h => False.elim h
  | _, _, _ :: _, _ :: _, hwf, hBu1, ⟨h1, h2, h3, h4, h5, hRest⟩ =>
    .cons h1 h2 h3
      (v2Obs_castB_sort_to_hasTypeB H hcl hvPos hM hSyn hwf h1 (hBu1 _ List.mem_cons_self) h4) h5
      (v2Obs_ctorFieldsWFCastB_to_wfb_of_model H hcl hvPos hM hSyn (.cons hwf h3 h4)
        (fun u hu => hBu1 u (List.mem_cons_of_mem _ hu)) hRest)

/-- Every well-typed telescope `VTelescopeWFB ... Γ tele` has `ClosedN (Γ.length + i)` on entry
`i`! -/
theorem v2Obs_teleWFB_closedN {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} (hcl : env.Closed) :
    ∀ {Γ tele : List VExpr},
      (∀ i (hi : i < Γ.length), (Γ[i]'hi).ClosedN (Γ.length - 1 - i)) →
      VTelescopeWFB InBound bud env U v Γ tele →
      ∀ i (hi : i < tele.length), (tele[i]'hi).ClosedN (Γ.length + i)
  | _, [], _, _, _, hi => nomatch hi
  | Γ, A :: rest, hΓ, .cons _ hA hRest, i, hi => by
    have hACl : A.ClosedN Γ.length := (isDefEqB_closedN hcl hA).1
    cases i with
    | zero => simpa using hACl
    | succ j =>
      have hΓ' : ∀ k (hk : k < (A :: Γ).length),
          ((A :: Γ)[k]'hk).ClosedN ((A :: Γ).length - 1 - k) :=
        fun k hk => by
          cases k with
          | zero => simpa using hACl
          | succ k' =>
            have hk' : k' < Γ.length := by simp at hk; omega
            have hSub : (A :: Γ).length - 1 - (k' + 1) = Γ.length - 1 - k' := by simp; omega
            rw [hSub]; exact hΓ k' hk'
      have hj : j < rest.length := by simp at hi; omega
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        v2Obs_teleWFB_closedN hcl hΓ' hRest j hj

/-- Every well-typed telescope `VTelescopeWFB ... Γ tele` in an environment where `nm` is fresh
never mentions `nm`! -/
theorem v2Obs_teleWFB_hasConst_false {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {nm : VName}
    (hFresh : env.constants nm = none) (hUses : EnvUsesOnlyDeclared env) :
    ∀ {Γ tele : List VExpr},
      (∀ g ∈ Γ, g.hasConst (· == nm) = false) →
      VTelescopeWFB InBound bud env U v Γ tele →
      ∀ e ∈ tele, e.hasConst (· == nm) = false
  | _, [], _, _, _, he => nomatch he
  | _, _ :: _, hΓ, .cons _ hA hRest, e, he => by
    have hANo := (v2Obs_isDefEqB_noConst hFresh hUses hΓ hA).1
    rcases List.mem_cons.mp he with rfl | htl
    · exact hANo
    · exact v2Obs_teleWFB_hasConst_false hFresh hUses
        (fun g hg => (List.mem_cons.mp hg).elim (· ▸ hANo) (hΓ g)) hRest e htl

/-- For a singleton `VInductDecl`, `vd.hasIndOcc e = false` implies `e.hasConst (· == vIt.name) =
false`. -/
theorem v2Obs_hasIndOcc_false_single_noConst {U : Nat} {params : List VExpr} {vIt : VInductType}
    {resLvl : VLevel} {hasLEB isKB : Bool} {e : VExpr}
    (h : (v2Obs_singleVd U params vIt resLvl hasLEB isKB).hasIndOcc e = false) :
    e.hasConst (· == vIt.name) = false :=
  v2Obs_hasConst_mono_pred (fun n hn => by
    simp [VInductDecl.indNames, v2Obs_singleVd, eq_of_beq hn]) h

/-- For a non-recursive singleton `VInductDecl` (`vd.isRec = false`), no constructor field mentions
`vIt.name`! -/
theorem v2Obs_isRec_false_fields_noConst {U : Nat} {params : List VExpr} {vIt : VInductType}
    {resLvl : VLevel} {hasLEB isKB : Bool}
    (hNr : (v2Obs_singleVd U params vIt resLvl hasLEB isKB).isRec = false)
    {c : VInductCtor} (hc : c ∈ vIt.ctors) {f : VExpr} (hf : f ∈ c.fields) :
    f.hasConst (· == vIt.name) = false := by
  have h1 : ∀ it ∈ (v2Obs_singleVd U params vIt resLvl hasLEB isKB).types,
      ∀ c' ∈ it.ctors, ∀ f' ∈ c'.fields,
        (v2Obs_singleVd U params vIt resLvl hasLEB isKB).hasIndOcc f' = false := by
    unfold VInductDecl.isRec at hNr
    simp only [List.any_eq_false, Bool.not_eq_true] at hNr
    exact hNr
  exact v2Obs_hasIndOcc_false_single_noConst (h1 vIt (by simp [v2Obs_singleVd]) c hc f hf)

/-- Singleton `vd.addIndTypes env` preserves `env.Closed` whenever `resLvl.WF U` and the
parameter/index telescopes are closed and level-well-formed! -/
theorem v2Obs_addIndTypes_closed_of_teleWFB {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {params indices : List VExpr}
    {resLvl : VLevel} {hasLEB isKB : Bool} {vIt : VInductType}
    (hItEq : vIt.indices = indices) (hcl : env.Closed) (hResWf : resLvl.WF U)
    (hParWF : VTelescopeWFB InBound bud env U v [] params)
    (hIdxWF : VTelescopeWFB InBound bud env U v params.reverse indices) :
    ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).addIndTypes env).Closed := by
  have hTele : VTelescopeWFB InBound bud env U v [] (params ++ indices) :=
    v2Obs_teleWFB_append hParWF (by simpa using hIdxWF)
  have hCl : ∀ i (hi : i < (params ++ indices).length), ((params ++ indices)[i]'hi).ClosedN i :=
    fun i hi => by simpa using v2Obs_teleWFB_closedN hcl (fun _ h => by cases h) hTele i hi
  have hLvl : ∀ e ∈ params ++ indices, e.LevelWF U := v2Obs_teleWFB_levelWF hcl hTele
  have hTyWF : ((v2Obs_singleVd U params vIt resLvl hasLEB isKB).indTypeExpr vIt).WF U 0 := by
    unfold VInductDecl.indTypeExpr v2Obs_singleVd; dsimp only; rw [hItEq]
    refine ⟨v2Obs_foralls_levelWF hLvl hResWf, ?_⟩
    have go : ∀ (xs : List VExpr) (k : Nat),
        (∀ i (hi : i < xs.length), (xs[i]'hi).ClosedN (k + i)) →
        (VExpr.foralls xs (.sort resLvl)).ClosedN k := by
      intro xs; induction xs with
      | nil => intro _ _; trivial
      | cons x rest ih =>
        intro k hxs
        exact ⟨by simpa using hxs 0 (Nat.zero_lt_succ _),
          ih (k + 1) fun i hi => by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              hxs (i + 1) (Nat.succ_lt_succ hi)⟩
    exact go (params ++ indices) 0 fun i hi => by simpa using hCl i hi
  refine ⟨fun c ci hc => ?_, fun df hdf => hcl.2 df hdf⟩
  simp only [VInductDecl.addIndTypes, v2Obs_singleVd, List.foldl_cons, List.foldl_nil,
    Spec.VEnv.addConstRaw] at hc
  split at hc
  · cases hc; exact hTyWF
  · exact hcl.1 c ci hc

end

#assert_std3 V2IndObsHookGuardClean
#assert_std3 v2Obs_hookGuard_of_clean
#assert_std3 v2Obs_castB_sort_to_hasTypeB
#assert_std3 v2Obs_teleWFCastB_to_teleWFB_of_gEnvModel
#assert_std3 v2Obs_singleVd
#assert_std3 v2Obs_indexArgsWFB_of_apps
#assert_std3 v2Obs_vLevelOfNat
#assert_std3 v2Obs_eraseInd
#assert_std3 v2Obs_eraseInd_id_of_noConst
#assert_std3 v2Obs_isDefEqB_eraseInd_sound
#assert_std3 v2Obs_nonRec_strengthen_fields_and_idxs
#assert_std3 v2Obs_lkLevelToVLevel_cons_fresh
#assert_std3 v2Obs_castB_sort_to_hasTypeB_ex
#assert_std3 v2Obs_teleWFCastB_to_teleWFB_ex
#assert_std3 v2Obs_teleWFCastB_to_ctxWfCastB
#assert_std3 v2Obs_stage1_checkOkCastB_to_checkOk_of_model
#assert_std3 v2Obs_teleWFB_to_ctxWfCastB
#assert_std3 v2Obs_ctorFieldsWFCastB_to_ctxWfCastB
#assert_std3 v2Obs_ctorFieldsWFCastB_to_wfb_of_model
#assert_std3 v2Obs_teleWFB_closedN
#assert_std3 v2Obs_teleWFB_hasConst_false
#assert_std3 v2Obs_hasIndOcc_false_single_noConst
#assert_std3 v2Obs_isRec_false_fields_noConst
#assert_std3 v2Obs_addIndTypes_closed_of_teleWFB

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
