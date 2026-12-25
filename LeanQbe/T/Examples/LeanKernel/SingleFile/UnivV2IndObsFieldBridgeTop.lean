/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeMinor
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — Top Capstone, Clean-Field Preservation & `Nat` `0`-Hyp Witness
  (`SingleFile/UnivV2IndObsFieldBridgeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Syntactic Clean-Field Preservation (`v2Obs_ctorFieldsClean_of_noNewDefRec`):**
   proves that `v2ObsCtorFieldsClean lkenv lkIt = true` is preserved across any environment
   extension `lkenv4` introducing no new `.defnInfo` or `.recInfo` constants relative to `lkenv`.
2. **Transitive Public Re-Exports of Compiled Inert-Precondition C0 Discharges (via
   `UnivV2IndObsFieldBridgeMinor`):**
   - `v2Obs_whnfInert_of_canon` (compiled `lk_v2_ind_tc_whnf` on WHNF-inert expressions),
   - `v2Obs_inferFvar_of_canon` (compiled `lk_v2_ind_tc_infer` on `.fvar`),
   - `v2Obs_whnfPosInert_of_canon` (compiled Stage-3 `lk_v2_ind_tc_whnf` positivity reflection),
   - `v2Obs_isRecArgInert_of_canon` (compiled `lk_v2_ind_is_rec_arg`),
   - `v2Obs_buildMinorInert_of_canon` (compiled `lk_v2_ind_build_minor`).
3. **Compile-Time `#eval`-Verified `0`-Hyp Constructive Witness on Real `Nat : Type`
   (`v2ObsNatVCtors`, `v2Obs_nat_isPosField`, `v2Obs_nat_envIndCl`,
   `lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness`, `isForall = false` raw & `Meta.whnf`):**
   unconditionally (`0` hyps!) inhabits syntactic clean-field verification on `Nat`, compiled
   `lk_v2_ind_is_rec_arg` (`v2ObsIsRecArgInertSpec`), compiled `lk_v2_ind_build_minor`
   (`v2ObsBuildMinorInertSpec`), compiled Stage-3 `lk_v2_ind_tc_whnf` positivity reflection
   (`v2ObsWhnfPosInertSpec`, with `TrExprS` determinism proved directly on `lkenvTmpNat`),
   AND non-vacuity of the pure-data env-slot / cdecl / TC-cache readiness invariants directly
   on real compiled `sfV2IndCanonPreEnv`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeTop

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec
open Env.Spec Env.Decl Env.InductiveCicBridge Env.DeclCicBridge
open Spec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeWitnessBase
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2IndObsBase UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open UnivV2IndObsCalleesCloseEnv
open UnivV2IndObsFinalCloseTcBridge
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnf2 UnivV2IndObsFieldBridgeC1
open UnivV2IndObsFieldBridgeClean UnivV2IndObsFieldBridgeRecArg UnivV2IndObsFieldBridgeMinor
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Syntactic Clean-Field Preservation Across Stage-4 Environment Extension -/

public section

/-- `v2ObsCtorFieldsClean` is preserved whenever `lkenv4` introduces no new `.defnInfo` or
`.recInfo` constants relative to `lkenv`. -/
theorem v2Obs_ctorFieldsClean_of_noNewDefRec {lkenv lkenv4 : LkEnv} {lkIt : LkInductiveType}
    (hNoDef : ∀ nm dv, lkenv4.find? nm = some (.defnInfo dv) →
      lkenv.find? nm = some (.defnInfo dv))
    (hNoRec : ∀ nm rv, lkenv4.find? nm = some (.recInfo rv) →
      lkenv.find? nm = some (.recInfo rv))
    (hClean : v2ObsCtorFieldsClean lkenv lkIt = true) :
    v2ObsCtorFieldsClean lkenv4 lkIt = true := by
  have hDefM : ∀ nm,
      (match lkenv.find? nm with | some (.defnInfo _) => false | _ => true) = true →
      (match lkenv4.find? nm with | some (.defnInfo _) => false | _ => true) = true := by
    intro nm hm
    cases hf4 : lkenv4.find? nm with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo dv => rw [hNoDef nm dv hf4] at hm; exact hm
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ =>
        rfl
  have hDefRecM : ∀ nm,
      (match lkenv.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true →
      (match lkenv4.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true := by
    intro nm hm
    cases hf4 : lkenv4.find? nm with
    | none => rfl
    | some ci =>
      cases ci with
      | defnInfo dv => rw [hNoDef nm dv hf4] at hm; exact hm
      | recInfo rv => rw [hNoRec nm rv hf4] at hm; exact hm
      | axInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ => rfl
  have hWhnf : ∀ e, v2ObsWhnfInertOpenOn lkenv e = true → v2ObsWhnfInertOpenOn lkenv4 e = true := by
    intro e; cases e with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => exact id
    | const nm _ => exact hDefM nm
    | app f a =>
      intro h; dsimp only [v2ObsWhnfInertOpenOn] at h ⊢
      cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
      | const nm _ =>
        rw [hhd] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hDefRecM nm h.2⟩
      | bvar _ | fvar _ => rfl
      | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        rw [hhd] at h; cases h
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro h; cases h
  have hPi : ∀ e, v2ObsPiSpineInert lkenv e = true → v2ObsPiSpineInert lkenv4 e = true := by
    intro e; induction e with
    | forallE _ _ bd _ _ ihb => exact ihb
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact hWhnf _
  have hCt : ∀ e, v2ObsCtorTypeClean lkenv e = true → v2ObsCtorTypeClean lkenv4 e = true := by
    intro e; induction e with
    | forallE _ dom bd _ _ ihb =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hPi dom hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩, ihb hc.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨hWhnf _ hc.1, hc.2⟩
  exact List.all_eq_true.mpr fun c hc => hCt c.type (List.all_eq_true.mp hClean c hc)

end

/-! ## 2. Concrete Real-Compiled `0`-Hyp Constructive Witness on Real `Nat : Type` -/

private theorem fb_wit_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem fb_wit_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty) ih
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp⟩

private theorem fb_wit_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem fb_wit_semAt_postMono (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q₁ Q₂ X himp ⟨hs, hn, h⟩ => ⟨hs, hn, hM g as bs xs m Q₁ Q₂ X himp h⟩
  | k + 1 => fun g as bs xs m Q₁ Q₂ X himp h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (fb_wit_semAt_postMono Γ₀ hM k g as bs xs m Q₁ Q₂ X himp h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_mono (fun r m' hq => himp r m' hq) (fun _ _ _ _ hx => hx) _ m hwp⟩

private theorem fb_wit_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (fb_wit_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem fb_wit_semAt_fn_body (Γ₀ : Env) :
    ∀ (k : Nat) {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X : XPost},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      witObsSemAt Γ₀ k nm as bs xs m Q X →
      ∃ j < k, ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧
        ∃ (ha : f.as = as) (hb : f.rs = bs),
          Func.wpRoInd RoState.empty (witObsSemAt Γ₀ j) sfBotCodeSpec f.body (ha ▸ xs) m
            (fun r m' => Q (hb ▸ r) m') X
  | 0, _, _, _, _, _, _, _, hmem, ⟨_, hnot, _⟩ => False.elim (hnot hmem)
  | k + 1, _, _, _, _, _, _, _, hmem, Or.inl h => by
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := fb_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem fb_wit_semAt_all (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) (k : Nat) : v2ObsEnvAll (witObsSemAt Γ₀ k) := by
  have hnd : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.2
  induction k with
  | zero =>
    intro ι hne nm as bs xs m Qs X hAll
    haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
    exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
  | succ k ih =>
    intro ι hne nm as bs xs m Qs X hAll
    haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
    by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · obtain ⟨j0, _, f0, hf0, hnm0, ha0, hb0, _⟩ :=
        fb_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
      subst hnm0; subst ha0; subst hb0
      refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
      refine v2Obs_func_wpRoInd_all (lkSfTcEngine_fns_wf f0 hf0)
        (fb_wit_semAt_postMono Γ₀ hM k) (fb_wit_semAt_xMono Γ₀ hX k)
        ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
      obtain ⟨ji, hji, fi, hfi, hnmi, hai, hbi, hwpi⟩ :=
        fb_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
      have hfeq : fi = f0 := fb_wit_fn_unique hnd hfi hf0 hnmi
      subst hfeq
      exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
        (fb_wit_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
    · refine Or.inl (ih fun i => ?_)
      rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
      · exact h1
      · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))

private theorem fb_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := fb_wit_semAt_mono
  hbmono := fb_wit_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem fb_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem fb_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [fb_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact fb_wit_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem fb_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem fb_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) fb_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) fb_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [fb_wit_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, fb_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => fb_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      fb_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := fb_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := fb_wit_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := fb_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := fb_wit_semAt_xMono Γ₀ hX _

public section

/-- Canonical `Nat : Type` constructor specs (`Nat.zero : Nat`, `Nat.succ : Nat → Nat`). -/
@[expose] def v2ObsNatVCtors : List VInductCtor :=
  let natNm := lkNameToVName v2ObsNatLkIt.name
  [ ⟨lkNameToVName (.str v2ObsNatLkIt.name "zero".toUTF8.toList), [], [], []⟩
  , ⟨lkNameToVName (.str v2ObsNatLkIt.name "succ".toUTF8.toList),
      [.const natNm []], [.succ .zero], []⟩ ]

/-- Constructive `0`-hyp positivity proof for EVERY constructor field of `Nat` (`Nat.zero` has `0`
fields; `Nat.succ`'s recursive field `Nat` satisfies `parseRecField 0 (.const Nat []) =
some ([], 0, [])`). -/
theorem v2Obs_nat_isPosField :
    let vIt : VInductType := ⟨lkNameToVName v2ObsNatLkIt.name, [], v2ObsNatVCtors⟩
    let vd : VInductDecl := v2Obs_singleVd 0 [] vIt (.succ .zero) true false
    ∀ vC ∈ v2ObsNatVCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk) := by
  dsimp only; intro vC hvC k hk
  simp only [v2ObsNatVCtors, List.mem_cons, List.not_mem_nil, or_false] at hvC
  rcases hvC with rfl | rfl
  · cases hk
  · cases k with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      right
      unfold v2Obs_singleVd VInductDecl.parseRecField VInductDecl.parseRecFieldAux
        VInductDecl.parseValidIndApp VInductDecl.findIndIdx VInductDecl.findIndIdx.go
        VInductDecl.indLvls VInductDecl.numParams VExpr.getAppFn VExpr.getAppArgs
        VExpr.getAppArgsAcc VExpr.bvars VLevel.params
      simp
    | succ k' => exact nomatch Nat.lt_of_succ_lt_succ hk

/-- Constructive `0`-hyp closedness proof for `(vdNat.addIndTypes Spec.VEnv.empty).Closed`. -/
theorem v2Obs_nat_envIndCl :
    let vIt : VInductType := ⟨lkNameToVName v2ObsNatLkIt.name, [], v2ObsNatVCtors⟩
    let vd : VInductDecl := v2Obs_singleVd 0 [] vIt (.succ .zero) true false
    (vd.addIndTypes Spec.VEnv.empty).Closed := by
  refine ⟨fun nm ci hci => ?_, fun df hdf => by
    simp [v2Obs_singleVd, VInductDecl.addIndTypes, Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hdf⟩
  simp only [v2Obs_singleVd, VInductDecl.addIndTypes, List.foldl_cons, List.foldl_nil,
    Spec.VEnv.addConstRaw, Spec.VEnv.empty] at hci
  split at hci
  · cases hci
    exact ⟨by simp [VInductDecl.indTypeExpr, VExpr.foralls, VExpr.LevelWF, VLevel.WF],
      by simp [VInductDecl.indTypeExpr, VExpr.foralls, VExpr.ClosedN]⟩
  · cases hci

private theorem fb_wit_trProj_tmpNat_false {env : Spec.VEnv} {U Γ sn idx inner innerTy proj projTy}
    (htp : TrProj env
      (({} : LkEnv).setConst (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩))
      U Γ sn idx inner innerTy proj projTy) : False := by
  rcases htp with ⟨_, _, _, _, _, _, _, _, _, _, _, hfind, _⟩
  simp only [LkEnv.find?, LkEnv.setConst, LkConstInfo.name, List.find?_cons] at hfind
  split at hfind <;> cases hfind

private theorem fb_wit_trExprS_tmpNat_det {env : Spec.VEnv} :
    ∀ {Δ : VLCtx} {e : LkExpr} {v1 v2 : VExpr},
      TrExprS env
        (({} : LkEnv).setConst (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩))
        [] Δ e v1 →
      TrExprS env
        (({} : LkEnv).setConst (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩))
        [] Δ e v2 →
      v1 = v2 := by
  intro Δ e v1 v2 h1
  induction h1 generalizing v2 with
  | bvar hlu => intro h2; cases h2 with | bvar hlu2 => rw [hlu] at hlu2; exact Option.some.inj hlu2
  | fvar hlu => intro h2; cases h2 with | fvar hlu2 => rw [hlu] at hlu2; exact Option.some.inj hlu2
  | sort hu => intro h2; cases h2 with | sort hu2 => rw [hu] at hu2; rw [Option.some.inj hu2]
  | const hus =>
      intro h2; cases h2 with | const hus2 => rw [hus] at hus2; rw [Option.some.inj hus2]
  | app _ _ ihf iha =>
      intro h2; cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
  | lam _ _ iht ihb =>
      intro h2; cases h2 with
      | lam ht2 hb2 => have ht := iht ht2; subst ht; rw [ihb hb2]
  | forallE _ _ iht ihb =>
      intro h2; cases h2 with
      | forallE ht2 hb2 => have ht := iht ht2; subst ht; rw [ihb hb2]
  | letE _ _ _ _ _ iht ihv ihb =>
      intro h2; cases h2 with
      | letE ht2 hv2 _ _ hb2 =>
        have ht := iht ht2; have hv := ihv hv2; subst ht; subst hv; exact ihb hb2
  | lit => intro h2; cases h2; rfl
  | mdata _ ih => intro h2; cases h2 with | mdata h2' => exact ih h2'
  | proj _ _ htp => exact False.elim (fb_wit_trProj_tmpNat_false htp)

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
`<= std3`) Field-Bridge Master Witness (`lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness`):**
unconditionally (`0` hyps!) inhabits the compiled inert-precondition C0 discharges DIRECTLY on
real compiled `Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` for real
**`Nat : Type` (`zero : Nat`, `succ : Nat → Nat`)**:
1. Syntactic clean-field verification `v2ObsCtorFieldsClean ({} : LkEnv) v2ObsNatLkIt = true`,
2. Compiled **`lk_v2_ind_is_rec_arg`** (`v2ObsIsRecArgInertSpec` on `Nat`) (`0` hyps!),
3. Compiled **`lk_v2_ind_build_minor`** (`v2ObsBuildMinorInertSpec` on `Nat`) (`0` hyps!),
4. Compiled Stage-3 **`lk_v2_ind_tc_whnf`** positivity reflection (`v2ObsWhnfPosInertSpec` on
   `Nat`, with `TrExprS` determinism proved directly on `lkenvTmpNat`) (`0` hyps!),
5. Constructive non-vacuity of the pure-data env-slot / cdecl / TC-cache readiness invariants on
   empty `LkEnv`, empty `lctxN`, and empty/cleared `td`! -/
theorem lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let vIt0Nat : VInductType := ⟨lkNameToVName v2ObsNatLkIt.name, [], []⟩
    let vd0Nat : VInductDecl :=
      { uvars := 0, params := [], types := [vIt0Nat], level := .succ .zero
      , largeElim := true, isK := false }
    let lkenvTmpNat : LkEnv :=
      ({} : LkEnv).setConst (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩)
    v2ObsCtorFieldsClean ({} : LkEnv) v2ObsNatLkIt = true ∧
    Γpre.Has "lk_v2_ind_is_rec_arg"
      (v2ObsIsRecArgInertSpec Spec.VEnv.empty [] v2ObsNatLkIt [] [] (.succ .zero) v2ObsNatVCtors
        false true witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorInertSpec Spec.VEnv.empty [] v2ObsNatLkIt [] [] (.succ .zero) v2ObsNatVCtors
        false true witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_tc_whnf"
      (v2ObsWhnfPosInertSpec (vd0Nat.addIndTypes Spec.VEnv.empty) lkenvTmpNat [] vd0Nat
        witRt 0#64) ∧
    (∃ (H : LkHeapMap) (ed : LkDecodeEnvData) (td : LkDecodeTcStateData),
      v2ObsEnvSlotsMatch H ed ({} : LkEnv) ∧ v2ObsLctxAllCdecl H [] ∧
      v2ObsTcCachesReadyAt .anonymous 0#64 H 0#64 ed [] td) := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvPostMono (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hM => fb_wit_semAt_postMono _ hM _
  have hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvAll (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hA => fb_wit_semAt_all _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
      (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)) hA _
  have hCleanNat : v2ObsCtorFieldsClean ({} : LkEnv) v2ObsNatLkIt = true :=
    v2Obs_nat_ctorFieldsClean fun _ h => by simp [LkEnv.find?] at h
  refine ⟨hCleanNat,
    v2Obs_isRecArgInert_of_canon fb_wit_deps fb_wit_api fb_wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_buildMinorInert_of_canon fb_wit_deps fb_wit_api fb_wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_whnfPosInert_of_canon fb_wit_deps fb_wit_api fb_wit_l2Sub witV2Ro hL1Le hB128
      fb_wit_trExprS_tmpNat_det,
    ⟨LkHeapMap.empty,
      LkDecodeEnvData.empty,
      LkDecodeTcStateData.init 0#64 0#64,
      (fun _ hs => nomatch hs),
      (fun _ hp => nomatch hp),
      Or.inr ⟨⟨(fun _ hs => nomatch hs), (fun _ hs => nomatch hs), (fun _ hs => nomatch hs)⟩,
        (fun _ hs => nomatch hs)⟩⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness
    | throwError "lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness missing"
  if ci.type.isForall then
    throwError "lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness must not be a raw forall"
  let whnfTy ← Lean.Elab.Command.liftTermElabM (Lean.Meta.whnf ci.type)
  if whnfTy.isForall then
    throwError "lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness must not be forall under whnf"

#assert_std3 v2Obs_ctorFieldsClean_of_noNewDefRec
#assert_std3 v2ObsNatVCtors
#assert_std3 v2Obs_nat_isPosField
#assert_std3 v2Obs_nat_envIndCl
#assert_std3 lk_sf_v2_ind_obs_field_bridge_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeTop
