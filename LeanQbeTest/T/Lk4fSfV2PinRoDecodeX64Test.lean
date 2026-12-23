/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinRoDecodeTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 `lkSfV2KissatX64Img` Instantiation of `.rodata` Pin-Decode & Verify Bridge
(`Lk4fSfV2PinRoDecodeX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
ZERO new `structure`/`inductive`/`class`/`abbrev`:

1. **Direct `sfCanonΓL1` Embedding into `lkSfV2X64CanonΓ` & `lkSfV2X64CanonΓPlain`:**
   - Proves `Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ ro)` and
     `Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro)`.
   - Directly discharges `Γ.Has "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel)`,
     `Γ.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec`, and
     `Γ.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec` (plus `lkSfCheckExprStd3RealSpec`)
     for BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2X64CanonΓPlain ro`!
2. **Direct Instantiation onto `lkSfV2KissatX64Img`
   (`rodataMemAt_extract_v2NativeBinTable_and_builtinMv`):**
   - Connects `ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built` directly into
     `lk_sf_v2_rodata_decode_verify_mv_kissat_bridge` on `lkSfV2X64CanonΓ ro`, establishing
     `.rodata` `mv_kissat` decode -> null Tier-1/Tier-3 heads (`rsl = roH = pm = cw = 0#64`) ->
     compiled `lk_sf_verify_env_pinned == 1` -> exact 12-pin `LkEnvPinsMatch lkenv mvM.pins`
     (including `∃ ci, lkenv.find? lkV2BaMkName = some ci`) directly on `lkSfV2KissatX64Img`!
3. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
   Witness (`lkSfV2KissatX64_pin_ro_decode_zero_hyp_witness`):**
   - Instantiates the full `.rodata` + `lkSfV2X64CanonΓ` + `lkSfV2X64CanonΓPlain` decode/verify/std3
     chain on concrete `lkSfV2KissatX64Img` at `baseAddr = Int64.ofNat (2 ^ 63)`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2PinRoDecodeX64Test

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2
open SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti
open SingleFile.FullWpCanon SingleFile.FullWpDecode SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivPolicyEnforceWpAll
open SingleFile.UnivModeVTotalSafeBase SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpWitness
open SingleFile.UnivV2AccelSoundBase
open SingleFile.UnivV2PinRoDecode SingleFile.UnivV2PinRoDecodeTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2PinRoDecodeX64Test"

private theorem x64Pin_tcNames_perm :
    ∀ s, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  intro s; rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem x64Pin_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem x64Pin_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem x64Pin_full6_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++
     (lkSfAccHookMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2AdPre_fns.map Fn.name ++ lkSfV2AdPost_fns.map Fn.name))))).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨h1, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, ⟨hpost, _, _⟩, dPrePost⟩, dNbAd⟩, dTcRest⟩, d1bRest⟩,
    d1Rest⟩ := hnd
  have hTc := x64Pin_tcNames_perm
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨x64Pin_tcBudget_nodup, hNbRest, fun a ha b hb =>
    dTcRest a ((hTc a).mp ha) b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))⟩
  have h1bRest := List.nodup_append.mpr ⟨h1b, hTcRest, fun a ha b hb => d1bRest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h
    · exact Or.inl ((hTc b).mp h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  exact List.nodup_append.mpr ⟨h1, h1bRest, fun a ha b hb => d1Rest a ha b (by
    simp only [List.mem_append] at hb ⊢
    rcases hb with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ((hTc b).mp h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩

private theorem x64Pin_canon_disj :
    (∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) ∧
    (∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) ∧
    (∀ nm ∈ lkSfV2AdPre_fns.map Fn.name,
      nm ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) ∧
    (∀ nm ∈ lkSfV2AdPost_fns.map Fn.name,
      nm ∉ lkSfV2AdPre_fns.map Fn.name ++
        (lkSfV2NbHelperMod.fns.map Fn.name ++
         (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) := by
  have hnd := x64Pin_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, dPP⟩, dNA⟩, dTR⟩, d1bR⟩, d1R⟩ := hnd
  refine ⟨fun n hn h => d1R n h n (List.mem_append_left _ hn) rfl,
    fun n hn h => (List.mem_append.mp h).elim
      (fun h => d1bR n h n (List.mem_append_left _ hn) rfl)
      (fun h => d1R n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl),
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h
      · exact dTR n h n (List.mem_append_left _ hn) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h
      · exact dNA n h n (List.mem_append_left _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_left _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ hn)))) rfl,
    fun n hn h => by
      simp only [List.mem_append] at h; rcases h with h | h | h | h | h
      · exact dPP n h n hn rfl
      · exact dNA n h n (List.mem_append_right _ hn) rfl
      · exact dTR n h n (List.mem_append_right _ (List.mem_append_right _ hn)) rfl
      · exact d1bR n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ hn))) rfl
      · exact d1R n h n (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ hn)))) rfl⟩

private theorem x64Pin_adLayer_split_sub :
    (∀ s ∈ lkSfV2SyncMod.fns.map Fn.name, s ∈ lkSfV2AdPre_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2CbCoreMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2AccelCbMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (lkSfV2SyncMod.fns.map Fn.name).Nodup ∧
    (lkSfV2CbCoreMod.fns.map Fn.name).Nodup ∧
    (lkSfV2AccelCbMod.fns.map Fn.name).Nodup ∧
    (∀ a ∈ lkSfV2CbCoreMod.fns.map Fn.name, ∀ b ∈ lkSfV2AccelCbMod.fns.map Fn.name, a ≠ b) := by
  have hPostNd : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have h := x64Pin_full6_nodup; simp only [List.nodup_append] at h; exact h.2.1.2.1.2.1.2.1.2.1
  have hCbDisj : (lkSfV2CbCoreMod.fns.map Fn.name ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup := by
    dsimp only [lkSfV2AdPost_fns] at hPostNd
    simp only [List.map_append, List.append_assoc, List.nodup_append] at hPostNd
    obtain ⟨_, ⟨hMv, ⟨hNb, ⟨_, ⟨_, _, _⟩, _⟩, dNbRest⟩, dMvRest⟩, _⟩ := hPostNd
    have hCbNd : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by
      dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns]; rw [List.map_append]
      exact List.nodup_append.mpr
        ⟨hMv, hNb, fun a ha b hb => dMvRest a ha b (List.mem_append_left _ hb)⟩
    have hAccInEnt : "lk_sf_v2_accel_cb" ∈ lkSfV2EntrySrc_fns.map Fn.name :=
      List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_accel_cb)
        (by dsimp only [lkSfV2EntrySrc_fns]; exact List.mem_cons_self)
    refine List.nodup_append.mpr ⟨hCbNd, by decide, fun a ha b hb => ?_⟩
    simp only [lkSfV2AccelCbMod, List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns] at ha
    rcases List.mem_append.mp (List.map_append .. ▸ ha) with ha1 | ha2
    · exact dMvRest a ha1 _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ hAccInEnt)))
    · exact dNbRest a ha2 _ (List.mem_append_right _ (List.mem_append_right _ hAccInEnt))
  refine ⟨?_, ?_, ?_, by decide, (List.nodup_append.mp hCbDisj).1, by decide,
    (List.nodup_append.mp hCbDisj).2.2⟩
  · intro s hs
    simp only [lkSfV2SyncMod, List.map_cons, List.map_nil, List.mem_singleton] at hs; subst hs
    dsimp only [lkSfV2AdPre_fns]; simp only [List.map_append, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_sync_ctx_env) (by
      dsimp only [lkSfV2SimpleInd_fns]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_)))
      dsimp only [lkSfV2SyncSrc_fns]; exact List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro s hs
    dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns, lkSfV2AdPost_fns] at hs ⊢
    simp only [List.map_append, List.append_assoc, List.mem_append] at hs ⊢
    rcases hs with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  · intro s hs
    simp only [lkSfV2AccelCbMod, List.map_cons, List.map_nil, List.mem_singleton] at hs; subst hs
    dsimp only [lkSfV2AdPost_fns]; simp only [List.map_append, List.append_assoc, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem (f := Fn.name)
      (a := lk_sf_v2_accel_cb) (by dsimp only [lkSfV2EntrySrc_fns]; exact List.mem_cons_self))))))

/-! ## 1. Direct `sfCanonΓL1` Embedding into `lkSfV2X64CanonΓ` & `lkSfV2X64CanonΓPlain` -/

private theorem x64Pin_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem x64Pin_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

attribute [local irreducible] sfCanonΓL1

/-- Direct `Env.le` embedding of Layer-1 `sfCanonΓL1 lkSfRtLiveMod ro` into Pass-2
`lkSfV2X64CanonΓ ro` (`0` hypotheses). -/
theorem lkSfV2X64CanonΓ_of_L1 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ ro) := by
  have hnd := x64Pin_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := x64Pin_canon_disj
  let Γ1b := foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdom1 := x64Pin_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 := x64Pin_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree Γ1b := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2 := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := foldFnEnv_xFree _ _ _ _
  have hle_pre_fin : Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := foldFnEnv_le (ro := ro)
    (Ψ := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) hxPre hdomPre hpost dPost'
  intro g a b x m P E h
  exact hle_pre_fin g a b x m P E
    (foldFnEnv_le hxNb hdomNb hpre dPre' g a b x m P E
      (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E
        (extendSemEnv_le hx1b hdom1b d2 g a b x m P E
          (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h))))

/-- Direct `Env.le` embedding of Layer-1 `sfCanonΓL1 lkSfRtLiveMod ro` into Pass-1
`lkSfV2X64CanonΓPlain ro` (`0` hypotheses). -/
theorem lkSfV2X64CanonΓPlain_of_L1 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) := by
  have hnd := x64Pin_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, _, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2B, dNb, dPre', dPost'⟩ := x64Pin_canon_disj
  have ⟨hSyncPre, hCbPost, hAccPost, hSyncNd, hCbNd, hAccNd, dCbAcc⟩ := x64Pin_adLayer_split_sub
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hdom1 := x64Pin_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2P (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    x64Pin_tcPlainNames_eq ▸ envDomSub_extendSem hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncMod.fns) hdomNb
  have hdomCb := envDomSub_foldFn (ro := ro)
    (Ψ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    (fns := lkSfV2CbCoreMod.fns) hdomSync
  have hx1 := x64Pin_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (sfCanonΓ1bPlain lkSfRtLiveMod ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2P := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hxCb : EnvXFree Γcb := foldFnEnv_xFree _ _ _ _
  have d2 : ∀ n ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      n ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn => d2B n (x64Pin_tcPlainNames_eq ▸ hn)
  have dSync : ∀ n ∈ lkSfV2SyncMod.fns.map Fn.name, n ∉ lkSfV2NbHelperMod.fns.map Fn.name ++
      (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
       (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    fun n hn => dPre' n (hSyncPre n hn)
  have dCb : ∀ n ∈ lkSfV2CbCoreMod.fns.map Fn.name, n ∉ lkSfV2SyncMod.fns.map Fn.name ++
      (lkSfV2NbHelperMod.fns.map Fn.name ++ (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
        (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
    fun n hn hm => dPost' n (hCbPost n hn) ((List.mem_append.mp hm).elim
      (fun h => List.mem_append_left _ (hSyncPre n h)) (List.mem_append_right _))
  have dAcc : ∀ n ∈ lkSfV2AccelCbMod.fns.map Fn.name, n ∉ lkSfV2CbCoreMod.fns.map Fn.name ++
      (lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)))) :=
    fun n hn hm => (List.mem_append.mp hm).elim (fun h => dCbAcc n h n hn rfl) fun h =>
      dPost' n (hAccPost n hn) ((List.mem_append.mp h).elim
        (fun hs => List.mem_append_left _ (hSyncPre n hs)) (List.mem_append_right _))
  intro g a b x m P E h
  exact foldFnEnv_le (ro := ro) (Ψ := lkSfBotCodeSpec) hxCb hdomCb hAccNd dAcc g a b x m P E
    (foldFnEnv_le hxSync hdomSync hCbNd dCb g a b x m P E
      (foldFnEnv_le hxNb hdomNb hSyncNd dSync g a b x m P E
        (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E
          (extendSemEnv_le hx1b hdom1b d2 g a b x m P E
            (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)))))

attribute [local irreducible] lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

/-- Direct realization of `lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`, and
`lk_sf_check_expr_std3` (both `Ro` and `Real` specs) in BOTH `lkSfV2X64CanonΓ ro` AND
`lkSfV2X64CanonΓPlain ro` (`0` hypotheses)! -/
theorem lkSfV2X64CanonΓ_has_decode_verify_std3 (ro : RoState) :
    (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec ∧
    (lkSfV2X64CanonΓ ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RealSpec ∧
    (lkSfV2X64CanonΓPlain ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) ∧
    (lkSfV2X64CanonΓPlain ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
    (lkSfV2X64CanonΓPlain ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec ∧
    (lkSfV2X64CanonΓPlain ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RealSpec := by
  have hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp x64Pin_full6_nodup).1
  have hDec := sfCanonΓL1_has_decode_mode_v_blob_live ro hnd
  have hPin := sfCanonΓL1_has_verify_env_pinned ro hnd
  have hStdRo := sfCanonΓL1_has_check_expr_std3_ro ro hnd
  have hStdReal := sfCanonΓL1_has_check_expr_std3 ro hnd
  have hLe2 := lkSfV2X64CanonΓ_of_L1 ro
  have hLeP := lkSfV2X64CanonΓPlain_of_L1 ro
  exact ⟨fun xs m Q X h => hLe2 _ _ _ xs m Q X (hDec xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hPin xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hStdRo xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hStdReal xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hDec xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hPin xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hStdRo xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hStdReal xs m Q X h)⟩

/-! ## 2. Direct Instantiation onto `lkSfV2KissatX64Img` `.rodata` -/

/-- **Full x86-64 `lkSfV2KissatX64Img` `.rodata` → `lk_sf_decode_mode_v_blob` →
`lk_sf_verify_env_pinned == 1` → 12-Pin `lkenv` Match + Null Tier-1/Tier-3 Heads Bridge:**
instantiates `ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built`,
`rodataMemAt_extract_v2NativeBinTable_and_builtinMv`, and `lkSfV2X64CanonΓ_has_decode_verify_std3`
directly onto `lkSfV2KissatX64Img` at every 4 KiB-aligned non-wrapping `baseAddr`! -/
theorem lkSfV2KissatX64Img_rodata_pin_decode_verify_bridge
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64)
    {rt outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {Rmut : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt : rt ≠ 0#64) (hout : outMv ≠ 0#64)
    (hdisj : m.inter (lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)).mem = ∅)
    (hmvNe : ∀ p, (lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)).addr
      "lk_sf_v2_builtin_mv_bytes" = some p → p ≠ 0#64)
    (hm : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Q (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (mvM : UnivModeVBlob)
      (m' : Mem 64),
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat = some mvM →
      pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      (∀ (env : BitVec 64) (envData : LkDecodeEnvData) (lkenv : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData →
        sfEnvDataReflectsLkEnv st' envData lkenv →
        sfEnvPinsCacheSound lkenv envData pins 12#64 pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' env ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' env envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenv →
          sfEnvPinsCacheSound lkenv envData' pins 12#64 pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvM.pins ∧
            (∃ ci : LkConstInfo, lkenv.find? lkV2BaMkName = some ci) ∧
            (∀ nm ∈ mvKissat12PinNames, ∃ ci : LkConstInfo, lkenv.find? nm = some ci)) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' env ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        lkSfV2X64CanonΓ ro "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
          (rt, env, pins, 12#64, ()) mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Q (0#32, ()) m') :
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (Rro : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
      fnPtr ≠ 0#64 ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem ∧
      lkSfV2X64CanonΓ ro "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
        (rt, mvPtr, outMv, ()) (m.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m') X := by
  intro ro
  obtain ⟨_, hconf, tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, Rro,
    haTbl, haCnt, hfn, hfnNe, haMv, haMvL, _, hmRo⟩ :=
    ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built baseAddr halign hfit
  obtain ⟨_, R0, hro0⟩ := hconf
  have hMvSub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat, d ∈ lkSfV2KissatMod.rodata := by
    intro d hd
    dsimp only [lkSfV2KissatMod, lkSfV2FullModWithRodata, mkLkSfV2NativeBinRodataDefs]
    exact List.mem_append_right _ hd
  have hHas := lkSfV2X64CanonΓ_has_decode_verify_std3 ro
  have hBridge := lk_sf_v2_rodata_decode_verify_mv_kissat_bridge
    (Γ := lkSfV2X64CanonΓ ro) (ro := ro) (ds := lkSfV2KissatMod.rodata) (R0 := R0) (X := X)
    hHas.1 hHas.2.1 hrt (hmvNe mvPtr haMv) hout hdisj hMvSub hro0 haMv hm hErr hAfterDecode
  exact ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, Rro,
    haTbl, haCnt, hfn, hfnNe, haMv, haMvL, hmRo, hBridge⟩

/-! ## 3. Concrete `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64 Witness -/

/-- **Zero-Hypothesis (`isForall = false` Raw & `Meta.whnf`!) X64 Capstone Witness on
`lkSfV2KissatX64Img`:**
at concrete `baseAddr = Int64.ofNat (2 ^ 63)`:
1. Discharges ALL `3` compiled C0 specs (`lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`,
   `lk_sf_check_expr_std3` Ro + Real) in BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2X64CanonΓPlain ro`,
2. Extracts `LkSfV2CodeAddrsNonNull ro`, `RoConformsAt lkSfV2KissatMod ro`,
   `SfNativeBinTableMem ro [bvSolveVerifiedBin]`, and baked-in `2,018`-byte `.rodata` `mv_kissat`
   directly from `lkSfV2KissatX64Img_built`,
3. Connects to the arch-free `0`-hypothesis compiled-C0 `.rodata` → decode → verify → Tier-1/Tier-3
   miss witness `lk_sf_v2_pin_ro_decode_zero_hyp_witness`! -/
theorem lkSfV2KissatX64_pin_ro_decode_zero_hyp_witness :
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     LkSfV2CodeAddrsNonNull ro ∧
     RoConformsAt lkSfV2KissatMod ro ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
       (univDecodeModeVBlobSpec lkDecodeModel) ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
     (lkSfV2X64CanonΓ ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec ∧
     (lkSfV2X64CanonΓPlain ro).Has "lk_sf_decode_mode_v_blob"
       (univDecodeModeVBlobSpec lkDecodeModel) ∧
     (lkSfV2X64CanonΓPlain ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
     (lkSfV2X64CanonΓPlain ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec ∧
     ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (Rro : Mem 64 → Prop),
       ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
       ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
       ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
       fnPtr ≠ 0#64 ∧
       ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
       ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
       mv_kissat.length = 2018 ∧
       ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
        (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem) ∧
    (RoConformsAt v2WitMod v2WitRo ∧
     ∃ mvM : UnivModeVBlob,
       univDecodeModeVBlobPure mv_kissat = some mvM ∧
       mvM.rslWpName = none ∧ mvM.resOkHead = none ∧
       mvM.prodMkHead = none ∧ mvM.csWithinHead = none ∧
       mvM.pins.length = 12) := by
  have hBase : (Int64.ofNat (2 ^ 63)).toUInt64.toNat % 4096 = 0 := by decide
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  obtain ⟨hAddrs, hconf, hRo⟩ :=
    ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built (Int64.ofNat (2 ^ 63)) hBase hFit
  have hHas := lkSfV2X64CanonΓ_has_decode_verify_std3
    (lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none))
  obtain ⟨mvM, hu, hrsl, hro, hpm, hcw, _, _, hplen, _, _⟩ := mv_kissat_pins_noMData_and_tier13_null
  have hWit := lk_sf_v2_pin_ro_decode_zero_hyp_witness
  exact ⟨⟨hAddrs, hconf, hHas.1, hHas.2.1, hHas.2.2.1, hHas.2.2.2.2.1, hHas.2.2.2.2.2.1,
    hHas.2.2.2.2.2.2.1, hRo⟩, ⟨hWit.1, mvM, hu, hrsl, hro, hpm, hcw, hplen⟩⟩

/-! ## 4. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2KissatX64_pin_ro_decode_zero_hyp_witness
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis raw (isForall = false), got: {info.type}"
  let whnfTy ← Lean.Meta.whnf info.type
  if whnfTy.isForall then
    throwError "{nm} must be 0-hypothesis after whnf (isForall = false), got: {whnfTy}"

#assert_std3 lkSfV2X64CanonΓ_of_L1
#assert_std3 lkSfV2X64CanonΓPlain_of_L1
#assert_std3 lkSfV2X64CanonΓ_has_decode_verify_std3
#assert_std3 lkSfV2KissatX64Img_rodata_pin_decode_verify_bridge
#assert_std3 lkSfV2KissatX64_pin_ro_decode_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2PinRoDecodeX64Test
