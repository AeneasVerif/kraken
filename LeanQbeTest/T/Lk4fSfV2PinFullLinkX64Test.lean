/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2PinDynX64Api
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 `lkSfV2KissatX64Img` End-to-End `.rodata` -> Decode -> Verify -> Dynamic Soundness Link
(`Lk4fSfV2PinFullLinkX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, ZERO new open hypothesis `structure`/`inductive`/`class`/`abbrev .*Hyp`
declarations, and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` on ALL headline witnesses.

Instantiates `SingleFile/UnivV2PinFullLink` directly onto the real compiled `1,345`-fn `670 KB`
x86-64 image `lkSfV2KissatX64Img` (`Amd64.Native.byteSemRoRel8M`):
1. **`lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3`**:
   embeds `sfCanonΓL1 lkSfRtLiveMod ro` into BOTH `lkSfV2X64CanonΓ ro` AND
   `lkSfV2X64CanonΓPlain ro`, directly realizing compiled `lk_sf_decode_mode_v_blob`,
   `lk_sf_verify_env_pinned`, and `lk_sf_check_expr_std3` (`Ro` + `Real`).
2. **`lkSfV2KissatX64_rodata_decode_verify_to_dyn_sound_M0_fl128`** &
   **`lkSfV2KissatX64_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128`**:
   chains compiled `lkSfV2X64CanonΓ ro` `.rodata` decode -> `lk_sf_verify_env_pinned == 1` ->
   `LkEnvBlobPinsMatch` -> `lkSfEnvPassesPins` directly into `Lk4fSfV2PinDynX64Api`'s
   `lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128` and
   `lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128` + `MR 167` arbitrary-circuit
   `m4ArbNb5WhnfRules` soundness (ZERO global `hpin4`/`hfaith4`/`hPF5`/`hFMv`/`hExecSound`!).
3. **`lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M`**:
   wraps `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M`, equipping the `lkSfV2X64CanonΓ ro`
   body WP directly with compiled `lk_sf_decode_mode_v_blob` + `lk_sf_verify_env_pinned == 1` ->
   `lkSfEnvPassesPins` (plus extracted `.rodata` `mv_kissat`, `SfNativeBinTableMem`, and ALL `4/4`
   `lk_sf_v2_ad_*` adapters).
4. **`lkSfV2KissatX64_v2Std3_pinFullLink_shortSlab_spec_and_returns`** &
   **`lkSfV2PinFullLinkX64_zero_hyp_witness`** (`isForall = false` raw & `Meta.whnf`):
   zero-hypothesis live `Amd64.Native.byteSemRoRel8M` `Spec` + non-vacuity + `Returns`, `8 MiB`
   `x64Target.FnSpecGen`, `JitWpX64` Tier-3 coupling, and full arch-free `.rodata` -> decode ->
   verify -> dynamic 12-pin & `MR 167` arbitrary-circuit witness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2PinFullLinkX64Test

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.ProofsTwoZoneExt Core.Spec Env.Spec Env.AddDecl
open Spec Spec.Model Spec.Consistency Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open TypeChecker.Spec TypeChecker.LiveAccelWp TypeChecker.EngineWpFullRec
open TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open Accel.JitWpX64 Accel.Qbe3WpKernelSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.ByteSemBridge SingleFile.ConcreteWitnesses SingleFile.FullWpCanon
open SingleFile.FullWpDecode SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.Wp SingleFile.Wp2
open SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinMulti
open SingleFile.NativeBinWpCore SingleFile.NativeBinWp
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp7
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivDecodeBridgeWpBase SingleFile.UnivDecodeBridgeWpSpecs
open SingleFile.UnivArenaDriverWpBase SingleFile.UnivArenaDriverWpPlain
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivArenaTotalSafetyWpBase SingleFile.UnivArenaTotalSafetyWpLoop
open SingleFile.UnivPolicyEnforceWpAll
open SingleFile.UnivModeVTotalSafeBase SingleFile.UnivModeVTotalSafeRo
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivModeVRootedCbSafeKissat SingleFile.UnivKissat10ModeVStepsAccel
open SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcCbUnifiedBase
open SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic
open SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcStrictBridgeBase SingleFile.UnivModeVAccelStrictBase
open SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpWitness
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5
open SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2KissatPosWitNb5Env
open SingleFile.UnivV2PinRoDecode SingleFile.UnivV2PinRoDecodeTop
open SingleFile.UnivV2PinDynSem SingleFile.UnivV2PinDynCb
open SingleFile.UnivV2PinDynTop SingleFile.UnivV2PinDynKissat SingleFile.UnivV2PinDynWitness
open SingleFile.UnivM4ArbCircuitSound
open SingleFile.UnivV2PinFullLink
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2PinDynX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2PinFullLinkX64Test"

private theorem flX64_tcNames_perm :
    ∀ s, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  intro s; rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem flX64_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem flX64_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem flX64_full6_nodup :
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
  have hTc := flX64_tcNames_perm
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨flX64_tcBudget_nodup, hNbRest, fun a ha b hb =>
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

private theorem flX64_canon_disj :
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
  have hnd := flX64_full6_nodup; simp only [List.nodup_append] at hnd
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

private theorem flX64_adLayer_split_sub :
    (∀ s ∈ lkSfV2SyncMod.fns.map Fn.name, s ∈ lkSfV2AdPre_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2CbCoreMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2AccelCbMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (lkSfV2SyncMod.fns.map Fn.name).Nodup ∧
    (lkSfV2CbCoreMod.fns.map Fn.name).Nodup ∧
    (lkSfV2AccelCbMod.fns.map Fn.name).Nodup ∧
    (∀ a ∈ lkSfV2CbCoreMod.fns.map Fn.name, ∀ b ∈ lkSfV2AccelCbMod.fns.map Fn.name, a ≠ b) := by
  have hPostNd : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have h := flX64_full6_nodup; simp only [List.nodup_append] at h; exact h.2.1.2.1.2.1.2.1.2.1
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

private theorem flX64_sfCanonΓL1_xFree (ro : RoState) :
    EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem flX64_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

attribute [local irreducible] sfCanonΓL1 kBudget

private theorem flX64_canonΓ_of_L1 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ ro) := by
  have hnd := flX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := flX64_canon_disj
  let Γ1b := foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdom1 := flX64_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 := flX64_sfCanonΓL1_xFree ro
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

private theorem flX64_canonΓPlain_of_L1 (ro : RoState) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) := by
  have hnd := flX64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, _, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2B, dNb, dPre', dPost'⟩ := flX64_canon_disj
  have ⟨hSyncPre, hCbPost, hAccPost, hSyncNd, hCbNd, hAccNd, dCbAcc⟩ := flX64_adLayer_split_sub
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hdom1 := flX64_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2P (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    flX64_tcPlainNames_eq ▸ envDomSub_extendSem hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncMod.fns) hdomNb
  have hdomCb := envDomSub_foldFn (ro := ro)
    (Ψ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    (fns := lkSfV2CbCoreMod.fns) hdomSync
  have hx1 := flX64_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (sfCanonΓ1bPlain lkSfRtLiveMod ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2P := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hxCb : EnvXFree Γcb := foldFnEnv_xFree _ _ _ _
  have d2 : ∀ n ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      n ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn => d2B n (flX64_tcPlainNames_eq ▸ hn)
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

/-! ## 1. Direct Compiled `lk_sf_decode_mode_v_blob` & `lk_sf_verify_env_pinned` in X64 `CanonΓ` -/

/-- Direct realization of compiled `lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`, and
`lk_sf_check_expr_std3` (`Ro` + `Real`) in BOTH `lkSfV2X64CanonΓ ro` AND
`lkSfV2X64CanonΓPlain ro` (`0` hypotheses). -/
theorem lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3 (ro : RoState) :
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
    (List.nodup_append.mp flX64_full6_nodup).1
  have hDec := sfCanonΓL1_has_decode_mode_v_blob_live ro hnd
  have hPin := sfCanonΓL1_has_verify_env_pinned ro hnd
  have hStdRo := sfCanonΓL1_has_check_expr_std3_ro ro hnd
  have hStdReal := sfCanonΓL1_has_check_expr_std3 ro hnd
  have hLe2 := flX64_canonΓ_of_L1 ro
  have hLeP := flX64_canonΓPlain_of_L1 ro
  exact ⟨fun xs m Q X h => hLe2 _ _ _ xs m Q X (hDec xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hPin xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hStdRo xs m Q X h),
    fun xs m Q X h => hLe2 _ _ _ xs m Q X (hStdReal xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hDec xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hPin xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hStdRo xs m Q X h),
    fun xs m Q X h => hLeP _ _ _ xs m Q X (hStdReal xs m Q X h)⟩

/-! ## 2. X64 `lkSfV2X64CanonΓ` 4-Stage Full-Link Dynamic Soundness Instantiations -/

/-- **X64 `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ`) Complete 4-Stage `.rodata` -> Decode ->
Verify -> Dynamic 12-Pin Soundness (`M = 0, fl = 128`, ZERO Global Pin Hypotheses!):**
chains compiled `lkSfV2X64CanonΓ ro "lk_sf_decode_mode_v_blob"` (on `mv_kissat_cic` in `ro.mem`)
-> compiled `lkSfV2X64CanonΓ ro "lk_sf_verify_env_pinned == 1"` -> `LkEnvBlobPinsMatch lkenv
(kwPinBlob kissatWorkCap8K 20)` -> `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)` ->
`lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128` directly in `lkSfV2X64CanonΓ ro`
& `lkSfV2AdCodeSpec ... ro`! -/
theorem lkSfV2KissatX64_rodata_decode_verify_to_dyn_sound_M0_fl128
    {Frame : Type} {C : NativeBinSyntaxCodec} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop} {symIdx : VExpr}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {ds : List RodataDef} {R0 Rmut : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {mDec : Mem 64} {Qdec : Post [i32]} {Xdec : XPost}
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : mDec.inter ro.mem = ∅)
    (hsub : ∀ d ∈ mkLkSfV2BuiltinMvRodataDefs mv_kissat_cic, d ∈ ds)
    (hro : (rodataMemAt ro.addr ro.codeAddr ds ⋆ R0) ro.mem)
    (haMv : ro.addr "lk_sf_v2_builtin_mv_bytes" = some pMv)
    (hmDec : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) mDec)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Qdec (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (ev cs pins : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let blob := kwPinBlob kissatWorkCap8K 20
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag 0#64 ev 0#64 0#64 0#64 cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure mv_kissat_cic = some mvM →
      pins ≠ 0#64 ∧ pes.length = 12 ∧
      lkDecodeModel.rawLive st' pins (12 * 32) tokP ∧
      ev ≠ 0#64 ∧ lkDecodeModel.den st' ev (.name (lkStrName1 "evalNativeBinRc")) ∧
      cs ≠ 0#64 ∧ lkDecodeModel.den st' cs (.expr (.const (lkStrName1 "NativeBinWp") [])) ∧
      ModeVBlobDen lkDecodeModel st' 0#64 ev 0#64 0#64 0#64 cs pes mvM ∧
      SfModeVRootsIn 0#64 ev 0#64 0#64 0#64 cs pes roots' ∧
      (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
        sfEnvDataReflectsLkEnv st' envData lkenvP →
        sfEnvPinsCacheSound lkenvP envData pins 12#64 pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenvP →
          sfEnvPinsCacheSound lkenvP envData' pins 12#64 pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
            lkSfEnvPassesPins lkenvP (kwPinSpecs kissatWorkCap8K 20)) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        lkSfV2X64CanonΓ ro "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
          (rt, envP, pins, 12#64, ()) mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv 0#64 ev 0#64 0#64 0#64 cs pins 12#64 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (12 * 32) tokP ⋆ Rmut) m' →
      Qdec (0#32, ()) m')
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) ∧
          (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE r)) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    lkSfV2X64CanonΓ ro "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (mDec.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m') Xdec ∧
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  let hHas := lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3 ro
  ⟨lk_sf_v2_rodata_decode_verify_mv_kissat_cic_to_passesPins hHas.1 hHas.2.1 hrt hpMv hout hdisj
      hsub hro haMv hmDec hErr hAfterDecode,
    lkSfV2X64_kissatCanonΓ_mvKissatCic_all4_ad_master_sound_M0_fl128 ro cfg hTr hΨM hΨLe hmE
      (fun fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
          misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore hQ =>
        hCb fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw e eE cb cbCtx inHook wpMode hits
          misses rej fuel0 capRaw Fcall m2 Q hv hFr he hcb0 hwp0 hin0 hraw0 h96 hfl0 hCore
          fun r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
              fuelN cenv' cver' m3 hle hflN herr hhit hCore' =>
            hQ r H' cb' cbCtx' ih' wm' hi' mi' rj' werr uc' pi' cpi' ew' wcE wcC wcL dcE dcC dcL
              fuelN cenv' cver' m3 hle hflN herr
              (fun hw0 hr0 =>
                let ⟨hBlobM, hToHit⟩ := hhit hw0 hr0
                hToHit (lkEnvBlobPinsMatch_kwPinBlob_to_passesPins hBlobM)) hCore')
      hs hdI hdE hAd⟩

/-- **X64 `lkSfV2KissatX64Img` (`lkSfV2X64CanonΓ`) Parametric Arbitrary-Blob + `MR 167`
Arbitrary-Circuit Full-Link Soundness (`M = 0, fl = 128`, ZERO Global Pin Hypotheses!):**
connects compiled `lkSfV2X64CanonΓ ro` `.rodata` decode + `lk_sf_verify_env_pinned == 1` on ANY
`LKMV` blob `bs` directly into `lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128`
AND `MR 167` arbitrary-circuit `m4ArbNb5WhnfRules` conservativity / `EnvModel` / consistency /
UNSAT-and-SAT exactness! -/
theorem lkSfV2KissatX64_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {bs : List UInt8} {blob : LkSfModeVBlob}
    (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hwfCast : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩)
    (hPinToPF : lkSfEnvPassesPins lkenv blob.pins →
      V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    {Rmut Rro : Mem 64 → Prop}
    {rt pMv outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
    {mDec : Mem 64} {Qdec : Post [i32]} {Xdec : XPost}
    (hrt : rt ≠ 0#64) (hpMv : pMv ≠ 0#64) (hout : outMv ≠ 0#64) (hdisj : mDec.inter ro.mem = ∅)
    (hDecBlob : decodeLkmvBlob bs = some blob)
    (hNoMd : ∀ p ∈ blob.pins, LkConstInfoNoMData p.expected)
    (hRo : (bytes pMv bs ⋆ Rro) ro.mem)
    (hmDec : (lkDecodeModel.inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) mDec)
    (hErr : ∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
      Qdec (rc, ()) m')
    (hAfterDecode : ∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
      (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
      let mvM : UnivModeVBlob :=
        { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
        , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
        , csWithinHead := blob.csWithinHead, csHead := blob.csHead
        , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
      let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
      lkDecodeModel.PreservesRoots st st' roots →
      univDecodeModeVBlobPure bs = some mvM →
      1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
      np.toNat = blob.pins.length ∧ pes.length = blob.pins.length ∧
      lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
      (LkSfModeVBlobTier13Null blob → rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
      SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
      (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
        (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
        UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
        sfEnvDataReflectsLkEnv st' envData lkenvP →
        sfEnvPinsCacheSound lkenvP envData pins np pes mvM.pins →
        (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
          univPinArrayMem pins pes ⋆ Fenv) mE →
        (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
          (envData' = envData ∨ ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
          UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
          sfEnvDataReflectsLkEnv st' envData' lkenvP →
          sfEnvPinsCacheSound lkenvP envData' pins np pes mvM.pins →
          (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
            lkSfEnvPassesPins lkenvP blob.pins) →
          (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
            univPinArrayMem pins pes ⋆ Fenv) mP →
          Qpin (ok, ()) mP) →
        lkSfV2X64CanonΓ ro "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
          (rt, envP, pins, np, ()) mE Qpin Xpin) →
      (lkDecodeModel.inv rt st' roots' ⋆
        sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
      Qdec (0#32, ()) m')
    (hCb : ∀ (fvSt : SfFVarStore) (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap)
      (headPin : Option (BitVec 64)) (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
      (Δ : VLCtx) (lps : List LkName) (k : Nat)
      (raw e : BitVec 64) (eE : LkExpr) (cb cbCtx : BitVec 64)
      (inHook wpMode : BitVec 32) (hits misses rej fuel0 : BitVec 64) (capRaw : Nat)
      (Fcall : Mem 64 → Prop) (m2 : Mem 64) (Q : Post [i64]),
      okV lps → LkExtFramed A Fcall → LiveExprIn H e eE →
      cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      raw ≠ 0#64 → 96 ≤ capRaw → fuel0.toNat ≤ k →
      SfStrictModeVCoreInv cfg fvSt H R A headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
        (lkAccelHooksMem cfg.base.hooks cb cbCtx inHook wpMode hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.base.envP 0#64 0#64 0#64 0#64 0#64 0#64
           fuel0 0#32 0#32 1#32 1#32 cfg.base.envP cfg.base.envVer ⋆
         region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m2 →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (cb' cbCtx' : BitVec 64) (ih' wm' : BitVec 32)
        (hi' mi' rj' : BitVec 64) (werr uc' pi' cpi' : BitVec 32)
        (ew' wcE wcC wcL dcE dcC dcL fuelN cenv' cver' : BitVec 64) (m3 : Mem 64),
        LkHeapLeOn (sfRcReach cfg H R) H H' → fuelN.toNat ≤ k →
        (werr ≠ 0#32 → r = 0#64) →
        (werr = 0#32 → r ≠ 0#64 →
          lkSfEnvPassesPins lkenv blob.pins ∧
          ∃ (symBs : List UInt8) (b0 b1 : ByteArray) (workCap : Nat) (h : LkExpr) (rc : UInt64),
            V2SymMatchesBin symBs bvSolveVerifiedBin ∧
            eE = lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h ∧
            b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
            lkQbe3ProofGateB8 bud env lkenv true h
              (lkV2Nb5ExpectedType wpHeadName C symBs b0 b1 workCap) ∧
            (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') ∧
            LiveExprIn H' r (lkV2Nb5OutExpr rc) ∧ lkExprLC (lkV2Nb5OutExpr rc) ∧
            TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v Δ (lkV2Nb5OutExpr rc) ∧
            TrExprS env lkenv lps Δ (lkV2Nb5OutExpr rc) (vV2Nb5OutExpr rc) ∧
            (∀ h', TrExprS env lkenv [] .empty h h' →
              TrExprS env lkenv lps Δ (lkV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h)
                (vV2Nb5TriggerExpr evalWpName C symBs b0 b1 workCap h'))) →
        SfStrictModeVCoreInv cfg fvSt H'
          (if werr = 0#32 ∧ r ≠ 0#64 then UnivTcWhnfDeepWpBase.rcAdd1 R r else R) A
          headPin ngPfx ngIdx pfxNm Δ lps k raw capRaw
          (lkAccelHooksMem cfg.base.hooks cb' cbCtx' ih' wm' hi' mi' rj' ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem raw ew' wcE wcC wcL dcE dcC dcL fuelN werr uc' pi'
             cpi' cenv' cver' ⋆ region (raw + 96#64) (capRaw - 96) ⋆ Fcall) m3 →
        Q (r, ()) m3) →
      lkCpp0TryReduceAccelGatedSpec Ψ (cfg.base.rt, raw, cfg.base.hooks, e, 1#32, ()) m2 Q
        (fun _ _ _ _ => False))
    {invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop}
    (hs : TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH 0 (sfTcCompiledExtEnv Ψ))
    (hdI : TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    (hdE : TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc invH (sfTcCompiledExtEnv Ψ))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γrec : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    let R5 : VDefEq → Prop :=
      m4ArbNb5WhnfRules evalWpName wpHeadName C [bvSolveVerifiedBin] bud env lkenv
    lkSfV2X64CanonΓ ro "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32] (rt, pMv, outMv, ())
      (mDec.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m') Xdec ∧
    SfStrictModeVAccelSound cfg Ψ ∧
    (∀ {fvSt H R Fr Δ lps k e e' Aty m} {Q : Post [i64]},
      okV lps → SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
      denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
      (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfStrictTcInvHAt cfg Ψ fvSt H'
          (if ar = 0#64 then R else UnivTcWhnfDeepWpBase.rcAdd1 R ar) Fr Δ lps k m' →
        (ar ≠ 0#64 → ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
          IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
        Q (ar, ()) m') →
      sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False) ∧
      sfMasterTcCbClosedEnv ro Ψ "lk_tc_accel_dispatch" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False)) ∧
    (∀ (body : Func qbe3Sig [i64]),
      (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
      ∃ Γ : Env, ModuleOk Γ bvSolveVerifiedBin.unit.mod ∧
        ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
          Func.wp Γ body xs m Q X) ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128 Γrec ∧
    sfTcAll7CicIn (fun k => k ≤ 8) bud env oc lkenv v okV cfg.base.tc invH 128
      (lkSfV2X64CanonΓ ro) ∧
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
      (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) ∧
    (lkSfEnvPassesPins lkenv blob.pins →
      ValidQbe3WhnfRulesCastB (fun k => k ≤ 8) bud env oc R5 ∧
      (∀ U v0 Γ e1 e2 A,
        IsDefEqCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R5) (env.addDefEqs R5) oc U v0 Γ
          e1 e2 A →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc U v0 Γ e1 e2 A) ∧
      (∃ M : ConstInterp boundedHierarchy8,
        EnvModel boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M ∧
        HasAllStdHooks boundedHierarchy8 (env.addDefEqs R5) M ∧
        DefEqSemHasType boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M ∧
        OneCtorProjSem boundedHierarchy8 (budWithQbe3Rules bud R5) (env.addDefEqs R5) M oc) ∧
      (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) (budWithQbe3Rules bud R5) (env.addDefEqs R5) oc
        0 (fun _ => 0) [] t (.const stdFalseName []))) ∧
    (∀ (b0 b1 : ByteArray) (workCap : Nat),
      b0.size + b1.size + workCap ≤ qbe3MaxBytes →
      ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap),
        let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          workCap hwp
        NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
        (rc = 20 → ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
        (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20)) := by
  have hHas := lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3 ro
  have hDec := lk_sf_v2_rodata_decode_verify_blob_to_passesPins (X := Xdec) hHas.1 hHas.2.1
    hrt hpMv hout hdisj hDecBlob hNoMd hRo hmDec hErr hAfterDecode
  have ⟨hAcc, hDisp, hBinOk, h7R, h7C, h4⟩ :=
    lkSfV2X64_kissatCanonΓ_dynNb5PF_all4_ad_master_sound_M0_fl128
      (PinPass := lkSfEnvPassesPins lkenv blob.pins) ro cfg hΨM hΨLe hmE hPinToPF hCb hs hdI hdE hAd
  refine ⟨hDec, hAcc, hDisp, hBinOk, h7R, h7C, h4, fun hPass => ?_, fun b0 b1 workCap hfit => ?_⟩
  · have hV5 := (m4ArbNb5WhnfRules_valid_castB (oc := oc) (hPinToPF hPass)).2
    have ⟨hCons, hMod, hNoF⟩ :=
      wfStd3CastB_withQbe3WhnfRules_model_and_consistent hwfCast hV5 hFalse
    exact ⟨hV5, hCons, hMod, hNoF⟩
  · obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
    obtain ⟨hsi, _, _, h20, hsat⟩ := hall hwp
    exact ⟨hwp, hsi, fun h => (h20 h).2, fun e hp hn => (hsat e hp hn).1⟩

/-! ## 3. Direct `Amd64.Native.byteSemRoRel8M` Full-Link Capstone Lift -/

/-- **Real `1,345`-Fn `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Complete Full-Link
Capstone Lift (`lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M`):**
wraps `lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M` and equips the `lkSfV2X64CanonΓ ro` body WP
directly with ALL compiled trigger-soundness preconditions on the REAL `670 KB` x86-64 image:
1. Compiled `lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`, and `lk_sf_check_expr_std3` in
   BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2X64CanonΓPlain ro`,
2. Live `lkSfV2X64_kissatAccelCodeSpec_mono` & ALL `4/4` compiled `lk_sf_v2_ad_*` adapters in
   `lkSfV2X64CanonΓ ro` & `lkSfV2AdCodeSpec ... ro` (`M = 0, fl = 128`),
3. Direct `.rodata` `mv_kissat` decode + verify bridge at `mvPtr` (null Tier-1/Tier-3 heads +
   exact 12 pins -> `LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap 0)` ->
   `lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap 0)`),
4. Universal `lk_sf_decode_mode_v_blob` + `lk_sf_verify_env_pinned == 1` -> `lkSfEnvPassesPins`
   for ANY `LKMV` blob `bs` (including `mv_kissat_cic` -> `lkSfEnvPassesPins lkenv (kwPinSpecs
   kissatWorkCap8K 20)` -> `V2MvKissatCicHitB8` -> `V2DynHitSoundB8` + `LkDefEqRel ... 20`)! -/
theorem lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M
    {slabLen maxBytes : Nat} {Q : NativePost} (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      ((lkSfV2X64CanonΓ ro).Has "lk_sf_decode_mode_v_blob"
          (univDecodeModeVBlobSpec lkDecodeModel) ∧
        (lkSfV2X64CanonΓ ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
        (lkSfV2X64CanonΓ ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec ∧
        (lkSfV2X64CanonΓPlain ro).Has "lk_sf_decode_mode_v_blob"
          (univDecodeModeVBlobSpec lkDecodeModel) ∧
        (lkSfV2X64CanonΓPlain ro).Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec ∧
        (lkSfV2X64CanonΓPlain ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec) →
      (∀ p as bs, SpecMono (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p as bs)) →
      (∀ {Ψ : CodeSpecEnv}, (∀ p as bs, SpecMono (Ψ p as bs)) →
        CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
        ∀ {pChk pES pIP pDE : BitVec 64}, SfV2AdOpsRoMatch ro pChk pES pIP pDE →
          let K := kBudget 0 128 6 0 + 1
          let Γr : Env := fun g a b xs m Q _ =>
            lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
          sfV2Ad4SpecsAt (lkSfV2X64CanonΓ ro)
            (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
              (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) pChk pES pIP pDE
            (Γr "lk_tc_check" [i64, i64, i64] [i64])
            (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
            (Γr "lk_tc_is_prop" [i64, i64] [i32])
            (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32])) →
      ∀ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro,
        ro.addr "lk_sf_native_bin_table" = some tblPtr →
        ro.addr "lk_sf_native_bin_count" = some cntPtr →
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
        mv_kissat.length = 2018 →
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
        (∀ {rt outMv : BitVec 64} {st : DecodeSt} {roots : Bag} {mvPad : BitVec 32}
          {Rmut : Mem 64 → Prop} {m0 : Mem 64} {Qdec : Post [i32]} {Xdec : XPost},
          rt ≠ 0#64 → mvPtr ≠ 0#64 → outMv ≠ 0#64 → m0.inter ro.mem = ∅ →
          (lkDecodeModel.inv rt st roots ⋆
            sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m0 →
          (∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
            rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
            (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
              sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
            Qdec (rc, ()) m') →
          (∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
            (pes : List PinEntryTuple) (tokP : lkDecodeModel.RawTok) (m' : Mem 64),
            let blob := kwPinBlob kissatWorkCap 20
            let mvM : UnivModeVBlob :=
              { rslWpName := blob.rslWpName, evalWpName := blob.evalWpName
              , resOkHead := blob.resOkHead, prodMkHead := blob.prodMkHead
              , csWithinHead := blob.csWithinHead, csHead := blob.csHead
              , pins := blob.pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩ }
            let roots' := bagAdd extra (bagAdd (sfModeVRootsBag rsl ev roH pm cw cs pes) roots)
            lkDecodeModel.PreservesRoots st st' roots →
            univDecodeModeVBlobPure mv_kissat = some mvM →
            1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧
            np.toNat = 12 ∧ pes.length = 12 ∧
            lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
            (rsl = 0#64 ∧ roH = 0#64 ∧ pm = 0#64 ∧ cw = 0#64) ∧
            ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM ∧
            SfModeVRootsIn rsl ev roH pm cw cs pes roots' ∧
            (∀ (envP : BitVec 64) (envData : LkDecodeEnvData) (lkenvP : LkEnv)
              (Fenv : Mem 64 → Prop) (mE : Mem 64) (Qpin : Post [i32]) (Xpin : XPost),
              UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData →
              sfEnvDataReflectsLkEnv st' envData lkenvP →
              sfEnvPinsCacheSound lkenvP envData pins np pes mvM.pins →
              (lkDecodeModel.inv rt st' roots' ⋆ envData.mem st' envP ⋆
                univPinArrayMem pins pes ⋆ Fenv) mE →
              (∀ (ok : BitVec 32) (envData' : LkDecodeEnvData) (mP : Mem 64),
                (envData' = envData ∨
                  ∃ fl' pk', envData' = { envData with qi := fl', upGen := pk' }) →
                UnivModeVTotalSafeBase.sfSafeEnvInv st' envP envData' →
                sfEnvDataReflectsLkEnv st' envData' lkenvP →
                sfEnvPinsCacheSound lkenvP envData' pins np pes mvM.pins →
                (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenvP blob ∧
                  lkSfEnvPassesPins lkenvP (kwPinSpecs kissatWorkCap 20)) →
                (lkDecodeModel.inv rt st' roots' ⋆ envData'.mem st' envP ⋆
                  univPinArrayMem pins pes ⋆ Fenv) mP →
                Qpin (ok, ()) mP) →
              lkSfV2X64CanonΓ ro "lk_sf_verify_env_pinned" [i64, i64, i64, i64] [i32]
                (rt, envP, pins, np, ()) mE Qpin Xpin) →
            (lkDecodeModel.inv rt st' roots' ⋆
              sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
              univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut)
              m' →
            Qdec (0#32, ()) m') →
          lkSfV2X64CanonΓ ro "lk_sf_decode_mode_v_blob" [i64, i64, i64] [i32]
            (rt, mvPtr, outMv, ()) (m0.union ro.mem) (fun rets m' => (Qdec rets ⋆ Eq ro.mem) m')
            Xdec) →
        ∀ ins, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
          ∀ inBufs scrBufs,
            ArenaMatchesInputs inBufs ins →
            ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
            ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
            ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
              lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
                (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
                (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
                (fun rets m' => ∃ outs : NativeOutputs,
                  ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧ Q ins ⟨rets.1, outs⟩)
                (fun _ _ _ _ => False)) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi slabLen) maxBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) := by
  refine lkSfV2KissatX64_v2Std3_pinDyn_byteSemRoRel8M hmax fun ro hconf hAddrs hMono hAd4
      tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro haTbl haCnt hfn haMv haMvL hLen hRoMem => ?_
  have hHas := lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3 ro
  have hRoMv : (bytes mvPtr mv_kissat ⋆
      (cell64 mvLenPtr 2018#64 ⋆
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆ Rro)))
      ro.mem := by
    framecalc
  have ⟨_, hLen12, hNullT, hNoMdNR⟩ := kwPinSpecs_noMData_and_not_refl kissatWorkCap 20
  refine hbodySpec ro hconf hAddrs
    ⟨hHas.1, hHas.2.1, hHas.2.2.1, hHas.2.2.2.2.1, hHas.2.2.2.2.2.1, hHas.2.2.2.2.2.2.1⟩
    hMono hAd4 tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro
    haTbl haCnt hfn haMv haMvL hLen hRoMem ?_
  intro rt outMv st roots mvPad Rmut m0 Qdec Xdec hrt hmvNe hout hdisj hm0 hErr hAfter
  refine lk_sf_v2_rodata_decode_verify_blob_to_passesPins (X := Xdec) hHas.1 hHas.2.1
    hrt hmvNe hout hdisj mv_kissat_decode_exact.2.2 (fun p hp => (hNoMdNR p hp).1) hRoMv hm0
    hErr ?_
  intro st' extra rsl ev roH pm cw cs pins np pes tokP m'
  dsimp only
  intro hpr hPure hMeta hm'
  rcases hMeta with ⟨h1, h256, hpn, hnpL, hpesL, hraw, hNull, hDen, hRI, hVer⟩
  exact hAfter st' extra rsl ev roH pm cw cs pins np pes tokP m' hpr hPure
    ⟨h1, h256, hpn, by simpa [kwPinBlob, hLen12] using hnpL,
     by simpa [kwPinBlob, hLen12] using hpesL, hraw, hNull hNullT, hDen, hRI, hVer⟩ hm'

/-! ## 4. Live `0`-Hypothesis `byteSemRoRel8M` Proof & X64 Full-Link Master Witness -/

private def flAdPostPre1 : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count]

private def flAdPostEntPre : List Fn :=
  [lk_sf_v2_accel_cb, lk_sf_v2_check_decl_hooks, lk_sf_v2_check_decl,
   lk_sf_v2_check_decls_hooks, lk_sf_v2_check_decls, lk_sf_v2_check_file_from_empty,
   lk_sf_v2_check_decls_native, lk_sf_v2_check_file_native,
   lk_sf_v2_check_file_mode_v_with_jit, lk_sf_v2_check_file_mode_v,
   lk_sf_v2_run_arena_decoded]

private def flAdPostMid : List Fn :=
  lkSfV2Std3Src_fns ++ flAdPostEntPre

private def flAdPostPre3 : List Fn :=
  flAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len :: flAdPostMid

private theorem flAdPost_split_ok :
    lkSfV2AdPost_fns =
      flAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] ∧
    "lk_sf_v2_builtin_mv_ptr" ∉ (lk_sf_v2_builtin_mv_len :: flAdPostMid).map Fn.name ∧
    "lk_sf_v2_builtin_mv_len" ∉ flAdPostMid.map Fn.name := by
  have hRoAcc : lkSfV2NbRoAccessor_fns =
      [lk_sf_v2_native_bin_table_ptr, lk_sf_v2_native_bin_table_count,
       lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] := rfl
  have hEnt : lkSfV2EntrySrc_fns =
      flAdPostEntPre ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := rfl
  have h1 : lkSfV2AdPost_fns =
      flAdPostPre1 ++ lk_sf_v2_builtin_mv_ptr :: lk_sf_v2_builtin_mv_len ::
        (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns) := by
    dsimp only [lkSfV2AdPost_fns, flAdPostPre1]
    rw [hRoAcc]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : lkSfV2AdPost_fns =
      flAdPostPre3 ++ [lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] := by
    rw [h1]; dsimp only [flAdPostPre3, flAdPostMid]; rw [hEnt]
    simp only [List.append_assoc, List.cons_append]
  have hndPost : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have hnd := lkSfV2AdLayer_names_nodup
    have hSp : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
      simp only [List.append_assoc]
    rw [hSp, List.map_append, List.nodup_append] at hnd
    exact hnd.2.1
  rw [h1, List.map_append, List.nodup_append] at hndPost
  have hndC := hndPost.2.1
  simp only [List.map_cons, List.nodup_cons] at hndC
  have hSubMid : ∀ s ∈ flAdPostMid.map Fn.name,
      s ∈ (lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns).map Fn.name := fun s hs => by
    dsimp only [flAdPostMid] at hs; rw [hEnt]
    simp only [List.map_append, List.mem_append] at hs ⊢
    rcases hs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine ⟨h2, fun hm => hndC.1 ?_, fun hm => hndC.2.1 (hSubMid _ hm)⟩
  simp only [List.map_cons, List.mem_cons] at hm ⊢
  exact hm.elim Or.inl (fun h => Or.inr (hSubMid _ h))

private theorem flLoadVal_ro_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hcell : (cell64 p v ⋆ R) ro.mem) (hdisj : ro.mem.inter m = ∅) :
    loadVal (roLoadMem ro.mem m) i64 p = some v := by
  have h2 : ((cell64 p v ⋆ R) ⋆ Eq m) (roLoadMem ro.mem m) :=
    sep_iff.mpr ⟨ro.mem, m, rfl, hdisj, hcell, rfl⟩
  exact loadVal_cell64 (sep_cast h2 (sep_assoc _ _ _))

private theorem flShortSlab_arena_reads_zero {m : Mem 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs (v2Std3Abi 0).scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let outPtr := (scrBufs.getD 1 (0#64, [])).1
    (outPtr ≠ 0#64 → ∃ R, (cell64 outPtr 0#64 ⋆ R) m ∧
      ArenaReadsOuts (storeMem m i64 outPtr 0#64) scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0]) ∧
    ArenaReadsOuts m scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] := by
  rcases hscr with ⟨hlen, hget⟩
  have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
  rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
  have hb1 : b1.2 = List.replicate 8 0 := by
    simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 1 (by decide)
  have hb1Eq : b1.2 = encodeU64LE 0 := by rw [hb1]; rfl
  dsimp only [arenaMem] at hm; rw [hb1Eq] at hm
  have hOutMem : (bytes b1.1 (encodeU64LE 0) ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := by
    framecalc
  have hCellEq : bytes b1.1 (encodeU64LE 0) = cell64 b1.1 0#64 := by
    dsimp only [cell64, cell, bytes, encodeU64LE]; rfl
  have hCell0 : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := hCellEq ▸ hOutMem
  have hReads0 : ArenaReadsOuts m [b0, b1] (v2Std3Abi 0).outs #[encodeU64LE 0] :=
    ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) hOutMem)
  refine ⟨fun _ => ⟨arenaMem inBufs ⋆ bytes b0.1 b0.2, hCell0, ?_⟩, hReads0⟩
  have hPost : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2))
      (storeMem m i64 b1.1 0#64) :=
    (store_cell64 0#64 hCell0).2
  exact ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) (hCellEq.symm ▸ hPost))

/-- **Zero-Hypothesis (`isForall = false`) Live `Amd64.Native.byteSemRoRel8M` Theorem Routed
Through `lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M`:**
proves `Spec`, non-vacuity (`¬ Spec ... (fun _ _ => False)`), existential `Returns`, and universal
`Returns → Q` on real `1,345`-fn `lkSfV2KissatX64Img` (`lk_sf_v2_check_single_file_std3`,
`v2Std3Abi 0`)! -/
theorem lkSfV2KissatX64_v2Std3_pinFullLink_shortSlab_spec_and_returns :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ _ => False)) ∧
    (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
    (∀ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs →
      obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have ⟨hspec, hret⟩ := lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M (slabLen := 0)
    (maxBytes := 4096) (Q := fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])
    (by decide) fun ro _ _ _ _ _ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro _ _ _ haMv haMvL _
      hRoMem _ ins _ inBufs scrBufs _ hscr _ _ m hm hdisj => by
    obtain ⟨hSplit2, hnotPtr, hnotLen⟩ := flAdPost_split_ok
    let Ψp := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := by
      unfold lkSfV2X64CanonΓPre; exact foldFnEnv_xFree _ _ _ _
    have hRoCell : (cell64 mvLenPtr 2018#64 ⋆
        (bytes mvPtr mv_kissat ⋆
          ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆ Rro)))
        ro.mem := by
      framecalc
    have hMvLenSpec : ∀ (Q0 : Post [i64]), Q0 (2018#64, ()) m →
        foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) flAdPostPre3
          "lk_sf_v2_builtin_mv_len" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
      intro Q0 hQ0
      have hSp : flAdPostPre3 =
          (flAdPostPre1 ++ [lk_sf_v2_builtin_mv_ptr]) ++
            lk_sf_v2_builtin_mv_len :: flAdPostMid := by
        dsimp only [flAdPostPre3]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hSp]
      refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_len) hxPre hnotLen ?_
      exact ⟨mvLenPtr, haMvL, 2018#64, flLoadVal_ro_cell64 hRoCell hdisj, hQ0⟩
    have hMvPtrSpec : ∀ (Q0 : Post [i64]), Q0 (mvPtr, ()) m →
        foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) flAdPostPre3
          "lk_sf_v2_builtin_mv_ptr" [] [i64] () m Q0 (fun _ _ _ _ => False) := by
      intro Q0 hQ0
      dsimp only [flAdPostPre3]
      refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_ptr) hxPre hnotPtr ?_
      exact ⟨mvPtr, haMv, hQ0⟩
    have hArenaSpec : ∀ (slabPtr filePtr fileLen : BitVec 64),
        let outPtr := (scrBufs.getD 1 (0#64, [])).1
        foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro) (flAdPostPre3 ++ [lk_sf_v2_check_arena_native])
          "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64]
          (slabPtr, 0#64, filePtr, fileLen, mvPtr, outPtr, ()) m
          (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' scrBufs (v2Std3Abi 0).outs outs ∧
            rets.1 = 15#64 ∧ outs = #[encodeU64LE 0])
          (fun _ _ _ _ => False) := by
      intro slabPtr filePtr fileLen
      have hOut := flShortSlab_arena_reads_zero hscr hm
      have hSp : flAdPostPre3 ++ [lk_sf_v2_check_arena_native] =
          flAdPostPre3 ++ lk_sf_v2_check_arena_native :: [] := rfl
      rw [hSp]
      refine foldFnEnv_intro_split (f := lk_sf_v2_check_arena_native) hxPre (by simp) ?_
      unfold Func.wpRoInd lk_sf_v2_check_arena_native lk_sf_v2_check_arena_native_body
      rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
      have hAfter : ∀ m0, ArenaReadsOuts m0 scrBufs (v2Std3Abi 0).outs #[encodeU64LE 0] →
          _J0 () m0 := by
        intro m0 h0; apply hJ0
        by_cases hsp : slabPtr = 0#64
        · subst hsp; sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
        · sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
      clear hJ0
      by_cases hoh : (scrBufs.getD 1 (0#64, [])).1 = 0#64
      · have hgo := hAfter m hOut.2; clear hAfter; rw [hoh]; sym => fsteps
      · obtain ⟨Roh, hCell, hreads⟩ := hOut.1 hoh
        have hgo := hAfter (storeMem m i64 (scrBufs.getD 1 (0#64, [])).1 0#64) hreads
        clear hAfter
        sym => fsteps
    unfold lkSfV2X64CanonΓ
    have hFin : lkSfV2AdPost_fns =
        (flAdPostPre3 ++ [lk_sf_v2_check_arena_native]) ++
          lk_sf_v2_check_single_file_std3 :: [] := by
      rw [hSplit2]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hFin]
    refine foldFnEnv_intro_split (f := lk_sf_v2_check_single_file_std3) hxPre (by simp) ?_
    have hLenZero : BitVec.ofNat 64 (scrBufs.getD 0 (0#64, [])).2.length = 0#64 := by
      rcases hscr with ⟨hlen, hget⟩
      have hlen2 : scrBufs.length = 2 := by simpa [v2Std3Abi, NativeAbi.ofArgs] using hlen
      rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
      have hb0 : b0.2 = List.replicate 0 0 := by
        simpa [v2Std3Abi, NativeAbi.ofArgs] using hget 0 (by decide)
      simp [hb0]
    have hMvLen2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
        (flAdPostPre3 ++ [lk_sf_v2_check_arena_native])
        "lk_sf_v2_builtin_mv_len" [] [i64] () m (fun r m' => r = (2018#64, ()) ∧ m' = m)
        (fun _ _ _ _ => False) := by
      have hnot : "lk_sf_v2_builtin_mv_len" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
      rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
      exact hMvLenSpec _ ⟨rfl, rfl⟩
    have hMvPtr2 : foldFnEnv ro Ψp (lkSfV2X64CanonΓPre ro)
        (flAdPostPre3 ++ [lk_sf_v2_check_arena_native])
        "lk_sf_v2_builtin_mv_ptr" [] [i64] () m (fun r m' => r = (mvPtr, ()) ∧ m' = m)
        (fun _ _ _ _ => False) := by
      have hnot : "lk_sf_v2_builtin_mv_ptr" ∉ [lk_sf_v2_check_arena_native].map Fn.name := by decide
      rw [foldFnEnv_append _ _ hxPre, foldFnEnv_eq_of_not_mem hnot]
      exact hMvPtrSpec _ ⟨rfl, rfl⟩
    dsimp only [v2Std3Abi, NativeAbi.ofArgs, nativeArgs, evalNativeArg]
    rw [hLenZero]
    unfold Func.wpRoInd lk_sf_v2_check_single_file_std3 lk_sf_v2_check_single_file_std3_body
    sym => fsteps; ftactic =>
      refine ⟨_, _, hMvLen2, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨mvL, ⟨⟩⟩ m1 ⟨heqL, rfl⟩
      cases heqL
      sym => fsteps; ftactic =>
        refine ⟨_, _, hMvPtr2, ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨mvP, ⟨⟩⟩ m2 ⟨heqP, rfl⟩
        cases heqP
        sym => fsteps; ftactic =>
          refine ⟨_, _, hArenaSpec _ _ _, ?_, fun _ _ _ _ h => h.elim⟩
          intro rets m' hret
          exact hret
  have hdom : nativeArenaDom (v2Std3Abi 0) 4096 #[[]] = true := by decide
  obtain ⟨obs0, hobs0, hrc0, houts0⟩ := RoCodeImage.total_of_spec hspec hdom
  have hNonVac : ¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
      (fun _ _ => False) := fun hF => RoCodeImage.post_of_returns hF hdom hobs0
  exact ⟨hspec, hNonVac, ⟨obs0, hobs0, hrc0, houts0⟩, fun obs hr => hret #[[]] obs hdom hr⟩

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) X64
Complete Full-Link Master Witness (`<= std3`, `0` Arm64 imports, `0` open structures):**
jointly certifies ALL `6` end-to-end pillars on `Amd64.Native.byteSemRoRel8M`:
1. Real compiled `1,345`-fn `670 KB` x86-64 `lkSfV2KissatX64Img_built` at `baseAddr = 2^63` with
   `LkSfV2CodeAddrsNonNull ro`, `RoConformsAt lkSfV2KissatMod ro`, and extracted `.data.rel.ro`
   `SfNativeBinTableMem` + `2,018 B` `.rodata` `mv_kissat`,
2. Direct compiled `lk_sf_decode_mode_v_blob`, `lk_sf_verify_env_pinned`, and
   `lk_sf_check_expr_std3` in BOTH `lkSfV2X64CanonΓ ro` AND `lkSfV2X64CanonΓPlain ro`,
3. Live `Amd64.Native.byteSemRoRel8M` `Spec` + non-vacuity + existential & universal `Returns`
   routed through `lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M`,
4. Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` + all `4/4`
   `lk_sf_v2_ad_*` adapters via `lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M`,
5. Closed SysV x86-64 `JitWpX64` Tier-3 coupling `lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64`,
6. Complete arch-free `.rodata` `mv_kissat_cic` -> decode -> verify -> `LkEnvBlobPinsMatch` ->
   `lkSfEnvPassesPins` -> `= 20` + `MR 147` `envV2Nb5Kissat` + `MR 167` arbitrary-circuit exactness
   (`lk_sf_v2_pin_full_link_zero_hyp_witness`)! -/
theorem lkSfV2PinFullLinkX64_zero_hyp_witness :
    -- 1. Real 1,345-fn 670 KB x86-64 binary + `.rodata` & `.data.rel.ro` extraction at 2^63:
    (lkSfV2KissatX64Built lkSfV2KissatX64Img ∧
      let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      LkSfV2CodeAddrsNonNull ro ∧ RoConformsAt lkSfV2KissatMod ro ∧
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
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
        mv_kissat.length = 2018 ∧
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem) ∧
    -- 2. Live `Amd64.Native.byteSemRoRel8M` `Spec` + non-vacuity + `Returns` via FullLink:
    (lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) ∧
      (¬ lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
        (nativeArenaDom (v2Std3Abi 0) 4096) "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0)
        (fun _ _ => False)) ∧
      (∃ obs, lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi 0) #[[]] obs ∧
        obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) ∧
    -- 3. Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit`:
    (let baseAddr : Int64 := Int64.ofNat (2 ^ 63)
     let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
       lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
     let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
     x64Target.FnSpecGen h (some ro)
       (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
       (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
         [i64, i64, i64, i64, i64, i64] [i32])
       (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0) ∧
    -- 4. Closed SysV x86-64 `JitWpX64` Tier-3 Mode-V coupling:
    V2ModeVJitExecSound (lkSfV2X64_jitWpX64RealizedExecRel jitWpX64EmitX64Real) ∧
    -- 5. Complete arch-free `.rodata` `mv_kissat_cic` -> decode -> verify -> `lkSfEnvPassesPins`
    --    + `MR 147` `envV2Nb5Kissat` + `MR 167` arbitrary-circuit exactness:
    (LkEnvBlobPinsMatch lkenvPinWit8K (kwPinBlob kissatWorkCap8K 20) ∧
      lkSfEnvPassesPins lkenvPinWit8K (kwPinSpecs kissatWorkCap8K 20) ∧
      NativeBinAlignedSlabIndep bvSolveVerifiedBin kissatUnsatBA kissatFuelBA
        kissatWorkCap8K 20 ∧
      V2Nb5EnvPinnedFaithfulB8 v2KissatQbe3Names v2KissatNbCodec
        lkV2EvalNbName lkV2NbWpName [bvSolveVerifiedBin]
        budV2Nb5Kissat8 envV2Nb5Kissat lkenvV2Nb5Kissat ∧
      (∀ (b0 b1 : ByteArray) (workCap : Nat),
        b0.size + b1.size + workCap ≤ qbe3MaxBytes →
        ∃ hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
            (zeroByteArray workCap),
          let rc := NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
            workCap hwp
          NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc ∧
          (rc = 20 → ∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → e.Unsat) ∧
          (∀ e : BVLogicalExpr, BVProg.parse b0.data.toList = some e → ¬ e.Unsat → rc ≠ 20))) := by
  have hFit : (Int64.ofNat (2 ^ 63)).toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64 := by
    have hsz := lkSfV2KissatX64Img_size_eq.1
    have h2 : (Int64.ofNat (2 ^ 63)).toUInt64.toNat = 2 ^ 63 := by decide
    have hlit : v2KissatLit.len < 2 ^ 63 := by decide
    omega
  have hRo := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    (Int64.ofNat (2 ^ 63)) (by decide) hFit
  have hRoExtract := rodataMemAt_extract_v2NativeBinTable_and_builtinMv hRo.2.1
  have hHas := lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3
    (lkSfV2KissatX64Img.roStateAtWith (Int64.ofNat (2 ^ 63)) (fun _ => none))
  have hShort := lkSfV2KissatX64_v2Std3_pinFullLink_shortSlab_spec_and_returns
  have hFnSpec := (lkSfV2KissatX64_modeVWithJit_pinDyn_fnSpecGen_8M
    (Int64.ofNat (2 ^ 63)) (by decide) hFit).1
  obtain ⟨_, ⟨hBlob8, hPass8, hSlab20⟩, ⟨_, hPf147, hArb⟩⟩ :=
    lk_sf_v2_pin_full_link_zero_hyp_witness
  exact ⟨⟨lkSfV2KissatX64Img_built, hRo.1, hRo.2.1, hHas.1, hHas.2.1, hHas.2.2.1,
      hHas.2.2.2.2.1, hHas.2.2.2.2.2.1, hHas.2.2.2.2.2.2.1, hRoExtract⟩,
    ⟨hShort.1, hShort.2.1, hShort.2.2.1⟩,
    hFnSpec,
    lkSfV2X64_v2ModeVJitExecSound_jitWpX64EmitX64,
    ⟨hBlob8, hPass8, hSlab20, hPf147, hArb⟩⟩

/-! ## 5. Compile-Time `0`-Hypothesis (`isForall = false` Raw & `Meta.whnf`) & `#assert_std3` -/

#eval show Lean.MetaM Unit from do
  let env ← Lean.getEnv
  for nm in [ ``lkSfV2KissatX64_v2Std3_pinFullLink_shortSlab_spec_and_returns
            , ``lkSfV2PinFullLinkX64_zero_hyp_witness ] do
    let some ci := env.find? nm | throwError "missing headline theorem {nm}"
    if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
      throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {ci.type}"
  Lean.logInfo "Lk4fSfV2PinFullLinkX64Test OK: 0-hyp (isForall = false raw & whnf) verified!"

#assert_std3 lkSfV2X64CanonΓ_pinFullLink_has_decode_verify_std3
#assert_std3 lkSfV2KissatX64_rodata_decode_verify_to_dyn_sound_M0_fl128
#assert_std3 lkSfV2KissatX64_rodata_decode_verify_to_dynNb5PF_arbCircuit_sound_M0_fl128
#assert_std3 lkSfV2KissatX64_v2Std3_pinFullLink_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_v2Std3_pinFullLink_shortSlab_spec_and_returns
#assert_std3 lkSfV2PinFullLinkX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2PinFullLinkX64Test
