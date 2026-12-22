/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
public import LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
public import LeanQbeTest.T.Lk4fSfV2X64Emit
public import LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 `byteSemRoRel8M` Phase-4 Capstone Scaffold (`Lk4fSfV2SoundCapstoneBase`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev
.*Hyp` declarations. Pre-wires all x86-64 `Amd64.Native.byteSemRoRel8M` Phase-4 capstone plumbing:
1. Real compiled `8 MiB` x86-64 `Sf5StageCanonDeps` + `MR 129` (`sfV2CanonΨ1b`,
   `lkTcFullRecEnv_compiled_le_sfV2CanonΓ2`, all `4/4` live-hook V2 TC adapters, and
   `sfV2Accel_all4_ad_master_sound_M0_fl128`) on `lkSfV2TcX64PlainBudgetApi` &
   `lkSfV2TcX64BudgetApi`.
2. Real compiled `8 MiB` x86-64 `MR 130` (`sfV2IndCanonΓ_has_tc_all7_m0_fl128` and
   `sfV2IndCanonΓ_has_ad_add_inductive_and_stages`) on `lkSfV2TcX64PlainBudgetApi`.
3. Exact `NativeAbi`s `v2Std3Abi` (`lk_sf_v2_check_single_file_std3`, 1 input `bs`, 2 scratch
   `#[slabLen, 8]`, `outs := #[(1, 8)]`) and `v2CheckFileModeVWithJitAbi`.
4. Canonical V2 Pass-1/Pass-2 envs (all `15` stage WPs + `bvSolve_universal_alignedSlabIndep`
   discharged unconditionally) + direct `Amd64.Native.byteSemRoRel8M` lifting theorems wrapping
   `lkSfV2KissatX64_spec_byteSemRoRel8M*`, `rodataMemAt_extract_v2NativeBinTable_and_builtinMv`,
   and `lkSfV2KissatX64Img_built`, plus `Returns → Q` corollaries and `[i32]` `FnSpecGen`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Examples.LeanKernel
open Runtime.ProofsTwoZoneExt (LkExtFramed)
open Core.Spec Env.Spec Env.AddDeclProofs Spec Spec.Model Spec.ModelCast Spec.CallSafeAdequacy
open Spec.TcEnvMetaCastCore Spec.TcEnvMetaCastInv Spec.TcEnvMetaSound TypeChecker.Spec
open TypeChecker.LocalCtxProofs TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.Engine TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpState
open TypeChecker.EngineWpState2 TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineProofs TypeChecker.LiveAccelWp Accel Accel.Qbe3WpKernelSound
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.Wp
open SingleFile.Wp2 SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcCicEnvWpBase SingleFile.UnivTcCicUnifiedWpBase SingleFile.UnivTcFullCicBase
open SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2 SingleFile.UnivTcFullCicCic3
open SingleFile.UnivTcFullCicClose SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivTcFullAssemblyWpBase SingleFile.UnivTcZeroAlgBase SingleFile.UnivCbBridgeWpBase
open SingleFile.UnivTcCbUnifiedBase SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcStrictBridgeBase
open SingleFile.UnivModeVAccelStrictBase SingleFile.UnivModeVAccelStrictDispatch
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivV2AccelSoundBase SingleFile.UnivV2AccelSoundNb5Recog
open SingleFile.UnivV2AccelSoundNb5 SingleFile.UnivV2AccelSoundModeVWp SingleFile.UnivV2AccelSoundCb
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivV2SimpleIndSoundBase SingleFile.UnivV2SimpleIndSoundHelpers
open SingleFile.UnivV2SimpleIndSoundChecks SingleFile.UnivV2SimpleIndSoundCtors
open SingleFile.UnivV2SimpleIndSoundBuild SingleFile.UnivV2SimpleIndSoundRec
open SingleFile.UnivV2SimpleIndSoundTop SingleFile.UnivNativeBinSlabIndepBitblast
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open SingleFile.UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSingleFileX64RtCert LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2SoundCapstoneBase"

private theorem v2X64_rtLive_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  exact hnd.1

private theorem v2X64_disj_of_check {xs ys : List String}
    (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hb heq => by
  subst heq
  have h1 := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hc := List.contains_iff_mem.mpr hb; rw [h1.2] at hc; cases hc

private theorem v2X64_all5Stage_nodup :
    (lkSfRtLiveMod.fns.map Fn.name ++ lkSfAccHookMod.fns.map Fn.name ++
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfIndLayerMod.fns.map Fn.name ++
     lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
    fun hf hm => by
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
      have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
        (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2)
      rw [hf] at h1; cases h1
  have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
      s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs =>
    let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
    hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  have h3ab := List.nodup_append.mpr
    ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, v2X64_disj_of_check hD.1.2⟩
  have h23 := List.nodup_append.mpr
    ⟨listNodup_nodup hS.1.2, h3ab,
     fun a ha b hb => v2X64_disj_of_check hD.1.1.2 a (hSub2 a ha) b hb⟩
  have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
    v2X64_disj_of_check hD.1.1.1.2 a ha b (by
      simp only [List.mem_append] at hb ⊢
      rcases hb with h2 | h3a | h3b
      · exact Or.inl (Or.inl (hSub2 b h2))
      · exact Or.inl (Or.inr h3a)
      · exact Or.inr h3b)⟩
  have hL {xs ys : List String}
      (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
      {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
    have h1 := List.all_eq_true.mp h a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
  have hAll := List.nodup_append.mpr ⟨v2X64_rtLive_nodup, h1b23, fun a ha b hb heq => by
    subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
    · exact hNotLive (hL hD.1.1.1.2 h1b) ha
    · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
    · exact hNotLive (hL hD.1.2 h3a) ha
    · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
  simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll

private theorem v2X64_sfCanonΓL1_xFree (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) :=
  foldFnEnv_xFree _ _ _ _

private theorem v2X64_sfCanonΓL1_dom (ro : RoState) :
    EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
  dsimp only [sfCanonΓL1]
  simpa only [List.append_nil] using
    envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot

private theorem v2X64_sfCanonΓL1_wp (ro : RoState) :
    ∀ f ∈ lkSfRtLiveMod.fns, ∀ xs m P E, sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (sfCanonΓL1 lkSfRtLiveMod ro) sfBotCodeSpec f.body xs m P E := by
  dsimp only [sfCanonΓL1]
  exact foldFnEnv_wp (fun _ _ _ _ _ _ _ _ h => False.elim h) envDomSub_bot
    v2X64_rtLive_nodup (fun _ _ hm => (List.not_mem_nil hm).elim)

attribute [local irreducible] sfCanonΓL1

private theorem v2X64_tcScc_sub_flatten :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ (sccOrder lkSfTcEngine_fns).flatten := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with
    | nil => exact fun ha => nomatch ha
    | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem v2X64_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := fun f hf =>
  lkSfV2TcX64BudgetMod_fns_scc_eq ▸ v2X64_tcScc_sub_flatten f hf

private theorem v2X64_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := fun f hf =>
  lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ v2X64_tcScc_sub_flatten f hf

public section

/-! ## 1. Real Compiled `8 MiB` x86-64 `Sf5StageCanonDeps` & `MR 129` V2 Accel/Adapter Soundness -/

/-- Real compiled `8 MiB` x86-64 `Sf5StageCanonDeps` binding Pass-1 Plain
`lkSfV2TcX64PlainSccCert` and Pass-2 Mode-V `lkSfV2TcX64SccCert` (`0` hypotheses). -/
theorem lkSfV2X64CanonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      lkSfV2TcX64BudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) :=
  ⟨lkSfRtLive_fns_wf, congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq,
   congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq,
   by rw [congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq]; exact v2X64_all5Stage_nodup,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64SccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert⟩

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain `Sf5StageCanonDeps` for `MR 130` (`SimpleInductV2`,
`0` hypotheses). -/
theorem lkSfV2X64PlainCanonDeps :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      lkSfV2TcX64PlainBudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) :=
  ⟨lkSfRtLive_fns_wf, congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq,
   congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq,
   by rw [congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq]
      exact v2X64_all5Stage_nodup,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert,
   fun _ _ => linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert,
   fun _ => linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert⟩

/-- Real compiled `8 MiB` x86-64 Pass-2 live hook table `sfV2CanonΨ1b`. -/
@[expose] def lkSfV2X64CanonΨ1b (Ψexec : CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  sfV2CanonΨ1b lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) Ψexec ro
/-- Real compiled `8 MiB` x86-64 Pass-2 Layer-2 environment `sfV2CanonΓ2`. -/
@[expose] def lkSfV2X64CanonΓ2 (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  sfV2CanonΓ2 lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψexec ro
/-- Real compiled `8 MiB` x86-64 Pass-2 V2 Sync environment `sfV2CanonΓSync`. -/
@[expose] def lkSfV2X64CanonΓSync (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  sfV2CanonΓSync lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψexec ro
/-- Real compiled `8 MiB` x86-64 Pass-2 V2 Adapter environment `sfV2CanonΓAd`. -/
@[expose] def lkSfV2X64CanonΓAd (Ψexec : CodeSpecEnv) (ro : RoState) : Env :=
  sfV2CanonΓAd lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψexec ro
/-- Real compiled `8 MiB` x86-64 Pass-2 V2 indirect adapter `CodeSpecEnv` (`sfV2AdCode`). -/
@[expose] def lkSfV2X64AdCode (Ψexec : CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  sfV2AdCode lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Ψexec ro
theorem lkSfV2X64CanonΨ1b_mono (Ψexec : CodeSpecEnv) (ro : RoState) :
    ∀ p as bs, SpecMono (lkSfV2X64CanonΨ1b Ψexec ro p as bs) :=
  sfV2CanonΨ1b_mono lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) Ψexec ro
theorem lkSfV2X64CanonΨ1b_has_accel_cb (Ψexec : CodeSpecEnv) (ro : RoState) {pV2 : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pV2)
    {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwp : Func.wpRoInd ro
      (sfV2CanonΓPlainPre lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) Ψexec ro)
      Ψexec lk_sf_v2_accel_cb.body xs m Q (fun _ _ _ _ => False)) :
    lkSfV2X64CanonΨ1b Ψexec ro pV2 [i64, i64, i64, i64] [i64] xs m Q X :=
  sfV2CanonΨ1b_has_accel_cb lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) Ψexec ro hAddr hwp
theorem lkSfV2X64CanonΨ1b_nonvacuous_null (Ψexec : CodeSpecEnv) (ro : RoState) {pV2 : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_accel_cb" = some pV2) {X : XPost} :
    lkSfV2X64CanonΨ1b Ψexec ro pV2 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) ∅
      (fun (r, ()) m' => r = 0#64 ∧ m' = ∅) X :=
  sfV2CanonΨ1b_nonvacuous_null lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) Ψexec ro hAddr

/-- Direct `MR 129` → `MR 131` lift of `lkTcFullRecEnv` into real compiled `8 MiB` x86-64
`lkSfV2X64CanonΓ2`. -/
theorem lkSfV2X64_lkTcFullRecEnv_le_sfV2CanonΓ2
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    {n : Nat} (hB : 4194304 + (sfTcNonRecDepth + n) * 1024 ≤ 7864320) {fn : Fn}
    (hfn : fn ∈ lkTcFullRecMod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (sfTcCompiledExtEnv Ψ) n fn.name fn.as fn.rs xs m Q
      (fun _ _ _ _ => False)) :
    lkSfV2X64CanonΓ2 Ψexec ro fn.name fn.as fn.rs xs m Q X :=
  lkTcFullRecEnv_compiled_le_sfV2CanonΓ2 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe hB hfn hrec

/-- Real compiled `8 MiB` x86-64 realization of all `4/4` `lkSfV2SyncSrc_fns` helpers. -/
theorem lkSfV2X64_canonΓSync_has_v2_helpers
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro)) :
    (lkSfV2X64CanonΓSync Ψexec ro).Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    (lkSfV2X64CanonΓSync Ψexec ro).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) ∧
    (lkSfV2X64CanonΓSync Ψexec ro).Has "lk_sf_v2_alloc_tc" sfV2CbAllocTcSpec ∧
    (lkSfV2X64CanonΓSync Ψexec ro).Has "lk_sf_v2_free_tc" sfCbFreeTcSpec :=
  sfV2CanonΓSync_has_v2_helpers lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe (by decide)

/-- Real compiled `8 MiB` x86-64 realization of ALL `4/4` V2 TC adapters in `lkSfV2X64CanonΓAd`
and `lkSfV2X64AdCode` at `M = 0, fl = 128`. -/
theorem lkSfV2X64_all4_ad_in_sfV2AdCode_M0_fl128
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE) :
    let K := kBudget 0 128 6 0 + 1
    let Γr : Env := fun g a b xs m Q _ =>
      lkTcFullRecBelow (sfTcCompiledExtEnv Ψ) K g a b xs m Q (fun _ _ _ _ => False)
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd Ψexec ro) (lkSfV2X64AdCode Ψexec ro) pChk pES pIP pDE
      (Γr "lk_tc_check" [i64, i64, i64] [i64])
      (Γr "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γr "lk_tc_is_prop" [i64, i64] [i32])
      (Γr "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfV2BudgetStep_all4_ad_in_sfV2AdCode_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hAd

/-- Real compiled `8 MiB` x86-64 live-hook `lk_sf_v2_ad_check` CIC soundness (`M = 0, fl = 128`). -/
theorem lkSfV2X64_ad_check_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e lp outErr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hde : LiveExprIn H e eE)
    (hdlp : LiveLpsIn H lp lps) (hLvlB : LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE)
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#64, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (r : BitVec 64) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB (fun k => k ≤ 8) bud env oc lkenv lps v H' .empty eE r) →
            ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
              let e0 := lkSfTcErrToAdErr te
              let err := if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0
              sfWriteOptU32 outErr err m2 (fun m3 =>
                lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m) :
    lkSfV2X64CanonΓAd Ψexec ro "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X ∧
    lkSfV2X64AdCode Ψexec ro pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X :=
  lk_sf_v2_ad_check_cic_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hAd invHOf hTriad
    hv hfp hSe hde hdlp hLvlB hEnter

/-- Real compiled `8 MiB` x86-64 live-hook `lk_sf_v2_ad_ensure_sort` CIC soundness. -/
theorem lkSfV2X64_ad_ensure_sort_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e s outErr : BitVec 64} {safety : BitVec 32} {x' e' : VExpr} {w : VLevel}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H .empty e e')
    (hBw : w.eval v ≤ 8)
    (hx : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' e')
    (heT : HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' (.sort w))
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#64, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (r : BitVec 64) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')) →
            ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
              let e0 := lkSfTcErrToAdErr te
              let err := if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0
              sfWriteOptU32 outErr err m2 (fun m3 =>
                lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (r, ()) m4) m3)) m) :
    lkSfV2X64CanonΓAd Ψexec ro "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, s, outErr, ()) m Q X ∧
    lkSfV2X64AdCode Ψexec ro pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, s, outErr, ()) m Q X :=
  lk_sf_v2_ad_ensure_sort_cic_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hAd invHOf hTriad
    hv hfp hSe hSs hd hBw hx heT hEnter

/-- Real compiled `8 MiB` x86-64 live-hook `lk_sf_v2_ad_is_prop` CIC soundness. -/
theorem lkSfV2X64_ad_is_prop_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP e outErr : BitVec 64} {safety : BitVec 32} {eE : LkExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e) (hde : LiveExprIn H e eE)
    (hlc : lkExprLC eE)
    (hpre : TcInferPreCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u')
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (res : BitVec 32) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (res = 1#32 → ∃ e', TrExprS env lkenv lps .empty eE e' ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' (.sort .zero)) →
            if res = 2#32 then
              ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
                let e0 := lkSfTcErrToAdErr te
                sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
                  lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
            else sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
              lkCps sfCbFreeTcSpec (tc, ())
                (fun () m4 => Q (if res = 1#32 then 1#32 else 0#32, ()) m4) m3)) m) :
    lkSfV2X64CanonΓAd Ψexec ro "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
      (ctx, envP, safety, e, outErr, ()) m Q X ∧
    lkSfV2X64AdCode Ψexec ro pIP [i64, i64, i32, i64, i64] [i32]
      (ctx, envP, safety, e, outErr, ()) m Q X :=
  lk_sf_v2_ad_is_prop_cic_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hAd invHOf hTriad
    hv hfp hSe hde hlc hpre hEnter

/-- Real compiled `8 MiB` x86-64 live-hook `lk_sf_v2_ad_is_def_eq` CIC soundness. -/
theorem lkSfV2X64_ad_is_def_eq_cic_sound_M0_fl128
    {Frame : Type} {bud env oc lkenv v okV rt pool st}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {pChk pES pIP pDE : BitVec 64} (hAd : SfV2AdOpsRoMatch ro pChk pES pIP pDE)
    {ctx envP t s outErr : BitVec 64} {safety : BitVec 32} {tE sE : LkExpr} {t' s' A : VExpr}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {lps : List LkName}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (invHOf : BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (hTriad : ∀ tc,
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc) 0
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v okV rt pool st tc (invHOf tc)
        (sfTcCompiledExtEnv Ψ))
    (hv : okV lps) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdt : LiveExprIn H t tE) (hds : LiveExprIn H s sE) (hlcT : lkExprLC tE) (hlcS : lkExprLC sE)
    (hcohT : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hp : TcDefEqPairCastB (fun k => k ≤ 8) bud env oc lps v .empty tE sE t' s' A)
    (hEnter : lkCps sfV2CbAllocTcSpec (ctx, envP, 0#64, safety, ())
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 outErr 15#32 m1 (fun m2 => Q (0#32, ()) m2)
        else ∃ k, k ≤ 128 ∧ invHOf tc H Fr .empty lps k m1 ∧
          ∀ (res : BitVec 32) (H' : LkHeapMap) (m2 : Mem 64),
            BorrowStepH S H H' → invHOf tc H' Fr .empty lps k m2 →
            (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' A) →
            if res = 2#32 then
              ∃ (te : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) (tc + 72#64) te ⋆ R) m2 ∧
                let e0 := lkSfTcErrToAdErr te
                sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) m2 (fun m3 =>
                  lkCps sfCbFreeTcSpec (tc, ()) (fun () m4 => Q (0#32, ()) m4) m3)
            else sfWriteOptU32 outErr 0#32 m2 (fun m3 =>
              lkCps sfCbFreeTcSpec (tc, ())
                (fun () m4 => Q (if res = 1#32 then 1#32 else 0#32, ()) m4) m3)) m) :
    lkSfV2X64CanonΓAd Ψexec ro "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
      (ctx, envP, safety, t, s, outErr, ()) m Q X ∧
    lkSfV2X64AdCode Ψexec ro pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctx, envP, safety, t, s, outErr, ()) m Q X :=
  lk_sf_v2_ad_is_def_eq_cic_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hAd invHOf hTriad
    hv hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hp hEnter

/-- Master real compiled `8 MiB` x86-64 `MR 129` V2 Accel + All-`4/4` Adapter Soundness. -/
theorem lkSfV2X64_accel_all4_ad_master_sound_M0_fl128
    {Frame : Type} {nsQ : Qbe3KernelNames} {C : NativeBinSyntaxCodec}
    {evalWpName wpHeadName : LkName} {nsL : LkAccelNames}
    {bud : VBudget} {env : SpecVEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {v : Nat → Nat} {okV : List LkName → Prop}
    {vRunSafeWp : Nat → Nat → Nat → Nat → VExpr → VExpr}
    {vEvalWp : Nat → Nat → Nat → VExpr → VExpr}
    {vResOkPair vPairNat : Nat → Nat → VExpr} {vResPairTy vPairTy : VExpr}
    {execRel : Nat → Nat → Nat → Nat → Nat → Prop}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    (cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v okV)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hpin4 : LkEnvPinnedForNativeBins nsQ C [bvSolveVerifiedBin]
      (lkTrSpecGateB8 bud env lkenv) lkenv)
    (hfaith4 : VEnvFaithfulNativeBins.{10} (fun k => k ≤ 8) nsQ C [bvSolveVerifiedBin] bud env)
    (hPF5 : V2Nb5EnvPinnedFaithfulB8 nsQ C evalWpName wpHeadName [bvSolveVerifiedBin] bud env lkenv)
    (hFMv : V2ModeVEnvFaithfulB8 nsL bud env lkenv vRunSafeWp vEvalWp vResOkPair vPairNat
      vResPairTy vPairTy)
    (hExecSound : V2ModeVJitExecSound execRel)
    (hResTyWf : vResPairTy.WF 0 0) (hPairTyWf : vPairTy.WF 0 0)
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
          V2AccelHitWitnessB8 nsQ C evalWpName wpHeadName nsL bud env oc lkenv v lps Δ
            vRunSafeWp vEvalWp vResOkPair vPairNat execRel H' eE r) →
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
    sfV2Ad4SpecsAt (lkSfV2X64CanonΓAd Ψexec ro) (lkSfV2X64AdCode Ψexec ro) pChk pES pIP pDE
      (Γrec "lk_tc_check" [i64, i64, i64] [i64])
      (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32])
      (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfV2Accel_all4_ad_master_sound_M0_fl128 lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    v2X64_tcScc_sub_budgetMod Ψexec ro cfg (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hpin4 hfaith4 hPF5 hFMv hExecSound
    hResTyWf hPairTyWf hCb hs hdI hdE hAd

/-! ## 2. Real Compiled `8 MiB` x86-64 `MR 130` `SimpleInductV2` Soundness -/

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain `SimpleInductV2` canonical environment. -/
@[expose] def lkSfV2X64IndCanonΓ (ro : RoState) : Env :=
  sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain `7/7` TC CIC soundness (`M = 0, fl = 128`). -/
theorem lkSfV2X64_indCanonΓ_has_tc_all7_m0_fl128
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH}
    (ro : RoState) (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcCompiledExtEnv sfBotCodeSpec)) :
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128
      (sfV2IndPreEnv ro sfBotCodeSpec
        (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro)) ∧
    sfTcAll7CicIn InBound bud env oc lkenv v okV tc invH 128 (lkSfV2X64IndCanonΓ ro) :=
  sfV2IndCanonΓ_has_tc_all7_m0_fl128 lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    v2X64_tcScc_sub_plainBudgetMod ro (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128)) hmE hs hdI hdE

/-- Real compiled `8 MiB` x86-64 `32/32` `SimpleInductV2` entrypoint & stage realization. -/
theorem lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages (ro : RoState) :
    let Γ0 := sfV2IndL1L2Base ro
    let Γpre := sfV2IndPreEnv ro sfBotCodeSpec Γ0
    let Γcan := lkSfV2X64IndCanonΓ ro
    let pSync := lkSfV2SyncSrc_fns
    let pHelp := pSync ++ lkSfV2IndHelperSrc_fns
    let pChk := pHelp ++ lkSfV2IndCheckSrc_fns
    let pBld := pChk ++ lkSfV2IndBuildSrc_fns
    Γcan.Has "lk_sf_v2_ad_add_inductive" (v2AdAddInductiveSpec Γpre) ∧
    Γpre.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γpre.Has "lk_v2_ind_destroy" (v2IndDestroySpec (foldFnEnv ro sfBotCodeSpec Γ0 pHelp)) ∧
    Γpre.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec (foldFnEnv ro sfBotCodeSpec Γ0
      (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const]))) ∧
    Γpre.Has "lk_v2_ind_check_flags_and_elim" (v2IndCheckFlagsAndElimSpec (foldFnEnv ro
      sfBotCodeSpec Γ0 (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const,
        lk_v2_ind_check_type]))) ∧
    Γpre.Has "lk_v2_ind_check_ctors" (v2IndCheckCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ0
      (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
        lk_v2_ind_check_flags_and_elim]))) ∧
    Γpre.Has "lk_v2_ind_declare_ind_ctors" (v2IndDeclareIndCtorsSpec (foldFnEnv ro sfBotCodeSpec Γ0
      (pHelp ++ [lk_v2_ind_destroy, lk_v2_ind_add_const, lk_v2_ind_check_type,
        lk_v2_ind_check_flags_and_elim, lk_v2_ind_check_ctors]))) ∧
    Γpre.Has "lk_v2_ind_build_minor" (v2IndBuildMinorSpec (foldFnEnv ro sfBotCodeSpec Γ0 pChk)) ∧
    Γpre.Has "lk_v2_ind_build_rule"
      (v2IndBuildRuleSpec (foldFnEnv ro sfBotCodeSpec Γ0 (pChk ++ [lk_v2_ind_build_minor]))) ∧
    Γpre.Has "lk_v2_ind_declare_rec" (v2IndDeclareRecSpec (foldFnEnv ro sfBotCodeSpec Γ0 pBld)) ∧
    Γpre.Has "lk_v2_ind_check_rec"
      (v2IndCheckRecSpec (foldFnEnv ro sfBotCodeSpec Γ0 (pBld ++ [lk_v2_ind_declare_rec]))) :=
  sfV2IndCanonΓ_has_ad_add_inductive_and_stages lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    v2X64_tcScc_sub_plainBudgetMod ro (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128))

/-! ## 3. Exact V2 `NativeAbi` Definitions (`v2Std3Abi` & `v2CheckFileModeVWithJitAbi`) -/

/-- Exact `NativeAbi` for TRUE 1-input **`lk_sf_v2_check_single_file_std3`**:
`1` input `bs`, `2` scratch `#[slabLen, 8]` (`slab` + `8 B out_hits`), `outs := #[(1, 8)]`. -/
@[expose] def v2Std3Abi (slabLen : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .scratchPtr 1]
    #[slabLen, 8] #[(1, 8)]

theorem v2Std3Abi_scratchWellFormed (slabLen : Nat) :
    (v2Std3Abi slabLen).scratchWellFormed = true := by
  simp [v2Std3Abi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]
theorem v2Std3Abi_wellFormed (slabLen : Nat) : (v2Std3Abi slabLen).wellFormed 1 = true := by
  simp [v2Std3Abi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed]
theorem v2Std3Abi_sig (slabLen : Nat) :
    nativeSig (v2Std3Abi slabLen).args.toList = [i64, i64, i64, i64, i64] := rfl
/-- Exact `NativeAbi` for `lk_sf_v2_check_file_mode_v_with_jit` (`2` inputs, `#[rtLen, 8]`). -/
@[expose] def v2CheckFileModeVWithJitAbi (rtLen : Nat) (nDecls jitFnAddr : UInt64 := 0) :
    NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .imm nDecls, .ptr 1, .imm jitFnAddr, .scratchPtr 1]
    #[rtLen, 8] #[(1, 8)]
theorem v2CheckFileModeVWithJitAbi_scratchWellFormed (rtLen : Nat) (nDecls jitFnAddr : UInt64) :
    (v2CheckFileModeVWithJitAbi rtLen nDecls jitFnAddr).scratchWellFormed = true := by
  simp [v2CheckFileModeVWithJitAbi, NativeAbi.ofArgs, NativeAbi.scratchWellFormed,
    NativeAbi.outsWellFormed]
theorem v2CheckFileModeVWithJitAbi_wellFormed (rtLen : Nat) (nDecls jitFnAddr : UInt64) :
    (v2CheckFileModeVWithJitAbi rtLen nDecls jitFnAddr).wellFormed 2 = true := by
  simp [v2CheckFileModeVWithJitAbi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed]
theorem v2CheckFileModeVWithJitAbi_sig (rtLen : Nat) (nDecls jitFnAddr : UInt64) :
    nativeSig (v2CheckFileModeVWithJitAbi rtLen nDecls jitFnAddr).args.toList =
      [i64, i64, i64, i64, i64, i64] := rfl
theorem lk_sf_v2_check_single_file_std3_mem_roExports :
    "lk_sf_v2_check_single_file_std3" ∈ lkSfV2RoExports :=
  lkSfV2PublicSyms_sub_roExports _ (by decide)
theorem lk_sf_v2_check_file_mode_v_with_jit_mem_roExports :
    "lk_sf_v2_check_file_mode_v_with_jit" ∈ lkSfV2RoExports :=
  lkSfV2PublicSyms_sub_roExports _ (by decide)
theorem lk_sf_v2_check_single_file_std3_sig :
    lk_sf_v2_check_single_file_std3.name = "lk_sf_v2_check_single_file_std3" ∧
    lk_sf_v2_check_single_file_std3.as = [i64, i64, i64, i64, i64] ∧
    lk_sf_v2_check_single_file_std3.rs = [i64] := ⟨rfl, rfl, rfl⟩
theorem lk_sf_v2_check_file_mode_v_with_jit_sig :
    lk_sf_v2_check_file_mode_v_with_jit.name = "lk_sf_v2_check_file_mode_v_with_jit" ∧
    lk_sf_v2_check_file_mode_v_with_jit.as = [i64, i64, i64, i64, i64, i64] ∧
    lk_sf_v2_check_file_mode_v_with_jit.rs = [i32] := ⟨rfl, rfl, rfl⟩

theorem lk_sf_v2_check_single_file_std3_mem_adLayer :
    lk_sf_v2_check_single_file_std3 ∈ lkSfV2AdLayerMod.fns := by
  dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]; refine List.mem_append_right _ ?_
  dsimp only [lkSfV2EntrySrc_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem lk_sf_v2_check_file_mode_v_with_jit_mem_adLayer :
    lk_sf_v2_check_file_mode_v_with_jit ∈ lkSfV2AdLayerMod.fns := by
  dsimp only [lkSfV2AdLayerMod, lkSfV2AdLayer_fns]; refine List.mem_append_right _ ?_
  dsimp only [lkSfV2EntrySrc_fns]
  repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem

/-! ## 4. Canonical V2 Pass-1 / Pass-2 x86-64 Envs & `Amd64.Native.byteSemRoRel8M` Lifting -/

/-- Complete canonical Pass-1 x86-64 V2 environment (`0` `callInd` on `lk_sf_v2_accel_cb`). -/
@[expose] def lkSfV2X64CanonΓPlain (ro : RoState) : Env :=
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro)
    lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  foldFnEnv ro lkSfBotCodeSpec Γcb lkSfV2AccelCbMod.fns

/-- Canonical Pass-2 x86-64 Layer-3b Pre environment (`lkSfV2AdPre_fns`, `40` fns). -/
@[expose] def lkSfV2X64CanonΓPre (ro : RoState) : Env :=
  let Γ1b := foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2AdPre_fns

/-- Complete canonical Pass-2 x86-64 V2 environment (covering all `108` `lkSfV2AdLayerMod` fns,
including `lk_sf_v2_check_single_file_std3` and `lk_sf_v2_check_file_mode_v_with_jit`). -/
@[expose] def lkSfV2X64CanonΓ (ro : RoState) : Env :=
  foldFnEnv ro
    (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro)
    (lkSfV2X64CanonΓPre ro) lkSfV2AdPost_fns

end

private theorem v2X64_tcNames_perm :
    ∀ s, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  intro s; rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem v2X64_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem v2X64_tcBudget_nodup :
    (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  exact listNodup_nodup hS.1.2

private theorem v2X64_full6_nodup :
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
  have hTc := v2X64_tcNames_perm
  have hPostPre := List.nodup_append.mpr
    ⟨hpre, hpost, fun a ha b hb => dPrePost a ha b (List.mem_append_left _ hb)⟩
  have hNbRest := List.nodup_append.mpr ⟨hnb, hPostPre, fun a ha b hb => dNbAd a ha b
    ((List.mem_append.mp hb).elim (List.mem_append_left _)
      (fun h => List.mem_append_right _ (List.mem_append_left _ h)))⟩
  have hTcRest := List.nodup_append.mpr ⟨v2X64_tcBudget_nodup, hNbRest, fun a ha b hb =>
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

private theorem v2X64_adLayer_split_sub :
    (∀ s ∈ lkSfV2SyncMod.fns.map Fn.name, s ∈ lkSfV2AdPre_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2CbCoreMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ s ∈ lkSfV2AccelCbMod.fns.map Fn.name, s ∈ lkSfV2AdPost_fns.map Fn.name) ∧
    (lkSfV2SyncMod.fns.map Fn.name).Nodup ∧
    (lkSfV2CbCoreMod.fns.map Fn.name).Nodup ∧
    (lkSfV2AccelCbMod.fns.map Fn.name).Nodup ∧
    (∀ a ∈ lkSfV2CbCoreMod.fns.map Fn.name, ∀ b ∈ lkSfV2AccelCbMod.fns.map Fn.name, a ≠ b) := by
  have hPostNd : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
    have h := v2X64_full6_nodup; simp only [List.nodup_append] at h; exact h.2.1.2.1.2.1.2.1.2.1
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

private theorem lkSfV2X64CanonΓPlain_xFree (ro : RoState) :
    EnvXFree (lkSfV2X64CanonΓPlain ro) :=
  foldFnEnv_xFree ro lkSfBotCodeSpec _ lkSfV2AccelCbMod.fns

private theorem lkSfV2X64CanonΓ_xFree (ro : RoState) :
    EnvXFree (lkSfV2X64CanonΓ ro) :=
  foldFnEnv_xFree ro _ _ lkSfV2AdPost_fns

private theorem wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : CodeSpecLe Ψ₁ Ψ₂)
    {as rs : List Ty} {body : Func as rs} {xs : Tup Val as} {m : Mem 64} {P : Post rs} {E : XPost}
    (h : Func.wpRoInd ro Γ₁ Ψ₁ body xs m P (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ₂ Ψ₂ body xs m P E :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hΓ hΨ (fun _ _ hq => hq)
    (fun _ _ _ _ hf => False.elim hf) (body Val Cont xs) m h

private theorem lkSfV2AdCodeSpec_mono_env {Γplain Γ₁ Γ₂ : RoState → Env}
    {Ψjit : RoState → CodeSpecEnv} {ro : RoState} (hΓ : Env.le (Γ₁ ro) (Γ₂ ro)) :
    CodeSpecLe (lkSfV2AdCodeSpec Γplain Γ₁ Ψjit ro) (lkSfV2AdCodeSpec Γplain Γ₂ Ψjit ro) := by
  intro p as bs xs0 m0 Q0 X0 c
  rcases c with ⟨g, hg, ha, has, hbs, hg0⟩ | ⟨ha, has, hbs, hind⟩ | hacc |
    ⟨ha, has, hbs, hcv⟩ | hcb
  · exact Or.inl ⟨g, hg, ha, has, hbs, hΓ g.name g.as g.rs (has ▸ xs0) m0 (hbs ▸ Q0) X0 hg0⟩
  · exact Or.inr (Or.inl ⟨ha, has, hbs, hΓ _ _ _ (has ▸ xs0) m0 (hbs ▸ Q0) X0 hind⟩)
  · exact Or.inr (Or.inr (Or.inl hacc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ha, has, hbs, hΓ _ _ _ (has ▸ xs0) m0 (hbs ▸ Q0) X0 hcv⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcb)))

private theorem lkSfV2CbCoreCodeSpec_mono_coreVm {Γ₁ Γ₂ : RoState → Env} {ro : RoState}
    (hΓ : Env.le (Γ₁ ro) (Γ₂ ro)) :
    CodeSpecLe (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec Γ₁) ro)
      (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec Γ₂) ro) :=
  fun _ _ _ _ _ _ _ c =>
    c.elim Or.inl fun ⟨haddr, ha, hb, hcv⟩ => Or.inr ⟨haddr, ha, hb, hΓ _ _ _ _ _ _ _ hcv⟩

private theorem v2X64_canon_disj :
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
  have hnd := v2X64_full6_nodup; simp only [List.nodup_append] at hnd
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

private theorem lkSfV2X64Canon_plain_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64PlainSccCert.sem (lkSfV2X64CanonΓPlain ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro)
        (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓPlain ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓPlain ro) lkSfBotCodeSpec f.body xs m P E) := by
  have hnd := v2X64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, _, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2B, dNb, dPre', dPost'⟩ := v2X64_canon_disj
  have ⟨hSyncPre, hCbPost, hAccPost, hSyncNd, hCbNd, hAccNd, dCbAcc⟩ := v2X64_adLayer_split_sub
  let Γ2P := sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) ro
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2P lkSfV2NbHelperMod.fns
  let Γsync := foldFnEnv ro lkSfBotCodeSpec Γnb lkSfV2SyncMod.fns
  let Γcb := foldFnEnv ro (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    Γsync lkSfV2CbCoreMod.fns
  have hdom1 := v2X64_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 : EnvDomSub Γ2P (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
    v2X64_tcPlainNames_eq ▸ envDomSub_extendSem hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomSync := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec)
    (fns := lkSfV2SyncMod.fns) hdomNb
  have hdomCb := envDomSub_foldFn (ro := ro)
    (Ψ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    (fns := lkSfV2CbCoreMod.fns) hdomSync
  have hx1 := v2X64_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree (sfCanonΓ1bPlain lkSfRtLiveMod ro) := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2P := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxSync : EnvXFree Γsync := foldFnEnv_xFree _ _ _ _
  have hxCb : EnvXFree Γcb := foldFnEnv_xFree _ _ _ _
  have d2 : ∀ n ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      n ∉ lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name :=
    fun n hn => d2B n (v2X64_tcPlainNames_eq ▸ hn)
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
  have hle_cb_acc : Env.le Γcb (lkSfV2X64CanonΓPlain ro) :=
    foldFnEnv_le (ro := ro) (Ψ := lkSfBotCodeSpec) hxCb hdomCb hAccNd dAcc
  have hle_sync_fin : Env.le Γsync (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_cb_acc g a b x m P E (foldFnEnv_le hxSync hdomSync hCbNd dCb g a b x m P E h)
  have hle_nb_fin : Env.le Γnb (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_sync_fin g a b x m P E (foldFnEnv_le hxNb hdomNb hSyncNd dSync g a b x m P E h)
  have hle_2_fin : Env.le Γ2P (lkSfV2X64CanonΓPlain ro) := fun g a b x m P E h =>
    hle_nb_fin g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_fin : Env.le (sfCanonΓ1bPlain lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_2_fin g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_fin : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓPlain ro) :=
    fun g a b x m P E h => hle_1b_fin g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, lkSfV2X64CanonΓPlain ro s a b x m P E →
        Γ2P s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hm))))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h1
    have h3 := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' (List.mem_append_right _ hm))).mp h2
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h4'
    exact wpRoInd_lift hle_1_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (v2X64_sfCanonΓL1_wp ro f hf xs m P _
        ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h4'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E h => ?_⟩
    have h4' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h4'
    exact wpRoInd_lift hle_1b_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P _ h4')
  · intro f hf xs m P E h; have hfmP := List.mem_map_of_mem (f := Fn.name) hf
    have h4' := hTo2 (List.mem_append_left _ (v2X64_tcPlainNames_eq ▸ hfmP)) h
    dsimp only [Γ2P, sfCanonΓ2Plain, extendSemEnv] at h4'; rw [ite_eq_left hfmP] at h4'
    have hxm : EnvXMono (lkSfV2X64CanonΓPlain ro) :=
      fun _ _ _ _ _ _ _ _ _ h' => lkSfV2X64CanonΓPlain_xFree ro _ _ _ _ _ _ _ _ h'
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64PlainSccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (linkedCertSccTables_sem_mono lkSfV2TcX64PlainSccCert hle_1b_fin _ _ _ _ _ _ _ h4')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' (List.mem_append_right _ hm))).mp h1'
    have h3' := (foldFnEnv_eq_of_not_mem (fun h' => dSync _ h' hm)).mp h2'
    exact wpRoInd_lift hle_nb_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P _ h3')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2Sync_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have hm : f.name ∈ lkSfV2SyncMod.fns.map Fn.name ++ (lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
          (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name))) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dCb _ h' hm)).mp h1'
    exact wpRoInd_lift hle_sync_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hxNb hdomNb hSyncNd dSync f hf xs m P _ h2')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2CbCore_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓPlain] at h
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dAcc _ h' (List.mem_append_left _ hfm))).mp h
    exact wpRoInd_lift hle_cb_acc (lkSfV2CbCoreCodeSpec_mono_coreVm hle_1_fin)
      (foldFnEnv_wp hxSync hdomSync hCbNd dCb f hf xs m P _ h1')
  · intro f hf; exact ⟨lkSfV2AccelCb_fns_wf f hf, foldFnEnv_wp hxCb hdomCb hAccNd dAcc f hf⟩

private theorem lkSfV2X64Canon_pass2_stage_ok (ro : RoState) :
    (∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, ∀ xs m P E,
      lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      lkSfV2TcX64SccCert.sem (lkSfV2X64CanonΓ ro) f.name f.as f.rs xs m P E) ∧
    (∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧ ∀ xs m P E,
      lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro) lkSfBotCodeSpec f.body xs m P E) ∧
    (∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧ ∀ xs m P E, lkSfV2X64CanonΓ ro f.name f.as f.rs xs m P E →
      Func.wpRoInd ro (lkSfV2X64CanonΓ ro)
        (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ
          (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) f.body xs m P E) := by
  have hnd := v2X64_full6_nodup; simp only [List.nodup_append] at hnd
  obtain ⟨_, ⟨h1b, ⟨_, ⟨hnb, ⟨hpre, hpost, _⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have ⟨d1b, d2, dNb, dPre', dPost'⟩ := v2X64_canon_disj
  let Γ1b := foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) Γ1b
  let Γnb := foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) Γ2 lkSfV2NbHelperMod.fns
  have hdom1 := v2X64_sfCanonΓL1_dom ro
  have hdom1b := envDomSub_foldFn (ro := ro) (Ψ := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
    (fns := lkSfAccHookMod.fns) hdom1
  have hdom2 := envDomSub_extendSem (names := lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
    (sem := fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) hdom1b
  have hdomNb := envDomSub_foldFn (ro := ro) (Ψ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (fns := lkSfV2NbHelperMod.fns) hdom2
  have hdomPre := envDomSub_foldFn (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := lkSfV2AdPre_fns) hdomNb
  have hx1 := v2X64_sfCanonΓL1_xFree ro
  have hx1b : EnvXFree Γ1b := foldFnEnv_xFree _ _ _ _
  have hx2 : EnvXFree Γ2 := extendSemEnv_xFree _ _ _
  have hxNb : EnvXFree Γnb := foldFnEnv_xFree _ _ _ _
  have hxPre : EnvXFree (lkSfV2X64CanonΓPre ro) := foldFnEnv_xFree _ _ _ _
  have hle_pre_fin : Env.le (lkSfV2X64CanonΓPre ro) (lkSfV2X64CanonΓ ro) := foldFnEnv_le (ro := ro)
    (Ψ := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) hxPre hdomPre hpost dPost'
  have hle_nb_fin : Env.le Γnb (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_pre_fin g a b x m P E (foldFnEnv_le hxNb hdomNb hpre dPre' g a b x m P E h)
  have hle_2_fin : Env.le Γ2 (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_nb_fin g a b x m P E (foldFnEnv_le hx2 hdom2 hnb dNb g a b x m P E h)
  have hle_1b_fin : Env.le Γ1b (lkSfV2X64CanonΓ ro) := fun g a b x m P E h =>
    hle_2_fin g a b x m P E (extendSemEnv_le hx1b hdom1b d2 g a b x m P E h)
  have hle_1_fin : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfV2X64CanonΓ ro) :=
    fun g a b x m P E h => hle_1b_fin g a b x m P E (foldFnEnv_le hx1 hdom1 h1b d1b g a b x m P E h)
  have hTo2 : ∀ {s}, s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
      (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) →
      ∀ {a b x m P E}, lkSfV2X64CanonΓ ro s a b x m P E →
        Γ2 s a b x m P (fun _ _ _ _ => False) := by
    intro s hm a b x m P E h; dsimp only [lkSfV2X64CanonΓ, lkSfV2X64CanonΓPre] at h
    have h1 := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h'
      (List.mem_append_right _ (List.mem_append_right _ hm)))).mp h
    have h2 := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' (List.mem_append_right _ hm))).mp h1
    exact (foldFnEnv_eq_of_not_mem (fun h' => dNb _ h' hm)).mp h2
  have hSplit3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfRtLive_fns_wf f hf, fun xs m P E h => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_right _ hfm)) h
    dsimp only [Γ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_right _ hfm))] at h3'
    exact wpRoInd_lift hle_1_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (v2X64_sfCanonΓL1_wp ro f hf xs m P _
        ((foldFnEnv_eq_of_not_mem (fun hm => d1b f.name hm hfm)).mp h3'))
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfAccHook_fns_wf f hf, fun xs m P E h => ?_⟩
    have h3' := hTo2 (List.mem_append_right _ (List.mem_append_left _ hfm)) h
    dsimp only [Γ2, extendSemEnv] at h3'
    rw [ite_eq_right (fun hm => d2 f.name hm (List.mem_append_left _ hfm))] at h3'
    exact wpRoInd_lift hle_1b_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx1 hdom1 h1b d1b f hf xs m P _ h3')
  · intro f hf xs m P E h; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    have h3' := hTo2 (List.mem_append_left _ hfm) h
    dsimp only [Γ2, extendSemEnv] at h3'; rw [ite_eq_left hfm] at h3'
    have hxm : EnvXMono (lkSfV2X64CanonΓ ro) :=
      fun _ _ _ _ _ _ _ _ _ h' => lkSfV2X64CanonΓ_xFree ro _ _ _ _ _ _ _ _ h'
    exact linkedCertSccTables_sem_xMono lkSfV2TcX64SccCert hxm _ _ _ _ _ _ _ E
      (fun _ _ _ _ hf0 => False.elim hf0)
      (linkedCertSccTables_sem_mono lkSfV2TcX64SccCert hle_1b_fin _ _ _ _ _ _ _ h3')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2NbHelper_fns_wf f hf, fun xs m P E h => ?_⟩
    dsimp only [lkSfV2X64CanonΓ, lkSfV2X64CanonΓPre] at h
    have hm : f.name ∈ lkSfV2NbHelperMod.fns.map Fn.name ++
        (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ++
         (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name)) :=
      List.mem_append_left _ hfm
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h' (List.mem_append_right _ hm))).mp h
    have h2' := (foldFnEnv_eq_of_not_mem (fun h' => dPre' _ h' hm)).mp h1'
    exact wpRoInd_lift hle_nb_fin (fun _ _ _ _ _ _ _ h' => h')
      (foldFnEnv_wp hx2 hdom2 hnb dNb f hf xs m P _ h2')
  · intro f hf; have hfm := List.mem_map_of_mem (f := Fn.name) hf
    refine ⟨lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_left _ hf), fun xs m P E h => ?_⟩
    have h1' := (foldFnEnv_eq_of_not_mem (fun h' => dPost' _ h' (List.mem_append_left _ hfm))).mp h
    exact wpRoInd_lift hle_pre_fin (fun _ _ _ _ _ _ _ hf0 => False.elim hf0)
      (foldFnEnv_wp hxNb hdomNb hpre dPre' f hf xs m P _ h1')
  · intro f hf
    refine ⟨lkSfV2AdLayer_fns_wf f (hSplit3b ▸ List.mem_append_right _ hf), fun xs m P E h => ?_⟩
    have hwp := foldFnEnv_wp hxPre hdomPre hpost dPost' f hf xs m P E h
    exact wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h' => h')
      (lkSfV2AdCodeSpec_mono_env hle_pre_fin) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx)
      (f.body Val Cont xs) m hwp

attribute [local irreducible] lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ

public section

/-- Unconditional `bvSolveVerifiedBin` zero-slack 8B-aligned slab independence (`0` hypotheses). -/
theorem lkSfV2X64_bvSolve_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc :=
  bvSolve_universal_alignedSlabIndep b0 b1 workCap hwp

/-- Arch-free V2 WP specification predicate for `lk_sf_v2_check_single_file_std3` under `dom` and
`Q`, receiving ALREADY-extracted `.data.rel.ro` `lk_sf_native_bin_table` + baked-in `.rodata`
`mv_kissat` (`2018` B) from `rodataMemAt_extract_v2NativeBinTable_and_builtinMv`. -/
@[expose] def v2Std3ExtractedWpSpec (slabLen : Nat) (dom : NativeDom) (Q : NativePost) : Prop :=
  ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
    ∀ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (Rro : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr →
      ro.addr "lk_sf_native_bin_count" = some cntPtr →
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
      mv_kissat.length = 2018 →
      ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
            (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
            (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧ Q ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)

/-- Direct `Amd64.Native.byteSemRoRel8M` capstone lifting theorem (`nativeArenaDom`): wraps
`lkSfV2KissatX64_spec_byteSemRoRel8M_arena` + `rodataMemAt_extract_v2NativeBinTable_and_builtinMv`
+ `lkSfV2KissatX64Img_built` + `bvSolve_universal_alignedSlabIndep` + all `15` stage WPs. -/
theorem lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M
    {slabLen maxBytes : Nat} {Q : NativePost} (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hbodySpec : v2Std3ExtractedWpSpec slabLen (nativeArenaDom (v2Std3Abi slabLen) maxBytes) Q) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi slabLen) maxBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q := by
  have hmemFn :
      (⟨"lk_sf_v2_check_single_file_std3", nativeSig (v2Std3Abi slabLen).args.toList, [i64],
        lk_sf_v2_check_single_file_std3.body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns :=
    lk_sf_v2_check_single_file_std3_mem_adLayer
  let hP := lkSfV2X64Canon_plain_stage_ok; let h2 := lkSfV2X64Canon_pass2_stage_ok
  refine lkSfV2KissatX64_spec_byteSemRoRel8M_arena lkSfV2KissatX64Img lkSfV2KissatX64Img_built
    lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ
    (fun r g a b x m P X h => lkSfV2X64CanonΓPlain_xFree r g a b x m P X _ h)
    (fun r g a b x m P X h => lkSfV2X64CanonΓ_xFree r g a b x m P X _ h)
    (fun r _ _ => (hP r).1) (fun r _ _ => (hP r).2.1) (fun r _ _ => (hP r).2.2.1)
    (fun r _ _ => (hP r).2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.1)
    (fun r _ _ => (hP r).2.2.2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.2.2)
    (fun r _ _ => (h2 r).1) (fun r _ _ => (h2 r).2.1) (fun r _ _ => (h2 r).2.2.1)
    (fun r _ _ => (h2 r).2.2.2.1) (fun r _ _ => (h2 r).2.2.2.2.1)
    (fun r _ _ => (h2 r).2.2.2.2.2)
    lkSfV2X64_bvSolve_alignedSlabIndep hmax lk_sf_v2_check_single_file_std3_mem_roExports
    lk_sf_v2_check_single_file_std3.body hmemFn (v2Std3Abi_scratchWellFormed slabLen)
    fun ro hconf hAddrs ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj => ?_
  obtain ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, Rro, hTbl, hCnt, hFn, hMv, hMvLen, hLen, hRo⟩ :=
    rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
  exact hbodySpec ro hconf hAddrs tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro
    hTbl hCnt hFn hMv hMvLen hLen hRo ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj

/-- Direct `Returns → Q` operational corollary of `lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M`. -/
theorem lkSfV2KissatX64_v2Std3_returns_sound
    {slabLen maxBytes : Nat} {Q : NativePost} (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hbodySpec : v2Std3ExtractedWpSpec slabLen (nativeArenaDom (v2Std3Abi slabLen) maxBytes) Q)
    {ins : NativeInputs} {obs : NativeObs}
    (hdom : nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true)
    (hret : lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs) : Q ins obs :=
  RoCodeImage.post_of_returns
    (lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M hmax hbodySpec) hdom hret

/-- Custom-domain `Amd64.Native.byteSemRoRel8M` capstone lifting theorem (`dom` + `Returns → Q`):
wraps `lkSfV2KissatX64_spec_byteSemRoRel8M` directly for any policy-restricted `dom`. -/
theorem lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom
    {slabLen : Nat} {dom : NativeDom} {Q : NativePost}
    (hdomArena : ∀ ins, dom ins = true →
      nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true)
    (hbodySpec : v2Std3ExtractedWpSpec slabLen dom Q) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M dom
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, dom ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) := by
  have hmemFn :
      (⟨"lk_sf_v2_check_single_file_std3", nativeSig (v2Std3Abi slabLen).args.toList, [i64],
        lk_sf_v2_check_single_file_std3.body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns :=
    lk_sf_v2_check_single_file_std3_mem_adLayer
  have hspec : lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M dom
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q := by
    let hP := lkSfV2X64Canon_plain_stage_ok; let h2 := lkSfV2X64Canon_pass2_stage_ok
    refine lkSfV2KissatX64_spec_byteSemRoRel8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
      lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ
      (fun r g a b x m P X h => lkSfV2X64CanonΓPlain_xFree r g a b x m P X _ h)
      (fun r g a b x m P X h => lkSfV2X64CanonΓ_xFree r g a b x m P X _ h)
      (fun r _ _ => (hP r).1) (fun r _ _ => (hP r).2.1) (fun r _ _ => (hP r).2.2.1)
      (fun r _ _ => (hP r).2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.1)
      (fun r _ _ => (hP r).2.2.2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.2.2)
      (fun r _ _ => (h2 r).1) (fun r _ _ => (h2 r).2.1) (fun r _ _ => (h2 r).2.2.1)
      (fun r _ _ => (h2 r).2.2.2.1) (fun r _ _ => (h2 r).2.2.2.2.1)
      (fun r _ _ => (h2 r).2.2.2.2.2)
      lkSfV2X64_bvSolve_alignedSlabIndep lk_sf_v2_check_single_file_std3_mem_roExports
      lk_sf_v2_check_single_file_std3.body hmemFn (v2Std3Abi_scratchWellFormed slabLen) hdomArena
      fun ro hconf hAddrs ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj => ?_
    obtain ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, Rro, hTbl, hCnt, hFn, hMv, hMvLen, hLen, hRo⟩ :=
      rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
    exact hbodySpec ro hconf hAddrs tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro
      hTbl hCnt hFn hMv hMvLen hLen hRo ins hdom inBufs scrBufs hin hscr hnwi hnws m hm hdisj
  exact ⟨hspec, fun _ _ hdom hret => RoCodeImage.post_of_returns hspec hdom hret⟩

/-- Direct `8 MiB` `x64Target.FnSpecGen` realization for `[i32]`
`lk_sf_v2_check_file_mode_v_with_jit` on `lkSfV2KissatX64Img` (`0` stage-WP hypotheses!). -/
theorem lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 :=
  let hP := lkSfV2X64Canon_plain_stage_ok; let h2 := lkSfV2X64Canon_pass2_stage_ok
  lkSfV2KissatX64_fnSpecGen_8M lkSfV2KissatX64Img lkSfV2KissatX64Img_built
    lkSfV2X64CanonΓPlain lkSfV2X64CanonΓ (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain)
    (fun r g a b x m P X h => lkSfV2X64CanonΓPlain_xFree r g a b x m P X _ h)
    (fun r g a b x m P X h => lkSfV2X64CanonΓ_xFree r g a b x m P X _ h)
    (fun r _ _ => (hP r).1) (fun r _ _ => (hP r).2.1) (fun r _ _ => (hP r).2.2.1)
    (fun r _ _ => (hP r).2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.1)
    (fun r _ _ => (hP r).2.2.2.2.2.1) (fun r _ _ => (hP r).2.2.2.2.2.2)
    (fun r _ _ => (h2 r).1) (fun r _ _ => (h2 r).2.1) (fun r _ _ => (h2 r).2.2.1)
    (fun r _ _ => (h2 r).2.2.2.1) (fun r _ _ => (h2 r).2.2.2.2.1)
    (fun r _ _ => (h2 r).2.2.2.2.2)
    lkSfV2X64_bvSolve_alignedSlabIndep
    (fun _ _ _ hca hcv => lkSf_csMv_of_singleton hca
      (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega)))
    (f := lk_sf_v2_check_file_mode_v_with_jit) lk_sf_v2_check_file_mode_v_with_jit_mem_adLayer
    baseAddr halign hfit

end

#assert_std3 lkSfV2X64CanonDeps
#assert_std3 lkSfV2X64PlainCanonDeps
#assert_std3 lkSfV2X64CanonΨ1b
#assert_std3 lkSfV2X64CanonΓ2
#assert_std3 lkSfV2X64CanonΓSync
#assert_std3 lkSfV2X64CanonΓAd
#assert_std3 lkSfV2X64AdCode
#assert_std3 lkSfV2X64CanonΨ1b_mono
#assert_std3 lkSfV2X64CanonΨ1b_has_accel_cb
#assert_std3 lkSfV2X64CanonΨ1b_nonvacuous_null
#assert_std3 lkSfV2X64_lkTcFullRecEnv_le_sfV2CanonΓ2
#assert_std3 lkSfV2X64_canonΓSync_has_v2_helpers
#assert_std3 lkSfV2X64_all4_ad_in_sfV2AdCode_M0_fl128
#assert_std3 lkSfV2X64_ad_check_cic_sound_M0_fl128
#assert_std3 lkSfV2X64_ad_ensure_sort_cic_sound_M0_fl128
#assert_std3 lkSfV2X64_ad_is_prop_cic_sound_M0_fl128
#assert_std3 lkSfV2X64_ad_is_def_eq_cic_sound_M0_fl128
#assert_std3 lkSfV2X64_accel_all4_ad_master_sound_M0_fl128
#assert_std3 lkSfV2X64IndCanonΓ
#assert_std3 lkSfV2X64_indCanonΓ_has_tc_all7_m0_fl128
#assert_std3 lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages
#assert_std3 v2Std3Abi
#assert_std3 v2Std3Abi_scratchWellFormed
#assert_std3 v2Std3Abi_wellFormed
#assert_std3 v2Std3Abi_sig
#assert_std3 v2CheckFileModeVWithJitAbi
#assert_std3 v2CheckFileModeVWithJitAbi_scratchWellFormed
#assert_std3 v2CheckFileModeVWithJitAbi_wellFormed
#assert_std3 v2CheckFileModeVWithJitAbi_sig
#assert_std3 lk_sf_v2_check_single_file_std3_mem_roExports
#assert_std3 lk_sf_v2_check_file_mode_v_with_jit_mem_roExports
#assert_std3 lk_sf_v2_check_single_file_std3_sig
#assert_std3 lk_sf_v2_check_file_mode_v_with_jit_sig
#assert_std3 lk_sf_v2_check_single_file_std3_mem_adLayer
#assert_std3 lk_sf_v2_check_file_mode_v_with_jit_mem_adLayer
#assert_std3 lkSfV2X64CanonΓPlain
#assert_std3 lkSfV2X64CanonΓPre
#assert_std3 lkSfV2X64CanonΓ
#assert_std3 lkSfV2X64_bvSolve_alignedSlabIndep
#assert_std3 v2Std3ExtractedWpSpec
#assert_std3 lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_v2Std3_returns_sound
#assert_std3 lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom
#assert_std3 lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M

end LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
