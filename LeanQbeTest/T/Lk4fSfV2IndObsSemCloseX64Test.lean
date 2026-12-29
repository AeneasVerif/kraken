/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 Inductive Semantic Discharge on `lkSfV2KissatX64Img`
(`Lk4fSfV2IndObsSemCloseX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test
(`0` `public import`s), `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**,
and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial:
`isTrue = false`, `isFalse = false`) on `lkSfV2IndObsSemCloseX64_zero_hyp_witness`!

Directly instantiates ALL arch-free inductive semantic discharges from
`UnivV2IndObsSemCloseTdOk` / `UnivV2IndObsSemCloseTc` / `UnivV2IndObsSemCloseTop` on the
**REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary
`lkSfV2KissatX64Img`** (`lkSfV2TcX64BudgetApi` / `lkSfV2TcX64SccCert` &
`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`, `Amd64.Native.byteSemRoRel8M`):

1. **`lkSfV2KissatX64_indSemClose_adAddIndLeaf_of_reduced`**:
   directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad :=
   lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre (lkSfCoreVmCodeSpec
   lkSfV2X64CanonΓPlain) ro` of `lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` from
   `v2IndSemS3Reduced` (eliminating ALL `6/6` `v2ObsWireS3TdOkProps`, `.sort`
   `lk_v2_ind_tc_ensure_sort`, `hNonEasy`, `hFieldBr`, `hSync`, `hMkLoc`, `hLctxPar`, `hCoh`,
   `hProjNoOcc`, `hNonLit`, `hCanonHooks`, `hParAl`, `hTyEquiv`, `hF8`, and `hDummy`!).
2. **`lkSfV2KissatX64_indSemClose_byteSemRoRel8M_dom`**:
   lifts any body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom` directly onto
   `lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M` + `Returns →
   lkSfV2SingleFileStd3DeclContainsPost`!
3. **`lkSfV2IndObsSemCloseX64_zero_hyp_witness`** (`raw & whnf isForall = false`):
   compile-time `MetaM`-verified **ZERO-hypothesis** concrete witness certifying on real compiled
   X64 `lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert` + `lkSfV2KissatX64Img`:
   - `6/6` `v2ObsWireS3TdOkProps` on concrete `v2IndSemTdCicOk` for BOTH monomorphic `Nat : Type`
     AND polymorphic `List.{u} : Type u → Type u`,
   - Real compiled X64 `lk_v2_ind_tc_ensure_sort` (Conjunct 10 on `.sort` for `Nat`),
     `lk_v2_ind_tc_whnf` (`v2ObsIsPiSort` for `Nat`), AND `lk_v2_ind_tc_infer` (`.fvar` field
     for polymorphic `List.{u}`) (`0` semantic TC hypotheses!),
   - Concrete `[idProp, idPropThm, Nat]` decoding, domain membership, constructive
     `SfBytesSoundDeclContainsCastB8`, AND real X64 `lkSfV2X64IndCanonΓ` stage realization!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2IndObsSemCloseX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open TypeChecker.Spec
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2 SingleFile.KissatWitness SingleFile.NativeBinWp
open SingleFile.NativeBinMulti (bvSolveVerifiedBin)
open SingleFile.FullWpCanon SingleFile.FullWpL1Env SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp
open SingleFile.UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData lkKernelFreshName)
open SingleFile.UnivArenaSnapWpBase (EnvPostMono linkedCertSccTables_sem_postMono
  foldFnEnv_postMono extendSemEnv_postMono)
open SingleFile.UnivDeclStepTotalSafeWitnessBase (witRt)
open SingleFile.UnivAddDeclOwned (SfEnvLiveCore)
open SingleFile.UnivAddDeclIndWpBase (LkInductNoHookShadow)
open SingleFile.UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivTcWhnfDeepWpBase (rcSupp)
open SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open SingleFile.UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open SingleFile.UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open SingleFile.UnivV2SimpleIndSoundTop SingleFile.UnivV2SimpleIndExtractTop
open SingleFile.UnivV2SimpleIndSafeState (v2HeapInv v2BagOfOptPtr)
open SingleFile.UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit)
open SingleFile.UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost)
open SingleFile.UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open SingleFile.UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open SingleFile.UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv
  lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom)
open SingleFile.UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvXMono v2ObsEnvAll
  v2Obs_envXFree_to_xMono V2IndObsHookGuard v2ObsIsPiSort v2ObsLctxNoDup
  sfV2IndCanonPreEnv sfCanonΓ1bPlain_postMono)
open SingleFile.UnivV2IndObsDischargeL1 (v2Obs_singleVd)
open SingleFile.UnivV2IndObsStage13SemTc (v2Obs_tcCastMeta_stage3_of_gEnvIndState)
open SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_okInd1_nonempty v2Obs_noStructProj)
open SingleFile.UnivV2IndObsStage13SemTop (v2ObsIndStage1Sem)
open SingleFile.UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt v2ObsTcCachesReady)
open SingleFile.UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open SingleFile.UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open SingleFile.UnivV2IndObsWireBase (v2ObsEnvNoLet v2ObsExprNoLit v2ObsLctxAllCdeclNoLet)
open SingleFile.UnivV2IndObsWirePos (v2ObsWireLctxOk v2ObsWireS3CacheReady v2ObsWireS3TdOkProps)
open SingleFile.UnivV2IndObsDriverWit
open SingleFile.UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf)
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains (SfBytesSoundDeclContainsCastB8
  lkSfV2SingleFileStd3DeclContainsPost)
open SingleFile.UnivV2GrandFusionAll (gf_linkedCertSccTables_sem_all)
open SingleFile.UnivV2All5Tc4FuseWalk
open SingleFile.UnivV2IndObsSemCloseTdOk
open SingleFile.UnivV2IndObsSemCloseTc
open SingleFile.UnivV2IndObsSemCloseTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2IndObsSemCloseX64Test"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfV2TcX64BudgetMod lkSfV2TcX64PlainBudgetMod

/-! ## 1. Compact X64 `Sf5StageCanonDeps`, `v2ObsEnvAll`, & `lkSfV2AdCodeSpec` Bridge -/

private theorem scx_foldFnEnv_mono {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hΨ : ∀ p a b xs m Q X, Ψ₁ p a b xs m Q X → Ψ₂ p a b xs m Q X)
    (hΓ : Env.le Γ₁ Γ₂) (fs : List Fn) :
    Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs) := by
  induction fs generalizing Γ₁ Γ₂ with
  | nil => intro g a b xs m Q X h; dsimp only [foldFnEnv] at h ⊢; exact hΓ g a b xs m Q _ h
  | cons f fs ih =>
    refine ih fun g a b xs m Q X h => ?_
    dsimp only [extendFnEnv] at h ⊢
    by_cases hnm : g = f.name
    · rw [ite_eq_left hnm] at h ⊢
      obtain ⟨ha, hb, hwp⟩ := h
      exact ⟨ha, hb, wpRoInd_conseq (RoState.CodeExtends.refl ro) hΓ hΨ
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ _ hwp⟩
    · rw [ite_eq_right hnm] at h ⊢; exact hΓ g a b xs m Q _ h

private theorem scx_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hnd := listNodup_nodup hS.2
  have hFnEq : ∀ {a b : Fn}, a ∈ lkSfTcEngineSccMod.fns → b ∈ lkSfTcEngineSccMod.fns →
      a.name = b.name → a = b := by
    intro a b ha hb hnm
    have go : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup →
        ∀ {x y : Fn}, x ∈ fs → y ∈ fs → x.name = y.name → x = y := by
      intro fs; induction fs with
      | nil => intro _ _ _ hx; cases hx
      | cons z zs ih =>
        intro hn x y hx hy hxy
        rw [List.map_cons, List.nodup_cons] at hn
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact False.elim (hn.1 (hxy ▸ List.mem_map_of_mem hy'))
        · exact False.elim (hn.1 (hxy.symm ▸ List.mem_map_of_mem hx'))
        · exact ih hn.2 hx' hy' hxy
    exact go hnd ha hb hnm
  intro f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact hFnEq (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem scx_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := by
  intro f hf
  have h1 := scx_tcScc_sub_budgetMod f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq] at h1
  rwa [lkSfV2TcX64PlainBudgetMod_fns_scc_eq]

private theorem scx_canonDeps_mv :
    Sf5StageCanonDeps lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
      lkSfV2TcX64BudgetMod.toModule (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀)
      (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) where
  hL1Wf := lkSfV2X64CanonDeps.hL1Wf
  hL2PlainNames := lkSfV2X64CanonDeps.hL2Names
  hL2Names := lkSfV2X64CanonDeps.hL2Names
  hAllNodup := lkSfV2X64CanonDeps.hAllNodup
  hSemPlainMono := lkSfV2X64CanonDeps.hSemMono
  hSemPlainXMono := lkSfV2X64CanonDeps.hSemXMono
  hSemMono := lkSfV2X64CanonDeps.hSemMono
  hSemXMono := lkSfV2X64CanonDeps.hSemXMono

private theorem scx_tcEngine_disj_extSigs :
    ∀ f ∈ lkSfTcEngine_fns, f.sig ∉ lkSfV2TcX64ExtSigs := by
  have hc : lkSfTcEngine_fns.all (fun f => !lkSfV2TcX64ExtSigs.contains f.sig) = true := by
    t_kernel_rfl
  intro f hf hm
  have h1 := List.all_eq_true.mp hc f hf
  rw [Bool.not_eq_true', List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem scx_tcSccCert_all (ro : RoState) :
    (v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvPostMono (lkSfV2TcX64SccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) ∧
    (v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvAll (lkSfV2TcX64SccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hNd : (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name).Nodup := by
    rw [congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq]
    exact listNodup_nodup hS.1.2
  have hWf : ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, f.Wf := fun f hf =>
    lkSfTcEngine_fns_wf f (mem_of_mem_sccOrder_flatten (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ hf))
  have hDisj : ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, f.sig ∉ lkSfV2TcX64ExtSigs := fun f hf =>
    scx_tcEngine_disj_extSigs f
      (mem_of_mem_sccOrder_flatten (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ hf))
  have hX1b : v2ObsEnvXMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)
  have hM1b : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    sfCanonΓ1bPlain_postMono lkSfRtLiveMod ro
  refine ⟨fun _ g a b xs m Q1 Q2 X hImp h =>
      linkedCertSccTables_sem_postMono lkSfV2TcX64SccCert
        (fun g' a' b' x' m' P Q E hI h0 => hM1b g' a' b' x' m' P Q E hI h0)
        g a b xs m Q1 Q2 X hImp h,
    fun hA => (gf_linkedCertSccTables_sem_all lkSfV2TcX64SccCert hWf hNd hDisj hM1b hX1b
      (fun h => hA h)).2.2⟩

private theorem scx_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h0 => False.elim h0)

private theorem scx_adCodeSpec_mono (ro : RoState) :
    CodeSpecMono (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) := by
  have hL1Pm : EnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) :=
    scx_sfCanonΓL1_postMono lkSfRtLiveMod ro
  have hPlainPm : EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
    have h1b : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) := by
      unfold sfCanonΓ1bPlain
      exact foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns hL1Pm
    have h2 : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
      unfold sfCanonΓ2Plain
      exact extendSemEnv_postMono _ h1b (linkedCertSccTables_sem_postMono _ h1b)
    have hNb := foldFnEnv_postMono ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      lkSfV2NbHelperMod.fns h2
    have hSync := foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2SyncMod.fns hNb
    have hCb := foldFnEnv_postMono ro
      (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
      lkSfV2CbCoreMod.fns hSync
    exact foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2AccelCbMod.fns hCb
  have hPrePm : EnvPostMono (lkSfV2X64CanonΓPre ro) := by
    have h1b := foldFnEnv_postMono ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
      lkSfAccHookMod.fns hL1Pm
    have h2 := extendSemEnv_postMono (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name) h1b
      (linkedCertSccTables_sem_postMono lkSfV2TcX64SccCert h1b)
    have hNb := foldFnEnv_postMono ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      lkSfV2NbHelperMod.fns h2
    exact foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2AdPre_fns hNb
  intro p a b xs m Q1 Q2 h hImp
  rcases h with ⟨g, hg, hca, rfl, rfl, h1⟩ | ⟨hca, rfl, rfl, h2⟩ | ⟨hca, rfl, rfl, h3⟩ |
      ⟨hca, rfl, rfl, h4⟩ | h5
  · exact Or.inl ⟨g, hg, hca, rfl, rfl, hPrePm _ _ _ _ m _ _ _ hImp h1⟩
  · exact Or.inr (Or.inl ⟨hca, rfl, rfl, hPrePm _ _ _ _ m _ _ _ hImp h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl, hPlainPm _ _ _ _ m _ _ _ hImp h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hca, rfl, rfl, hPrePm _ _ _ _ m _ _ _ hImp h4⟩)))
  · rcases h5 with ⟨bin, hmem, rfl, rfl, haddr, hsp⟩ | ⟨rfl, rfl, hca, hvm⟩
    · rcases hsp with ⟨b0, b1, wc, hwp, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hm, hk⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bin, hmem, rfl, rfl, haddr,
        b0, b1, wc, hwp, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hm,
        fun m' hm' => hImp _ _ (hk m' hm')⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hca,
        hPlainPm _ _ _ _ m _ _ _ hImp hvm⟩))))

attribute [local irreducible] lkSfV2X64CanonΓPlain

private theorem scx_nb_disj_l12 :
    ∀ nm ∈ lkSfV2NbHelperMod.fns.map Fn.name,
      nm ∉ lkSfRtLiveMod.fns.map Fn.name ∧ nm ∉ lkSfAccHookMod.fns.map Fn.name ∧
      nm ∉ lkSfTcEngine_fns.map Fn.name := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, _, dTcRest⟩, d1bRest⟩, d1Rest⟩ := hnd
  intro nm hnm
  dsimp only [lkSfRtLiveMod, lkSfAccHookMod, lkSfV2NbHelperMod] at hnm ⊢
  refine ⟨fun h1 => d1Rest nm h1 nm (by simp [hnm]) rfl,
    fun h1b => d1bRest nm h1b nm (by simp [hnm]) rfl,
    fun h2 => dTcRest nm h2 nm (by simp [hnm]) rfl⟩

private theorem scx_adPre_split :
    lkSfV2AdPre_fns = lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
  dsimp only [lkSfV2AdPre_fns]; simp only [List.append_assoc]

private theorem scx_addInd_not_in_guardAdCb :
    "lk_sf_v2_ad_add_inductive" ∉ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns).map Fn.name := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSp : lkSfV2AdLayer_fns =
      lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  rw [hSp] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, dIndRest⟩, _⟩, _⟩, _⟩, _⟩ := hnd
  have hInEntry :
      (lkSfV2IndEntrySrc_fns.map Fn.name).contains "lk_sf_v2_ad_add_inductive" = true := by
    t_kernel_rfl
  have hIn : "lk_sf_v2_ad_add_inductive" ∈ lkSfV2SimpleInd_fns.map Fn.name := by
    dsimp only [lkSfV2SimpleInd_fns]
    simp only [List.map_append, List.mem_append]
    exact Or.inr (List.contains_iff_mem.mp hInEntry)
  intro hBad
  simp only [List.map_append, List.mem_append] at hBad
  exact dIndRest _ hIn _ (by rcases hBad with h | h <;> simp [h]) rfl

attribute [local irreducible] lkSfV2SimpleInd_fns lkSfV2GuardSrc_fns lkSfV2AdCbSrc_fns
  lkSfV2NbHelperMod lkSfAccHookMod lkSfRtLiveMod

private theorem scx_indCanon_le_adCodeSpec (ro : RoState) {pAI : BitVec 64}
    (hAddr : ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI) :
    ∀ xs mx Px Xx,
      sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun G => lkSfV2TcX64SccCert.sem G) ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
        (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro pAI
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx := by
  intro xs mx Px Xx h
  refine Or.inr (Or.inl ⟨hAddr, rfl, rfl, ?_⟩)
  have h1bLe : Env.le (sfCanonΓ1bPlain lkSfRtLiveMod ro)
      (foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
        (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
    unfold sfCanonΓ1bPlain
    exact scx_foldFnEnv_mono (fun _ _ _ _ _ _ _ h0 => False.elim h0)
      (fun _ _ _ _ _ _ _ h0 => h0) lkSfAccHookMod.fns
  have h2Le : Env.le
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun G => lkSfV2TcX64SccCert.sem G) ro)
      (extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
        (fun G => lkSfV2TcX64SccCert.sem G)
        (foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
          (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)) := by
    intro g a b ys m Q X0 h0
    unfold sfCanonΓ2Plain at h0; dsimp only [extendSemEnv] at h0 ⊢
    by_cases hm : g ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name
    · rw [ite_eq_left hm] at h0 ⊢
      exact linkedCertSccTables_sem_mono lkSfV2TcX64SccCert h1bLe g a b ys m Q _ h0
    · rw [ite_eq_right hm] at h0 ⊢
      exact h1bLe g a b ys m Q _ h0
  have h2LeNb : Env.le
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun G => lkSfV2TcX64SccCert.sem G) ro)
      (foldFnEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        (extendSemEnv (lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name)
          (fun G => lkSfV2TcX64SccCert.sem G)
          (foldFnEnv ro (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro)
            (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
        lkSfV2NbHelperMod.fns) := by
    intro g a b ys m Q X0 h0
    have hNotIn : g ∉ lkSfV2NbHelperMod.fns.map Fn.name := fun hg => by
      obtain ⟨hn1, hn1b, hn2⟩ := scx_nb_disj_l12 g hg
      have h0' := h0; unfold sfCanonΓ2Plain at h0'; dsimp only [extendSemEnv] at h0'
      by_cases hm : g ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name
      · rw [congrArg (List.map Fn.name) lkSfV2TcX64BudgetMod_fns_scc_eq] at hm
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
        exact hn2 (List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf))
      · rw [ite_eq_right hm] at h0'
        have hD1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
          unfold sfCanonΓL1
          simpa only [List.append_nil] using
            envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns)
              envDomSub_bot
        have hD1b : EnvDomSub (sfCanonΓ1bPlain lkSfRtLiveMod ro)
            (lkSfAccHookMod.fns.map Fn.name ++ lkSfRtLiveMod.fns.map Fn.name) := by
          unfold sfCanonΓ1bPlain
          exact envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfAccHookMod.fns) hD1
        rcases List.mem_append.mp (hD1b g a b ys m Q _ h0') with hL | hR
        · exact hn1b hL
        · exact hn1 hR
    rw [foldFnEnv_eq_of_not_mem hNotIn]
    exact extendSemEnv_xFree _ _ _ g a b ys m Q _ X0 (h2Le g a b ys m Q _ h0)
  unfold lkSfV2X64CanonΓPre
  rw [scx_adPre_split, foldFnEnv_append ro lkSfBotCodeSpec (foldFnEnv_xFree _ _ _ _)]
  rw [foldFnEnv_eq_of_not_mem scx_addInd_not_in_guardAdCb]
  dsimp only [sfV2IndCanonΓ, SingleFile.UnivV2SimpleIndSoundBase.sfV2SimpleIndEnv] at h
  have hLeInd := scx_foldFnEnv_mono (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
    (fun _ _ _ _ _ _ _ h0 => False.elim h0) h2LeNb lkSfV2SimpleInd_fns
  have hRes := hLeInd "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs mx Px _ h
  exact hRes

/-! ## 2. Headline X64 Inductive Leaf Discharge & `byteSemRoRel8M` All-5 Coupling -/

/-- **Headline 1 — Direct X64 Discharge of `v2IndObsAdAddIndLeaf` on Real `1,345`-Fn
`lkSfV2KissatX64Img` (`lkSfV2KissatX64_indSemClose_adAddIndLeaf_of_reduced`):**
directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad := lkSfV2AdCodeSpec
lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro` of
`lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` directly on real compiled X64
`lkSfV2TcX64BudgetApi` / `lkSfV2TcX64SccCert` from `v2IndSemS3Reduced` (eliminating ALL `6/6`
`v2ObsWireS3TdOkProps`, `.sort` `lk_v2_ind_tc_ensure_sort`, `hNonEasy`, `hFieldBr`, `hSync`,
`hMkLoc`, `hLctxPar`, `hCoh`, `hProjNoOcc`, `hNonLit`, `hCanonHooks`, `hParAl`, `hTyEquiv`,
`hF8`, and `hDummy`!). -/
theorem lkSfV2KissatX64_indSemClose_adAddIndLeaf_of_reduced
    (ro : RoState)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hAIAddr : ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop),
      (∃ np', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      v2ObsExprNoLet lkIt.type = true ∧ v2IndSemNotLitName lkIt.name = true ∧
      LkInductNoHookShadow [lkIt] ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (lps' = [] ∧ ¬ resLvl.IsZero) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 okInd)
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1Sem : v2ObsIndStage1Sem lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
      (fun G => lkSfV2TcX64SccCert.sem G) ro rt budSub env lkenv lps np tys isU)
    (hS3Red : v2IndSemS3Reduced lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
      (fun G => lkSfV2TcX64SccCert.sem G) ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hPreInd : v2AdAddInductiveSpec
      (sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
        (fun G => lkSfV2TcX64SccCert.sem G) ro)
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
          ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False)) :
    let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 := by
  let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have ⟨hSemM, hSemA⟩ := scx_tcSccCert_all ro
  exact v2IndSem_adAddIndLeaf_of_reduced scx_canonDeps_mv lkSfV2TcX64BudgetApi
    scx_tcScc_sub_budgetMod ro Ψ_ad (scx_adCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) lkSfV2X64CanonDeps.hL1Wf hSemM hSemA
    (scx_indCanon_le_adCodeSpec ro hAIAddr) S hConst hFresh hNoStruct hMpzB hIndGuard hMeta
    hTdNg hS1Sem hS3Red hPreInd

/-- **Headline 2 — X64 `byteSemRoRel8M` All-5-Decl-Kinds Bridge
(`lkSfV2KissatX64_indSemClose_byteSemRoRel8M_dom`):**
lifts ANY body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes`
directly onto the real compiled `1,345`-fn `lkSfV2KissatX64Img` under
`Amd64.Native.byteSemRoRel8M` (`Spec` AND `Returns → lkSfV2SingleFileStd3DeclContainsPost`),
paired with `lkSfV2KissatX64_indSemClose_adAddIndLeaf_of_reduced`! -/
theorem lkSfV2KissatX64_indSemClose_byteSemRoRel8M_dom
    {slabLen : Nat}
    (hbodySpec : v2Std3ExtractedWpSpec slabLen
      (lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes)
      lkSfV2SingleFileStd3DeclContainsPost) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen)
      lkSfV2SingleFileStd3DeclContainsPost ∧
    (∀ ins obs, lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs →
      lkSfV2SingleFileStd3DeclContainsPost ins obs) :=
  lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom
    (fun _ h => by
      have h1 := (lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom
        (lkSfV2SingleFileStd3NoMDataAll5FusedDom_props h).1).1
      simp only [SingleFile.UnivV2DriverWpTop.lkSfV2SingleFileStd3Dom, Bool.and_eq_true] at h1
      exact h1.1.1) hbodySpec

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Concrete
IndObsSemClose X64 Master Witness (`lkSfV2IndObsSemCloseX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on the REAL compiled `1,345`-fn `670 KB` `8 MiB`-stack
Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`:
1. `6/6` `v2ObsWireS3TdOkProps` on concrete `v2IndSemTdCicOk` for BOTH monomorphic `Nat : Type`
   AND polymorphic `List.{u} : Type u → Type u`;
2. Real compiled X64 `lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert` discharges of
   `lk_v2_ind_tc_ensure_sort` (Conjunct 10 on `.sort` for `Nat`), `lk_v2_ind_tc_whnf`
   (`v2ObsIsPiSort` for `Nat`), AND `lk_v2_ind_tc_infer` (`.fvar` field for polymorphic
   `List.{u}`) (`0` semantic TC hypotheses!);
3. Concrete `[idProp, idPropThm, Nat]` decoding, domain membership, constructive
   `SfBytesSoundDeclContainsCastB8`, AND real X64 `lkSfV2X64IndCanonΓ` stage realization! -/
theorem lkSfV2IndObsSemCloseX64_zero_hyp_witness :
    let Γx64 := sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty
    let vItNat0 : VInductType := ⟨lkNameToVName v2ObsNatLkIt.name, [], []⟩
    let vdNat0 : VInductDecl := v2Obs_singleVd 0 [] vItNat0 (.succ .zero) true false
    let envNatInd := vdNat0.addIndTypes Spec.VEnv.empty
    let budNatInd := addIndTypesBudget VBudget.empty vdNat0 (v2Obs_okInd1 [])
    let lkenvNatTmp := ({} : LkEnv).setConst
      (.axInfo ⟨⟨v2ObsNatLkIt.name, [], v2ObsNatLkIt.type⟩, false⟩)
    let tdNatOk := v2IndSemTdCicOk (fun k => k ≤ 8) budNatInd envNatInd lkenvNatTmp []
      (v2Obs_okInd1 [])
    let uNm := lkStrName1 "u"
    let vItList0 : VInductType := ⟨lkNameToVName v2IndSemListLkIt.name, [], []⟩
    let vdList0 : VInductDecl :=
      v2Obs_singleVd 1 [.sort (.succ (.param 0))] vItList0 (.succ (.param 0)) true false
    let envListInd := vdList0.addIndTypes Spec.VEnv.empty
    let budListInd := addIndTypesBudget VBudget.empty vdList0 (v2Obs_okInd1 [uNm])
    let lkenvListTmp := ({} : LkEnv).setConst
      (.axInfo ⟨⟨v2IndSemListLkIt.name, [uNm], v2IndSemListLkIt.type⟩, false⟩)
    let tdListOk := v2IndSemTdCicOk (fun k => k ≤ 8) budListInd envListInd lkenvListTmp [uNm]
      (v2Obs_okInd1 [uNm])
    -- 1. `6/6` `v2ObsWireS3TdOkProps` on BOTH `Nat` and polymorphic `List.{u}`:
    v2ObsWireS3TdOkProps witRt 0#64 tdNatOk ∧
    v2ObsWireS3TdOkProps witRt 0#64 tdListOk ∧
    -- 2. Real X64 compiled `lk_v2_ind_tc_ensure_sort` (`.sort` fast-path) on `Nat`:
    (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32} {H : LkHeapMap}
        {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {uE : LkLevel} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H envRaw ed lctxN td →
      LiveExprIn H dty (.sort uE) →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
      TrExprS envNatInd lkenvNatTmp [] Δ (.sort uE) dtyV →
      (∀ us, us.length = 0 → v2Obs_okInd1 [] us →
        let v := fun i => us.getD i 0
        HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
          Δ.toVCtx xV dtyV ∧
        ∃ w, w.eval v ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
            Δ.toVCtx dtyV (.sort w)) →
      v2Call1 Γx64 "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
        (fun se m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            td'.ngPfx = td.ngPfx ∧
            ∃ (uE' : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE') ∧ lkLevelToVLevel [] uE' = some uF ∧ uF.WF 0 ∧
              ∀ us, us.length = 0 → v2Obs_okInd1 [] us →
                let v := fun i => us.getD i 0
                uF.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) budNatInd envNatInd (fun _ _ _ _ _ _ => False) 0 v
                  Δ.toVCtx xV (.sort uF))) m) ∧
    -- 3. Real X64 compiled `lk_v2_ind_tc_whnf` (`v2ObsIsPiSort`) on `Nat`:
    (∀ {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
        {pfxNm : LkName} {ngIdx : BitVec 64} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln te H ext ed td lctxN rest F m →
      v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H envRaw ed lctxN td →
      LiveExprIn H e eE → v2ObsIsPiSort eE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      v2Call1 Γx64 "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
        (fun r m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsWireS3CacheReady tdNatOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
          td'.ngPfx = td.ngPfx ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE)) m) ∧
    -- 4. Real X64 compiled `lk_v2_ind_tc_infer` (`.fvar`) on polymorphic `List.{u}`:
    (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
        {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {rest : Bag}
        {Δ : VLCtx} {fid : LkName} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st witRt 0#64 envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      v2ObsLctxAllCdeclNoLet H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk (fun k => k ≤ 8) budListInd envListInd lkenvListTmp [uNm]
        (v2Obs_okInd1 [uNm]) H lctxN lh Δ →
      (∀ entry ∈ Δ.entries, ∃ f A, entry = (some f, .vlam A)) →
      v2ObsTcCachesReady H envRaw ed lctxN td →
      LiveExprIn H e (.fvar fid) →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      TrExprS envListInd lkenvListTmp [uNm] Δ (.fvar fid) eV →
      v2Call1 Γx64 "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
        (fun r m' => ∃ tmpErr' H' ext' td',
          v2IndTcPost st witRt 0#64 envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsTcCachesReady H' envRaw ed lctxN td' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
              TrExprS envListInd lkenvListTmp [uNm] Δ rE rV ∧
              ∀ us, us.length = 1 → v2Obs_okInd1 [uNm] us →
                let v := fun i => us.getD i 0
                HasTypeCastB (fun k => k ≤ 8) budListInd envListInd (fun _ _ _ _ _ _ => False)
                  1 v Δ.toVCtx eV rV ∧
                ∃ u, u.eval v ≤ 8 ∧
                  HasTypeCastB (fun k => k ≤ 8) budListInd envListInd (fun _ _ _ _ _ _ => False)
                    1 v Δ.toVCtx rV (.sort u))) m) ∧
    -- 5. Concrete `[idProp, idPropThm, Nat]` soundness & real X64 `lkSfV2X64IndCanonΓ` realization:
    (sfDecodeFilePure v2All5BothNatLksfBytes =
        some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl] ∧
      lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
        #[v2All5BothNatLksfBytes] = true ∧
      SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes ∧
      (lkSfV2X64IndCanonΓ RoState.empty).Has "lk_sf_v2_ad_add_inductive"
        (v2AdAddInductiveSpec (sfV2IndPreEnv RoState.empty sfBotCodeSpec
          (sfV2IndL1L2Base RoState.empty)))) := by
  have hB128 := lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128)
  have hNatNeQ : lkNameToVName v2ObsNatLkIt.name ≠ vNameQuot := by
    intro h; injection h with _ h2
    rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2
    revert h2; decide
  have hNatNeQM : lkNameToVName v2ObsNatLkIt.name ≠ vNameQuotMk := by
    intro h; injection h with h1 _; cases h1
  have hNat1Ok : v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) []
      v2ObsNatLkIt [] [] (.succ .zero) (v2Obs_okInd1 []) :=
    ⟨v2Obs_okInd1_nonempty [], trivial, rfl, rfl, ⟨hNatNeQ, hNatNeQM⟩,
      fun _ _ _ => ⟨by simp [VLevel.eval], .nil, .nil⟩⟩
  have hMetaNat := v2Obs_tcCastMeta_stage3_of_gEnvIndState (lkenv := ({} : LkEnv)) (lps := [])
    (lkIt := v2ObsNatLkIt) (params := []) (indices := []) (resLvl := .succ .zero)
    (okInd := v2Obs_okInd1 []) (isKB := false) (hasLEB := true)
    (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
    (fun _ _ hd => False.elim hd) (fun _ _ => rfl) hNat1Ok
  have hListCl : (v2Obs_singleVd 1 [.sort (.succ (.param 0))]
      ⟨lkNameToVName v2IndSemListLkIt.name, [], []⟩ (.succ (.param 0)) true false).addIndTypes
      Spec.VEnv.empty |>.Closed := by
    refine ⟨fun nm c hc => ?_, fun df hd => by
      simp [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw,
        Spec.VEnv.empty] at hd⟩
    simp only [VInductDecl.addIndTypes, v2Obs_singleVd, Spec.VEnv.addConstRaw,
      Spec.VEnv.empty, List.foldl] at hc
    split at hc
    · cases hc; simp [VInductDecl.indTypeExpr, VExpr.foralls, VExpr.WF, VExpr.LevelWF,
        VExpr.ClosedN, VLevel.WF]
    · cases hc
  exact ⟨v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _,
    v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _,
    fun hPre hRdy hLive hReach hTr hTyAll =>
      v2IndSem_tcEnsureSort_sort_of_canon lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        scx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64 (fun _ _ _ _ _ _ _ h => h) hB128
        hMetaNat (v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _) hPre hRdy hLive hReach hTr hTyAll,
    fun hPre hRdy he hPiS heR =>
      v2IndSem_tcWhnf_piSort_cacheReady_of_canon lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        scx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64 (fun _ _ _ _ _ _ _ h => h) hB128
        (v2IndSem_s3TdOkProps witRt 0#64 _ _ _ _ _ _) hPre hRdy he hPiS heR,
    fun hPre hAllCd hNoDup hLctxOk hNamed hRdy he heR hTr =>
      v2IndSem_tcInfer_fvar_of_canon lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        scx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64 (fun _ _ _ _ _ _ _ h => h) hB128
        hListCl hPre hAllCd hNoDup hLctxOk hNamed hRdy he heR hTr,
    ⟨v2All5BothNat_decode, v2All5BothNat_dom, v2All5BothNat_sound_constructive,
     (lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages RoState.empty).1⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2IndObsSemCloseX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2IndObsSemCloseX64_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in lkSfV2IndObsSemCloseX64_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "Lk4fSfV2IndObsSemCloseX64Test OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 lkSfV2KissatX64_indSemClose_adAddIndLeaf_of_reduced
#assert_std3 lkSfV2KissatX64_indSemClose_byteSemRoRel8M_dom
#assert_std3 lkSfV2IndObsSemCloseX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2IndObsSemCloseX64Test
