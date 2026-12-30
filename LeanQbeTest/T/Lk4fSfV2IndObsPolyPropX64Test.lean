/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop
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
# X64 Phase-4 Polymorphic + `Prop` Direct-Engine Inductive Closure on `lkSfV2KissatX64Img`
(`Lk4fSfV2IndObsPolyPropX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test
(`0` `public import`s), `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**,
and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial:
`isTrue = false`, `isFalse = false`) on `lkSfV2IndObsPolyPropX64_zero_hyp_witness`!

Directly instantiates the unrestricted polymorphic + `Prop` 6-stage direct-engine Inductive closure
from `UnivV2IndObsPolyProp{Meta,Stage3,Top}` on the **REAL compiled `1,345`-function, `670 KB`,
`8 MiB`-stack Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`** (`lkSfV2TcX64BudgetApi` /
`lkSfV2TcX64SccCert` & `lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`,
`Amd64.Native.byteSemRoRel8M`):

1. **`lkSfV2KissatX64_indPolyProp_adAddIndLeaf_of_reduced`**:
   directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad` of
   `lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` for **ALL non-hook-shadowing
   universe-polymorphic (`lps' ≠ []`), impredicative `Prop`-level (`resLvl.IsZero`), and indexed
   inductives** (including `Nat`, `True`, `And`, `List.{u}`, `Option.{u}`, `PUnit.{u}`, `MyEq.{u}`)
   — plus nullary canonical hook `False` — from `v2IndSemS1CheckOnly` + `v2IndSemS3Stage3Only`
   (**ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`,
   ZERO `sfTcCompiledExtEnv`!**). Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`) are
   covered through `v2IndSem_stage3_checkOk_polyProp`, pending relaxing
   `V2IndObsStage3Callees.hCanonHooks` in `UnivV2IndObsStage3Walk.lean`.
2. **`lkSfV2KissatX64_indPolyProp_byteSemRoRel8M_dom`**:
   lifts any body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom` directly onto
   `lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M` + `Returns →
   lkSfV2SingleFileStd3DeclContainsPost`!
3. **`lkSfV2IndObsPolyPropX64_zero_hyp_witness`** (`raw & whnf isForall = false`):
   compile-time `MetaM`-verified **ZERO-hypothesis** concrete witness certifying on real compiled
   X64 `lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert` + `lkSfV2KissatX64Img`:
   - `0`-TC-hyp compiled X64 Stage-1 (`lk_v2_ind_check_type`) on `Nat : Type`, `False : Prop`,
     `True : Prop`, AND polymorphic `PUnit.{u} : Sort u`,
   - Unrestricted 6-stage poly+Prop X64 extraction (`v2IndSem_ad_add_inductive_extract_polyProp`)
     on `Nat`, literal `False : Prop`, `True : Prop`, polymorphic `PUnit.{u}` (all 4 with `0`
     Stage-1 TC hyps!), impredicative binary `And : Prop → Prop → Prop`, polymorphic recursive
     `List.{u} : Type u → Type u`, polymorphic non-recursive `Option.{u} : Type u → Type u`,
     AND indexed polymorphic K-like `Prop` `MyEq.{u} : ∀ (α : Sort u), α → α → Prop`
     (`params = 2`, `indices = 1`),
   - Literal canonical-hook polymorphic indexed K-like `Prop` `Eq.{u}` (`v2IndSem_tyEquiv_poly`,
     `v2IndSem_ctorParamAlign_of_eqv`, `v2IndSem_stage3_checkOk_polyProp`),
   - Real X64 `lkSfV2X64IndCanonΓ` realization + concrete `[idProp, idPropThm, Nat]` soundness!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2IndObsPolyPropX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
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
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open SingleFile.UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open SingleFile.UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open SingleFile.UnivV2SimpleIndSoundTop SingleFile.UnivV2SimpleIndExtractTop
open SingleFile.UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom_implies_std3Dom)
open SingleFile.UnivV2IndObsBase (v2ObsEnvPostMono v2ObsEnvXMono v2ObsEnvAll
  v2Obs_envXFree_to_xMono V2IndObsHookGuard v2ObsIsPiSort
  sfV2IndCanonPreEnv sfCanonΓ1bPlain_postMono)
open SingleFile.UnivV2IndObsStage1 (v2Stage1CheckOkCastB)
open SingleFile.UnivV2IndObsStage3Base (v2Stage3CheckOkCastB V2IndObsCanonHooksOk
  v2Obs_canonHooksOk_of_noShadow v2Obs_lkLevelsToVLevels_params)
open SingleFile.UnivV2IndObsStage3TeleBase (V2IndObsCtorParamAlign)
open SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_okInd1_pos v2Obs_noStructProj)
open SingleFile.UnivV2IndObsFieldBridgeBase (v2ObsNatLkIt)
open SingleFile.UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open SingleFile.UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open SingleFile.UnivV2IndObsWireBase (V2IndObsWireEntryInv V2IndObsWireSt0 V2IndObsWireSt1
  V2IndObsWireSt3 v2ObsEnvNoLet v2ObsExprNoLit)
open SingleFile.UnivV2IndObsDriverWit
open SingleFile.UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf)
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains (SfBytesSoundDeclContainsCastB8
  lkSfV2SingleFileStd3DeclContainsPost)
open SingleFile.UnivV2GrandFusionAll (gf_linkedCertSccTables_sem_all)
open SingleFile.UnivV2All5Tc4FuseWalk
open SingleFile.UnivV2IndObsSemCloseTdOk
open SingleFile.UnivV2IndObsSemCloseTop
open SingleFile.UnivV2IndObsS1CloseBase
open SingleFile.UnivV2IndObsS1CloseSortCheck
open SingleFile.UnivV2IndObsS1CloseTop
open SingleFile.UnivV2IndObsPolyPropMeta
open SingleFile.UnivV2IndObsPolyPropStage3
open SingleFile.UnivV2IndObsPolyPropTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2IndObsPolyPropX64Test"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfV2TcX64BudgetMod lkSfV2TcX64PlainBudgetMod

/-! ## 1. Compact X64 `Sf5StageCanonDeps`, `v2ObsEnvAll`, & `lkSfV2AdCodeSpec` Bridge -/

private theorem ppx_foldFnEnv_mono {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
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

private theorem ppx_tcScc_sub_budgetMod :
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

private theorem ppx_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := by
  intro f hf
  have h1 := ppx_tcScc_sub_budgetMod f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq] at h1
  rwa [lkSfV2TcX64PlainBudgetMod_fns_scc_eq]

private theorem ppx_canonDeps_mv :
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

private theorem ppx_tcEngine_disj_extSigs :
    ∀ f ∈ lkSfTcEngine_fns, f.sig ∉ lkSfV2TcX64ExtSigs := by
  have hc : lkSfTcEngine_fns.all (fun f => !lkSfV2TcX64ExtSigs.contains f.sig) = true := by
    t_kernel_rfl
  intro f hf hm
  have h1 := List.all_eq_true.mp hc f hf
  rw [Bool.not_eq_true', List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem ppx_tcSccCert_all (ro : RoState) :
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
    ppx_tcEngine_disj_extSigs f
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

private theorem ppx_plainTcSccCert_all (ro : RoState) :
    (v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvPostMono (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) ∧
    (v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod ro) →
      v2ObsEnvAll (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro))) := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hNd : (lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name).Nodup := by
    rw [congrArg (List.map Fn.name) lkSfV2TcX64PlainBudgetMod_fns_scc_eq]
    exact listNodup_nodup hS.1.2
  have hWf : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, f.Wf := fun f hf =>
    lkSfTcEngine_fns_wf f
      (mem_of_mem_sccOrder_flatten (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))
  have hDisj : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, f.sig ∉ lkSfV2TcX64ExtSigs :=
    fun f hf => ppx_tcEngine_disj_extSigs f
      (mem_of_mem_sccOrder_flatten (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ hf))
  have hX1b : v2ObsEnvXMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)
  have hM1b : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    sfCanonΓ1bPlain_postMono lkSfRtLiveMod ro
  refine ⟨fun _ g a b xs m Q1 Q2 X hImp h =>
      linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert
        (fun g' a' b' x' m' P Q E hI h0 => hM1b g' a' b' x' m' P Q E hI h0)
        g a b xs m Q1 Q2 X hImp h,
    fun hA => (gf_linkedCertSccTables_sem_all lkSfV2TcX64PlainSccCert hWf hNd hDisj hM1b hX1b
      (fun h => hA h)).2.2⟩

private theorem ppx_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h0 => False.elim h0)

private theorem ppx_adCodeSpec_mono (ro : RoState) :
    CodeSpecMono (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) := by
  have hL1Pm : EnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) :=
    ppx_sfCanonΓL1_postMono lkSfRtLiveMod ro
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

private theorem ppx_nb_disj_l12 :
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

private theorem ppx_adPre_split :
    lkSfV2AdPre_fns = lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
  dsimp only [lkSfV2AdPre_fns]; simp only [List.append_assoc]

private theorem ppx_addInd_not_in_guardAdCb :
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

private theorem ppx_indCanon_le_adCodeSpec (ro : RoState) {pAI : BitVec 64}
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
    exact ppx_foldFnEnv_mono (fun _ _ _ _ _ _ _ h0 => False.elim h0)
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
    · rw [ite_eq_right hm] at h0 ⊢; exact h1bLe g a b ys m Q _ h0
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
      obtain ⟨hn1, hn1b, hn2⟩ := ppx_nb_disj_l12 g hg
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
  rw [ppx_adPre_split, foldFnEnv_append ro lkSfBotCodeSpec (foldFnEnv_xFree _ _ _ _)]
  rw [foldFnEnv_eq_of_not_mem ppx_addInd_not_in_guardAdCb]
  dsimp only [sfV2IndCanonΓ, SingleFile.UnivV2SimpleIndSoundBase.sfV2SimpleIndEnv] at h
  have hLeInd := ppx_foldFnEnv_mono (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
    (fun _ _ _ _ _ _ _ h0 => False.elim h0) h2LeNb lkSfV2SimpleInd_fns
  exact hLeInd "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs mx Px _ h

/-! ## 2. Headline X64 Poly+Prop Inductive Leaf Discharge & `byteSemRoRel8M` Coupling -/

/-- **Headline 1 — Unrestricted Poly+Prop X64 Discharge of `v2IndObsAdAddIndLeaf` on Real `1,345`-Fn
`lkSfV2KissatX64Img` (`lkSfV2KissatX64_indPolyProp_adAddIndLeaf_of_reduced`):**
directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad` of
`lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` for **ALL non-hook-shadowing
universe-polymorphic (`lps' ≠ []`), impredicative `Prop`-level (`resLvl.IsZero`), and indexed
inductives** (including `Nat`, `True`, `And`, `List.{u}`, `Option.{u}`, `PUnit.{u}`, `MyEq.{u}`)
— plus nullary canonical hook `False` — from `v2IndSemS1CheckOnly` + `v2IndSemS3Stage3Only`
(**ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`, ZERO
`sfTcCompiledExtEnv`!**). Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`) are covered
through `v2IndSem_stage3_checkOk_polyProp`, pending relaxing `V2IndObsStage3Callees.hCanonHooks`
in `UnivV2IndObsStage3Walk.lean`. -/
theorem lkSfV2KissatX64_indPolyProp_adAddIndLeaf_of_reduced
    (ro : RoState)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hAIAddr : ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv) (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧ v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1 : v2IndSemS1CheckOnly lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
      (fun G => lkSfV2TcX64SccCert.sem G) ro rt 0#64 budSub env lkenv (.inductDecl lps np tys isU))
    (hS3 : v2IndSemS3Stage3Only lkSfRtLiveMod lkSfV2TcX64BudgetMod.toModule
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
  have ⟨hSemM, hSemA⟩ := ppx_tcSccCert_all ro
  exact v2IndSem_adAddIndLeaf_polyProp ppx_canonDeps_mv lkSfV2TcX64BudgetApi
    ppx_tcScc_sub_budgetMod ro Ψ_ad (ppx_adCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) lkSfV2X64CanonDeps.hL1Wf hSemM hSemA
    (ppx_indCanon_le_adCodeSpec ro hAIAddr) S hConst hNoStruct hMpzB hIndGuard hMeta
    hTdNg hS1 hS3 hPreInd

/-- **Headline 2 — X64 `byteSemRoRel8M` All-5-Decl-Kinds Poly+Prop Bridge
(`lkSfV2KissatX64_indPolyProp_byteSemRoRel8M_dom`):**
lifts ANY body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes`
directly onto the real compiled `1,345`-fn `lkSfV2KissatX64Img` under
`Amd64.Native.byteSemRoRel8M` (`Spec` AND `Returns → lkSfV2SingleFileStd3DeclContainsPost`),
paired with `lkSfV2KissatX64_indPolyProp_adAddIndLeaf_of_reduced`! -/
theorem lkSfV2KissatX64_indPolyProp_byteSemRoRel8M_dom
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

/-! ## 3. Private Multi-Regime Helper Lemmas for the `0`-Hyp X64 Master Witness -/

private theorem ppx_tr_sort_inv {lps : List LkName} {uE : LkLevel} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.sort uE)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params = [] ∧ indices = [] ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | cons _ _ => rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr; cases hTr
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_nil] at hTr
    cases hTr with
    | sort h1 =>
      rw [hu] at h1; injection h1 with hEq
      exact ⟨(List.append_eq_nil_iff.mp hpi).1, (List.append_eq_nil_iff.mp hpi).2, hEq.symm⟩

private theorem ppx_tr_pi1_inv {lps : List LkName} {un : LkName} {dE : LkExpr} {uE : LkLevel}
    {bi : LkBinderInfo} {uV : VLevel} {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.forallE un dE (.sort uE) bi)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 1 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons x xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB =>
      cases xs with
      | cons _ _ => simp only [List.foldr_cons] at hB; cases hB
      | nil =>
        simp only [List.foldr_nil] at hB
        cases hB with
        | sort h1 =>
          rw [hu] at h1; injection h1 with hEq
          have hLen : (params ++ indices).length = 1 := by rw [hpi]; rfl
          rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem ppx_tr_pi2_inv {lps : List LkName} {un1 un2 : LkName} {d1 d2 : LkExpr}
    {uE : LkLevel} {bi1 bi2 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.sort uE) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 2 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons x xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons y ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | cons _ _ => simp only [List.foldr_cons] at hB2; cases hB2
          | nil =>
            simp only [List.foldr_nil] at hB2
            cases hB2 with
            | sort h1 =>
              rw [hu] at h1; injection h1 with hEq
              have hLen : (params ++ indices).length = 2 := by rw [hpi]; rfl
              rw [List.length_append] at hLen; exact ⟨by omega, hEq.symm⟩

private theorem ppx_tr_pi3_inv {lps : List LkName} {un1 un2 un3 : LkName} {d1 d2 d3 : LkExpr}
    {uE : LkLevel} {bi1 bi2 bi3 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.forallE un3 d3 (.sort uE) bi3) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | nil => simp only [List.foldr_nil] at hB2; cases hB2
          | cons _ zs =>
            simp only [List.foldr_cons] at hB2
            cases hB2 with
            | forallE _ hB3 =>
              cases zs with
              | cons _ _ => simp only [List.foldr_cons] at hB3; cases hB3
              | nil =>
                simp only [List.foldr_nil] at hB3
                cases hB3 with
                | sort h1 => rw [hu] at h1; injection h1 with hEq; exact hEq.symm

private theorem ppx_noSh (lkIt : LkInductiveType)
    (h : decide (∀ nm ∈ SingleFile.UnivAddDeclIndWpBase.lkStdHookNames,
      nm ∉ SingleFile.UnivAddDeclIndWpBase.lkInductDeclaredNames [lkIt]) = true) :
    LkInductNoHookShadow [lkIt] := by
  unfold LkInductNoHookShadow; exact of_decide_eq_true h

private theorem ppx_false_not_hooks :
    let ds := ({ uvars := 0, params := []
               , types := [{ name := lkNameToVName v2PolyPropFalseLkIt.name, indices := []
                           , ctors := [] }]
               , level := .zero, largeElim := true, isK := false } : VInductDecl).allDeclaredNames
    vNameEq ∉ ds ∧ vNameIff ∉ ds ∧ vNameNonempty ∉ ds :=
  ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl),
   of_decide_eq_true (by t_kernel_rfl)⟩

private theorem ppx_leadEqv_and :
    v2IndSemLeadForallDomsEqv 1 v2PolyPropAndLkIt.type
      (v2PolyPropAndLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 2 v2PolyPropAndLkIt.type
      (v2PolyPropAndLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropAndLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppx_leadEqv_list :
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2IndSemListLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppx_leadEqv_option :
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropOptionLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppx_leadEqv_myEq :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropMyEqLkIt.type
      (v2PolyPropMyEqLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropMyEqLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppx_leadEqv_eq :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropEqLkIt.type
      (v2PolyPropEqLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropEqLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppx_eq_stage1CheckOk :
    v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv)
      [lkStrName1 "u"] v2PolyPropEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero
      (v2Obs_okInd1 [lkStrName1 "u"]) := by
  refine ⟨⟨[1], rfl, rfl⟩, trivial, rfl, rfl,
    ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl)⟩,
    fun us _ hok => ?_⟩
  have hus : us = [1] := hok; subst hus
  refine ⟨by simp [VLevel.eval], ?_, ?_⟩
  · refine .cons (u := .succ (.param 0)) (by simp [VLevel.eval])
      (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by simp [VLevel.eval])) ?_
    exact .cons (u := .param 0) (by simp [VLevel.eval])
      (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty) (env := Spec.VEnv.empty)
        (U := 1) (v := fun i => ([1] : List Nat).getD i 0) (Γ := [.sort (.param 0)])
        (i := 0) (A := .sort (.param 0)) .zero) .nil
  · exact .cons (u := .param 0) (by simp [VLevel.eval])
      (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty) (env := Spec.VEnv.empty)
        (U := 1) (v := fun i => ([1] : List Nat).getD i 0) (Γ := [.bvar 0, .sort (.param 0)])
        (i := 1) (A := .sort (.param 0)) (.succ .zero)) .nil

/-! ## 4. Compile-Time `MetaM`-Verified `0`-Hyp X64 Master Witness -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Concrete
Poly+Prop X64 Master Witness (`lkSfV2IndObsPolyPropX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!) on the REAL compiled `1,345`-fn `670 KB` `8 MiB`-stack
Kissat-enabled x86-64 binary `lkSfV2KissatX64Img` across **ALL Lean 4 inductive regimes**:
1. `0`-TC-hyp full compiled X64 Stage-1 (`lk_v2_ind_check_type`) on `Nat`, `False`, `True`, AND
   polymorphic `PUnit.{u}`;
2. Full 6-stage poly+Prop X64 extraction (`v2IndSem_ad_add_inductive_extract_polyProp`) with `0`
   Stage-1 TC hyps on `Nat`, literal `False : Prop`, `True : Prop`, AND polymorphic `PUnit.{u}`;
3. Full 6-stage poly+Prop X64 extraction on `And : Prop → Prop → Prop`, polymorphic recursive
   `List.{u} : Type u → Type u`, polymorphic non-recursive `Option.{u} : Type u → Type u`, AND
   indexed polymorphic K-like `Prop` `MyEq.{u} : ∀ (α : Sort u), α → α → Prop` (`params = 2`,
   `indices = 1`);
4. Literal canonical-hook polymorphic indexed K-like `Prop` `Eq.{u}`: `v2IndSem_tyEquiv_poly`,
   `v2IndSem_ctorParamAlign_of_eqv`, AND `v2IndSem_stage3_checkOk_polyProp`;
5. Concrete `[idProp, idPropThm, Nat]` soundness & real X64 `lkSfV2X64IndCanonΓ` realization! -/
theorem lkSfV2IndObsPolyPropX64_zero_hyp_witness :
    let Γx64 := sfV2IndCanonPreEnv lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty
    let Γind := sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty
    let uNm := lkStrName1 "u"
    let s1ZeroHyp := fun (lps : List LkName) (lkIt : LkInductiveType) =>
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        V2IndObsWireSt0 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt m0 →
        Γx64 "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        Γx64 "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False)
    let extract6Body := fun (declV : LkDecl) (tcCtx envRaw decl outErr : BitVec 64)
        (m : Mem 64) (Q : Post [i32]) (X : XPost) =>
      v2IndSemS3Stage3Only lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty witRt 0#64
        VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
      V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
        declV m →
      v2AdAddInductiveSpec Γx64 (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m Q
        (fun _ _ _ _ => False) →
      Γind "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
        (fun r m' => Q r m' ∧ (r.1 = 0#32 →
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
            (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
              vd.uvars = lps.length ∧
              ∀ it ∈ tys, ∃ vit ∈ vd.types,
                vit.name = lkNameToVName it.name ∧
                ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name))) X
    let extract6ZeroS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost},
        extract6Body declV tcCtx envRaw decl outErr m Q X
    let extract6WithS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost},
        v2IndSemS1CheckOnly lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty witRt 0#64
          VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
        extract6Body declV tcCtx envRaw decl outErr m Q X
    -- 1. 100% `0`-TC-hyp compiled X64 Stage-1 on `Nat`, `False`, `True`, `PUnit.{u}`:
    (s1ZeroHyp [] v2ObsNatLkIt ∧ s1ZeroHyp [] v2PolyPropFalseLkIt ∧
      s1ZeroHyp [] v2PolyPropTrueLkIt ∧ s1ZeroHyp [uNm] v2PolyPropPUnitLkIt) ∧
    -- 2. Full 6-stage poly+Prop X64 extraction with `0` Stage-1 TC hyps:
    (extract6ZeroS1 (.inductDecl [] 0 [v2ObsNatLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)) ∧
    -- 3. Full 6-stage poly+Prop X64 extraction on `And`, `List.{u}`, `Option.{u}`, & `MyEq.{u}`:
    (extract6WithS1 (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
      extract6WithS1 (.inductDecl [uNm] 1 [v2IndSemListLkIt] false) ∧
      extract6WithS1 (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
      extract6WithS1 (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false)) ∧
    -- 4. Literal canonical-hook polymorphic indexed K-like `Prop` `Eq.{u}`:
    ((∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = 1 → ls2.length = 1 →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → v2Obs_okInd1 [uNm] (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty U' v' []
            ((VExpr.foralls ([.sort (.param 0), .bvar 0] ++ [.bvar 1]) (.sort .zero)).instL ls1)
            ((VExpr.foralls ([.sort (.param 0), .bvar 0] ++ [.bvar 1]) (.sort .zero)).instL ls2)
            (.sort u)) ∧
      V2IndObsCtorParamAlign Spec.VEnv.empty ({} : LkEnv) [uNm] v2PolyPropEqLkIt
        [.sort (.param 0), .bvar 0] [.bvar 1] .zero true true ∧
      (∀ {st : BitVec 64} {vCtors : List VInductCtor} {isRecB isImpredB hasProjsB hasEtaB
          isNotZeroB : Bool} {m3 : Mem 64},
        v2Stage3CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) ({} : LkEnv) [uNm] v2PolyPropEqLkIt
          [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors (v2Obs_okInd1 [uNm])
          isRecB isImpredB true hasProjsB true →
        V2IndObsWireSt3 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st [uNm] v2PolyPropEqLkIt
          [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors (v2Obs_okInd1 [uNm])
          isRecB isImpredB true hasProjsB hasEtaB true isNotZeroB m3 →
        ∃ vCtors' : List VInductCtor,
          v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) [uNm]
            v2PolyPropEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors'
            (v2Obs_okInd1 [uNm]) isRecB isImpredB true hasProjsB true ∧
          V2IndObsWireSt3 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st [uNm] v2PolyPropEqLkIt
            [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors' (v2Obs_okInd1 [uNm])
            isRecB isImpredB true hasProjsB hasEtaB true isNotZeroB m3)) ∧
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
  have ⟨hSemM, hSemA⟩ := ppx_plainTcSccCert_all RoState.empty
  have hS0 := gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hConst0 : DefEqsConstInvB VBudget.empty Spec.VEnv.empty := fun _ _ hd => False.elim hd
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNoSt0 : v2Obs_noStructProj ({} : LkEnv) := fun _ _ h => by simp [LkEnv.find?] at h
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) := trEnvCastB_empty rfl (fun _ _ h => h)
  let uNm := lkStrName1 "u"
  have hNdU : [uNm].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  have hS1Nat := v2IndSem_s1CheckOnly_sort_of_canon lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi ppx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64
    (fun _ _ _ _ _ _ _ h => h) hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2ObsNatLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.succ .zero, .succ .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1False := v2IndSem_s1CheckOnly_sort_of_canon lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi ppx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64
    (fun _ _ _ _ _ _ _ h => h) hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropFalseLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1True := v2IndSem_s1CheckOnly_sort_of_canon lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi ppx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64
    (fun _ _ _ _ _ _ _ h => h) hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropTrueLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1PUnit := v2IndSem_s1CheckOnly_sort_of_canon lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi ppx_tcScc_sub_plainBudgetMod RoState.empty witRt 0#64
    (fun _ _ _ _ _ _ _ h => h) hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.param uNm, .param 0, rfl, by
      simp [lkLevelToVLevel, lkLookupParamIdx, uNm], fun us _ hok => by
        have hus : us = [1] := hok; subst hus; simp [VLevel.eval]⟩
  have hSelfConst : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
      (resLvl : VLevel) (okInd : List Nat → Prop) (isKB hasLEB : Bool)
      (us : List Nat) (hus : us.length = lps.length) (hok : okInd us) (hNd : lps.Nodup),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vd0 okInd)
        (vd0.addIndTypes Spec.VEnv.empty) lps (fun i => us.getD i 0)
        (.const lkIt.name (lps.map LkLevel.param)) := by
    intro lps lkIt params indices resLvl okInd isKB hasLEB us hus hok hNd vIt0 vd0 us' hus' _
    have hPar := v2Obs_lkLevelsToVLevels_params hNd
    rw [hPar] at hus'; injection hus' with hEq; subst hEq
    have hMap : (VLevel.params lps.length).map (VLevel.eval fun i => us.getD i 0) = us := by
      apply List.ext_getElem (by simp [VLevel.params, hus])
      intro i hi1 hi2
      simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
        Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hMap]
    simp only [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, ↓reduceIte]
    exact hok
  refine ⟨⟨fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_nat_zeroTcHyp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 rfl rfl
        (fun _ _ _ => by simp [VLevel.eval]) hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 rfl rfl
        (fun _ _ _ => by simp [VLevel.eval]) hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp (uV := .param 0) lkSfV2X64PlainCanonDeps
        lkSfV2TcX64PlainBudgetApi ppx_tcScc_sub_plainBudgetMod RoState.empty
        (fun _ _ _ _ _ _ _ h => h) hB128 lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 rfl
        (by simp [lkLevelToVLevel, lkLookupParamIdx])
        (fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval])
        hSt0 hQ0⟩,
    ⟨fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppx_tr_sort_inv (uV := .succ .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          simp only [v2ObsNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          have h0 := hSelfConst [] v2ObsNatLkIt [] [] (.succ .zero) (v2Obs_okInd1 []) isKB hasLEB
            us hus hok .nil
          rcases hc with rfl | rfl
          · exact h0
          · exact ⟨h0, h0⟩) hS1Nat hS3 hEntry hPre,
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppx_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun vCtors isKB hasLEB hMap => ?_,
            (fun _ h => nomatch h), fun _ _ _ => by simp [VLevel.eval],
            (fun _ _ _ hc => nomatch hc)⟩
          have hNil : vCtors = [] := by
            cases vCtors with | nil => rfl | cons _ _ => simp [v2PolyPropFalseLkIt] at hMap
          subst hNil
          exact ⟨fun hm => False.elim (ppx_false_not_hooks.1 hm),
            fun hm => False.elim (ppx_false_not_hooks.2.1 hm),
            fun hm => False.elim (ppx_false_not_hooks.2.2 hm),
            fun _ => Or.inr (by rfl)⟩) hS1False hS3 hEntry hPre,
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppx_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [] v2PolyPropTrueLkIt [] [] .zero (v2Obs_okInd1 []) isKB hasLEB us
            hus hok .nil) hS1True hS3 hEntry hPre,
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppx_tr_sort_inv (uV := .param 0)
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [uNm] v2PolyPropPUnitLkIt [] [] (.param 0) (v2Obs_okInd1 [uNm])
            isKB hasLEB us hus hok hNdU) hS1PUnit hS3 hEntry hPre⟩,
    ⟨fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppx_tr_pi2_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl
            rw [← hnp]; exact ppx_leadEqv_and.2
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [] v2PolyPropAndLkIt params indices .zero (v2Obs_okInd1 [])
              isKB hasLEB us hus hok .nil
            exact ⟨fun _ hu => by cases hu; simp [VLevel.eval],
              fun _ hu => by cases hu; simp [VLevel.eval], trivial, trivial,
              ⟨⟨h0, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry hPre,
     fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppx_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact ppx_leadEqv_list.1
            · exact ppx_leadEqv_list.2
          · have h0 := hSelfConst [uNm] v2IndSemListLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok hNdU
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, ⟨h0, trivial⟩, h0, trivial⟩) hS1 hS3 hEntry hPre,
     fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppx_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact ppx_leadEqv_option.1
            · exact ppx_leadEqv_option.2
          · have h0 := hSelfConst [uNm] v2PolyPropOptionLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok hNdU
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, h0, trivial⟩) hS1 hS3 hEntry hPre,
     fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
        ppx_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
        lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain rfl := ppx_tr_pi3_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppx_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl
            rw [← hnp]; exact ppx_leadEqv_myEq
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [uNm] v2PolyPropMyEqLkIt params indices .zero
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok hNdU
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.param uNm) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            exact ⟨hSortB, trivial, ⟨⟨⟨h0, trivial⟩, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry hPre⟩,
    ⟨fun hl1 hl2 hw1 hw2 heq hok =>
      v2IndSem_tyEquiv_poly hS0 hConst0 ppx_eq_stage1CheckOk (v2Obs_okInd1_pos [uNm])
        (fun _ _ _ => by simp [VLevel.eval]) hl1 hl2 hw1 hw2 heq hok,
     v2IndSem_ctorParamAlign_of_eqv hNoSt0 rfl
      (TrExprS.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))))
      (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ppx_leadEqv_eq),
     fun h3 hSt3 =>
      v2IndSem_stage3_checkOk_polyProp hS0 hConst0 hFresh0 ppx_eq_stage1CheckOk
        (fun _ _ _ => by simp [VLevel.eval]) h3 hSt3⟩,
    ⟨v2All5BothNat_decode, v2All5BothNat_dom, v2All5BothNat_sound_constructive,
     (lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages RoState.empty).1⟩⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2IndObsPolyPropX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2IndObsPolyPropX64_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in lkSfV2IndObsPolyPropX64_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "Lk4fSfV2IndObsPolyPropX64Test OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 lkSfV2KissatX64_indPolyProp_adAddIndLeaf_of_reduced
#assert_std3 lkSfV2KissatX64_indPolyProp_byteSemRoRel8M_dom
#assert_std3 lkSfV2IndObsPolyPropX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2IndObsPolyPropX64Test
