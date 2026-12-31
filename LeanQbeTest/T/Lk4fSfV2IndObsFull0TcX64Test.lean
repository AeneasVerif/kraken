/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcTop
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
# X64 Phase-4 Full `0`-TC-Hyp, `0`-`hPreInd` Inductive Closure on `lkSfV2KissatX64Img`
  (`Lk4fSfV2IndObsFull0TcX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64/AArch64/RiscV imports), leaf test
(`0` explicit `public import`s), `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**,
and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` (with every whnf conjunct non-trivial:
`isTrue = false`, `isFalse = false`) on `lkSfV2IndObsFull0TcX64_zero_hyp_witness`!

Directly instantiates the **100% `0`-TC-hyp (`0` `hS1`, `0` `hS3`), `0`-`hPreInd`, `0`-`hRep`**
6-stage compiled inductive closure + live `SfEnvLiveCore` on the **REAL compiled `1,345`-fn,
`670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary `lkSfV2KissatX64Img`**
(`lkSfV2TcX64BudgetApi` / `lkSfV2TcX64SccCert` & `lkSfV2TcX64PlainBudgetApi` /
`lkSfV2TcX64PlainSccCert`, `Amd64.Native.byteSemRoRel8M`):

1. **`lkSfV2KissatX64_indFull0Tc_adAddIndLeaf`**:
   directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad` of
   `lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` with **ZERO `hS1`, ZERO `hS3`,
   ZERO `hPreInd`, ZERO `hRep`**, ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `TcLower*InvH`,
   and ZERO `sfTcCompiledExtEnv`!
2. **`lkSfV2KissatX64_indFull0Tc_byteSemRoRel8M_dom`**:
   lifts any body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom` directly onto
   `lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M` + `Returns →
   lkSfV2SingleFileStd3DeclContainsPost`!
3. **`lkSfV2IndObsFull0TcX64_zero_hyp_witness`** (`raw & whnf isForall = false`):
   compile-time `MetaM`-verified **ZERO-hypothesis** concrete X64 master witness certifying on
   real compiled `lkSfV2KissatX64Img` (`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`):
   - **100% `0`-TC-hyp (`0` `hS1`, `0` `hS3`), `0`-`hPreInd`, `0`-`hRep` full 6-stage compiled
     inductive extraction + live `SfEnvLiveCore`** across ALL 10 non-hook-shadowing inductives:
     `MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`, `Option.{u}`,
     `MyProd.{u, v}`, AND indexed polymorphic K-like `MyEq.{u}`,
   - Real X64 `lkSfV2X64IndCanonΓ` realization + concrete `[idProp, idPropThm, Nat]` soundness!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2IndObsFull0TcX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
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
open SingleFile.UnivDeclStepTotalSafeBase (sfSafeEnvInv sfSafeTcInv)
open SingleFile.UnivDeclStepTotalSafeWitnessBase (witRt)
open SingleFile.UnivAddDeclOwned (SfEnvLiveCore)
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
open SingleFile.UnivV2IndObsStage3Base (V2IndObsCanonHooksOk)
open SingleFile.UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open SingleFile.UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open SingleFile.UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open SingleFile.UnivV2IndObsWireBase (V2IndObsWireEntryInv v2ObsEnvNoLet v2ObsExprNoLit)
open SingleFile.UnivV2IndObsDriverWit
open SingleFile.UnivV2IndObsDriverStep (v2IndObsAdAddIndLeaf)
open SingleFile.UnivV2QuotAndNonIndSoundDeclContains (SfBytesSoundDeclContainsCastB8
  lkSfV2SingleFileStd3DeclContainsPost)
open SingleFile.UnivV2GrandFusionAll (gf_linkedCertSccTables_sem_all)
open SingleFile.UnivV2All5Tc4FuseWalk
open SingleFile.UnivV2IndObsSemCloseTdOk (v2IndSemNotLitName v2IndSemLeadForallDomsEqv)
open SingleFile.UnivV2IndObsPolyPropTop (v2PolyPropFalseLkIt v2PolyPropTrueLkIt v2PolyPropAndLkIt
  v2PolyPropOptionLkIt v2PolyPropPUnitLkIt v2PolyPropMyEqLkIt)
open SingleFile.UnivV2TcTriadCloseInv (tcBound8Expr v2TcKernelHookRoots vNameRootStr)
open SingleFile.UnivV2IndObsTcEngCore (v2IndTcEngEnvOk v2IndTcEngNgenOk)
open SingleFile.UnivV2IndObsTcEngEnv (v2IndTcEng_empty_envOk)
open SingleFile.UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady)
open SingleFile.UnivV2IndObsTcEngTop (v2IndTcEngMyNatLkIt v2IndTcEngMyListLkIt
  v2IndTcEngOrLkIt v2IndTcEngMyProdLkIt)
open SingleFile.UnivV2IndObsFull0TcStage3a (f0PosWhnfAllFields)
open SingleFile.UnivV2IndObsFull0TcExtract (v2IndFull0Tc_ad_add_inductive_extract)
open SingleFile.UnivV2IndObsFull0TcTop (v2IndFull0Tc_adAddIndLeaf v2IndFull0TcEmptyDeclMeta
  v2IndFull0Tc_declMeta_10)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2IndObsFull0TcX64Test"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  lkSfV2TcX64BudgetMod lkSfV2TcX64PlainBudgetMod

/-! ## 1. Compact X64 `Sf5StageCanonDeps`, `v2ObsEnvAll`, `semAt` Mono, & `lkSfV2AdCodeSpec` -/

private theorem f0x_foldFnEnv_mono {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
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

private theorem f0x_tcScc_sub_budgetMod :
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

private theorem f0x_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := by
  intro f hf
  have h1 := f0x_tcScc_sub_budgetMod f hf
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq] at h1
  rwa [lkSfV2TcX64PlainBudgetMod_fns_scc_eq]

private theorem f0x_canonDeps_mv :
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

private theorem f0x_tcEngine_disj_extSigs :
    ∀ f ∈ lkSfTcEngine_fns, f.sig ∉ lkSfV2TcX64ExtSigs := by
  have hc : lkSfTcEngine_fns.all (fun f => !lkSfV2TcX64ExtSigs.contains f.sig) = true := by
    t_kernel_rfl
  intro f hf hm
  have h1 := List.all_eq_true.mp hc f hf
  rw [Bool.not_eq_true', List.contains_iff_mem.mpr hm] at h1; cases h1

private theorem f0x_tcSccCert_all (ro : RoState) :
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
    f0x_tcEngine_disj_extSigs f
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

private theorem f0x_plainTcSccCert_all (ro : RoState) :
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
    fun f hf => f0x_tcEngine_disj_extSigs f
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

private theorem f0x_env_semScc_postMono {M : Module} {Γext : Env} :
    v2ObsEnvPostMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S f as bs xs m Q₂ X
  have hPre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m Q₁ X ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ Q₂ himp
    subst hr
    refine Env.lfp_pre (sccOp_mono M Γext) f as fn.rs xs m Q₂ X
      ⟨hsig, fn, hmem, hnm, ha, rfl, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact Env.lfp_le hPre f as bs xs m Q₁ X hS Q₂ himp

private theorem f0x_budgetEnv_semScc_postMono {M : BudgetModule} {Γext : Env} (sb : Nat) :
    v2ObsEnvPostMono (BudgetEnv.semScc M Γext sb) := by
  let S := BudgetEnv.semScc M Γext
  let H : BudgetEnv := fun s f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S s f as bs xs m Q₂ X
  have hPre : BudgetEnv.le (BudgetEnv.sccOp M Γext H) H := by
    intro s f as bs xs m Q₁ X ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ Q₂ himp
    subst hr
    refine BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono M Γext) s f as bfn.toFn.rs xs m Q₂ X
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact BudgetEnv.lfp_le hPre sb f as bs xs m Q₁ X hS Q₂ himp

private theorem f0x_chunkTablesSemAt_postMono {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (maxB k : Nat)
    (extSigs : List SigEntry) (c : ChunkTables T lt tables exits nX) {Γ : Env}
    (hΓ : v2ObsEnvPostMono Γ) :
    v2ObsEnvPostMono (chunkTablesSemAt maxB extSigs c Γ k) := by
  cases c with
  | legacy _ _ => intro _ _ _ _ _ _ _ _ _ h; exact False.elim h
  | acyc cc =>
    intro g a b xs m P Q E hImp h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, f0x_env_semScc_postMono g a b xs m P Q E hImp h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P Q E hImp h2⟩
  | recBudgetSCC _ bfs _ _ _ _ =>
    intro g a b xs m P Q E hImp h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, f0x_budgetEnv_semScc_postMono _ g a b xs m P Q E hImp h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P Q E hImp h2⟩

private theorem f0x_semChunksTablesAt_postMono {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (maxB k : Nat) :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ : Env},
      v2ObsEnvPostMono Γ → v2ObsEnvPostMono (semChunksTablesAt maxB extSigs Γ k cs)
  | [], _, _, hΓ => hΓ
  | c :: cs, extSigs, _, hΓ =>
    f0x_semChunksTablesAt_postMono maxB k cs (c.fns.map Fn.sig ++ extSigs)
      (f0x_chunkTablesSemAt_postMono maxB k extSigs c hΓ)

private theorem f0x_mv_monoSemAt :
    ∀ {k'}, k' ≤ 7864320 → ∀ g a b xs m P Q E,
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64SccCert.chunks g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64SccCert.chunks g a b xs m Q E := fun {k'} _ g a b xs m P Q E h hImp => by
  have h1 := sfCanonΓ1bPlain_postMono lkSfRtLiveMod RoState.empty
  unfold sfCanonΓ1bPlain at h1
  exact f0x_semChunksTablesAt_postMono 7864320 k' lkSfV2TcX64SccCert.chunks _ h1
    g a b xs m P Q E hImp h

private theorem f0x_plain_monoSemAt :
    ∀ {k'}, k' ≤ 3670016 → ∀ g a b xs m P Q E,
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64PlainSccCert.chunks g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
          lkSfAccHookMod.fns)
        k' lkSfV2TcX64PlainSccCert.chunks g a b xs m Q E := fun {k'} _ g a b xs m P Q E h hImp => by
  have h1 := sfCanonΓ1bPlain_postMono lkSfRtLiveMod RoState.empty
  unfold sfCanonΓ1bPlain at h1
  exact f0x_semChunksTablesAt_postMono 3670016 k' lkSfV2TcX64PlainSccCert.chunks _ h1
    g a b xs m P Q E hImp h

private theorem f0x_sfCanonΓL1_postMono (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h0 => False.elim h0)

private theorem f0x_adCodeSpec_mono (ro : RoState) :
    CodeSpecMono (lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro) := by
  have hL1Pm : EnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) :=
    f0x_sfCanonΓL1_postMono lkSfRtLiveMod ro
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

private theorem f0x_nb_disj_l12 :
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

private theorem f0x_adPre_split :
    lkSfV2AdPre_fns = lkSfV2SimpleInd_fns ++ (lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns) := by
  dsimp only [lkSfV2AdPre_fns]; simp only [List.append_assoc]

private theorem f0x_addInd_not_in_guardAdCb :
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

private theorem f0x_indCanon_le_adCodeSpec (ro : RoState) {pAI : BitVec 64}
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
    exact f0x_foldFnEnv_mono (fun _ _ _ _ _ _ _ h0 => False.elim h0)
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
      obtain ⟨hn1, hn1b, hn2⟩ := f0x_nb_disj_l12 g hg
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
  rw [f0x_adPre_split, foldFnEnv_append ro lkSfBotCodeSpec (foldFnEnv_xFree _ _ _ _)]
  rw [foldFnEnv_eq_of_not_mem f0x_addInd_not_in_guardAdCb]
  dsimp only [sfV2IndCanonΓ, SingleFile.UnivV2SimpleIndSoundBase.sfV2SimpleIndEnv] at h
  have hLeInd := f0x_foldFnEnv_mono (ro := ro) (Ψ₁ := sfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
    (fun _ _ _ _ _ _ _ h0 => False.elim h0) h2LeNb lkSfV2SimpleInd_fns
  exact hLeInd "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs mx Px _ h

/-! ## 2. Headline X64 Full `0`-TC-Hyp, `0`-`hPreInd` Leaf & `byteSemRoRel8M` Coupling -/

/-- **Headline 1 — Full `0`-TC-Hyp, `0`-`hPreInd`, `0`-`hRep` X64 Discharge** of
`v2IndObsAdAddIndLeaf`
on Real `1,345`-Fn `lkSfV2KissatX64Img` (`lkSfV2KissatX64_indFull0Tc_adAddIndLeaf`):
directly discharges `v2IndObsAdAddIndLeaf` at the exact canonical X64 `Ψ_ad` of
`lkSfV2KissatX64_v2Std3_all5_tc4Le_indLeaf_byteSemRoRel8M` with **ZERO `hS1`, ZERO `hS3`,
ZERO `hPreInd`, ZERO `hRep`**, ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `TcLower*InvH`,
and ZERO `sfTcCompiledExtEnv`! -/
theorem lkSfV2KissatX64_indFull0Tc_adAddIndLeaf
    (ro : RoState)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hAIAddr : ro.codeAddr "lk_sf_v2_ad_add_inductive" = some pAI)
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (hEnvOk : v2IndTcEngEnvOk budSub env lkenv) (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hDeclMeta :
      (∀ lps' np' lkIt', LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
        tcBound8Expr lkIt'.type = true ∧ lkExprLC lkIt'.type ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps' (fun i => us.getD i 0) lkIt'.type) ∧
        (∀ c ∈ lkIt'.ctors, tcBound8Expr c.type = true ∧ v2ObsExprNoLet c.type = true) ∧
        ((match vNameRootStr (lkNameToVName lkIt'.name) with
          | none => True | some r => r ∉ v2TcKernelHookRoots) ∧
         lkNameToVName lkIt'.name ≠ vNameQuot ∧ lkNameToVName lkIt'.name ≠ vNameQuotMk ∧
         lkNameToVName lkIt'.name ≠ vNameQuotLift ∧ lkNameToVName lkIt'.name ≠ vNameQuotInd)) ∧
      (∀ (lps' : List LkName) (lkIt' : LkInductiveType) (params indices : List VExpr)
          (resLvl : VLevel),
        LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt'] false →
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
          (v2Obs_okInd1 lps') →
        TrExprS env lkenv lps' .empty lkIt'.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) →
        V2IndObsHookGuard env lkenv lps' params.length lkIt' →
        v2ObsExprNoLet lkIt'.type = true ∧
        v2IndSemNotLitName lkIt'.name = true ∧
        (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
          vCtors.map VInductCtor.name = lkIt'.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        (∀ c ∈ lkIt'.ctors, v2IndSemLeadForallDomsEqv params.length lkIt'.type c.type = true) ∧
        (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
        (∀ (isKB hasLEB : Bool),
          let vIt0 : VInductType := ⟨lkNameToVName lkIt'.name, indices, []⟩
          let vd0 : VInductDecl :=
            { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          (∀ c ∈ lkIt'.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
            LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type) ∧
          (∀ parFids : List LkName, parFids.length = params.length →
            f0PosWhnfAllFields (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
              (vd0.addIndTypes env)
              (lkenv.setConst (.axInfo ⟨⟨lkIt'.name, lps', lkIt'.type⟩, false⟩))
              lps' parFids vd0 lkIt'))))
    (hLeFlag : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (okInd : List Nat → Prop)
        (isRecB isImpredB hasProjsB isNotZeroB : Bool),
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl :=
        { uvars := lps'.length, params := params, types := [vIt], level := resLvl
        , largeElim := lkIt.hasLargeElim, isK := lkIt.isK }
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl okInd →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB lkIt.isK hasProjsB lkIt.hasEta
        lkIt.hasLargeElim isNotZeroB →
      v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl vCtors
        okInd isRecB isImpredB lkIt.isK hasProjsB lkIt.hasLargeElim →
      (lkIt.hasLargeElim = true → lkIt.hasEta = false ∨ resLvl.IsZero ∨ resLvl.IsNotZero) ∧
      (lkIt.hasLargeElim = false → ¬ vd.CanLargeElim))
    (hTdCache : ∀ lps' np' lkIt',
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt'] false →
      v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed_i H1 td_i)
    (hTdNgOk : ∃ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td_i.ngIdx.toNat) :
    let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
      (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 := by
  let Ψ_ad := lkSfV2AdCodeSpec lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre
    (lkSfCoreVmCodeSpec lkSfV2X64CanonΓPlain) ro
  have ⟨hSemM, hSemA⟩ := f0x_tcSccCert_all ro
  exact v2IndFull0Tc_adAddIndLeaf f0x_canonDeps_mv lkSfV2TcX64BudgetApi
    f0x_tcScc_sub_budgetMod ro Ψ_ad (f0x_adCodeSpec_mono ro) (fun _ _ _ _ _ _ _ h => h)
    (lkSfV2TcX64_budget_sound_fl128_ok (Nat.le_refl 128)) lkSfV2X64CanonDeps.hL1Wf hSemM hSemA
    f0x_mv_monoSemAt (f0x_indCanon_le_adCodeSpec ro hAIAddr) S hEnvOk hMpzB hIndGuard hDeclMeta
    hLeFlag hTdCache hTdNgOk

/-- **Headline 2 — X64 `byteSemRoRel8M` Full `0`-TC-Hyp Bridge
(`lkSfV2KissatX64_indFull0Tc_byteSemRoRel8M_dom`):**
lifts ANY body WP over `lkSfV2SingleFileStd3NoMDataAll5FusedDom slabLen maxNativeArenaBytes`
directly onto the real compiled `1,345`-fn `lkSfV2KissatX64Img` under
`Amd64.Native.byteSemRoRel8M` (`Spec` AND `Returns → lkSfV2SingleFileStd3DeclContainsPost`),
paired with `lkSfV2KissatX64_indFull0Tc_adAddIndLeaf`! -/
theorem lkSfV2KissatX64_indFull0Tc_byteSemRoRel8M_dom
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

/-! ## 3. Compile-Time `MetaM`-Verified `0`-Hyp X64 Master Witness (ALL 10 Inductives!) -/

/-- **Compile-Time `MetaM`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) Concrete
Full `0`-TC-Hyp, `0`-`hPreInd` X64 Master Witness (`lkSfV2IndObsFull0TcX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders, **ZERO `hS1`, ZERO `hS3`, ZERO `hPreInd`, ZERO `hRep`**!)
on the REAL compiled `1,345`-fn `670 KB` `8 MiB`-stack Kissat-enabled x86-64 binary
`lkSfV2KissatX64Img` (`lkSfV2TcX64PlainBudgetApi` / `lkSfV2TcX64PlainSccCert`):
1. Full 6-stage `0`-TC-hyp compiled inductive extraction + live `SfEnvLiveCore` across ALL 10
   non-hook-shadowing inductives (`MyNat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `MyList.{u}`,
   `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`);
2. Concrete `[idProp, idPropThm, Nat]` soundness & real X64 `lkSfV2X64IndCanonΓ` realization! -/
theorem lkSfV2IndObsFull0TcX64_zero_hyp_witness :
    let Γind := sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty
    let uNm := lkStrName1 "u"; let vNm := lkStrName1 "v"
    let full0Tc := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        (∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
          (cell64 tcCtx stRaw ⋆ R_c) m →
          LkLiveHeapInv witRt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
          sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
          (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
          (td0.mem (H0, ext0) stRaw witRt 0#64 envRaw ⋆ R_t) m →
          (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
            v2IndTcEngS1CacheReady VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps' envRaw ed0
              H0 td0) ∧
          ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
            v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat) →
        V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
          declV m →
        Γind "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
          (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
          (fun r m4 => r.1 = 0#32 →
            ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
              v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
              (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
                vd.uvars = lps.length ∧
                ∀ it ∈ tys, ∃ vit ∈ vd.types,
                  vit.name = lkNameToVName it.name ∧
                  ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
              (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
                let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
                declV = .inductDecl lps' params.length [lkIt'] false ∧
                vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                     , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
                v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl okInd ∧
                TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
                  (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
                v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
                v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasLargeElim) ∧
              ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4) X
    -- 1. 100% 0-TC-hyp, 0-`hPreInd` 6-stage X64 extraction + live `SfEnvLiveCore` on ALL 10 shapes:
    (full0Tc (.inductDecl [] 0 [v2IndTcEngMyNatLkIt] false) ∧
      full0Tc (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
      full0Tc (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
      full0Tc (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false) ∧
      full0Tc (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
      full0Tc (.inductDecl [] 2 [v2IndTcEngOrLkIt] false) ∧
      full0Tc (.inductDecl [uNm] 1 [v2IndTcEngMyListLkIt] false) ∧
      full0Tc (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
      full0Tc (.inductDecl [uNm, vNm] 2 [v2IndTcEngMyProdLkIt] false) ∧
      full0Tc (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false)) ∧
    -- 2. Concrete `[idProp, idPropThm, Nat]` soundness & real X64 `lkSfV2X64IndCanonΓ` realization:
    (sfDecodeFilePure v2All5BothNatLksfBytes =
        some [v2IndObsIdPropDecl, v2IndObsIdPropThmDecl, v2IndObsNatDecl] ∧
      lkSfV2SingleFileStd3NoMDataAll5FusedDom (1024 * 1024) maxNativeArenaBytes
        #[v2All5BothNatLksfBytes] = true ∧
      SfBytesSoundDeclContainsCastB8 v2All5BothNatLksfBytes ∧
      (lkSfV2X64IndCanonΓ RoState.empty).Has "lk_sf_v2_ad_add_inductive"
        (v2AdAddInductiveSpec (sfV2IndPreEnv RoState.empty sfBotCodeSpec
          (sfV2IndL1L2Base RoState.empty)))) := by
  have hB128 := lkSfV2TcX64Plain_budget_sound_fl128_ok (Nat.le_refl 128)
  have ⟨hSemM, hSemA⟩ := f0x_plainTcSccCert_all RoState.empty
  have hRun : ∀ {declV}, v2IndFull0TcEmptyDeclMeta declV →
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {X : XPost},
        (∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
          (cell64 tcCtx stRaw ⋆ R_c) m →
          LkLiveHeapInv witRt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
          sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
          (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
          (td0.mem (H0, ext0) stRaw witRt 0#64 envRaw ⋆ R_t) m →
          (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
            v2IndTcEngS1CacheReady VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps' envRaw ed0
              H0 td0) ∧
          ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
            v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat) →
        V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
          declV m →
        sfV2IndCanonΓ lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
          (fun G => lkSfV2TcX64PlainSccCert.sem G) RoState.empty
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
          (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
          (fun r m4 => r.1 = 0#32 →
            ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
              v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
              (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
                vd.uvars = lps.length ∧
                ∀ it ∈ tys, ∃ vit ∈ vd.types,
                  vit.name = lkNameToVName it.name ∧
                  ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
              (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
                let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
                declV = .inductDecl lps' params.length [lkIt'] false ∧
                vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                     , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
                v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl okInd ∧
                TrExprS Spec.VEnv.empty ({} : LkEnv) lps' .empty lkIt'.type
                  (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
                v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
                v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) lps'
                  lkIt' params indices resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB
                  lkIt'.hasLargeElim) ∧
              ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
                (SfEnvLiveCore witRt H4 envRaw lkenv' ⋆ F4) m4) X :=
    fun {_} hM {_ _ _ _ _ _} hR hE =>
    v2IndFull0Tc_ad_add_inductive_extract lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
      f0x_tcScc_sub_plainBudgetMod RoState.empty (fun _ _ _ _ _ _ _ h => h) hB128
      lkSfV2X64PlainCanonDeps.hL1Wf hSemM hSemA f0x_plain_monoSemAt
      (gEnvIndState_empty boundedHierarchy8 VBudget.empty)
      (trEnvCastB_empty rfl (fun _ _ h => h)) (fun _ _ => rfl) v2IndTcEng_empty_envOk hM hR hE
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := v2IndFull0Tc_declMeta_10
  exact ⟨⟨hRun m1, hRun m2, hRun m3, hRun m4, hRun m5, hRun m6, hRun m7, hRun m8, hRun m9,
      hRun m10⟩,
    v2All5BothNat_decode, v2All5BothNat_dom, v2All5BothNat_sound_constructive,
    (lkSfV2X64_indCanonΓ_has_ad_add_inductive_and_stages RoState.empty).1⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2IndObsFull0TcX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2IndObsFull0TcX64_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in lkSfV2IndObsFull0TcX64_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "Lk4fSfV2IndObsFull0TcX64Test OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 lkSfV2KissatX64_indFull0Tc_adAddIndLeaf
#assert_std3 lkSfV2KissatX64_indFull0Tc_byteSemRoRel8M_dom
#assert_std3 lkSfV2IndObsFull0TcX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2IndObsFull0TcX64Test
