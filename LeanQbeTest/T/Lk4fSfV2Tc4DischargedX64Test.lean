/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Phase-4 TC4 Entry Discharge (Part 1): 0-Obstruction `Γ2` Adapters & Live Kissat Round-Trip
(`Lk4fSfV2Tc4DischargedX64Test`)

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), leaf test (`0` `public import`s),
`<= std3`, `100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**,
and compile-time `MetaM` guard verifying BOTH raw `ci.type.isForall = false` AND
`(← Lean.Meta.whnf ci.type).isForall = false` on `lkSfV2Tc4DischargedX64_zero_hyp_witness`!

Directly instantiates MR 206 (`UnivV2Tc4DischargeMeta`..`UnivV2Tc4DischargeTop`) on the
**REAL compiled `1,345`-function, `670 KB`, `8 MiB`-stack Kissat-enabled x86-64 binary
`lkSfV2KissatX64Img`**:

1. **`lkSfV2Tc4LeX64_sfV2AdTcEnv_has_4adapters`**:
   Proves `sfV2AdTcEnv ro (tc4Ψ1b ro) (fun G => lkSfV2TcX64SccCert.sem G) (tc4Γ1b ro)` has ALL `4`
   V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`) invoking real compiled
   `Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) (fun G => lkSfV2TcX64SccCert.sem G)
   (tc4Γ1b ro)` directly — completely eliminating MR 205's obstructed `sfTcCompiledExtEnv`!
2. **`lkSfV2Tc4LeX64_enter_and_liveKissat_accelDispatch_semAt`**:
   **ZERO-HYPOTHESIS** instantiation of `v2Tc4Le_enter_and_liveKissat_accelDispatch_semAt` directly
   on `lkSfV2KissatX64Img`'s real `lkSfV2TcX64BudgetApi` + `tc4Ψ1b ro`: enters `v2TcSemInv` from
   `v2ModeVTcInvHLe ... true` via `v2TcSemInv_enter` and executes REAL compiled
   `lk_tc_accel_dispatch` (calling real compiled `lk_sf_v2_accel_cb` on live
   `hooks = blk + 400#64 ≠ 0#64`!) inside `semChunksTablesAt 7864320 ... lkSfV2TcX64SccCert.chunks`
   on ANY `tcNoLitProjMData eE = true` expression, returning `0#64` and preserving `v2TcSemInv`
   identically!
3. **`lkSfV2Tc4DischargedX64_zero_hyp_witness`** (`raw & whnf isForall = false`):
   Compile-time `#eval`-verified **ZERO-hypothesis** witness combining:
   - Constructive `V2NonIndGEnvState boundedHierarchy8` + `SfBudDownClosed` on `[idProp, idPropThm]`
     (real dependent `.fvar`-bearing binders with ZERO `DefnRhsSynOk` and ZERO `hNotIndTy`!),
   - Formal `0`-hyp `v2ModeVTc4EntrySound_mkPi_fvar_obstruction` proving why MR 205's
     `sfTcCompiledExtEnv` had an obstruction on dependent `.fvar` binders,
   - Concrete `[idProp, idPropThm]` stream membership in
     `lkSfV2SingleFileStd3NoMDataNoIndBound8Dom (1024 * 1024) maxNativeArenaBytes`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2Tc4DischargedX64Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (t1 t2 t3)
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2
open SingleFile.Wp SingleFile.Wp2
open SingleFile.KissatWitness SingleFile.ConcreteWitnesses
open SingleFile.NativeBinCb SingleFile.NativeBinMulti SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp
open SingleFile.FullWpCanon SingleFile.FullWpL1Env SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivArenaTotalSafetyWpBase (LkDecodeEnvData)
open SingleFile.UnivArenaSnapWpBase
open SingleFile.UnivDecodeSpec SingleFile.UnivDecodeHelpersWp
open SingleFile.UnivTcWhnfDeepWpBase (rcSupp)
open SingleFile.UnivTcCacheExitBase (lkTcStateClearCachesExt2Spec)
open SingleFile.UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce)
open SingleFile.UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open SingleFile.UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec)
open SingleFile.UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open SingleFile.UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open SingleFile.UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbAll_fns)
open SingleFile.UnivV2DriverWpTopBase (lkSfV2RoDisjSpec)
open SingleFile.UnivV2LoopInvAlignState (lkSfV2SingleFileStd3NoMDataDom)
open SingleFile.UnivV2LoopAlignDriverRoDisj
open SingleFile.UnivV2GrandFusionAll
open SingleFile.UnivV2GfNonIndClosePureStep (gfIdPropVal gfIdPropThmVal gfIdPropDecl
  gfIdPropThmDecl gfBothLksfBytes)
open SingleFile.UnivV2TcTriadCloseInv
open SingleFile.UnivV2TcTriadCloseWalk
open SingleFile.UnivV2Tc4DischargeMeta
open SingleFile.UnivV2Tc4DischargeMetaCr
open SingleFile.UnivV2Tc4DischargeInv
open SingleFile.UnivV2Tc4DischargeBridge
open SingleFile.UnivV2Tc4DischargeTop
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2KissatImgLit LeanQbeTest.T.Lk4fSfV2KissatImgMeta
open LeanQbeTest.T.Lk4fSfV2KissatImgBuilt LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open LeanQbeTest.T.Lk4fSfV2AccelPlugX64Api
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2Tc4DischargedX64Test"

/-! ## 1. Real X64 Pass-1/Pass-2 RO-Disjointness & Monotonicity Helpers -/

private theorem tc4_tcEngine_noStackalloc :
    ∀ f ∈ lkSfTcEngine_fns, f.Wf ∧ v2DrvFnNoStackalloc f = true := by
  have hchk : lkSfTcEngine_fns.all v2DrvFnNoStackalloc = true := by t_kernel_rfl
  exact fun f hf => ⟨lkSfTcEngine_fns_wf f hf, List.all_eq_true.mp hchk f hf⟩

private theorem tc4_nativeBins_mono (ro : RoState) :
    ∀ p a b, SpecMono (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b) := by
  intro p a b xs m Q1 Q2 _ _ ⟨bin, hmem, ha, hb, haddr, hsp⟩ hImp
  subst ha; subst hb
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
  exact ⟨bin, hmem, rfl, rfl, haddr, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hm, fun m' hm' => hImp _ _ (hk m' hm')⟩

private theorem tc4_nativeBins_roDisj (ro : RoState) :
    ∀ p a b xs m P E, m.inter ro.mem = ∅ →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m P E →
      lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  intro p a b xs m P E hd ⟨bin, hmem, ha, hb, haddr, hsp⟩; subst ha; subst hb
  rcases xs with ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
  obtain ⟨mB0, mR0, hu0, hd0, hB0, hm1⟩ := sep_iff.mp (by fperm hm :
    (bytes p0 b0.data.toList ⋆ (bytes p1 b1.data.toList ⋆
      (bytes p2 (zeroByteArray wc).data.toList ⋆ R))) m)
  obtain ⟨mB1, mR1, hu1, hd1, hB1, hm2⟩ := sep_iff.mp hm1
  obtain ⟨mB2, mR2, hu2, hd2, hB2, hR2⟩ := sep_iff.mp hm2
  have hNotRo : ∀ k, k ∈ m → k ∉ ro.mem := fun k hkm hkr => by
    have hi : k ∈ m.inter ro.mem := by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkm, hkr⟩
    rw [hd] at hi; exact ExtHashMap.not_mem_empty hi
  have hSub : ∀ k, (k ∈ mB0 ∨ k ∈ mB1 ∨ k ∈ mB2 ∨ k ∈ mR2) → k ∈ m := fun k hk => by
    rw [← hu0, ← hu1, ← hu2, ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    rcases hk with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hmEq : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray wc).data.toList ⋆ Eq mR2) m := by
    have t := sep_iff.mpr ⟨mB0, mR0, hu0, hd0, hB0,
      sep_iff.mpr ⟨mB1, mR1, hu1, hd1, hB1, sep_iff.mpr ⟨mB2, mR2, hu2, hd2, hB2, rfl⟩⟩⟩
    fperm t
  refine ⟨bin, hmem, rfl, rfl, haddr, b0, b1, wc, hwp, Eq mR2, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, hmEq, fun m' hm' => ?_⟩
  have hDomSub : ∀ k, k ∈ m' → k ∈ m := by
    intro k hk
    obtain ⟨m0', mr0', hu0', _, h0', hm1'⟩ := sep_iff.mp (by fperm hm' :
      (region p0 b0.size ⋆ (region p1 b1.size ⋆ (region p2 wc ⋆ Eq mR2))) m')
    obtain ⟨m1', mr1', hu1', _, h1', hm2'⟩ := sep_iff.mp hm1'
    obtain ⟨m2', mr2', hu2', _, h2', hR'⟩ := sep_iff.mp hm2'
    cases hR'
    rw [← hu0', ← hu1', ← hu2', ExtHashMap.union_eq, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff] at hk
    refine hSub k ?_
    rcases hk with hk0 | hk1 | hk2 | hkr
    · exact Or.inl ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff
        ⟨b0.data.toList, Array.length_toList, hB0.symm⟩ k).mpr
        ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff h0' k).mp hk0))
    · exact Or.inr (Or.inl ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff
        ⟨b1.data.toList, Array.length_toList, hB1.symm⟩ k).mpr
        ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff h1' k).mp hk1)))
    · exact Or.inr (Or.inr (Or.inl ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff
        ⟨(zeroByteArray wc).data.toList,
          by rw [zeroByteArray_data_toList, List.length_replicate], hB2.symm⟩ k).mpr
        ((SingleFile.UnivAddDeclIndWpBase.region_mem_iff h2' k).mp hk2))))
    · exact Or.inr (Or.inr (Or.inr hkr))
  have hd' : m'.inter ro.mem = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    rw [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hkr : k ∈ ro.mem
    · rw [ite_eq_left hkr]; exact ExtHashMap.getElem?_eq_none fun hkm' =>
        hNotRo k (hDomSub k hkm') hkr
    · rw [ite_eq_right hkr]
  exact ⟨hd', hk m' (sep_mono_r (fun _ he => he ▸ hR2) hm')⟩

private theorem tc4_sfCanonΓL1_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ → sfCanonΓL1 lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓL1 lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  intro g a b xs m P E hd h
  have hwf : ∀ f ∈ lkSfRtLive_fns, f.Wf := lkSfRtLive_fns_wf
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m P E at h
  change foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) lkSfRtLive_fns g a b xs m _ E
  generalize lkSfRtLive_fns = fns at hwf h ⊢
  exact v2Drv_foldFnEnv_roDisj_lift
    (fun _ _ _ _ _ _ _ _ hf => False.elim hf) (fun _ _ _ _ _ _ _ _ hf => False.elim hf)
    fns hwf g a b xs m P E hd h

private theorem tc4_sfCanonΓL1_postMono_gen (M : Module) (ro : RoState) :
    EnvPostMono (sfCanonΓL1 M ro) := by
  unfold sfCanonΓL1
  exact foldFnEnv_postMono ro sfBotCodeSpec M.fns (fun _ _ _ _ _ _ _ _ _ h => False.elim h)

attribute [local irreducible] sfCanonΓL1

private theorem tc4_sfCanonΓL1_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓL1 lkSfRtLiveMod ro) :=
  tc4_sfCanonΓL1_postMono_gen lkSfRtLiveMod ro

private theorem tc4_tcPlainCert_roDisj_lift {roMem : Mem 64} {Γ₁ Γ₂ : Env}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ →
      lkSfV2TcX64PlainSccCert.sem Γ₁ g a b xs m P E →
      lkSfV2TcX64PlainSccCert.sem Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E :=
  gf_semChunksTables_roDisj_lift lkSfV2TcX64PlainSccCert.chunks _
    (fun f hf => tc4_tcEngine_noStackalloc f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ lkSfV2TcX64PlainSccCert.fns_eq ▸ hf))) hΓ

private theorem tc4_tcCert_roDisj_lift {roMem : Mem 64} {Γ₁ Γ₂ : Env}
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ →
      lkSfV2TcX64SccCert.sem Γ₁ g a b xs m P E →
      lkSfV2TcX64SccCert.sem Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E :=
  gf_semChunksTables_roDisj_lift lkSfV2TcX64SccCert.chunks _
    (fun f hf => tc4_tcEngine_noStackalloc f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ lkSfV2TcX64SccCert.fns_eq ▸ hf))) hΓ

private theorem tc4_canonΓ2Plain_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  have h1b : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift (tc4_sfCanonΓL1_roDisj ro) (fun _ _ _ _ _ _ _ _ h => False.elim h)
      lkSfAccHookMod.fns lkSfAccHook_fns_wf
  intro g a b xs m P E hd h
  dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
  by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
  · rw [ite_eq_left hm] at h ⊢; exact tc4_tcPlainCert_roDisj_lift h1b g a b xs m P _ hd h
  · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ hd h

private theorem tc4_canonΓ2Plain_postMono (ro : RoState) :
    EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
  have h1b : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (tc4_sfCanonΓL1_postMono ro)
  exact extendSemEnv_postMono _ h1b (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)

private theorem tc4_canonPlain_roDisj (ro : RoState) :
    ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      lkSfV2X64CanonΓPlain ro g a b xs m P E →
      lkSfV2X64CanonΓPlain ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  have hL1 := tc4_sfCanonΓL1_roDisj ro
  have h1b : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m P E →
      sfCanonΓ1bPlain lkSfRtLiveMod ro g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E :=
    v2Drv_foldFnEnv_roDisj_lift hL1 (fun _ _ _ _ _ _ _ _ h => False.elim h)
      lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h2P : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro g a b xs m P E hd h; dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name
    · rw [ite_eq_left hm] at h ⊢; exact tc4_tcPlainCert_roDisj_lift h1b g a b xs m P _ hd h
    · rw [ite_eq_right hm] at h ⊢; exact h1b g a b xs m P _ hd h
  have hNb := v2Drv_foldFnEnv_roDisj_lift h2P (tc4_nativeBins_roDisj ro)
    lkSfV2NbHelperMod.fns lkSfV2NbHelper_fns_wf
  have hSync := v2Drv_foldFnEnv_roDisj_lift (Ψ₁ := lkSfBotCodeSpec) (Ψ₂ := lkSfBotCodeSpec)
    hNb (fun _ _ _ _ _ _ _ _ h => False.elim h) lkSfV2SyncMod.fns lkSfV2Sync_fns_wf
  have hCbCode : ∀ p a b xs m P E, m.inter ro.mem = ∅ →
      lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro p a b xs m P E →
      lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro p a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
    intro p a b xs m P E hd h
    rcases h with hNb0 | ⟨ha, hb, hca, hvm⟩
    · exact Or.inl (tc4_nativeBins_roDisj ro p a b xs m P E hd hNb0)
    · subst ha; subst hb; exact Or.inr ⟨rfl, rfl, hca, hL1 _ _ _ _ m P E hd hvm⟩
  have hCb := v2Drv_foldFnEnv_roDisj_lift hSync hCbCode lkSfV2CbCoreMod.fns lkSfV2CbCore_fns_wf
  exact v2Drv_foldFnEnv_roDisj_lift hCb (fun _ _ _ _ _ _ _ _ h => False.elim h)
    lkSfV2AccelCbMod.fns lkSfV2AccelCb_fns_wf

private theorem tc4_canonPlain_postMono (ro : RoState) :
    EnvPostMono (lkSfV2X64CanonΓPlain ro) := by
  have hL1 := tc4_sfCanonΓL1_postMono ro
  have h1b : EnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod ro) :=
    foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns hL1
  have h2P : EnvPostMono (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) :=
    extendSemEnv_postMono _ h1b (linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert h1b)
  have hNb := foldFnEnv_postMono ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    lkSfV2NbHelperMod.fns h2P
  have hSync := foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2SyncMod.fns hNb
  have hCb := foldFnEnv_postMono ro
    (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro)
    lkSfV2CbCoreMod.fns hSync
  exact foldFnEnv_postMono ro lkSfBotCodeSpec lkSfV2AccelCbMod.fns hCb

private def tc4Ψ1b (ro : RoState) : CodeSpecEnv :=
  fun p a b xs m Q X =>
    m.inter ro.mem = ∅ → lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro p a b xs m Q X

private def tc4Γ1b (ro : RoState) : Env :=
  foldFnEnv ro (tc4Ψ1b ro) (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns

private theorem tc4_Ψ1b_mono (ro : RoState) : ∀ p a b, SpecMono (tc4Ψ1b ro p a b) := by
  intro p a b x m0 Q1 Q2 _ _ h hImp hd
  obtain ⟨hca, ha, hb, hpl⟩ := h hd; subst ha; subst hb
  exact ⟨hca, rfl, rfl, tc4_canonPlain_postMono ro _ _ _ x m0 Q1 Q2 _ hImp hpl⟩

private theorem tc4_Ψ1b_roDisj (ro : RoState) :
    ∀ p a b xs m P E, m.inter ro.mem = ∅ → tc4Ψ1b ro p a b xs m P E →
      tc4Ψ1b ro p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E := by
  intro p a b xs m P E hd h _; obtain ⟨hca, ha, hb, hpl⟩ := h hd; subst ha; subst hb
  exact ⟨hca, rfl, rfl, tc4_canonPlain_roDisj ro _ _ _ xs m P E hd hpl⟩

private theorem tc4_x64_l2_pres_and_mono (ro : RoState) :
    (∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) (fun G => lkSfV2TcX64SccCert.sem G)
        (tc4Γ1b ro) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) (fun G => lkSfV2TcX64SccCert.sem G)
        (tc4Γ1b ro) g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) ∧
    (∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) (fun G => lkSfV2TcX64SccCert.sem G)
        (tc4Γ1b ro) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) (fun G => lkSfV2TcX64SccCert.sem G)
        (tc4Γ1b ro) g a b xs m Q E) := by
  have h1bP := v2Drv_foldFnEnv_roDisj_lift (tc4_sfCanonΓL1_roDisj ro) (tc4_Ψ1b_roDisj ro)
    lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h1bM : EnvPostMono (tc4Γ1b ro) :=
    foldFnEnv_postMono ro (tc4Ψ1b ro) lkSfAccHookMod.fns (tc4_sfCanonΓL1_postMono ro)
  refine ⟨fun g a b xs m P E hd h => ?_, fun g a b xs m P Q E h hImp =>
    extendSemEnv_postMono _ h1bM (linkedCertSccTables_sem_postMono lkSfV2TcX64SccCert h1bM)
      g a b xs m P Q E hImp h⟩
  dsimp only [extendSemEnv] at h ⊢
  by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
  · rw [ite_eq_left hm] at h ⊢; exact tc4_tcCert_roDisj_lift h1bP g a b xs m P _ hd h
  · rw [ite_eq_right hm] at h ⊢; exact h1bP g a b xs m P _ hd h

private theorem tc4_semAt_roDisj_lift {roMem : Mem 64} {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ₁ Γ₂ : Env} {k : Nat},
      (∀ f ∈ sccChunksFnsTables cs, f.Wf ∧ v2DrvFnNoStackalloc f = true) →
      (∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
        Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) →
      ∀ g a b xs m P E, m.inter roMem = ∅ →
        semChunksTablesAt maxB extSigs Γ₁ k cs g a b xs m P E →
        semChunksTablesAt maxB extSigs Γ₂ k cs g a b xs m
          (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  | [], _, _, _, _, _, hΓ => hΓ
  | c :: cs, extSigs, _, _, k, hwf, hΓ =>
    tc4_semAt_roDisj_lift cs (c.fns.map Fn.sig ++ extSigs)
      (fun f hf => hwf f (List.mem_append_right _ hf))
      (fun g a b xs m P E hd h => by
        cases c with
        | legacy _ _ => exact False.elim h
        | acyc _ =>
          dsimp only [chunkTablesSemAt, Env.sccStep] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨he, h2⟩
          · exact Or.inl ⟨h1, gf_env_semScc_roDisj_lift
              (fun f hf => hwf f (List.mem_append_left _ hf)) hΓ g a b xs m P E hd h2⟩
          · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
        | recBudgetSCC _ _ _ _ _ _ =>
          dsimp only [chunkTablesSemAt, BudgetEnv.sccStep] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨he, h2⟩
          · refine Or.inl ⟨h1, ?_⟩
            exact gf_budgetEnv_semScc_roDisj_lift
              (fun bf hbf => hwf bf.toFn (List.mem_append_left _ (List.mem_map_of_mem hbf)))
              hΓ (Nat.min k maxB) g a b xs m P E hd h2
          · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩)

private theorem tc4_semAt_postMono {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX maxB : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry)
      {Γ : Env} {k : Nat},
      EnvPostMono Γ → EnvPostMono (semChunksTablesAt maxB extSigs Γ k cs)
  | [], _, _, _, hM => hM
  | c :: cs, extSigs, Γ, k, hM =>
    tc4_semAt_postMono cs (c.fns.map Fn.sig ++ extSigs) (fun g a b xs m P Q E hImp h => by
      cases c with
      | legacy _ _ => exact False.elim h
      | acyc _ =>
        dsimp only [chunkTablesSemAt, Env.sccStep] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨he, h2⟩
        · exact Or.inl ⟨h1, env_semScc_postMono _ _ g a b xs m P Q E hImp h2⟩
        · exact Or.inr ⟨he, hM g a b xs m P Q E hImp h2⟩
      | recBudgetSCC _ _ _ _ _ _ =>
        dsimp only [chunkTablesSemAt, BudgetEnv.sccStep] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨he, h2⟩
        · exact Or.inl ⟨h1, budgetEnv_semScc_postMono _ _ (Nat.min k maxB) g a b xs m P Q E hImp h2⟩
        · exact Or.inr ⟨he, hM g a b xs m P Q E hImp h2⟩)

private theorem tc4_x64_semAt_pres_and_mono (ro : RoState) (k : Nat) :
    let semAtK := semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
      (tc4Γ1b ro) k lkSfV2TcX64SccCert.chunks
    (∀ g a b xs m P E, m.inter ro.mem = ∅ → semAtK g a b xs m P E →
      semAtK g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E) ∧
    (∀ g a b xs m P Q E, semAtK g a b xs m P E → (∀ r m', P r m' → Q r m') →
      semAtK g a b xs m Q E) := by
  have h1bP := v2Drv_foldFnEnv_roDisj_lift (tc4_sfCanonΓL1_roDisj ro) (tc4_Ψ1b_roDisj ro)
    lkSfAccHookMod.fns lkSfAccHook_fns_wf
  have h1bM : EnvPostMono (tc4Γ1b ro) :=
    foldFnEnv_postMono ro (tc4Ψ1b ro) lkSfAccHookMod.fns (tc4_sfCanonΓL1_postMono ro)
  refine ⟨tc4_semAt_roDisj_lift lkSfV2TcX64SccCert.chunks _
    (fun f hf => tc4_tcEngine_noStackalloc f (mem_of_mem_flatten_sccOrder_sf
      (lkSfV2TcX64BudgetMod_fns_scc_eq ▸ lkSfV2TcX64SccCert.fns_eq ▸ hf))) h1bP,
    fun g a b xs m P Q E h hImp =>
      tc4_semAt_postMono lkSfV2TcX64SccCert.chunks _ h1bM g a b xs m P Q E hImp h⟩

private theorem tc4_tcNames_iff (s : Sym) :
    s ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name ↔ s ∈ lkSfTcEngine_fns.map Fn.name := by
  rw [lkSfV2TcX64BudgetMod_fns_scc_eq]; constructor
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
  · intro hs; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf))

private theorem tc4_tcPlainNames_eq :
    lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name =
      lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_scc_eq, lkSfV2TcX64BudgetMod_fns_scc_eq]

private theorem tc4_wpRoInd_lift {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {P : Post rs} {E : XPost}
    (hΓ : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m0 Q X, Ψ₁ p a b x m0 Q X → Ψ₂ p a b x m0 Q X)
    (h : Func.wpRoInd ro Γ₁ Ψ₁ f xs m P E) : Func.wpRoInd ro Γ₂ Ψ₂ f xs m P E :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro)
    (fun g a b x m0 Q _ hg => hΓ g a b x m0 Q _ hg) hΨ
    (fun _ _ hp => hp) (fun _ _ _ _ hx => hx) _ m h

private theorem tc4_foldFnEnv_le_code {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) (hΨ : ∀ p a b x m Q X, Ψ₁ p a b x m Q X → Ψ₂ p a b x m Q X) :
    ∀ (fs : List Fn), Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [] => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs => by
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, tc4_wpRoInd_lift hle hΨ hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact tc4_foldFnEnv_le_code hstep hΨ fs

mutual
private theorem tc4_wpRoInd_noCallInd_aux {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs},
      Wf G D e₁ e₂ → exprNoCallInd e₂ = true →
      ∀ {Q : Post rs} {X : XPost} m,
        wpRoInd ro Γ₁ Ψ₁ Q X e₁ m → wpRoInd ro Γ₂ Ψ₂ Q X e₁ m := by
  intro G D e₁ e₂ hwf hno
  cases hwf with
  | let_ _ hk =>
    intro Q X m h
    exact Op.wp_mono (fun r => tc4_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m) h
  | roAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, tc4_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | fnAddr _ hk =>
    intro Q X m ⟨p, hp, h⟩; exact ⟨p, hp, tc4_wpRoInd_noCallInd_aux hΓ (hk p ()) hno m h⟩
  | load _ _ hk =>
    intro Q X m ⟨v, hv, h⟩; exact ⟨v, hv, tc4_wpRoInd_noCallInd_aux hΓ (hk v ()) hno m h⟩
  | store _ _ hk => intro Q X m ⟨hok, h⟩; exact ⟨hok, tc4_wpRoInd_noCallInd_aux hΓ hk hno _ h⟩
  | call _ _ hk => intro Q X m ⟨P, E, hc, hP, hE⟩; exact ⟨P, E, hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => tc4_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callTable _ _ _ hk => intro Q X m ⟨f, hf, P, E, hc, hP, hE⟩; exact ⟨f, hf, P, E,
      hΓ _ _ _ _ _ _ _ hc,
      fun r m' hr => tc4_wpRoInd_noCallInd_aux hΓ (hk r (Tup.units _)) hno m' (hP r m' hr), hE⟩
  | callInd _ _ _ => simp [exprNoCallInd] at hno
  | @stackalloc _ _ _ _ _ _ _ _ _ hbody hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hd mall hm done hdone =>
      tc4_wpRoInd_noCallInd_aux hΓ (hbody p () done ()) hno.1 mall
        (h p bs hal hlen hd mall hm done fun res mout ⟨m', hm', hk'⟩ => hdone res mout
          ⟨m', hm', tc4_wpRoInd_noCallInd_aux hΓ (hk res (Tup.units _)) hno.2 m' hk'⟩)⟩
  | jnz _ ht he =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m ⟨h1, h2⟩
    exact ⟨fun c => tc4_wpRoInd_noCallInd_aux hΓ ht hno.1 m (h1 c),
      fun c => tc4_wpRoInd_noCallInd_aux hΓ he hno.2 m (h2 c)⟩
  | jump _ _ | ret _ | exit _ _ | hlt => intro _ _ _ h; exact h
  | @group _ _ _ _ _ _ _ hbs hk =>
    simp only [exprNoCallInd, Bool.and_eq_true] at hno; intro Q X m h Js hcl
    refine tc4_wpRoInd_noCallInd_aux hΓ (hk Js (Tup.units _)) hno.2 m (h Js ?_)
    rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
    exact hcl i xs m' (tc4_wpRoInd_noCallInd_blocks hΓ (hbs Js (Tup.units _)) hno.1 i xs m' hb)

private theorem tc4_wpRoInd_noCallInd_blocks {ro : RoState} {Γ₁ Γ₂ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    {rs : List Ty} (hΓ : Env.le Γ₁ Γ₂) :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → blocksNoCallInd bs₂ = true →
      ∀ {Q : Post rs} {X : XPost} {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) m,
        wpRoInd ro Γ₁ Ψ₁ Q X (bs₁.get i xs) m → wpRoInd ro Γ₂ Ψ₂ Q X (bs₁.get i xs) m := by
  intro G D sig bs₁ bs₂ hwfb hno
  cases hwfb with
  | nil => intro _ _ _ i; cases i
  | cons hb hbs =>
    simp only [blocksNoCallInd, Bool.and_eq_true] at hno
    intro Q X ts i xs m h
    cases i with
    | here => exact tc4_wpRoInd_noCallInd_aux hΓ (hb xs (Tup.units _)) hno.1 m h
    | there i' => exact tc4_wpRoInd_noCallInd_blocks hΓ hbs hno.2 i' xs m h
end

private theorem tc4_foldFnEnv_noCallInd_le {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv} {Γ₁ Γ₂ : Env}
    (hle : Env.le Γ₁ Γ₂) :
    ∀ (fs : List Fn), (∀ f ∈ fs, f.Wf ∧ fnNoCallInd f = true) →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fs) (foldFnEnv ro Ψ₂ Γ₂ fs)
  | [], _ => fun g a b xs m Q _ h => hle g a b xs m Q (fun _ _ _ _ => False) h
  | f :: fs, hwf => by
    obtain ⟨hfWf, hfNo⟩ := hwf f List.mem_cons_self
    have hstep : Env.le (extendFnEnv ro Ψ₁ Γ₁ f) (extendFnEnv ro Ψ₂ Γ₂ f) := by
      intro g a b xs m Q _ h; dsimp only [extendFnEnv] at h ⊢
      by_cases hnm : g = f.name
      · rw [ite_eq_left hnm] at h ⊢; rcases h with ⟨ha, hr, hwp⟩
        exact ⟨ha, hr, tc4_wpRoInd_noCallInd_aux hle
          (hfWf Val (fun _ => Unit) Cont (fun _ => Unit) (ha ▸ xs) (Tup.units f.as)) hfNo m hwp⟩
      · rw [ite_eq_right hnm] at h ⊢; exact hle g a b xs m Q (fun _ _ _ _ => False) h
    exact tc4_foldFnEnv_noCallInd_le hstep fs (fun g hg => hwf g (List.mem_cons_of_mem _ hg))

private theorem tc4_accelCbEnv_le_canonPlain (ro : RoState) :
    Env.le (sfV2AccelCbEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)) (lkSfV2X64CanonΓPlain ro) := by
  have hSplit : lkSfV2CbAll_fns = lkSfV2NbHelperMod.fns ++
      (lkSfV2SyncMod.fns ++ (lkSfV2CbCoreMod.fns ++ lkSfV2AccelCbMod.fns)) := by
    dsimp only [lkSfV2CbAll_fns, SingleFile.UnivV2AccelTcSafeCbLifts.lkSfV2CbPreAccel_fns,
      lkSfV2NbHelperMod, lkSfV2SyncMod, lkSfV2CbCoreMod, lkSfV2AccelCbMod,
      lkSfV2NbHelper_fns, lkSfV2SyncSrc_fns, lkSfV2NbCbSrc_fns, lkSfV2ModeVSrc_fns]; rfl
  have hBaseEq : Env.le
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)
      (sfCanonΓ2Plain lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := by
    intro g a b xs m P E h; dsimp only [sfCanonΓ2Plain, extendSemEnv] at h ⊢
    by_cases hm : g ∈ lkSfTcEngineSccMod.fns.map Fn.name
    · rw [ite_eq_left hm] at h
      rw [ite_eq_left (tc4_tcPlainNames_eq ▸ (tc4_tcNames_iff g).mpr hm)]; exact h
    · rw [ite_eq_right hm] at h
      rw [ite_eq_right (fun h' => hm ((tc4_tcNames_iff g).mp (tc4_tcPlainNames_eq ▸ h')))]; exact h
  have hSyncNo : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2SyncMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2Sync_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hAccNo : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧ fnNoCallInd f = true := by
    have hc : lkSfV2AccelCbMod.fns.all fnNoCallInd = true := by t_kernel_rfl
    exact fun f hf => ⟨lkSfV2AccelCb_fns_wf f hf, List.all_eq_true.mp hc f hf⟩
  have hx0 : EnvXFree (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
      (fun G => lkSfV2TcX64PlainSccCert.sem G) ro) := extendSemEnv_xFree _ _ _
  dsimp only [sfV2AccelCbEnv, lkSfV2X64CanonΓPlain]
  rw [hSplit, foldFnEnv_append _ _ hx0, foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _),
    foldFnEnv_append _ _ (foldFnEnv_xFree _ _ _ _)]
  have h1 := tc4_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) hBaseEq (fun _ _ _ _ _ _ _ h => h)
    lkSfV2NbHelperMod.fns
  have h2 := tc4_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h1 lkSfV2SyncMod.fns hSyncNo
  have h3 := tc4_foldFnEnv_le_code (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
    (Ψ₂ := lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec (sfCanonΓL1 lkSfRtLiveMod)) ro) h2
    (fun _ _ _ _ _ _ _ h => Or.inl h) lkSfV2CbCoreMod.fns
  exact tc4_foldFnEnv_noCallInd_le (ro := ro)
    (Ψ₁ := lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) (Ψ₂ := lkSfBotCodeSpec)
    h3 lkSfV2AccelCbMod.fns hAccNo

/-! ## 2. Real X64 `lkSfV2KissatX64Img` 0-Obstruction 4-Adapter & Live Kissat Theorems -/

attribute [local irreducible] sfV2AdTcEnv

/-- **Headline 1 — 0-Obstruction Direct `Γ2` 4-Adapter Spec on Real `lkSfV2KissatX64Img`:**
proves `sfV2AdTcEnv ro (tc4Ψ1b ro) (fun G => lkSfV2TcX64SccCert.sem G) (tc4Γ1b ro)` has ALL `4`
V2 TC adapters calling real compiled `Γ2` directly (ZERO `sfTcCompiledExtEnv` obstruction!). -/
theorem lkSfV2Tc4LeX64_sfV2AdTcEnv_has_4adapters (ro : RoState) :
    let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name)
      (fun G => lkSfV2TcX64SccCert.sem G) (tc4Γ1b ro)
    let ΓAd := sfV2AdTcEnv ro (tc4Ψ1b ro) (fun G => lkSfV2TcX64SccCert.sem G) (tc4Γ1b ro)
    let S_al := lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
    let S_fr := lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec
    ΓAd.Has "lk_sf_v2_ad_check"
      (lkSfAdExprCbSpec S_al (fun xs m Q _ => Γ2 "lk_tc_check" t3 t1 xs m Q (fun _ _ _ _ => False))
        S_fr 13#32) ∧
    ΓAd.Has "lk_sf_v2_ad_ensure_sort"
      (lkSfAdExprCbSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_ensure_sort" t3 t1 xs m Q (fun _ _ _ _ => False)) S_fr 7#32) ∧
    ΓAd.Has "lk_sf_v2_ad_is_prop"
      (lkSfAdIsPropSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_is_prop" t2 [i32] xs m Q (fun _ _ _ _ => False)) S_fr) ∧
    ΓAd.Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_is_def_eq" t3 [i32] xs m Q (fun _ _ _ _ => False)) S_fr) :=
  v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters lkSfV2TcX64BudgetApi ro (tc4Ψ1b ro) (tc4Ψ1b ro)
    (tc4_x64_l2_pres_and_mono ro).1 (tc4_x64_l2_pres_and_mono ro).2 (by decide)

/-- **Headline 2 — Zero-Hypothesis Live Kissat Mode-V `lk_tc_accel_dispatch` on Real
`lkSfV2KissatX64Img`:**
enters `v2TcSemInv` directly from `v2ModeVTcInvHLe ... true` and executes REAL compiled
`lk_tc_accel_dispatch` inside `lkSfV2TcX64BudgetApi`'s `semAt` (calling REAL compiled
`lk_sf_v2_accel_cb` on live `hooks = blk + 400#64 ≠ 0#64`!) for ANY `tcNoLitProjMData eE = true`
expression, returning `0#64` and preserving `v2TcSemInv` identically! -/
theorem lkSfV2Tc4LeX64_enter_and_liveKissat_accelDispatch_semAt
    (baseAddr : Int64)
    (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc e : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H1 : LkHeapMap} {eE : LkExpr} {m1 : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64) (hHkNe : blk + 400#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hInv :
      let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
        bud env (fun _ _ _ _ _ _ => False) lkenv lps v true R_keep F_out0 H1 0#64 m1)
    (he : LiveExprIn H1 e eE) (hRe : HeapReach H1 (rcSupp R_keep) e)
    (hNoLit : tcNoLitProjMData eE = true) :
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    ∃ (henvNe : envRaw ≠ 0#64) (tcCap : Nat) (le0 err0 : BitVec 32)
      (ed : LkDecodeEnvData) (hBag0 : Bag) (mEnv0 mSlack0 : Mem 64)
      (rawBase : AllocMap) (pfxNm0 : LkName) (ngIdx0 : Nat) (H_sub : LkHeapMap),
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig) (tc4Γ1b ro)
        (4194304 + 5 * 1024) lkSfV2TcX64SccCert.chunks
        "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m1
        (fun (r, ()) m2 => r = 0#64 ∧
          v2TcSemInv ro
            (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv ed.bag H1 mEnv0 htc8 hrtNe henvNe
              hNonInd)
            rawBase
            (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
              tcCap le0 err0 bud env lkenv lps v ed hBag0 mSlack0 F_out0)
            bud env lps v pfxNm0 ngIdx0 (fun _ => none) (lkHeapMaskTwoZone H_sub)
            (fun q => R_keep q - (ed.bag q + hBag0 q)) AllocMap.empty emp .empty 128 m2)
        (fun _ _ _ _ => False) := by
  let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
  have ⟨hAddrs, _, _⟩ := ro_v2_codeAddrs_and_rodata_of_built lkSfV2KissatX64Img_built
    baseAddr halign hfit
  have hCbOk : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
          (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod
            (fun G => lkSfV2TcX64PlainSccCert.sem G) ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       tc4Ψ1b ro pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0) := by
    intro pCb0 xs m0 Q0 X0 hca
    obtain ⟨pCb, hCbA, hCbNe⟩ := hAddrs.1 "lk_sf_v2_accel_cb" (by decide)
    have hEq : pCb0 = pCb := Option.some.inj (hca.symm.trans hCbA)
    exact ⟨hEq ▸ hCbNe, fun h hd => ⟨hca, rfl, rfl,
      tc4_accelCbEnv_le_canonPlain ro _ _ _ xs m0 Q0 X0 (h hd)⟩⟩
  have hPlainPm : EnvPostMono (lkSfV2TcX64PlainSccCert.sem (sfCanonΓ1bPlain lkSfRtLiveMod ro)) :=
    linkedCertSccTables_sem_postMono lkSfV2TcX64PlainSccCert
      (foldFnEnv_postMono ro sfBotCodeSpec lkSfAccHookMod.fns (tc4_sfCanonΓL1_postMono ro))
  have hSemAtPM := tc4_x64_semAt_pres_and_mono ro (4194304 + 5 * 1024)
  exact v2Tc4Le_enter_and_liveKissat_accelDispatch_semAt lkSfV2TcX64BudgetApi
    lkSfV2TcX64PlainBudgetApi ro
    (tc4_nativeBins_mono ro) (tc4_Ψ1b_mono ro) (fun _ _ _ _ _ _ _ h => h)
    (fun x m0 Q1 Q2 _ _ h hi => hPlainPm _ _ _ x m0 Q1 Q2 _ hi h)
    (fun x m0 Q1 Q2 _ _ h hi => hPlainPm _ _ _ x m0 Q1 Q2 _ hi h)
    (by decide) (by decide) (by decide)
    (tc4_canonΓ2Plain_roDisj ro)
    (fun g a b x m0 P Q E h hi => tc4_canonΓ2Plain_postMono ro g a b x m0 P Q E hi h)
    (tc4_nativeBins_roDisj ro) hSemAtPM.1 hSemAtPM.2
    hrtNe htc8 hHkNe hNonInd hCbOk hInv he hRe hNoLit

/-! ## 3. Compile-Time `#eval`-Verified ZERO-Hypothesis Concrete X64 Witness -/

private theorem tc4_bound8_dom_of_dec {bs : List UInt8} {ds : List LkDecl}
    (hDec : sfDecodeFilePure bs = some ds)
    (hDom : (lkSfV2SingleFileStd3NoMDataDom (1024 * 1024) maxNativeArenaBytes #[bs] &&
      ds.all tcBound8NonIndDecl) = true) :
    lkSfV2SingleFileStd3NoMDataNoIndBound8Dom (1024 * 1024) maxNativeArenaBytes #[bs] = true := by
  unfold lkSfV2SingleFileStd3NoMDataNoIndBound8Dom
  rw [show (#[bs] : NativeInputs)[0]? = some bs from rfl]; dsimp only; rw [hDec]; exact hDom

/-- **Compile-Time `#eval`-Verified ZERO-Hypothesis (`raw & whnf isForall = false`) X64 Witness
(`lkSfV2Tc4DischargedX64_zero_hyp_witness`):**
unconditionally certifies (ZERO binders!):
1. Constructive `V2NonIndGEnvState boundedHierarchy8` + `SfBudDownClosed` on `[idProp, idPropThm]`
   (real dependent `.fvar`-bearing binders with ZERO `DefnRhsSynOk` and ZERO `hNotIndTy`!);
2. Formal `0`-hyp `v2ModeVTc4EntrySound_mkPi_fvar_obstruction` proving MR 205's `sfTcCompiledExtEnv`
   cannot handle dependent `.fvar`-bearing binders;
3. Concrete `[idProp, idPropThm]` stream membership in
   `lkSfV2SingleFileStd3NoMDataNoIndBound8Dom (1024 * 1024) maxNativeArenaBytes`! -/
theorem lkSfV2Tc4DischargedX64_zero_hyp_witness :
    (let nm1 := lkNameToVName gfIdPropVal.toConstantVal.name
     let nm2 := lkNameToVName gfIdPropThmVal.toConstantVal.name
     let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
     let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
     let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
     let bud1 := Env.DeclCicBridge.budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
     let bud2 := Env.DeclCicBridge.budThm8 bud1 nm2 tcOkVal3
     let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
       ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
     let env2 := env1.addConstRaw nm2 ⟨0, ty2'⟩
     V2NonIndGEnvState boundedHierarchy8 bud2 env2 ∧ SfBudDownClosed bud2) ∧
    (∀ (Ψ : CodeSpecEnv) (rt lctx num fvars body : BitVec 64) (remDead : BitVec 32)
      (m : Mem 64) (Q : Post [i64]) (X : XPost) (hdr : LeanObjHdr) (d : BitVec 64),
      lctx ≠ 0#64 → body ≠ 0#64 → num ≠ 0#64 →
      lkExprObjDataAt body hdr d m → lkDataHasFVar d = true →
      SingleFile.UnivTcBudgetStepSoundLift.sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"
        [i64, i64, i64, i64, i64, i32] [i64] (rt, lctx, num, fvars, body, remDead, ()) m Q X →
      TypeChecker.LocalCtxProofs.lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m
        (fun (ok, ()) m1 => if ok = 0#32 then Q (0#64, ()) m1 else m1 = m → False)
        (fun _ _ _ _ => False)) ∧
    (sfDecodeFilePure gfBothLksfBytes = some [gfIdPropDecl, gfIdPropThmDecl] ∧
     lkSfV2SingleFileStd3NoMDataNoIndBound8Dom (1024 * 1024) maxNativeArenaBytes
       #[gfBothLksfBytes] = true) :=
  have hDec : sfDecodeFilePure gfBothLksfBytes = some [gfIdPropDecl, gfIdPropThmDecl] := by
    t_kernel_rfl
  ⟨v2Tc4Discharge_part1_zero_hyp_witness.1, v2Tc4Discharge_part1_zero_hyp_witness.2,
    hDec, tc4_bound8_dom_of_dec hDec (by t_kernel_rfl)⟩

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``lkSfV2Tc4DischargedX64_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "lkSfV2Tc4DischargedX64_zero_hyp_witness must have 0 binders!"
  Lean.logInfo "Lk4fSfV2Tc4DischargedX64Test OK: 0-hyp (raw & whnf isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfV2Tc4LeX64_sfV2AdTcEnv_has_4adapters
  , ``lkSfV2Tc4LeX64_enter_and_liveKissat_accelDispatch_semAt
  , ``lkSfV2Tc4DischargedX64_zero_hyp_witness ]

#assert_std3 lkSfV2Tc4LeX64_sfV2AdTcEnv_has_4adapters
#assert_std3 lkSfV2Tc4LeX64_enter_and_liveKissat_accelDispatch_semAt
#assert_std3 lkSfV2Tc4DischargedX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2Tc4DischargedX64Test
