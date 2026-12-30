/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeInfer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Semantic Discharge — Shard 2: Compiled `sfV2IndCanonPreEnv` TC-Wrapper Discharges
  (`SingleFile/UnivV2IndObsSemCloseTc`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Compiled Stage-3 `lk_v2_ind_tc_ensure_sort` on `.sort uE`
   (`v2IndSem_tcEnsureSort_sort_of_canon` — `0` semantic TC hypotheses!):**
   directly discharges **Conjunct 10 of `v2ObsWireS3TcSound`** on ANY `.sort uE` input inside
   real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` (stepping real compiled
   `lk_sf_v2_alloc_tc` → `api.step` on `lk_tc_ensure_sort` / `lean__tc_ensure_sort` /
   `lean__tc_ensure_sort_core` → `lk_sf_v2_free_tc`), preserving BOTH
   **`v2ObsWireS3CacheReady tdCicOk`** (for ANY `tdCicOk` satisfying `v2ObsWireS3TdOkProps`,
   including our `0`-hyp `v2IndSemTdCicOk`!) AND `td'.ngPfx = td.ngPfx`, and proving
   `uF.WF lps.length ∧ InBound (uF.eval v) ∧ HasTypeCastB ... xV (.sort uF)`!
2. **Compiled `lk_v2_ind_tc_whnf` on `v2ObsIsPiSort` (`v2IndSem_tcWhnf_piSort_cacheReady_of_canon`
   — `0` semantic TC hypotheses!):**
   steps real compiled `lk_v2_ind_tc_whnf` on ANY `.forallE` / `.sort` expression inside
   `sfV2IndCanonPreEnv`, preserving BOTH `v2ObsWireS3CacheReady tdCicOk` AND `td'.ngPfx = td.ngPfx`
   and returning `r = e`!
3. **Compiled Stage-3 `lk_v2_ind_tc_infer` on `.fvar fid` (`v2IndSem_tcInfer_fvar_of_canon`
   — `0` semantic TC hypotheses!):**
   upgrades `v2Obs_inferFvar_of_canon` directly to Stage-3 CIC typing soundness on ANY live
   `.fvar fid` bound in `v2ObsWireLctxOk` (covering ALL parameter-typed constructor fields of
   `Option.{u}`, `List.{u}`, `Box.{u}`, `Prod.{u,v}`, `Sum.{u,v}`!), proving
   `v2ObsExprNoLet rE = true`, `lkExprLC rE`, `TrExprS envInd lkenvTmp lps Δ rE rV`,
   `HasTypeCastB ... eV rV`, AND `∃ u, InBound (u.eval v) ∧ HasTypeCastB ... rV (.sort u)`!
4. **Reduced Stage-3 `v2ObsWireS3TcSound` Constructor (`v2IndSem_s3TcSound_of_nonSort`):**
   automatically plugs `v2IndSem_s3TdOkProps` (`6/6` cache laws) AND
   `v2IndSem_tcEnsureSort_sort_of_canon` (Conjunct 10 on `.sort`) into `v2ObsWireS3TcSound`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsSemCloseTc leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTc

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.Whnf TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpCore TypeChecker.EngineWpCore2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (VLCtx.FVarsNodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivTcDefEqDeltaWpBase (lkExprTag liveExprIn_lkObjTagSpec liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (TcCastMeta TrExprCohSub TcInferPreCastB LkExprLevelsBound lkExprLC)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeWhnf
open UnivV2IndObsFieldBridgeWhnf2a
open UnivV2IndObsFieldBridgeInfer (v2Obs_inferFvar_of_canon)
open UnivV2IndObsWireBase UnivV2IndObsWirePos UnivV2IndObsWireTcVer
open UnivV2IndObsSemCloseTdOk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Generic `v2ObsWireS3CacheReady` + `td.ngPfx` Fast-Path Wrapper Core -/

private theorem tc_easy_cacheReady_core
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    {pfxNm : LkName} {ngIdx : BitVec 64}
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {as : List Ty} {tcFn : Sym} {mkArgs : BitVec 64 → Tup Val as}
    {errFb : BitVec 32}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td)
    (he : LiveExprIn H e eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hInner : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (H1 : LkHeapMap) (td1 : LkDecodeTcStateData)
        (m1 : Mem 64),
      let ext1 := AllocMap.insert ext tcRaw tcCap
      let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
      tcRaw ≠ 0#64 → LiveExprIn H1 e eE →
      HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase))) e →
      v2HeapInv H1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1 →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro tcFn as [i64] (mkArgs tcRaw) m1
        (fun r m2 => r.1 = e ∧ LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
          v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) e) ∧
          (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty ext1 ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed.mem (H1, ext1) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2) (fun _ _ _ _ => False))
    (hQ : ∀ (r : BitVec 64) (tmpErr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
        (td' : LkDecodeTcStateData) (m' : Mem 64),
      v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td' lctxN rest F m' →
      v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' →
      td'.ngPfx = td.ngPfx →
      LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      (r = 0#64 → tmpErr' ≠ 0#32) →
      (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE) →
      Q (r, ()) m') :
    v2IndTcExprWrapSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) tcFn mkArgs errFb st Q
      m := by
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  dsimp only [v2IndTcExprWrapSpec]
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨te, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te 0#32
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmx; fperm hmx)
          (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
    have h10' := v2Obs_extSplit_dom_eq h10 hDom
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10',
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H) (rt := rt) (pool := pool) h10' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx),
      by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm0'⟩
  have hLctx0 := hPre0.2.2.2.2.2.2.2.1
  let Pinner : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    v2ObsTcWhnfNoLetOk Hx ed tdx ∧ tdCicOk pfxNm ngIdx Hx ed lctxN tdx ∧
    tdx.ngPfx = td.ngPfx ∧ LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H Hx
  have hPinnerCl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → Pinner H1 td1 :=
    fun H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1 =>
      ⟨⟨⟨fun s hs hst => absurd ((hc2 s hs).symm.trans hst) (by decide),
         fun s hs hst => absurd ((hc3 s hs).symm.trans hst) (by decide)⟩,
        ⟨fun s hs hst => absurd ((hc0 s hs).symm.trans hst) (by decide),
         fun s hs hst => absurd ((hc1 s hs).symm.trans hst) (by decide),
         fun s hs hst => absurd ((hc2 s hs).symm.trans hst) (by decide),
         fun s hs hst => absurd ((hc3 s hs).symm.trans hst) (by decide),
         fun s hs hst => absurd ((hc4 s hs).symm.trans hst) (by decide)⟩⟩,
       hProps.1 pfxNm ngIdx H1 ed lctxN td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1, hNgEq, hLeNg⟩
  have hPinnerMono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 →
      Pinner H1 td1 → Pinner H2 td1 :=
    fun hTc1 hLc1 hWf2 hle hP =>
      ⟨v2Obs_tcWhnfNoLetOk_mono hTc1 hWf2 hle hP.1,
       hProps.2.1 hTc1 hLc1 hWf2 (Nat.le_refl _) hle hP.2.1,
       hP.2.2.1,
       lkHeapLeOn_reach_trans hP.2.2.2 (hP.2.2.1 ▸ hle.anti fun _ =>
         heapReach_mono_roots fun q hq => by
           simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega)⟩
  have hMkNg : ∀ {H' : LkHeapMap} {td' : LkDecodeTcStateData},
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) H H' →
      td'.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H' →
      v2ObsTdNgenFresh pfxNm H' lctxN td' := fun hLeB hNgEq hLeNg => by
    obtain ⟨hNotNum, hAll, tdPfxNm, hTdPfx, hNe⟩ := hRdy.1
    have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        rest))) lh := fun hne => by
      cases hLctx0 with
      | nil => exact absurd rfl hne
      | cons _ hc _ _ =>
        exact TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
          omega)
    exact ⟨hNotNum, v2ObsWire_lctxAllFvarPfx_mono hLeB hLctx0 hLhR hAll, tdPfxNm,
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hTdPfx, hNe⟩
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := Pinner)
    hAlloc hPre0 (hRdy.2.imp_right fun ⟨hW, hC⟩ => ⟨hW, hC, rfl, LkHeapLeOn.refl _ H⟩)
    hPinnerCl (fun _ _ _ hTc1 hLc1 hWf2 hle hP => hPinnerMono hTc1 hLc1 hWf2 hle hP)
    (fun H1 td1 m1 hPost1 hP1 => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe _ hcap120 htcFit hextNone hle01 hEnv1 hTc1 _ hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hFr1 hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    have hPost2 : v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 15#32 H H1 ext ext ed td1 lctxN
        rest F m2 := by
      rcases hPost1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
      have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mx →
          (∀ m0, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F m0 → q ∈ m0) → q ∈ mx :=
        fun q mx hmx h0 =>
          v2Obs_fb2_cell32_dom_eq (st + 164#64) 0#32 15#32
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              sfLocalCtxMem (st + 168#64) lh ln pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
            (by unfold v2IndTcOuterMem at hmx; fperm hmx)
            (fun m0 hm0 => h0 m0 (by unfold v2IndTcOuterMem; fperm hm0))
      have h8' := v2Obs_extSplit_dom_eq h8 hDom
      have h1' : LkDecodePreservesReach (H, ext) (H1, ext)
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
          (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
            ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 15#32 F mF → q ∈ mF) :=
        ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
          (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
            v2Obs_fb2_cell32_dom_eq (st + 164#64) 15#32 0#32
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
              (by unfold v2IndTcOuterMem at hmF; fperm hmF)
              (fun m0 hm0 => hF m0 (by unfold v2IndTcOuterMem; fperm hm0)))))) hr⟩, h1.2⟩
      exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool) h8' q c hq mx
          (by unfold v2IndTcSliceMem at hmx; fperm hmx),
        by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm2⟩
    exact hQ 0#64 15#32 H1 ext td1 m2 hPost2
      ⟨hMkNg hPost1.1.2 hP1.2.2.1 hP1.2.2.2, Or.inr ⟨hP1.1, hP1.2.1⟩⟩
      hP1.2.2.1 hP1.2.2.2 (fun _ => by decide) (fun h => absurd rfl h)
  · dsimp only; rw [ite_eq_right htcNe]
    let ext1 := AllocMap.insert ext tcRaw tcCap
    let Rbase := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR he
    have he0 : e ≠ 0#64 := (v2Obs_liveExpr_ctor_s1 he1).1
    have heR1 : HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase))) e :=
      heapReach_mono_roots (fun q hq => by simp only [Rbase, rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hle01 (fun _ hx => TwoZoneReach.root hx) e
          heR)
    refine ⟨_, hInner tcRaw tcCap H1 td1 m1 htcNe he1 heR1 hInv1 hm1,
      fun r m2 ⟨hrEq, hle12a, hInv2, hm2⟩ => ?_⟩
    rcases r with ⟨rVal, ⟨⟩⟩; dsimp only at hrEq; cases hrEq
    let H2 := H1.incAtN e 1
    have hle12 : LkHeapLeOn (HeapReach H1 (rcSupp Rbase)) H1 H2 := hle12a.anti fun _ _ => trivial
    have hEnv2 := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv1
      (lkDecodePreservesOn_of_heapLeOn (hle12a.anti fun _ _ => trivial) (fun _ _ _ h => h))
      hInv2.1.1
    have hTc2 := sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc1
      (lkDecodePreservesOn_of_heapLeOn (hle12a.anti fun _ _ => trivial) (fun _ _ _ h => h))
    have hAr2 : v2EnvRecArityOk (H2, ext1) ed :=
      v2Obs_fb2_envRecArityOk_mono hEnv1 hAr1 hInv2.1.1 hle12
    have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext1) Rbase
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
      ⟨lkDecodePreservesOn_of_heapLeOn hle12 (fun _ _ _ h => h), hle12⟩
    have hBag2 : rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag Rbase)) e =
        bagAdd (v2BagOfOptPtr e) (bagAdd (v2BagOfTcTmp lh 0#64 0#64 0#64)
          (bagAdd td1.bag Rbase)) := by
      funext q; simp only [rcAdd1, v2BagOfTcTmp, v2BagOfOptPtr, he0, ↓reduceIte, bagAdd, bagSingle,
        bagEmpty]
      split <;> omega
    have hP2 : Pinner H2 td1 :=
      hPinnerMono (R1 := rest) hTc1 hLc1 hInv2.1.1 (hle12a.anti fun _ _ => trivial) hP1
    have hSwap : ∀ {Ha Hb : LkHeapMap} {P0 : Mem 64 → Prop} {mx : Mem 64},
        (td1.mem (Ha, ext1) stRaw rt pool envRaw ⋆ ed.mem (Ha, ext1) envRaw ⋆ P0) mx →
        (td1.mem (Hb, ext1) stRaw rt pool envRaw ⋆ ed.mem (Hb, ext1) envRaw ⋆ P0) mx := by
      intro Ha Hb P0 mx h
      have h1 := sep_mono (fun _ hx => v2_pos_tc_mem_mono (HA := Ha) (HB := Hb) hx)
        (by fperm h : (td1.mem (Ha, ext1) stRaw rt pool envRaw ⋆ _) mx)
      have h2 := sep_mono (fun _ hx => v2_pos_env_mem_mono (HA := Ha) (HB := Hb) hx)
        (by fperm h1 : (ed.mem (Ha, ext1) envRaw ⋆ _) mx)
      fperm h2
    have hm2' := hSwap (Ha := H1) (Hb := H2) (by fperm hm2)
    have hFr2 : LkExtFramed ext1
        (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
           0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
         td1.mem (H2, ext1) stRaw rt pool envRaw ⋆ ed.mem (H2, ext1) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := fun q c hq mx hmx =>
      hFr1 q c hq mx (by have h1 := hSwap (Ha := H2) (Hb := H1) (by fperm hmx); fperm h1)
    refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm2'; fperm hm2', ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := Pinner)
      hFree htcNe hcap120 htcFit hextNone rfl hle01 hPres12 hSplit1 hEnv2 hTc2 hAr2 hNg1
      hLctx0 hP2
      (fun H3 hLc2 hWf3 hle23 hPx => hPinnerMono (R1 := bagAdd (v2BagOfOptPtr e) rest)
        hTc2 hLc2 hWf3 hle23 hPx)
      (hBag2 ▸ hInv2) hFr2 (by fperm hm2')
      (fun H3 m3 hle23 hPost3 hP3 => ?_), fun _ _ h => h⟩
    refine v2Obs_fb2_exprTail_step hErrMap hPost3 hP3 (Or.inl ⟨he0, rfl⟩)
      (fun rOut teOut m4 hPost4 hP4 h0 hne => ?_)
    have he3 : LiveExprIn H3 e eE :=
      liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, he0, ↓reduceIte, bagSingle]; omega))
        (liveExprIn_mono_on (hle12a.anti fun _ _ => trivial) (heapClosed_reach H1 _) heR1 he1)
    exact hQ rOut teOut H3 (AllocMap.erase ext1 tcRaw) td1 m4 hPost4
      ⟨hMkNg hPost4.1.2 hP4.2.2.1 hP4.2.2.2, Or.inr ⟨hP4.1, hP4.2.1⟩⟩
      hP4.2.2.1 hP4.2.2.2 h0
      fun hrNe => by obtain ⟨hEq1, hEq2⟩ := hne hrNe; subst hEq1; subst hEq2; exact ⟨rfl, rfl, he3⟩

/-! ## 2. Compiled `lk_v2_ind_tc_ensure_sort` on `.sort uE` (`0` Semantic TC Hyps!) -/

public section

/-- **Compiled Stage-3 `lk_v2_ind_tc_ensure_sort` Discharge on `.sort uE`
(`v2IndSem_tcEnsureSort_sort_of_canon` — `0` semantic TC hypotheses!):**
directly discharges **Conjunct 10 of `v2ObsWireS3TcSound`** on ANY `.sort uE` input inside real
compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, preserving BOTH
`v2ObsWireS3CacheReady tdCicOk` AND `td'.ngPfx = td.ngPfx`! -/
theorem v2IndSem_tcEnsureSort_sort_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop}
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hmE : TcCastMeta InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp)
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
    {Δ : VLCtx} {uE : LkLevel} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td)
    (hLive : LiveExprIn H dty (.sort uE))
    (hReach : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty)
    (hTr : TrExprS envInd lkenvTmp lps Δ (.sort uE) dtyV)
    (hTyAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx xV dtyV ∧
      ∃ w, InBound (w.eval v) ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx dtyV (.sort w)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
            td'.ngPfx = td.ngPfx ∧
            ∃ (uE' : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE') ∧ lkLevelToVLevel lps uE' = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                InBound (uF.eval v) ∧
                HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                  Δ.toVCtx xV (.sort uF))) m := by
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.1
  have hMemLk : lk_tc_ensure_sort ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_ensure_sort ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemCore : lean__tc_ensure_sort_core ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk6 : minFloor + 6 * stepCost ≤ maxB := by
    have h1 : 6 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  cases hTr with
  | @sort _ _ uF huL =>
    refine ⟨_, hSound (st, dty, ()) m _ (fun _ _ _ _ => False)
      (tc_easy_cacheReady_core deps api hL2Sub ro rt pool hL1Le hB128 hProps hPre hRdy hLive
        hReach (fun tcRaw tcCap H1 td1 m1 _ he1 heR1 hInv1 hm1 => ?_)
        (fun se te' H' ext' td' m' hPost hRdy' hNgEq _ h0 hne =>
          ⟨te', H', ext', td', hPost, h0, fun hseNe => by
            obtain ⟨hte0, _, hL'⟩ := hne hseNe
            refine ⟨hte0, hRdy', hNgEq, uE, uF, hL', huL, lkLevelToVLevel_wf huL,
              fun us hlen hok => ?_⟩
            obtain ⟨hxTy, _, _, hSortTy⟩ := hTyAll us hlen hok
            exact ⟨hmE.inBound_wf.2.2 (Nat.le_succ _) (hmE.sort_inv hSortTy), hxTy⟩⟩)),
      fun _ _ h => h⟩
    have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
    have hTag := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
    have hInc := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
    have hDec := v2Obs_fb_lift_ext api ro (k := minFloor + 5 * stepCost) (by omega) (by omega)
      (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
    refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64, i64]) (bs := [i64])
      (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        lkSfAccHookMod.fns) (minFloor + 6 * stepCost) "lk_tc_ensure_sort" [i64, i64, i64] [i64]
        xs m' Q' (fun _ _ _ _ => False))
      deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
      (fun xs m' Q' _ hs => deps.hSemPlainXMono _
        (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
        (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
          (api.hbmono _ (minFloor + 6 * stepCost) maxB hk6 _ _ _ _ _ _ _ hs)))
      (tcRaw, dty, dty, ()) m1 _ _ ?_
    refine api.step (k := minFloor + 6 * stepCost) hMemLk (by omega) (by omega) hk6 ?_
    rw [show minFloor + 6 * stepCost - stepCost = minFloor + 5 * stepCost by omega]
    refine lk_tc_ensure_sort_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
    let Qmid : Post tExpE := fun (ok, r, err, ()) m2 => ok = true ∧ r = dty ∧ err = 0#32 ∧
      LkHeapLeOn (fun _ => True) H1 (H1.incAtN dty 1) ∧
      v2HeapInv (H1.incAtN dty 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) dty) ∧
      (LkTwoZoneExtInv rt (H1.incAtN dty 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
        ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2
    refine ⟨stRaw, _, by unfold sfTcMem at hm1; fperm hm1, rt, _,
      by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, Qmid, ?_, ?_⟩
    · refine api.step (k := minFloor + 5 * stepCost) hMemLean (by omega) (by omega) (by omega) ?_
      rw [show minFloor + 5 * stepCost - stepCost = minFloor + 4 * stepCost by omega]
      refine lean__tc_ensure_sort_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 Qmid _ ?_
      refine ⟨Qmid, ?_, fun _ _ h => h⟩
      refine api.step (k := minFloor + 4 * stepCost) hMemCore (by omega) (by omega) (by omega) ?_
      rw [show minFloor + 4 * stepCost - stepCost = minFloor + 3 * stepCost by omega]
      refine lean__tc_ensure_sort_core_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 Qmid _ ?_
      have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
      refine ⟨fun r mx => r.1 = 3#32 ∧ m1 = mx,
        hTag (dty, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he1 ⟨rfl, rfl⟩), ?_⟩
      rintro ⟨tg, ⟨⟩⟩ mx ⟨rfl, rfl⟩
      dsimp only; rw [ite_eq_left rfl]
      refine ⟨fun () m2 => LkHeapLeOn (fun _ => True) H1 (H1.incAtN dty 1) ∧
          v2HeapInv (H1.incAtN dty 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
            (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) dty) ∧
          (LkTwoZoneExtInv rt (H1.incAtN dty 1) LkPersistMap.empty
            (AllocMap.insert ext tcRaw tcCap) ⋆
            sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
              0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
            td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
            ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
            region (tcRaw + 120#64) (tcCap - 120) ⋆
            v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2,
        hInc (dty, ()) m1 _ _ (v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH he1)
          (Or.inr (Or.inr heR1))
          (by fperm hm1) fun m2 hSub2 hInv2 hm2 => ⟨hSub2, hInv2, by fperm hm2⟩), ?_⟩
      rintro ⟨⟩ m2 ⟨hSub2, hInv2, hm2⟩; exact ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
    · rintro ⟨_, _, _, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m3 => m3 = m2,
        hDec (rt, 1#64, ()) m2 _ _ (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
        ?_⟩
      rintro _ m3 rfl; exact ⟨trivial, hSub2, hInv2, hm2⟩

/-! ## 3. Compiled `lk_v2_ind_tc_whnf` on `v2ObsIsPiSort` Preserving `v2ObsWireS3CacheReady` -/

/-- **Compiled `lk_v2_ind_tc_whnf` Discharge on `v2ObsIsPiSort`
(`v2IndSem_tcWhnf_piSort_cacheReady_of_canon` — `0` semantic TC hypotheses!):**
steps real compiled `lk_v2_ind_tc_whnf` on ANY `.forallE` / `.sort` expression inside
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`, preserving BOTH
`v2ObsWireS3CacheReady tdCicOk` AND `td'.ngPfx = td.ngPfx`, and returning `r = e`! -/
theorem v2IndSem_tcWhnf_piSort_cacheReady_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {tdCicOk : LkName → BitVec 64 → LkHeapMap → LkDecodeEnvData → List (BitVec 64) →
      LkDecodeTcStateData → Prop}
    (hProps : v2ObsWireS3TdOkProps rt pool tdCicOk)
    {st e envRaw stRaw lh ln : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
    {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hRdy : v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H envRaw ed lctxN td)
    (he : LiveExprIn H e eE) (hPiS : v2ObsIsPiSort eE = true)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsWireS3CacheReady tdCicOk pfxNm ngIdx H' envRaw ed lctxN td' ∧
          td'.ngPfx = td.ngPfx ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧ r = e ∧ LiveExprIn H' r eE)) m := by
  have hSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).1
  have hMemLk : lk_tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hMemLean : lean__tc_whnf ∈ lkSfTcEngineSccMod.fns := v2Obs_fb2_mem_core_fns (by
    dsimp only [lkTcCoreRecFns]; repeat (first | exact List.mem_cons_self | apply
      List.mem_cons_of_mem))
  have hk5 : minFloor + 5 * stepCost ≤ maxB := by
    have h1 : 5 * stepCost ≤ sfTcSoundBudgetC 0 * (128 + 1) * stepCost :=
      Nat.mul_le_mul_right stepCost (by decide)
    omega
  refine ⟨_, hSound (st, e, ()) m _ (fun _ _ _ _ => False)
    (tc_easy_cacheReady_core deps api hL2Sub ro rt pool hL1Le hB128 hProps hPre hRdy he heR
      (fun tcRaw tcCap H1 td1 m1 _ he1 heR1 hInv1 hm1 => ?_)
      (fun r te' H' ext' td' m' hPost hRdy' hNgEq _ h0 hne =>
        ⟨te', H', ext', td', hPost, hRdy', hNgEq, h0, hne⟩)),
    fun _ _ h => h⟩
  have hC := sfAssemblyCore_compiledCalleeEnv sfBotCodeSpec
  have hTag := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has)
  have hInc := v2Obs_fb_lift_ext api ro (k := minFloor + 3 * stepCost) (Nat.le_refl _) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hRtCore.inc_has)
  have hDec1 := v2Obs_fb_lift_ext api ro (k := minFloor + 4 * stepCost) (by omega) (by omega)
    (by decide) (by decide) (by decide) (sfMpzBoundLe_lift_asm hC.hDecExt)
  refine v2Obs_fb2_lift_l2_to_canon (as := [i64, i64]) (bs := [i64])
    (S := fun xs m' Q' _ => semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
      lkSfAccHookMod.fns) (minFloor + 5 * stepCost) "lk_tc_whnf" [i64, i64] [i64] xs m' Q'
      (fun _ _ _ _ => False))
    deps hL2Sub ro hL1Le (List.mem_map_of_mem hMemLk) (by decide) (fun _ _ _ _ h => h)
    (fun xs m' Q' _ hs => deps.hSemPlainXMono _
      (v2Obs_envXFree_to_xMono (foldFnEnv_xFree _ _ _ _)) _ _ _ _ _ _ _ _
      (fun _ _ _ _ h => h.elim) (api.hsem _ _ _ _ _ _ _ _
        (api.hbmono _ (minFloor + 5 * stepCost) maxB hk5 _ _ _ _ _ _ _ hs)))
    (tcRaw, e, ()) m1 _ _ ?_
  refine api.step (k := minFloor + 5 * stepCost) hMemLk (by omega) (by omega) hk5 ?_
  rw [show minFloor + 5 * stepCost - stepCost = minFloor + 4 * stepCost by omega]
  refine lk_tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
  refine ⟨stRaw, _, by unfold sfTcMem at hm1; fperm hm1, rt, _,
    by unfold LkDecodeTcStateData.mem at hm1; fperm hm1,
    fun (ok, r, err, ()) m2 => ok = true ∧ r = e ∧ err = 0#32 ∧
      LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
      v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
        (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
      (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
        sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
        td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
        ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2, ?_,
    fun ⟨ok, r, err, ⟨⟩⟩ m2 ⟨hok, hr, herr, h1, h2, h3⟩ => by
      subst hok; subst hr; subst herr; simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨fun _ m3 => m3 = m2,
        hDec1 (rt, 1#64, ()) m2 _ _ (Or.inl (Or.inr (by simp [lkDecNonFreeSpec, isTaggedScalar]))),
        ?_⟩
      rintro _ m3 rfl; exact ⟨trivial, h1, h2, h3⟩⟩
  refine api.step (k := minFloor + 4 * stepCost) hMemLean (by omega) (by omega) (by omega) ?_
  rw [show minFloor + 4 * stepCost - stepCost = minFloor + 3 * stepCost by omega]
  refine lean__tc_whnf_wp _ _ (fun _ _ _ _ _ _ _ h => h) _ m1 _ _ ?_
  refine ⟨0#32, _, by unfold sfTcMem sfKernelDiagMem at hm1; fperm hm1, ?_⟩
  dsimp only; rw [ite_eq_right (fun h : (0#32 : BitVec 32) ≠ 0#32 => h rfl)]
  have hLh1 := lkTwoZoneExt_to_liveHeapInv (by fperm hm1) hInv1.1.2.2.2.2.2.1
  refine ⟨fun r mx => r.1 = BitVec.ofNat 32 (lkExprTag eE) ∧ m1 = mx,
    hTag (e, ()) m1 _ _ (liveExprIn_lkObjTagSpec hLh1 he1 ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨tg, ⟨⟩⟩ mx ⟨htg, rfl⟩
  have htg' : tg = BitVec.ofNat 32 (lkExprTag eE) := htg; subst htg'
  cases eE with
  | sort _ | forallE _ _ _ _ =>
    rw [ite_eq_left (by dsimp only [lkExprTag]; decide)]
    refine ⟨fun () m2 => LkHeapLeOn (fun _ => True) H1 (H1.incAtN e 1) ∧
        v2HeapInv (H1.incAtN e 1) (rcAdd1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td1.bag
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))) e) ∧
        (LkTwoZoneExtInv rt (H1.incAtN e 1) LkPersistMap.empty (AllocMap.insert ext tcRaw tcCap) ⋆
          sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
            0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
          td1.mem (H1, AllocMap.insert ext tcRaw tcCap) stRaw rt pool envRaw ⋆
          ed.mem (H1, AllocMap.insert ext tcRaw tcCap) envRaw ⋆
          region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2,
      hInc (e, ()) m1 _ _ (v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH he1) (Or.inr (Or.inr heR1))
        (by fperm hm1) fun m2 hSub2 hInv2 hm2 => ⟨hSub2, hInv2, by fperm hm2⟩), ?_⟩
    rintro ⟨⟩ m2 ⟨hSub2, hInv2, hm2⟩; exact ⟨rfl, rfl, rfl, hSub2, hInv2, hm2⟩
  | _ => cases hPiS

/-! ## 4. Compiled Stage-3 `lk_v2_ind_tc_infer` on `.fvar fid` (`0` Semantic TC Hyps!) -/

private theorem tc_lookupFVar_of_split :
    ∀ {pfx tl : List (Option LkName × VLocalDecl)} {fid : LkName} {A : VExpr},
      VLCtx.FVarsNodup (pfx ++ (some fid, .vlam A) :: tl) →
      (∀ entry ∈ pfx, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      vLCtxLookupFVar (pfx ++ (some fid, .vlam A) :: tl) fid = some (.bvar pfx.length)
  | [], _, fid, _, _, _ => by simp [vLCtxLookupFVar]
  | (some f0, .vlam B) :: rest, tl, fid, A, hNd, hLam => by
    have hNe : f0 ≠ fid := fun heq => by
      subst heq
      exact hNd.1 (some f0, .vlam A) (List.mem_append_right rest List.mem_cons_self) rfl
    have hBeq : (f0 == fid) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [List.cons_append, vLCtxLookupFVar, hBeq, Bool.false_eq_true, ↓reduceIte]
    rw [tc_lookupFVar_of_split hNd.2 (fun e he => hLam e (List.mem_cons_of_mem _ he))]
    simp [Option.map, VExpr.liftN]
  | (none, .vlam B) :: rest, tl, fid, A, hNd, hLam => by
    simp only [List.cons_append, vLCtxLookupFVar]
    rw [tc_lookupFVar_of_split (pfx := rest) hNd (fun e he => hLam e (List.mem_cons_of_mem _ he))]
    simp [Option.map, VExpr.liftN]
  | (_, .vlet _ _) :: _, _, _, _, _, hLam =>
    False.elim (hLam _ List.mem_cons_self)

private theorem tc_vctx_of_vlam_append :
    ∀ {pfx tl : List (Option LkName × VLocalDecl)},
      (∀ entry ∈ pfx, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      VLCtx.toVCtx ⟨pfx ++ tl⟩ = (VLCtx.toVCtx ⟨pfx⟩) ++ (VLCtx.toVCtx ⟨tl⟩) ∧
      (VLCtx.toVCtx ⟨pfx⟩).length = pfx.length
  | [], _ => fun _ => ⟨rfl, rfl⟩
  | (_, .vlam _) :: rest, tl => fun hLam => by
    have ⟨h1, h2⟩ := tc_vctx_of_vlam_append (pfx := rest) (tl := tl)
      (fun e he => hLam e (List.mem_cons_of_mem _ he))
    exact ⟨by simpa [VLCtx.toVCtx, vLCtxToVCtx] using h1,
      by simp only [VLCtx.toVCtx, vLCtxToVCtx, List.length_cons] at h2 ⊢; omega⟩
  | (_, .vlet _ _) :: _, _ => fun hLam => False.elim (hLam _ List.mem_cons_self)

private theorem tc_vlookup_append :
    ∀ (pre suf : List VExpr) (A : VExpr),
      VLookup (pre ++ A :: suf) pre.length (A.liftN (pre.length + 1) 0)
  | [], suf, A => .zero
  | B :: pre, suf, A => by
    have h1 := VLookup.succ (A := B) (tc_vlookup_append pre suf A)
    simpa [VExpr.liftN_liftN_same, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1

private theorem tc_ctxWf_prefix_lookup {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    ∀ {pre suf : List VExpr} {A : VExpr},
      CtxWfCastB InBound bud env oc U v (pre ++ A :: suf) →
      HasTypeCastB InBound bud env oc U v (pre ++ A :: suf) (.bvar pre.length)
        (A.liftN (pre.length + 1) 0) ∧
      ∃ u, InBound (u.eval v) ∧
        HasTypeCastB InBound bud env oc U v (pre ++ A :: suf) (A.liftN (pre.length + 1) 0)
          (.sort u)
  | [], suf, A, hWf => by
    cases hWf with
    | @cons _ _ u0 _ hBu hTy =>
      have hLift : CtxLift 0 1 suf ([A] ++ suf) := .zero rfl
      have hTy1 : HasTypeCastB InBound bud env oc U v (A :: suf) (A.liftN 1 0) (.sort u0) := by
        simpa [HasTypeCastB, VExpr.liftN] using IsDefEqCastB.liftN hcl hcur hLift hTy
      exact ⟨.bvar (tc_vlookup_append [] suf A), u0, hBu, hTy1⟩
  | B :: pre, suf, A, hWf => by
    cases hWf with
    | cons hWfTail _ _ =>
      obtain ⟨_, u, hBu, hTyTail⟩ := tc_ctxWf_prefix_lookup hcl hcur hWfTail
      have hLift : CtxLift 0 1 (pre ++ A :: suf) ([B] ++ (pre ++ A :: suf)) := .zero rfl
      have hTy1 : HasTypeCastB InBound bud env oc U v (B :: pre ++ A :: suf)
          (A.liftN ((B :: pre).length + 1) 0) (.sort u) := by
        simpa [HasTypeCastB, VExpr.liftN, VExpr.liftN_liftN_same, Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using IsDefEqCastB.liftN hcl hcur hLift hTyTail
      exact ⟨.bvar (tc_vlookup_append (B :: pre) suf A), u, hBu, hTy1⟩

private theorem tc_exprNoLet_of_eqv :
    ∀ {a b : LkExpr}, a.eqv b = true → v2ObsExprNoLet a = true → v2ObsExprNoLet b = true := by
  intro a; induction a with
  | bvar _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | fvar _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | mvar _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | sort _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | const _ _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | lit _ =>
    intro b h _; cases b <;> first | rfl | (simp [LkExpr.eqv, LkExpr.eqWith] at h)
  | app f1 a1 ihf iha =>
    intro b h hnl; cases b with
    | app f2 a2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at hnl ⊢
      exact ⟨ihf h.1 hnl.1, iha h.2 hnl.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | lam _ d1 b1 _ ihd ihb =>
    intro b h hnl; cases b with
    | lam _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at hnl ⊢
      exact ⟨ihd h.1 hnl.1, ihb h.2 hnl.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | forallE _ d1 b1 _ ihd ihb =>
    intro b h hnl; cases b with
    | forallE _ d2 b2 _ =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.and_eq_true] at h
      simp only [v2ObsExprNoLet, Bool.and_eq_true] at hnl ⊢
      exact ⟨ihd h.1 hnl.1, ihb h.2 hnl.2⟩
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | letE _ _ _ _ _ => intro _ _ hnl; cases hnl
  | mdata _ x1 ih =>
    intro b h hnl; cases b with
    | mdata _ x2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      exact ih (b := x2) h.2 hnl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h
  | proj _ _ x1 ih =>
    intro b h hnl; cases b with
    | proj _ _ x2 =>
      simp only [LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true] at h
      exact ih (b := x2) h.2 hnl
    | _ => simp [LkExpr.eqv, LkExpr.eqWith] at h

private theorem tc_lookupFVar_mem_entries :
    ∀ {es : List (Option LkName × VLocalDecl)} {fid : LkName} {eV : VExpr},
      vLCtxLookupFVar es fid = some eV →
      (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      ∃ pfx A tl, es = pfx ++ (some fid, .vlam A) :: tl
  | [], _, _, h, _ => by simp [vLCtxLookupFVar] at h
  | (some f0, .vlam A) :: rest, fid, _, h, hLam => by
    unfold vLCtxLookupFVar at h
    by_cases he : f0 == fid
    · exact ⟨[], A, rest, by rw [eq_of_beq he]; rfl⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨_, hw, _⟩ := h
      obtain ⟨pfx, B, tl, hSpl⟩ := tc_lookupFVar_mem_entries hw
        (fun e he => hLam e (List.mem_cons_of_mem _ he))
      exact ⟨(some f0, .vlam A) :: pfx, B, tl, by simp [hSpl]⟩
  | (none, .vlam A) :: rest, fid, _, h, hLam => by
    unfold vLCtxLookupFVar at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, hw, _⟩ := h
    obtain ⟨pfx, B, tl, hSpl⟩ := tc_lookupFVar_mem_entries hw
      (fun e he => hLam e (List.mem_cons_of_mem _ he))
    exact ⟨(none, .vlam A) :: pfx, B, tl, by simp [hSpl]⟩
  | (_, .vlet _ _) :: _, _, _, _, hLam => False.elim (hLam _ List.mem_cons_self)

/-- **Compiled Stage-3 `lk_v2_ind_tc_infer` Discharge on `.fvar fid`
(`v2IndSem_tcInfer_fvar_of_canon` — `0` semantic TC hypotheses!):**
directly discharges compiled `lk_v2_ind_tc_infer` on ANY live `.fvar fid` bound in
`v2ObsWireLctxOk` inside real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro`
(covering ALL parameter-typed constructor fields of `Option.{u}`, `List.{u}`, `Box.{u}`,
`Prod.{u,v}`, `Sum.{u,v}`!), returning `v2IndTcPost`, `v2ObsTcCachesReady`, `v2ObsExprNoLet rE =
true`, `lkExprLC rE`, `TrExprS envInd lkenvTmp lps Δ rE rV`, AND `HasTypeCastB ... eV rV ∧
∃ u, InBound (u.eval v) ∧ HasTypeCastB ... rV (.sort u)`! -/
theorem v2IndSem_tcInfer_fvar_of_canon
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop}
    {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {Δ : VLCtx} {fid : LkName} {eV : VExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCl : envInd.Closed)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAllCd : v2ObsLctxAllCdeclNoLet H lctxN)
    (hNoDup : v2ObsLctxNoDup H lctxN)
    (hLctxOk : v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ)
    (hNamed : ∀ entry ∈ Δ.entries, ∃ f A, entry = (some f, .vlam A))
    (hRdy : v2ObsTcCachesReady H envRaw ed lctxN td)
    (he : LiveExprIn H e (.fvar fid))
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (hTr : TrExprS envInd lkenvTmp lps Δ (.fvar fid) eV) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          v2ObsTcCachesReady H' envRaw ed lctxN td' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
              TrExprS envInd lkenvTmp lps Δ rE rV ∧
              ∀ us, us.length = lps.length → okInd us →
                let v := fun i => us.getD i 0
                HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                  Δ.toVCtx eV rV ∧
                ∃ u, InBound (u.eval v) ∧
                  HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                    Δ.toVCtx rV (.sort u))) m := by
  cases hTr with
  | fvar hlu =>
    obtain ⟨pfx, A, tl, hSpl⟩ := tc_lookupFVar_mem_entries hlu hLctxOk.2.2.1
    obtain ⟨tyE, hFvarTy, hTrTy⟩ := hLctxOk.2.2.2.1 pfx fid A tl hSpl
    have hInf := v2Obs_inferFvar_of_canon deps api hL2Sub ro rt pool hL1Le hB128
    have hTyProps : v2ObsExprNoLet tyE = true ∧ tyE.structLooseBVarRange = 0 := by
      obtain ⟨p, dp, np, ip, fp, up, tp, _, _, _, hp, hcP, hcD, _, _, _, ht⟩ := hFvarTy
      obtain ⟨dp0, np0, _, hcP0, _, _, _, tp0, _, ty0, hcD0, ht0, hNl0, hLc0, _⟩ := hAllCd p hp
      have hDet : ∀ {q t1 t2 os1 os2 sc1 sc2},
          LkTwoZoneCtor H LkPersistMap.empty q t1 os1 sc1 →
          LkTwoZoneCtor H LkPersistMap.empty q t2 os2 sc2 → os1 = os2 := fun ha hb => by
        rcases ha.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hb.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
          · cases h
        · cases h
      have hOsP := hDet hcP hcP0; injection hOsP with hdpEq _; subst hdpEq
      have hOsD := hDet hcD hcD0
      injection hOsD with _ h1'; injection h1' with _ h2'; injection h2' with _ h3'
      injection h3' with htpEq _; subst htpEq
      have hEq := liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 ht ht0
      subst hEq; exact ⟨hNl0, hLc0⟩
    have hEvEq : eV = .bvar pfx.length := by
      have hLu2 := tc_lookupFVar_of_split (hSpl ▸ hLctxOk.2.1)
        (fun entry he => hLctxOk.2.2.1 entry (hSpl ▸ List.mem_append_left _ he))
      rw [← hSpl] at hLu2
      exact Option.some.inj (hlu.symm.trans hLu2)
    have hTrWeak : TrExprS envInd lkenvTmp lps Δ tyE (A.liftN (pfx.length + 1) 0) := by
      have hNd' : VLCtx.FVarsNodup ((pfx ++ [(some fid, .vlam A)]) ++ tl) := by
        simpa [List.append_assoc] using hSpl ▸ hLctxOk.2.1
      have hAllNamed : ∀ entry ∈ pfx ++ [(some fid, .vlam A)],
          ∃ f B, entry = (some f, .vlam B) := fun entry he =>
        hNamed entry (hSpl ▸ by simpa [List.append_assoc] using List.mem_append_left tl he)
      have hW := v2ObsWire_trExprS_weaken_ext (Δsub := ⟨tl⟩) hCl hNd' hAllNamed hTyProps.2 hTrTy
      have hΔEq : ({ entries := (pfx ++ [(some fid, .vlam A)]) ++ tl } : VLCtx) = Δ := by
        cases Δ; dsimp only at hSpl; simp only [List.append_assoc, List.singleton_append]
        exact congrArg VLCtx.mk hSpl.symm
      rw [hΔEq, List.length_append, List.length_singleton] at hW
      exact hW
    refine v2Obs_call1_of_has hInf ⟨envRaw, stRaw, lh, ln, tmpErr, H, ext, ed, td, lctxN, rest,
      fid, tyE, F, hPre, he, hNoDup, hFvarTy, hRdy, heR,
      fun r te' H' ext' td' m' hPost hRdy' h0 hne =>
        ⟨te', H', ext', td', hPost, hRdy', h0, fun hrNe => ?_⟩⟩
    obtain ⟨hte0, rE, hrL, hEqv⟩ := hne hrNe
    have hNlR : v2ObsExprNoLet rE = true := tc_exprNoLet_of_eqv hEqv hTyProps.1
    have hLcR : lkExprLC rE := (v2Obs_eqv_bvarRange hEqv).symm.trans hTyProps.2
    have hTrR : TrExprS envInd lkenvTmp lps Δ rE (A.liftN (pfx.length + 1) 0) :=
      v2Obs_eqv_trExprS hEqv hTrWeak
    refine ⟨hte0, rE, A.liftN (pfx.length + 1) 0, hrL, hNlR, hLcR, hTrR, fun us hlen hok => ?_⟩
    have hWfΔ := hLctxOk.2.2.2.2 us hlen hok
    have hCtxEq : Δ.toVCtx = VLCtx.toVCtx ⟨pfx⟩ ++ A :: VLCtx.toVCtx ⟨tl⟩ := by
      have ⟨hAp, _⟩ := tc_vctx_of_vlam_append (pfx := pfx) (tl := (some fid, .vlam A) :: tl)
        (fun entry he => hLctxOk.2.2.1 entry (hSpl ▸ List.mem_append_left _ he))
      have hΔEq : Δ.toVCtx = VLCtx.toVCtx ⟨pfx ++ (some fid, .vlam A) :: tl⟩ := by
        cases Δ; dsimp only at hSpl; rw [hSpl]
      rw [hΔEq, hAp]; rfl
    have hLenPfx : (VLCtx.toVCtx ⟨pfx⟩).length = pfx.length :=
      (tc_vctx_of_vlam_append (pfx := pfx) (tl := (some fid, .vlam A) :: tl)
        (fun entry he => hLctxOk.2.2.1 entry (hSpl ▸ List.mem_append_left _ he))).2
    rw [hEvEq, hCtxEq, ← hLenPfx]
    exact tc_ctxWf_prefix_lookup hCl (fun h => False.elim h) (hCtxEq ▸ hWfΔ)

/-! ## 5. Reduced Stage-3 `v2ObsWireS3TcSound` Constructor -/

/-- **Reduced `v2ObsWireS3TcSound` Constructor (`v2IndSem_s3TcSound_of_nonSort`):**
automatically discharges ALL `6/6` cache laws (`v2ObsWireS3TdOkProps` via `v2IndSem_s3TdOkProps`)
AND Conjunct 10 (`lk_v2_ind_tc_ensure_sort`) on ALL `.sort uE` inputs (via
`v2IndSem_tcEnsureSort_sort_of_canon`), reducing `v2ObsWireS3TcSound` strictly to:
- `lk_v2_ind_tc_check` (Conjunct 7),
- `lk_v2_ind_tc_is_def_eq` (Conjunct 8),
- `lk_v2_ind_tc_infer` (Conjunct 9), and
- non-`.sort` `lk_v2_ind_tc_ensure_sort` (`∀ uE, dtyE ≠ .sort uE`)! -/
theorem v2IndSem_s3TcSound_of_nonSort
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {InBound : Nat → Prop} {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {okInd : List Nat → Prop}
    (hmE : TcCastMeta InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp)
    (hChk :
      ∀ {st envRaw stRaw lh ln origTy lparams : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh .empty →
      v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
        pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H origTy origTyE → v2ObsExprNoLet origTyE = true →
      v2ObsExprNoLit origTyE = true →
      lkExprLC origTyE → origTyE.structHasFVar = false →
      origTyE.structHasExprMVar = false → origTyE.structHasLevelMVar = false →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) origTy →
      LiveLpsIn H lparams lps →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) lparams →
      (∀ us, us.length = lps.length → okInd us →
        TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
          (fun i => us.getD i 0) .empty origTyE ∧
        LkExprLevelsBound InBound budInd envInd lps (fun i => us.getD i 0) origTyE) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
        (fun chk m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln chk tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (chk = 0#64 → tmpErr' ≠ 0#32) ∧
            (chk ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
                pfxNm ngIdx H' envRaw ed lctxN td' ∧
              (∃ rE, LiveExprIn H' chk rE) ∧
              ∃ origTyV : VExpr,
                TrExprS envInd lkenvTmp lps .empty origTyE origTyV ∧
                ∀ us, us.length = lps.length → okInd us →
                  let v := fun i => us.getD i 0
                  ∃ ty0, HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False)
                    lps.length v [] origTyV ty0)) m)
    (hDefEq :
      ∀ {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
        pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H a aE → v2ObsExprNoLet aE = true → v2ObsExprNoLit aE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a →
      lkExprLC aE → TrExprS envInd lkenvTmp lps Δ aE aV →
      LiveExprIn H b bE → v2ObsExprNoLet bE = true → v2ObsExprNoLit bE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b →
      lkExprLC bE → TrExprS envInd lkenvTmp lps Δ bE bV →
      (∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ aE ∧
        TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ bE ∧
        LkExprLevelsBound InBound budInd envInd lps v aE ∧
        LkExprLevelsBound InBound budInd envInd lps v bE ∧
        ∃ u1 u2, InBound (u1.eval v) ∧ InBound (u2.eval v) ∧
          HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx aV (.sort u1) ∧
          HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx bV (.sort u2)) →
      sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
        [i32] (st, a, b, ()) m
        (fun r m1 => r.1 = 1#32 → ∀ te1 H1 ext1 td1,
          v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te1 H H1 ext ext1 ed td1 lctxN rest F m1 →
          v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
            pfxNm ngIdx H1 envRaw ed lctxN td1)
        (fun _ _ _ _ => False))
    (hInfer :
      ∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
        pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H e eE → v2ObsExprNoLet eE = true → v2ObsExprNoLit eE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
      lkExprLC eE → TrExprS envInd lkenvTmp lps Δ eE eV →
      (∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ eE ∧
        LkExprLevelsBound InBound budInd envInd lps v eE ∧
        TcInferPreCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ true eE) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
        (fun r m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (r = 0#64 → tmpErr' ≠ 0#32) ∧
            (r ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
                pfxNm ngIdx H' envRaw ed lctxN td' ∧
              ∃ (rE : LkExpr) (rV : VExpr),
                LiveExprIn H' r rE ∧ v2ObsExprNoLet rE = true ∧ lkExprLC rE ∧
                TrExprS envInd lkenvTmp lps Δ rE rV ∧
                ∀ us, us.length = lps.length → okInd us →
                  let v := fun i => us.getD i 0
                  HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                    Δ.toVCtx eV rV ∧
                  ∃ u, InBound (u.eval v) ∧
                    HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                      Δ.toVCtx rV (.sort u))) m)
    (hEsNonSort :
      ∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
        {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
        {lctxN : List (BitVec 64)} {rest : Bag} {pfxNm : LkName} {ngIdx : BitVec 64}
        {Δ : VLCtx} {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
      (∀ uE, dtyE ≠ .sort uE) →
      v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
      V2IndObsEnvTableAligned m ed lkenvTmp →
      v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
      v2ObsEnvNoLet lkenvTmp → v2ObsLctxAllCdeclNoLet H lctxN →
      v2ObsLctxFreshAt pfxNm ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      v2ObsWireLctxOk InBound budInd envInd lkenvTmp lps okInd H lctxN lh Δ →
      v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
        pfxNm ngIdx H envRaw ed lctxN td →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm td.ngIdx H lctxN) →
      LiveExprIn H dty dtyE → v2ObsExprNoLet dtyE = true →
      HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
      lkExprLC dtyE → TrExprS envInd lkenvTmp lps Δ dtyE dtyV →
      (∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        TrExprCohSub InBound budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps v Δ dtyE ∧
        HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx xV
          dtyV ∧
        ∃ w, InBound (w.eval v) ∧
          HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
            Δ.toVCtx dtyV (.sort w)) →
      v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
        (fun se m' =>
          ∃ tmpErr' H' ext' td',
            v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
              lctxN rest F m' ∧
            (se = 0#64 → tmpErr' ≠ 0#32) ∧
            (se ≠ 0#64 → tmpErr' = 0#32 ∧
              v2ObsWireS3CacheReady (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd)
                pfxNm ngIdx H' envRaw ed lctxN td' ∧
              ∃ (uE : LkLevel) (uF : VLevel),
                LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
                uF.WF lps.length ∧
                ∀ us, us.length = lps.length → okInd us →
                  let v := fun i => us.getD i 0
                  InBound (uF.eval v) ∧
                  HasTypeCastB InBound budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                    Δ.toVCtx xV (.sort uF))) m) :
    v2ObsWireS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool InBound budInd envInd lkenvTmp lps
      okInd (v2IndSemTdCicOk InBound budInd envInd lkenvTmp lps okInd) := by
  have hProps := v2IndSem_s3TdOkProps rt pool InBound budInd envInd lkenvTmp lps okInd
  refine ⟨hProps, hChk, hDefEq, hInfer, ?_⟩
  intro st envRaw stRaw lh ln dty tmpErr H ext ed td lctxN rest pfxNm ngIdx Δ dtyE xV dtyV F m
    hPre hAl hSlot hMeta hEnvNl hAllCd hFr hNd hLctxOk hRdy hTdFr hLive hNl hReach hLc hTr hTy
  cases dtyE with
  | sort uE =>
    refine v2Call1_mono (v2IndSem_tcEnsureSort_sort_of_canon deps api hL2Sub ro rt pool hL1Le hB128
      hmE hProps hPre hRdy hLive hReach hTr fun us hlen hok =>
        let ⟨_, hx, hw⟩ := hTy us hlen hok; ⟨hx, hw⟩) fun se m' h => ?_
    obtain ⟨te', H', ext', td', hPost, h0, hne⟩ := h
    exact ⟨te', H', ext', td', hPost, h0, fun hseNe =>
      let ⟨h1, h2, _, hRest⟩ := hne hseNe; ⟨h1, h2, hRest⟩⟩
  | _ =>
    exact hEsNonSort (fun _ h => by cases h) hPre hAl hSlot hMeta hEnvNl hAllCd hFr hNd hLctxOk
      hRdy hTdFr hLive hNl hReach hLc hTr hTy

end

#assert_std3 v2IndSem_tcEnsureSort_sort_of_canon
#assert_std3 v2IndSem_tcWhnf_piSort_cacheReady_of_canon
#assert_std3 v2IndSem_tcInfer_fvar_of_canon
#assert_std3 v2IndSem_s3TcSound_of_nonSort

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTc
