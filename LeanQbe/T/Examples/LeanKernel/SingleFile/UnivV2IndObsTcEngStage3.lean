/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3TdOk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Infer1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf2a
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 4b: `0`-TC-Hyp Discharge of ALL 4 Compiled Stage-3 TC Wrappers
  (`SingleFile/UnivV2IndObsTcEngStage3`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges ALL 4 compiled Stage-3 TypeChecker wrappers inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` directly from MR 207 Part 2's compiled C0
`lkSfTcEngineSccMod` (`v2SemCutAt` on Plain `hooks = 0#64`) with **ZERO TC hypotheses**,
preserving `v2IndTcEngS3CacheReady` (`v2IndTcEngTdOk` + `v2IndTcEngNgenOk`) across every call:

1. **`v2IndTcEng_s3_tcCheck_of_engine` (`lk_v2_ind_tc_check` at `Δ = .empty`):**
   `v2Rank_lkCheck` + `v2TcSemCachesValidB_reset_fvars` + `v2IndTcEngNgenOk_of_exit`!
2. **`v2IndTcEng_s3_tcIsDefEq_of_engine` (`lk_v2_ind_tc_is_def_eq` at open `Δ`):**
   `v2IndTcEngS3ExtendFvSt` + `v2Rank_lkIsDefEq` + `v2IndTcEngNgenOk_of_exit`!
3. **`v2IndTcEng_s3_tcInfer_of_engine` (`lk_v2_ind_tc_infer` at open `Δ`):**
   `v2IndTcEngS3ExtendFvSt` + `v2Rank_lkInfer` + `v2IndTcEngNgenOk_of_exit`!
4. **`v2IndTcEng_s3_tcEnsureSort_of_engine` (`lk_v2_ind_tc_ensure_sort` at open `Δ`):**
   `v2IndTcEngS3ExtendFvSt` + `v2Rank_lkEnsureSort` + `v2IndTcEngNgenOk_of_exit`!
5. **`v2IndTcEngS3TcSound` & `v2IndTcEng_s3TcSound_discharged` (`0` TC hyps!):**
   unconditional 4-wrapper Stage-3 TC-soundness package for ANY `v2IndTcEngEnvOk` Stage-3
   temporary environment `(budInd, envInd, lkenvTmp)`!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsTcEngStage3 leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.Whnf TypeChecker.DefEq TypeChecker.Infer TypeChecker.Engine
open TypeChecker.EngineWpState
open TypeChecker.EngineWpCore2 (lkTcCoreRecFns)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecMod_mem_core)
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcWhnfDeepWpBase (rcSupp rcFull)
open UnivTcTotalTermBase (LiveLctxChainMemSafe RcReachMs)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivV2SimpleIndSoundBase (v2Call1 v2EnvSub_refl)
open UnivV2SimpleIndSoundHelpers (v2IndTcCheckSpec v2IndTcInferSpec v2IndTcEnsureSortSpec
  v2IndTcIsDefEqSpec lk_v2_ind_tc_is_def_eq_wp)
open UnivV2SimpleIndSoundTop (sfV2IndPreFns sfV2IndPreEnv)
open UnivV2SimpleIndSafeState (v2BagOfOptPtr)
open UnivV2SimpleIndSafeChecksBase (v2_ctor_obj_cell64)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcPre v2IndTcPost v2IndTcSliceMem v2IndTcOuterMem
  v2ExtFramed_of_split)
open UnivV2IndObsBase (V2IndObsEnvTableAligned sfV2IndCanonPreEnv
  v2ObsLctxFvarTy v2ObsLctxFreshAt v2ObsLctxNoDup v2ObsLctxFreshAt_mono v2ObsLctxNoDup_mono)
open UnivV2IndObsStage1 (v2Obs_extSplit_dom_eq v2Obs_envTableAligned_of_leOn)
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_sound_preFns)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet v2Obs_canon_has_allocTc_all5Clean
  v2Obs_fb_allocTc_all5Clean_step_gen v2Obs_fb_freeTc_post_step_gen)
open UnivV2IndObsFieldBridgeWhnf2a (v2Obs_fb2_cell32_dom_eq)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_noStructProj)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_lctxAllFvarPfx_mono)
open UnivV2TcTriadCloseInv (tcBound8Expr lkExprNoFVar lkNameGenFresh vExprLevelEquiv)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData tc_bound8Expr_noLitProjMData)
open UnivV2Tc4Part2Meta (v2Sort6Bound v2Sort7Type v2Sort7OrBareSort
  v2Sort6Bound_of_tcBound8 v2LkExprHasFVar_noFVar_false)
open UnivV2Tc4Part2Core (v2DefEqSortOk v2DefEqPre v2CtxCompatCastB_of_callStep)
open UnivV2Tc4Part2Infer1 (v2Rank_lkCheck v2Rank_lkIsDefEq v2Rank_lkInfer v2Rank_lkEnsureSort)
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngBridge
open UnivV2IndObsTcEngEnv (v2IndTcEng_trExprS_to_trExprCastB_noLet)
open UnivV2IndObsTcEngStage1 (v2IndTcEng_exprWrap_any)
open UnivV2IndObsTcEngStage3TdOk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv
  UnivV2Tc4Part2Meta.v2TcSemInvB UnivV2Tc4Part2Core.v2SemCutAt
  TypeChecker.EngineWpFullRec.lkTcFullRecEnv
  lkSfRtLiveMod lkSfAccHookMod lkTcFullRecMod

/-! ## 1. Private Helpers: `lk_v2_ind_tc_is_def_eq` Soundness, `Δ` Lookup, & Shared Exit -/

private theorem s3_tcBound8_noFVar :
    ∀ {e : LkExpr}, tcBound8Expr e = true → lkExprNoFVar e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s3_tcBound8_noFVar h.1, s3_tcBound8_noFVar h.2]
  | .lam _ d b _, h | .forallE _ d b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s3_tcBound8_noFVar h.1, s3_tcBound8_noFVar h.2]
  | .letE _ t v b _, h => by
    simp only [tcBound8Expr, Bool.and_eq_true] at h
    simp [lkExprNoFVar, s3_tcBound8_noFVar h.1.1, s3_tcBound8_noFVar h.1.2, s3_tcBound8_noFVar h.2]
  | .fvar _, h | .mvar _, h | .lit _, h | .mdata _ _, h | .proj _ _ _, h => by
    simp [tcBound8Expr] at h

private theorem s3_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    {R : Bag} (hLc : LiveLctxChainMemSafe H lctxN lh)
    (hSub : ∀ q, 0 < v2BagOfOptPtr lh q → 0 < R q) :
    lh ≠ 1#64 → HeapReach H (rcSupp R) lh := fun hne => by
  cases hLc with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (hSub lh (by unfold v2BagOfOptPtr bagSingle; simp [hc.1]))

private theorem s3_ctor_mono_on {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {p : BitVec 64}
    {tg : Nat} {os : List (BitVec 64)} {sc : List UInt8}
    (hle : LkHeapLeOn S H1 H2) (hp : S p)
    (hc : LkTwoZoneCtor H1 LkPersistMap.empty p tg os sc) :
    LkTwoZoneCtor H2 LkPersistMap.empty p tg os sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, htg, hsz, hpay⟩ | ⟨po, hpo, _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hle p o hp ho
    exact ⟨h1, h2, Or.inl ⟨o', ho', by rw [htg']; exact htg, by rw [hoth']; exact hsz,
      hpay'.trans hpay⟩⟩
  · cases hpo

private theorem s3_lctxFvarTy_back {H1 H2 : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {R : Bag} {id : LkName} {tyE : LkExpr}
    (hLc1 : LiveLctxChainMemSafe H1 lctxN lh) (hwf2 : LkHeapWf H2)
    (hLhR : lh ≠ 1#64 → HeapReach H1 (rcSupp R) lh)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2)
    (hTy2 : v2ObsLctxFvarTy H2 lctxN id tyE) :
    v2ObsLctxFvarTy H1 lctxN id tyE := by
  have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64},
      LiveLctxChainMemSafe H1 ns p → (p ≠ 1#64 → HeapReach H1 (rcSupp R) p) →
      ∀ q ∈ ns, ∀ dp np ip fp up tp idx un (bi : LkBinderInfo),
        LkTwoZoneCtor H2 LkPersistMap.empty q 0 [dp, np] (scalarToBytes i64 id.hash) →
        LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] [bi.toU8.toNat.toUInt8] →
        LiveNatIn H2 ip idx → LiveNameIn H2 fp id → LiveNameIn H2 up un → LiveExprIn H2 tp tyE →
        v2ObsLctxFvarTy H1 ns id tyE := by
    intro ns p hLc; induction hLc with
    | nil => intro _ _ h; cases h
    | @cons p dp1 np1 rest1 fid1 _ hc1 hent1 hrest1 ih =>
      intro hRp q hq dp2 np2 ip2 fp2 up2 tp2 idx2 un2 bi2 hc2 hcD2 hi2 hf2 hu2 ht2
      have hRp0 : HeapReach H1 (rcSupp R) p :=
        hRp fun h1 => by rw [h1] at hc1; exact absurd hc1.2.1 (by decide)
      rcases List.mem_cons.mp hq with rfl | htl
      · have hc1' := s3_ctor_mono_on hle hRp0 hc1
        obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc1' hc2
        injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
        have hRdp : HeapReach H1 (rcSupp R) dp1 :=
          TwoZoneReach.step hRp0 (v2_ctor_obj_cell64 (rt := 0#64) hc1 (k := 0) (by simp)
            (by simp)).1
        rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1, ht1⟩ |
          ⟨_, _, _, _, _, _, _, _, _, hcD1, _, _, _, _, _⟩
        · have hcD1' := s3_ctor_mono_on hle hRdp hcD1
          obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2
          injection hOsD with hip h2; injection h2 with hfp h3; injection h3 with hup h4
          injection h4 with htp _; subst hip hfp hup htp
          have hRfp : HeapReach H1 (rcSupp R) fp1 :=
            TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 1) (by simp)
              (by simp)).1
          have hRtp : HeapReach H1 (rcSupp R) tp1 :=
            TwoZoneReach.step hRdp (v2_ctor_obj_cell64 (rt := 0#64) hcD1 (k := 3) (by simp)
              (by simp)).1
          have hfEq : fid1 = id :=
            liveNameIn_func hwf2 (liveNameIn_mono_on hle (heapClosed_reach H1 _) hRfp hf1) hf2
          have htEq : ty1 = tyE :=
            liveExprIn_func hwf2 (liveExprIn_mono_on hle (heapClosed_reach H1 _) hRtp ht1) ht2
          subst hfEq htEq
          exact ⟨q, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, List.mem_cons_self,
            hc1, hcD1, hi1, hf1, hu1, ht1⟩
        · have hcD1' := s3_ctor_mono_on hle hRdp hcD1
          exact absurd (lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcD1' hcD2).1 (by decide)
      · have hRnp : HeapReach H1 (rcSupp R) np1 :=
          TwoZoneReach.step hRp0 (v2_ctor_obj_cell64 (rt := 0#64) hc1 (k := 1) (by simp)
            (by simp)).1
        obtain ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', hq', a1, a2, a3, a4, a5, a6⟩ :=
          ih (fun _ => hRnp) q htl dp2 np2 ip2 fp2 up2 tp2 idx2 un2 bi2 hc2 hcD2 hi2 hf2 hu2 ht2
        exact ⟨q', dp', np', ip', fp', up', tp', idx', un', bi', List.mem_cons_of_mem _ hq',
          a1, a2, a3, a4, a5, a6⟩
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcd, hi, hf, hu, ht⟩ := hTy2
  exact go hLc1 hLhR q hq dp np ip fp up tp idx un bi hc hcd hi hf hu ht

private theorem s3_lctxFvarTy_in_delta {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {pfxNm : LkName} {H : LkHeapMap} {lctxN : List (BitVec 64)} {lh : BitVec 64}
    {Δ : VLCtx} {id : LkName} {tyE : LkExpr}
    (hWfH : LkHeapWf H)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H lctxN lh Δ)
    (hTy : v2ObsLctxFvarTy H lctxN id tyE) :
    Δ.lookupFVar id ≠ none := by
  have go : ∀ {ns : List (BitVec 64)} {p : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      LiveLctxChainMemSafe H ns p →
      (∀ entry ∈ es, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
      UnivTcCicUnifiedWpBase.LiveVLCtxChainWfCastB (fun k => k ≤ 8) budInd envInd
        (fun _ _ _ _ _ _ => False) lkenvTmp lps
        (fun i => (List.replicate lps.length 1).getD i 0) H p es →
      v2ObsLctxFvarTy H ns id tyE →
      vLCtxLookupFVar es id ≠ none := by
    intro ns p es hLc; induction hLc generalizing es with
    | nil => intro _ _ h; obtain ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ := h; cases hq
    | @cons p dp0 np0 rest0 fid0 _ hc0 _ hrest0 ih =>
      intro hLam hCh hTy'
      cases es with
      | nil => exact absurd hc0.2.1 (by rw [hCh]; decide)
      | cons hd tl =>
        rcases hd with ⟨fv?, ld⟩
        have hLam0 := hLam (fv?, ld) List.mem_cons_self
        cases ld with
        | vlet _ _ => exact False.elim hLam0
        | vlam ty' =>
          rcases hCh with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE0, bi, u,
            hc1, hc2, hi, hf, hu, ht, hfvEq, _, _, _, _, _, htl⟩
          subst hfvEq
          obtain ⟨_, hOs, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc0 hc1
          injection hOs with hdp h1; injection h1 with hnp _; subst hdp hnp
          simp only [vLCtxLookupFVar]
          by_cases hEq : fid = id
          · subst hEq; simp
          · have hbf : (fid == id) = false := beq_eq_false_iff_ne.mpr hEq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨q, dpA, npA, ipA, fpA, upA, tpA, idxA, unA, biA, hq, hcA, hcdA, hiA, hfA,
              huA, htA⟩ := hTy'
            rcases List.mem_cons.mp hq with rfl | htlM
            · obtain ⟨_, hOsA, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc1 hcA
              injection hOsA with hdpA _; subst hdpA
              obtain ⟨_, hOsD, _⟩ := lkTwoZoneCtor_det (fun _ => Or.inr rfl) hc2 hcdA
              injection hOsD with _ h2; injection h2 with hfpA _; subst hfpA
              exact absurd (liveNameIn_func hWfH hf hfA) hEq
            · have htlNe := ih (fun e he => hLam e (List.mem_cons_of_mem _ he)) htl
                ⟨q, dpA, npA, ipA, fpA, upA, tpA, idxA, unA, biA, htlM, hcA, hcdA, hiA, hfA,
                 huA, htA⟩
              cases hlu : vLCtxLookupFVar tl id with
              | none => exact absurd hlu htlNe
              | some _ => simp
  exact go hLctxOk.1.1 hLctxOk.1.2.2.1 hLctxOk.2.2.1 hTy

private theorem s3_s3LctxOk_mono {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv}
    {lps : List LkName} {pfxNm : LkName} {H H' : LkHeapMap} {lctxN : List (BitVec 64)}
    {lh : BitVec 64} {R : Bag} {Δ : VLCtx}
    (hWf' : LkHeapWf H')
    (hle : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh) R))) H H')
    (h : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H lctxN lh Δ) :
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps pfxNm H' lctxN lh Δ := by
  have hLhR := s3_lctx_lh_reach h.1.1 (R := bagAdd (v2BagOfOptPtr lh) R)
    (fun q hq => by simp only [bagAdd]; omega)
  have hLctxOk1 : UnivV2IndObsWirePos.v2ObsWireLctxOk (fun k => k ≤ 8) budInd envInd lkenvTmp lps
      (v2Obs_okInd1 lps) H' lctxN lh Δ := by
    cases hLc0 : h.1.1 with
    | nil =>
      refine ⟨.nil, h.1.2.1, h.1.2.2.1, fun pfx fid A tl hs => ?_, h.1.2.2.2.2⟩
      obtain ⟨tyE, ht, _⟩ := h.1.2.2.2.1 pfx fid A tl hs
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := ht; cases hp
    | cons _ hc _ _ =>
      exact UnivV2IndObsWirePos.v2ObsWire_lctxOk_mono hle (heapClosed_reach H _)
        (hLhR fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)) h.1
  refine ⟨hLctxOk1, h.2.1, ?_, ?_, ?_⟩
  · have hCh := h.2.2.1; have hLen := h.2.1; have hLc := h.1.1
    generalize Δ.entries = es at hCh hLen ⊢
    cases es with
    | nil => exact hCh
    | cons hd tl =>
      have hne : lh ≠ 1#64 := by
        cases hLc with
        | nil => simp at hLen
        | cons _ hc _ _ => exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
      exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on hle (heapClosed_reach H _)
        (hLhR hne) hCh
  · exact v2ObsWire_lctxAllFvarPfx_mono hle h.1.1 hLhR h.2.2.2.1
  · intro id tyE hTy'
    exact h.2.2.2.2 id tyE (s3_lctxFvarTy_back h.1.1 hWf' hLhR hle hTy')

private theorem s3_canon_has_isDefEq (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    Γc.Has "lk_v2_ind_tc_is_def_eq" (v2IndTcIsDefEqSpec Γc) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γ2 := sfCanonΓ2Plain L1Mod L2PlainMod semL2Plain ro
  let p16 := lkSfV2SyncSrc_fns ++ [lk_v2_ind_dec_arr, lk_v2_ind_mk_short_str,
    lk_v2_ind_mk_short_name, lk_v2_ind_name_in_list, lk_v2_ind_check_dup_lparams,
    lk_v2_ind_check_no_mvar_fvar, lk_v2_ind_mk_app_n, lk_v2_ind_has_occ,
    lk_v2_ind_tc_whnf, lk_v2_ind_tc_infer, lk_v2_ind_tc_check, lk_v2_ind_tc_ensure_sort]
  let suf17 := [lk_v2_ind_mk_local_for, lk_v2_ind_is_valid_app, lk_v2_ind_check_positivity,
    lk_v2_ind_is_rec_arg] ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
    [lk_v2_ind_declare_rec, lk_v2_ind_check_rec]
  have hSp : sfV2IndPreFns = p16 ++ lk_v2_ind_tc_is_def_eq :: suf17 := by
    dsimp only [sfV2IndPreFns, p16, suf17, lkSfV2IndHelperSrc_fns]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  dsimp only; intro xs mx Qx Xx hS
  have hx2 : EnvXFree Γ2 := by unfold Γ2 sfCanonΓ2Plain; exact extendSemEnv_xFree _ _ _
  unfold sfV2IndCanonPreEnv sfV2IndPreEnv; rw [hSp]
  rw [foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)]
  have hEq1 : foldFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16)
      (lk_v2_ind_tc_is_def_eq :: suf17) =
      foldFnEnv ro sfBotCodeSpec
        (extendFnEnv ro sfBotCodeSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) lk_v2_ind_tc_is_def_eq)
        suf17 := rfl
  rw [hEq1]
  have hNotSuf : "lk_v2_ind_tc_is_def_eq" ∉ suf17.map Fn.name := by decide
  rw [foldFnEnv_eq_of_not_mem hNotSuf]
  dsimp only [extendFnEnv, lk_v2_ind_tc_is_def_eq]
  rw [ite_eq_left rfl]
  have hBack : ∀ f as bs xs' m' Q' X',
      f ∈ ["lk_sf_v2_alloc_tc", "lk_tc_is_def_eq", "lk_sf_v2_free_tc",
           "lk_sf_v2_tc_err_to_ad_err"] →
      Γc f as bs xs' m' Q' X' →
      foldFnEnv ro sfBotCodeSpec Γ2 p16 f as bs xs' m' Q' X' := by
    intro f as bs xs' m' Q' X' hf h'
    have hNotTail : f ∉ (lk_v2_ind_tc_is_def_eq :: suf17).map Fn.name := by
      rcases List.mem_cons.mp hf with rfl | hf1
      · decide
      · rcases List.mem_cons.mp hf1 with rfl | hf2
        · decide
        · rcases List.mem_cons.mp hf2 with rfl | hf3
          · decide
          · rcases List.mem_singleton.mp hf3 with rfl; decide
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv at h'
    rw [hSp, foldFnEnv_append ro sfBotCodeSpec hx2 p16 (lk_v2_ind_tc_is_def_eq :: suf17)] at h'
    rw [foldFnEnv_eq_of_not_mem hNotTail] at h'; exact h'
  have hRestr : v2IndTcIsDefEqSpec (foldFnEnv ro sfBotCodeSpec Γ2 p16) xs mx Qx Xx := by
    rcases xs with ⟨st', t', s', ⟨⟩⟩
    dsimp only [v2IndTcIsDefEqSpec] at hS ⊢
    obtain ⟨v0, F0, hm0, h0⟩ := hS
    refine ⟨v0, F0, hm0, fun m0 hm0' => ?_⟩
    obtain ⟨e0, Fe0, hme0, Q1, hQ1, hk1⟩ := h0 m0 hm0'
    refine ⟨e0, Fe0, hme0, Q1, hBack _ _ _ _ _ _ _ (by simp) hQ1, fun tc m1 hq1 => ?_⟩
    rcases tc with ⟨tc, ⟨⟩⟩; dsimp only at hk1 ⊢
    have h1 := hk1 (tc, ()) m1 hq1
    by_cases htc0 : tc = 0#64
    · rw [ite_eq_left htc0] at h1 ⊢; exact h1
    · rw [ite_eq_right htc0] at h1 ⊢
      obtain ⟨Q2, hQ2, hk2⟩ := h1
      refine ⟨Q2, hBack _ _ _ _ _ _ _ (by simp) hQ2, fun r m2 hq2 => ?_⟩
      rcases r with ⟨r, ⟨⟩⟩; dsimp only at hk2 ⊢
      obtain ⟨te, Fte, hmte, Q3, hQ3, hk3⟩ := hk2 (r, ()) m2 hq2
      refine ⟨te, Fte, hmte, Q3, hBack _ _ _ _ _ _ _ (by simp) hQ3, fun u m3 hq3 => ?_⟩
      have h3 := hk3 u m3 hq3; dsimp only at h3 ⊢
      by_cases hBad : r = 2#32 ∨ te ≠ 0#32
      · rw [ite_eq_left hBad] at h3 ⊢
        by_cases hte : te ≠ 0#32
        · rw [ite_eq_left hte] at h3 ⊢
          obtain ⟨Q4, hQ4, hk4⟩ := h3
          exact ⟨Q4, hBack _ _ _ _ _ _ _ (by simp) hQ4, hk4⟩
        · rw [ite_eq_right hte] at h3 ⊢; exact h3
      · rw [ite_eq_right hBad] at h3 ⊢; exact h3
  exact ⟨rfl, rfl, func_wp_to_wpRoInd
    (lk_v2_ind_tc_is_def_eq_wp (v2EnvSub_refl _) xs mx Qx _ hRestr)⟩

private theorem s3_post_setErr {st rt pool envRaw stRaw lh ln r : BitVec 64} {te0 te1 : BitVec 32}
    {H0 H' : LkHeapMap} {ext0 ext' : AllocMap} {ed : LkDecodeEnvData} {td' : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m m' : Mem 64}
    (hPost : v2IndTcPost st rt pool envRaw stRaw lh ln r te0 H0 H' ext0 ext' ed td' lctxN rest F m)
    (hm' : (cell (t := i32) (st + 164#64) te1 ⋆
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
       td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed.mem (H', ext') envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m') :
    v2IndTcPost st rt pool envRaw stRaw lh ln r te1 H0 H' ext0 ext' ed td' lctxN rest F m' := by
  rcases hPost with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _⟩
  have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1 F mx →
      (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te0 F mA → q ∈ mA) → q ∈ mx :=
    fun q mx hmx h0 =>
      v2Obs_fb2_cell32_dom_eq (st + 164#64) te0 te1
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
        (by unfold v2IndTcOuterMem at hmx; fperm hmx)
        (fun mA hmA => h0 mA (by unfold v2IndTcOuterMem; fperm hmA))
  have h8' := v2Obs_extSplit_dom_eq h8 hDom
  have h1' : LkDecodePreservesReach (H0, ext0) (H', ext')
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q => q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te1 F mF → q ∈ mF) :=
    ⟨⟨h1.1.1, fun q sz tok hK hr => h1.1.2 q sz tok
      (hK.imp id (fun h => h.imp id (fun h => h.imp id (fun hF mF hmF =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) te1 te0
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
            sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)
          (by unfold v2IndTcOuterMem at hmF; fperm hmF)
          (fun mA hmA => hF mA (by unfold v2IndTcOuterMem; fperm hmA)))))) hr⟩, h1.2⟩
  exact ⟨h1', h2, h3, h4, h5, h6, h7, h8',
    fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) h8' q c hq mx
      (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem; fperm hm'⟩

private theorem s3_ngenOk_any_idx {tdPfx0 : LkName} {n m : Nat}
    (hNg0 : v2IndTcEngNgenOk lkKernelFreshName tdPfx0 n) :
    v2IndTcEngNgenOk lkKernelFreshName tdPfx0 m := by
  refine ⟨hNg0.1, fun id hId => ⟨fun j hj => ?_, (hNg0.2.1 id hId).2⟩,
    fun k => ⟨fun j hj => by injection hj with hp _; exact absurd hp.symm hNg0.1,
      (hNg0.2.2 k).2⟩⟩
  subst hj
  let kBig : Nat := max n (2 ^ 64)
  have hFrBig : lkNameGenFresh lkKernelFreshName 0 (.num tdPfx0 kBig) :=
    ⟨fun k hk => by injection hk with hp _; exact absurd hp hNg0.1, hId.2⟩
  have hlt := (hNg0.2.1 (.num tdPfx0 kBig) hFrBig).1 kBig rfl
  dsimp only [kBig] at hlt; omega

private theorem s3_errToAd_ne_zero (te : BitVec 32) (hte : te ≠ 0#32) :
    lkSfTcErrToAdErr te ≠ 0#32 := by
  unfold lkSfTcErrToAdErr
  by_cases h13 : te.ule 13#32 = true
  · rw [ite_eq_left h13]; exact hte
  · rw [ite_eq_right h13]
    by_cases h1 : te = 14#32
    · rw [ite_eq_left h1]; decide
    · rw [ite_eq_right h1]
      by_cases h2 : te = 15#32
      · rw [ite_eq_left h2]; decide
      · rw [ite_eq_right h2]
        by_cases h3 : te = 16#32
        · rw [ite_eq_left h3]; decide
        · rw [ite_eq_right h3]
          by_cases h4 : te = 17#32
          · rw [ite_eq_left h4]; decide
          · rw [ite_eq_right h4]; decide

/-! ## 2. Public Stage-3 4-Wrapper Soundness Package & `0`-TC-Hyp Discharges -/

public section

/-- **0-TC-Hyp Stage-3 Compiled `lk_v2_ind_tc_check` (`v2IndTcEng_s3_tcCheck_of_engine`):**
discharges Wrapper 1 (`lk_v2_ind_tc_check` at `Δ = .empty`) inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` directly from `v2Rank_lkCheck` on Plain
`hooks = 0#64`, preserving `v2IndTcEngS3CacheReady`! -/
theorem v2IndTcEng_s3_tcCheck_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {ngIdx : BitVec 64} {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hRdy : v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed [] td)
    (hOrigL : LiveExprIn H origTy origTyE) (hOrigB8 : tcBound8Expr origTyE = true)
    (hOrigLc : lkExprLC origTyE)
    (hOrigR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy)
    (hLpsL : LiveLpsIn H lparams lps)
    (hLpsR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps (fun i => us.getD i 0) origTyE) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
            [] rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed [] td' ∧
            (∃ rE, LiveExprIn H' chk rE) ∧
            ∃ origTyV : VExpr,
              TrExprS envInd lkenvTmp lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v [] origTyV ty0)) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hChkSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx Hx ed [] tdx
  have hProps := v2IndTcEng_s3TdOk_props (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, s3_ngenOk_any_idx hNg0⟩,
      hProps.1 lkKernelFreshName ngIdx H1 ed [] td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 [] 1#64 → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr 1#64) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 hLc1 hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hLc1 hWf2 (Nat.le_refl _) hle hTd⟩
  refine ⟨_, hChkSound (st, origTy, lparams, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcCheckSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.imp_right fun h => ⟨hRdy.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hFvWf0, hFv7_0, hAg0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  obtain ⟨hLeFv, hSent, _, hFvWf1, hFv7_1, hMatches1, hCompat1, hCompatB1, hCaches1⟩ :=
    v2IndTcEng_s3_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hInv1.1.1
      (ngIdx := 0#64) (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
      (v2IndTcEng_s3LctxOk_nil H1) hNgOk1 hFvWf0 hFv7_0 hAg0 hCaches0
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
    have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
        bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv0
      (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr 1#64) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, hLpsSub, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := v2IndTcEngS3ExtendFvSt lkKernelFreshName H1 [] fvSt0) (Δ := .empty)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 rfl hNgOk1.2.1 hFvWf1 trivial .nil rfl hCompat1 hCaches1
      hMatches1 hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have hOrig1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hOrigR hOrigL
  have hOrigR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) origTy hOrigR
  have hLps1 := liveLpsIn_mono_on hle01 (heapClosed_reach H _) hLpsR hLpsL
  have hLpsR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) lparams hLpsR
  have hFn : lk_tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_check hFn rfl rfl rfl (by decide) ?_
  have hNf := s3_tcBound8_noFVar hOrigB8
  have hNo := tc_bound8Expr_noLitProjMData hOrigB8
  have hS6 := v2Sort6Bound_of_tcBound8 (lps := lps) hv3 hOrigB8
  have hOrigRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) origTy :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) origTy (hReachSub origTy hOrigR1)
  refine v2Rank_lkCheck (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_1 hCompatB1 hS6
    (hExprSub origTy origTyE hOrig1 hOrigR1) hOrigRc
    (hLpsSub lparams lps hLps1 hLpsR1) (hReachSub lparams hLpsR1) hOrigLc hNo
    (hLvlB us1 hUs1L hUs1Ok) (fun id hid => False.elim (v2LkExprHasFVar_noFVar_false hNf hid))
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', _, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  obtain ⟨dS, hdS⟩ := hSent
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ dS (hStep.1 _ dS hdS)).2
  have hTdOk2 : v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H2 ed [] td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    exact ⟨fvSt', hFvWf2, hFv7',
      (fun _ _ h => let ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := h; nomatch hp), hCaches2⟩
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨tyE, htyH', hRel⟩ := hOk hrNe
  have hty3 : LiveExprIn H3 rOut tyE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut tyE htyH')
  obtain ⟨_, hTrEEx, _, hOpen⟩ := hRel.2.2.2.2.2.1 rfl
  obtain ⟨origTyV, hTrS, _⟩ := hTrEEx hNf
  obtain ⟨_, tyV, _, _, _, _, _, hHasTy, _⟩ :=
    hOpen .empty origTyV .nil (fun hf => by rw [hNf] at hf; cases hf) hTrS
  exact ⟨rfl, ⟨hP3.1, Or.inr hP3.2⟩, ⟨tyE, hty3⟩, origTyV, hTrS, fun us _ hOkUs => by
    have hEq : us = us1 := hOkUs; subst hEq; exact ⟨tyV, hHasTy⟩⟩

/-- **0-TC-Hyp Stage-3 Compiled `lk_v2_ind_tc_is_def_eq` (`v2IndTcEng_s3_tcIsDefEq_of_engine`):**
discharges Wrapper 2 (`lk_v2_ind_tc_is_def_eq` at arbitrary open `Δ`) inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` directly from `v2Rank_lkIsDefEq` on Plain
`hooks = 0#64`, proving BOTH `v2IndTcEngS3CacheReady` preservation AND `IsDefEqCastB`! -/
theorem v2IndTcEng_s3_tcIsDefEq_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
    {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hNgLe : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hFrL : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hRdy : v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td)
    (haL : LiveExprIn H a aE) (haNo : tcNoLitProjMData aE = true) (haNl : v2ObsExprNoLet aE = true)
    (haR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a)
    (haLc : lkExprLC aE) (haTr : TrExprS envInd lkenvTmp lps Δ aE aV)
    (hbL : LiveExprIn H b bE) (hbNo : tcNoLitProjMData bE = true) (hbNl : v2ObsExprNoLet bE = true)
    (hbR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b)
    (hbLc : lkExprLC bE) (hbTr : TrExprS envInd lkenvTmp lps Δ bE bV)
    (hSortOk : v2DefEqSortOk lps (fun i => (List.replicate lps.length 1).getD i 0) aE bE)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      ∃ u1 u2, u1.eval v ≤ 8 ∧ u2.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx aV (.sort u1) ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx bV (.sort u2)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
      [i32] (st, a, b, ()) m
      (fun r m' => ∃ te' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 1#32 → te' = 0#32 ∧
          v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
            ed lctxN td' ∧
          ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
            let v := fun i => us.getD i 0
            ∀ u1 u2,
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV (.sort u1) →
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx bV (.sort u2) →
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u1) ∧
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u2)))
      (fun _ _ _ _ => False) := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hSound := s3_canon_has_isDefEq L1Mod L2PlainMod semL2Plain ro
  have hAlloc := v2Obs_canon_has_allocTc_all5Clean deps api hL2Sub ro hL1Le hB128
  have hAf := v2Obs_canon_has_alloc_free_err_dec deps api hL2Sub ro hL1Le hB128
  have hFree := hAf.2.1; have hErrMap := hAf.2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx Hx ed lctxN tdx
  have hProps := v2IndTcEng_s3TdOk_props (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, s3_ngenOk_any_idx hNg0⟩,
      hProps.1 lkKernelFreshName ngIdx H1 ed lctxN td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 hLc1 hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hLc1 hWf2 (Nat.le_refl _) hle hTd⟩
  refine hSound (st, a, b, ()) m _ _ ?_
  dsimp only [v2IndTcIsDefEqSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  refine ⟨tmpErr, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0, fun m0 hm0' => ?_⟩
  refine ⟨envRaw, _, by fperm hm0', ?_⟩
  have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln 0#32 H ext ed td lctxN rest F m0 := by
    rcases hPre with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩
    have hDom : ∀ q mx, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mx →
        (∀ mA, v2IndTcOuterMem st rt pool envRaw stRaw lh ln tmpErr F mA → q ∈ mA) → q ∈ mx :=
      fun q mx hmx h0 =>
        v2Obs_fb2_cell32_dom_eq (st + 164#64) tmpErr 0#32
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
  refine ⟨_, v2Obs_fb_allocTc_all5Clean_step_gen (P := P) hAlloc hPre0
    (hRdy.2.imp_right fun h => ⟨hRdy.1, h⟩) hPcl
    (fun _ _ _ hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun H1 td1 m1 hPost1 _ => ?_)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 hcap120 htcFit hextNone hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 _ hm1 => ?_),
    fun _ _ h => h⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm1 := hPost1.2.2.2.2.2.2.2.2.2
    refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    exact ⟨15#32, H1, ext, td1, s3_post_setErr hPost1 (by fperm hm2), fun h => absurd h (by decide)⟩
  · dsimp only; rw [ite_eq_right htcNe]
    obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
    obtain ⟨fvSt0, hFvWf0, hFv7_0, hAg0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
    have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
        (bagAdd ed.bag rest)))) H H1 :=
      hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega
    have hLhR0 := s3_lctx_lh_reach hLctx0
      (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
      (fun q hq => by simp only [bagAdd]; omega)
    have hFrL1 := v2ObsLctxFreshAt_mono hle01 hInv1.1.1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
    have hNdL1 := v2ObsLctxNoDup_mono hle01 hInv1.1.1 hLctx0 hLhR0 hNdL
    have hLctxOk1 := s3_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
    obtain ⟨hLeFv, hSent, hAgree1, hFvWf1, hFv7_1, hMatches1, hCompat1, hCompatB1, hCaches1⟩ :=
      v2IndTcEng_s3_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hInv1.1.1
        hNgLe hFrL1 hNdL1 hLctxOk1 hNgOk1 hFvWf0 hFv7_0 hAg0 hCaches0
    have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
      have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
        funext q; simp only [bagAdd]; omega
      have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
          bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
        funext q; simp only [bagAdd]; omega
      exact v2Obs_envTableAligned_of_leOn hEnv0
        (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
        (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
    have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
      v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
    obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
      hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
      hSem1⟩ :=
      v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
        (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
        (fvSt := v2IndTcEngS3ExtendFvSt lkKernelFreshName H1 lctxN fvSt0) (Δ := Δ)
        hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
        hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf1 hLctxOk1.1.2.1
        (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches1 hMatches1 hm1
    obtain ⟨hClean, _, hCut128⟩ :=
      v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
        (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
        (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
        (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
        (pfx0 := lkKernelFreshName) (ng0 := 0)
    have ha1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) haR haL
    have haR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) a haR
    have hb1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hbR hbL
    have hbR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
      (fun _ hx => TwoZoneReach.root hx) b hbR
    have haRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
        (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) a :=
      UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) a (hReachSub a haR1)
    have hbRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
        (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) b :=
      UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) b (hReachSub b hbR1)
    have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
      False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
    have haCb :=
      v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct haNl haTr
    have hbCb :=
      v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct hbNl hbTr
    obtain ⟨u1, u2, _, _, haTy1, hbTy1⟩ := hTyAll us1 hUs1L hUs1Ok
    have hDePre : v2DefEqPre budInd envInd lkenvTmp lps v1 Δ aE bE :=
      Or.inr (Or.inl ⟨aV, bV, u1, u2, haTr, hbTr, haCb, hbCb, haTy1, hbTy1⟩)
    have hFn : lk_tc_is_def_eq ∈ lkTcFullRecMod.fns :=
      lkTcFullRecMod_mem_core
        (by dsimp only [lkTcCoreRecFns]
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
    refine ⟨_, v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2)
      (by decide) lk_tc_is_def_eq hFn rfl rfl rfl (by decide)
      (v2Rank_lkIsDefEq (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
        hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_1 hCompatB1 hSortOk
        (hExprSub a aE ha1 haR1) haRc (hExprSub b bE hb1 hbR1) hbRc haLc hbLc haNo hbNo hDePre
        fun res fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_),
      fun _ _ h => h⟩
    obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
      hImpNg2, hFvWf2, hCaches2, _, hInv2, hFr2, hm2⟩ :=
      v2IndTcEng_tcSem_exit (r_out := 0#64) hrtNe henvNe hstNe htcNe htc8
        hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1 hRawTc hRawRest hExtToRaw hAextSub hFToAext
        hdSlRest hmEF0 hmRest0 (by rw [ite_eq_left rfl]; exact hSem2)
    obtain ⟨dS, hdS⟩ := hSent
    have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
      v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ dS (hStep.1 _ dS hdS)).2
    have hTdOk2 : v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H2 ed lctxN
        td2 := by
      intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
      refine ⟨fvSt', hFvWf2, hFv7', fun id tyE hTy2 d hd => ?_, hCaches2⟩
      have hTy1 := s3_lctxFvarTy_back hLc1 hInv2.1.1
        (s3_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle12 hTy2
      have hInΔ := s3_lctxFvarTy_in_delta hInv1.1.1 hLctxOk1 hTy1
      have hEq1 := (hStep.2.1 id d hd hInΔ).symm.trans (hAgree1 id tyE hTy1)
      exact Option.some.inj hEq1
    refine ⟨dyn'.err, _, by unfold sfTcMem sfKernelDiagMem at hm2; fperm hm2, ?_⟩
    refine ⟨_, v2Obs_fb_freeTc_post_step_gen (P := P) (r := 0#64) hFree htcNe hcap120 htcFit
      hextNone rfl hle01 hPres12 hSplit2 hEnv2 hTc2 hAr2 hNg2 hLctx0
      ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩
      (fun H3 hLc2 hWf3 hle23 hPx => hPmono (R1 := bagAdd (v2BagOfOptPtr 0#64) rest)
        hTc2 hLc2 hWf3 hle23 hPx)
      hInv2 hFr2 hm2 (fun H3 m3 _ hPost3 hP3 => ?_), fun _ _ h => h⟩
    by_cases hBad : res = 2#32 ∨ dyn'.err ≠ 0#32
    · rw [ite_eq_left hBad]
      by_cases hte : dyn'.err ≠ 0#32
      · rw [ite_eq_left hte]
        refine ⟨fun a m4 => a.1 = lkSfTcErrToAdErr dyn'.err ∧ m4 = m3,
          hErrMap (dyn'.err, ()) m3 _ _ ⟨rfl, rfl⟩, ?_⟩
        rintro ⟨ae, ⟨⟩⟩ m4 ⟨rfl, hm4Eq⟩; cases hm4Eq
        have hm3 := hPost3.2.2.2.2.2.2.2.2.2
        refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3,
          fun m5 hm5 => ?_⟩
        exact ⟨lkSfTcErrToAdErr dyn'.err, H3, AllocMap.erase ext2 tcRaw, td2,
          s3_post_setErr hPost3 (by fperm hm5), fun h => absurd h (by decide)⟩
      · rw [ite_eq_right hte]
        have hm3 := hPost3.2.2.2.2.2.2.2.2.2
        refine ⟨0#32, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm3; fperm hm3,
          fun m5 hm5 => ?_⟩
        exact ⟨13#32, H3, AllocMap.erase ext2 tcRaw, td2,
          s3_post_setErr hPost3 (by fperm hm5), fun h => absurd h (by decide)⟩
    · rw [ite_eq_right hBad]
      refine ⟨0#32, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, fun h1 => ?_⟩
      have hRes1 : res = 1#32 := by
        by_cases hr1 : res = 1#32
        · exact hr1
        · rw [ite_eq_right hr1] at h1; exact absurd h1 (by decide)
      have hRel := hOk hRes1
      have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
      refine ⟨rfl, ⟨hP3.1, Or.inr hP3.2⟩, fun us _ hOkUs u1' u2' hTa hTb => ?_⟩
      have hEq : us = us1 := hOkUs; subst hEq
      exact hRel.2 Δ aV bV (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
        haTr hbTr haCb hbCb (.sort u1') (.sort u2') hTa hTb

/-- **0-TC-Hyp Stage-3 Compiled `lk_v2_ind_tc_infer` (`v2IndTcEng_s3_tcInfer_of_engine`):**
discharges Wrapper 3 (`lk_v2_ind_tc_infer` at arbitrary open `Δ`) inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` directly from `v2Rank_lkInfer` on Plain
`hooks = 0#64`, preserving `v2IndTcEngS3CacheReady`! -/
theorem v2IndTcEng_s3_tcInfer_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
    {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hNgLe : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hFrL : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hRdy : v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td)
    (heL : LiveExprIn H e eE) (heNo : tcNoLitProjMData eE = true) (heNl : v2ObsExprNoLet eE = true)
    (heS6 : v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) eE)
    (heR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e)
    (heLc : lkExprLC eE) (heTr : TrExprS envInd lkenvTmp lps Δ eE eV)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      ∃ T, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx eV T) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed lctxN td' ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ tcNoLitProjMData rE = true ∧ lkExprLC rE ∧
              v2Sort7Type lps (fun i => (List.replicate lps.length 1).getD i 0) rE ∧
              TrExprS envInd lkenvTmp lps Δ rE rV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ r2, vExprLevelEquiv rV r2 ∧
                  HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps.length v Δ.toVCtx eV r2 ∧
                  ((∀ uE, rE ≠ .sort uE) →
                    ∃ u, u.eval v ≤ 8 ∧
                      HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                        lps.length v Δ.toVCtx r2 (.sort u)))) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hInfSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx Hx ed lctxN tdx
  have hProps := v2IndTcEng_s3TdOk_props (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, s3_ngenOk_any_idx hNg0⟩,
      hProps.1 lkKernelFreshName ngIdx H1 ed lctxN td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 hLc1 hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hLc1 hWf2 (Nat.le_refl _) hle hTd⟩
  refine ⟨_, hInfSound (st, e, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcInferSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.imp_right fun h => ⟨hRdy.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hFvWf0, hFv7_0, hAg0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := s3_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hFrL1 := v2ObsLctxFreshAt_mono hle01 hInv1.1.1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  have hNdL1 := v2ObsLctxNoDup_mono hle01 hInv1.1.1 hLctx0 hLhR0 hNdL
  have hLctxOk1 := s3_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  obtain ⟨hLeFv, hSent, hAgree1, hFvWf1, hFv7_1, hMatches1, hCompat1, hCompatB1, hCaches1⟩ :=
    v2IndTcEng_s3_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hInv1.1.1
      hNgLe hFrL1 hNdL1 hLctxOk1 hNgOk1 hFvWf0 hFv7_0 hAg0 hCaches0
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
    have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
        bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv0
      (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := v2IndTcEngS3ExtendFvSt lkKernelFreshName H1 lctxN fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf1 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches1 hMatches1 hm1
  obtain ⟨hClean, _, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have he1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) heR heL
  have heR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) e heR
  have heRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) e :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) e (hReachSub e heR1)
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have heCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct heNl heTr
  obtain ⟨T0, hTy0⟩ := hTyAll us1 hUs1L hUs1Ok
  have hFn : lk_tc_infer ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 2) (by decide)
    lk_tc_infer hFn rfl rfl rfl (by decide) ?_
  refine v2Rank_lkInfer (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hClean (fun _ h => h) hCut128 (Nat.le_refl 128) hSem1 hFv7_1 hCompatB1
    (UnivV2Tc4Part2Meta.v2Sort7OrBareSort_of_sort6 heS6)
    (hExprSub e eE he1 heR1) heRc heLc heNo (Or.inl ⟨eV, T0, heTr, heCb, hTy0⟩)
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  obtain ⟨dS, hdS⟩ := hSent
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ dS (hStep.1 _ dS hdS)).2
  have hTdOk2 : v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H2 ed lctxN
      td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    refine ⟨fvSt', hFvWf2, hFv7', fun id tyE hTy2 d hd => ?_, hCaches2⟩
    have hTy1 := s3_lctxFvarTy_back hLc1 hInv2.1.1
      (s3_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle12 hTy2
    have hInΔ := s3_lctxFvarTy_in_delta hInv1.1.1 hLctxOk1 hTy1
    exact Option.some.inj ((hStep.2.1 id d hd hInΔ).symm.trans (hAgree1 id tyE hTy1))
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨tyE, htyH', hRel⟩ := hOk hrNe
  have hty3 : LiveExprIn H3 rOut tyE :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut tyE htyH')
  have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
  obtain ⟨rV, r2, hTrR, _, hEqvR, hHasR2, hSortR2⟩ :=
    hRel.2.2.2.2.2.2 rfl Δ eV T0 (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
      heTr heCb hTy0
  exact ⟨rfl, ⟨hP3.1, Or.inr hP3.2⟩, tyE, rV, hty3, hRel.1, hRel.2.1, hRel.2.2.1.2 heS6, hTrR,
    fun us _ hOkUs => by
      have hEq : us = us1 := hOkUs; subst hEq; exact ⟨r2, hEqvR, hHasR2, hSortR2⟩⟩

/-- **0-TC-Hyp Stage-3 Compiled `lk_v2_ind_tc_ensure_sort`
(`v2IndTcEng_s3_tcEnsureSort_of_engine`):**
discharges Wrapper 4 (`lk_v2_ind_tc_ensure_sort` at arbitrary open `Δ`) inside real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` directly from `v2Rank_lkEnsureSort` (rank 5)
on Plain `hooks = 0#64`, preserving `v2IndTcEngS3CacheReady`! -/
theorem v2IndTcEng_s3_tcEnsureSort_of_engine
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp)
    {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
    {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64}
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m)
    (hAl : V2IndObsEnvTableAligned m ed lkenvTmp)
    (hSlot : v2ObsEnvSlotsMatch H ed lkenvTmp) (hMeta : v2ObsEnvMetaMatch ed lkenvTmp)
    (hNgLe : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hFrL : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hLctxOk : v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ)
    (hRdy : v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td)
    (hdL : LiveExprIn H dty dtyE) (hdNo : tcNoLitProjMData dtyE = true)
    (hdNl : v2ObsExprNoLet dtyE = true)
    (hdS7 : v2Sort7OrBareSort lps (fun i => (List.replicate lps.length 1).getD i 0) dtyE)
    (hdR : HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty)
    (hdLc : lkExprLC dtyE) (hdTr : TrExprS envInd lkenvTmp lps Δ dtyE dtyV)
    (hTyAll : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx xV dtyV ∧
      ∃ w, w.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx dtyV (.sort w)) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed lctxN td' ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                uF.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx xV (.sort uF))) m := by
  let us1 := List.replicate lps.length 1
  let v1 : Nat → Nat := fun i => us1.getD i 0
  have hvPos : ∀ i < lps.length, 1 ≤ v1 i := fun i hi => by
    dsimp only [v1, us1, List.getD]; simp [hi]
  have hv3 : ∀ i, v1 i ≤ 3 := fun i => by
    dsimp only [v1, us1, List.getD]; by_cases hi : i < lps.length <;> simp [hi]
  have hUs1L : us1.length = lps.length := List.length_replicate
  have hUs1Ok : v2Obs_okInd1 lps us1 := rfl
  have hEsSound := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.1
  let P : LkHeapMap → LkDecodeTcStateData → Prop := fun Hx tdx =>
    (∃ tdPfxNm, LiveNameIn Hx tdx.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm tdx.ngIdx.toNat) ∧
    v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx Hx ed lctxN tdx
  have hProps := v2IndTcEng_s3TdOk_props (budInd := budInd) (envInd := envInd)
    (lkenvTmp := lkenvTmp) (lps := lps) rt pool
  have hPcl : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData),
      td1.ngPfx = td.ngPfx → LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H1 →
      (∀ s ∈ td1.c0.slots, s.st = 0#32) → (∀ s ∈ td1.c1.slots, s.st = 0#32) →
      (∀ s ∈ td1.c2.slots, s.st = 0#32) → (∀ s ∈ td1.c3.slots, s.st = 0#32) →
      (∀ s ∈ td1.c4.slots, s.st = 0#32) → (∀ s ∈ td1.s0.slots, s.st = 0#64) →
      (∀ s ∈ td1.s1.slots, s.st = 0#64) → P H1 td1 := by
    intro H1 td1 hNgEq hLeNg hc0 hc1 hc2 hc3 hc4 hs0 hs1
    obtain ⟨tdPfx0, hPfx0, hNg0⟩ := hRdy.1
    have hPfx1 : LiveNameIn H1 td1.ngPfx tdPfx0 :=
      hNgEq ▸ liveNameIn_mono_on hLeNg (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hPfx0
    exact ⟨⟨tdPfx0, hPfx1, s3_ngenOk_any_idx hNg0⟩,
      hProps.1 lkKernelFreshName ngIdx H1 ed lctxN td1 hc0 hc1 hc2 hc3 hc4 hs0 hs1⟩
  have hPmono : ∀ {H1 H2 : LkHeapMap} {ext1 : AllocMap} {td1 : LkDecodeTcStateData} {R1 : Bag},
      sfSafeTcInv (H1, ext1) stRaw envRaw td1 → LiveLctxChainMemSafe H1 lctxN lh → LkHeapWf H2 →
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td1.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) R1))))) H1 H2 → P H1 td1 → P H2 td1 := by
    intro H1 H2 ext1 td1 R1 hTc1 hLc1 hWf2 hle ⟨⟨pfx, hPfx, hNg⟩, hTd⟩
    have hPfx2 : LiveNameIn H2 td1.ngPfx pfx :=
      liveNameIn_mono_on hle (heapClosed_reach H1 _) (TwoZoneReach.root (by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx
    exact ⟨⟨pfx, hPfx2, hNg⟩, hProps.2.1 hTc1 hLc1 hWf2 (Nat.le_refl _) hle hTd⟩
  refine ⟨_, hEsSound (st, dty, ()) m _ _ ?_, fun _ _ h => h⟩
  dsimp only [v2IndTcEnsureSortSpec]
  have hEnv0 := hPre.2.2.2.1; have hInv0 := hPre.2.2.2.2.2.2.2.2.1
  have hm0 := hPre.2.2.2.2.2.2.2.2.2.2.2; have hrtNe := hPre.1
  have hLctx0 := hPre.2.2.2.2.2.2.2.1
  refine v2IndTcEng_exprWrap_any (P := P) deps api hL2Sub ro rt pool hL1Le hB128 (by decide)
    hPre (hRdy.2.imp_right fun h => ⟨hRdy.1, h⟩) hPcl
    (fun hTc1 hLc1 hWf2 hle hPx => hPmono hTc1 hLc1 hWf2 hle hPx)
    (fun tcRaw tcCap H1 td1 m1 htcNe htc8 _ _ _ hle01 hEnv1 hTc1 hVer1 hAr1 hNg1
        hLc1 hP1 hInv1 hSplit1 hm1 => ?_)
    (fun H1 td1 m1 hPost1 _ => ⟨15#32, H1, ext, td1, hPost1, fun _ => by decide,
      fun h => absurd rfl h⟩)
  obtain ⟨⟨tdPfxNm, hPfx1, hNgOk1⟩, hTdOk1⟩ := hP1
  obtain ⟨fvSt0, hFvWf0, hFv7_0, hAg0, hCaches0⟩ := hTdOk1 tdPfxNm hPfx1 hNgOk1
  have hleLh : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
      (bagAdd ed.bag rest)))) H H1 :=
    hle01.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLhR0 := s3_lctx_lh_reach hLctx0
    (R := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
    (fun q hq => by simp only [bagAdd]; omega)
  have hFrL1 := v2ObsLctxFreshAt_mono hle01 hInv1.1.1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  have hNdL1 := v2ObsLctxNoDup_mono hle01 hInv1.1.1 hLctx0 hLhR0 hNdL
  have hLctxOk1 := s3_s3LctxOk_mono hInv1.1.1 hleLh hLctxOk
  obtain ⟨hLeFv, hSent, hAgree1, hFvWf1, hFv7_1, hMatches1, hCompat1, hCompatB1, hCaches1⟩ :=
    v2IndTcEng_s3_fvSt_enter_ok hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hInv1.1.1
      hNgLe hFrL1 hNdL1 hLctxOk1 hNgOk1 hFvWf0 hFv7_0 hAg0 hCaches0
  have hAl1 : V2IndObsEnvTableAligned m1 ed lkenvTmp := by
    have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
      funext q; simp only [bagAdd]; omega
    have hSw2 : ∀ a b c d : Bag, bagAdd a (bagAdd b (bagAdd c d)) =
        bagAdd c (bagAdd a (bagAdd b d)) := fun a b c d => by
      funext q; simp only [bagAdd]; omega
    exact v2Obs_envTableAligned_of_leOn hEnv0
      (hle01.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (hSw _ _ _ ▸ hInv0) (hSw2 _ _ _ _ ▸ hInv1)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by fperm hm1) hAl
  have hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenvTmp :=
    v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv0 hInv1.1.1 hle01 hSlot
  obtain ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe, hRawTc, hRawRest,
    hExtToRaw, hAextSub, hFToAext, _, hdSlRest, hmEF0, hmRest0, hExprSub, _, hReachSub,
    hSem1⟩ :=
    v2IndTcEng_tcSem_enter (bud := budInd) (env := envInd) (lkenv := lkenvTmp) (lps := lps)
      (v := v1) (pfx0 := lkKernelFreshName) (pfxNm := tdPfxNm) (ng0 := 0)
      (fvSt := v2IndTcEngS3ExtendFvSt lkKernelFreshName H1 lctxN fvSt0) (Δ := Δ)
      hrtNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hTc1 hVer1 hNg1 hLc1 hInv1 hSplit1
      hAl1 hSlot1 hMeta hPfx1 hLctxOk1.2.1 hNgOk1.2.1 hFvWf1 hLctxOk1.1.2.1
      (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) hLctxOk1.2.2.1 hCompat1 hCaches1 hMatches1 hm1
  obtain ⟨hClean, hUnfoldB, hCut128⟩ :=
    v2IndTcEng_plain_mkCut api hB128 hMonoSemAt htc8 hrtNe henvNe hEnv hvPos hv3 (rt := rt)
      (pool := pool) (envRaw := envRaw) (envVer := ed.ver) (stRaw := stRaw) (tc := tcRaw)
      (R_env := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) (H1 := H1) (mEnv0 := mEnv0)
      (rawBase := rawBase) (A_ext0 := A_ext0) (mExt0 := mSlack.union mRest0)
      (pfx0 := lkKernelFreshName) (ng0 := 0)
  have hd1 := liveExprIn_mono_on hle01 (heapClosed_reach H _) hdR hdL
  have hdR1 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H _) hle01
    (fun _ hx => TwoZoneReach.root hx) dty hdR
  have hdRc : RcReachMs (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) bagEmpty
      (UnivMpzBoundLeReach.lkHeapMaskTwoZone H_sub) dty :=
    UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp] at hq ⊢; unfold rcFull; omega) dty (hReachSub dty hdR1)
  have hNoStruct : v2Obs_noStructProj lkenvTmp := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have hdCb := v2IndTcEng_trExprS_to_trExprCastB_noLet (bud := budInd) (v := v1) hNoStruct hdNl hdTr
  obtain ⟨hXTy1, w, hwLe, hSortTy1⟩ := hTyAll us1 hUs1L hUs1Ok
  have hFn : lk_tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core
      (by dsimp only [lkTcCoreRecFns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hExtFr : ∀ {H0 R0 A0 m0}, v2IndTcEngExtInv A_ext0 (mSlack.union mRest0) H0 R0 A0 m0 →
      LkExtFramed A0 (Eq m0) := fun ⟨_, hA, hm0, hFr⟩ => by subst hA; subst hm0; exact hFr
  refine v2IndTcEng_lift_fullRec_to_canon deps api hL2Sub ro hL1Le hB128 (rk := 5) (by decide)
    lk_tc_ensure_sort hFn rfl rfl rfl (by decide) ?_
  refine v2Rank_lkEnsureSort (extInv := v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
    hEnv.2.2.2.2.1 hvPos hEnv.2.2.2.2.1.1 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv.2.2.2.2.2.2.2.2.2.1
    hClean (fun hHk => absurd rfl hHk) hUnfoldB (fun _ h => h) hExtFr
    hCut128 (Nat.le_refl 128) hSem1 hFv7_1 hCompatB1 hdS7
    (hExprSub dty dtyE hd1 hdR1) hdRc
    (UnivTcDefEqDeltaWpBase.liveExprIn_liveObjAtH (hExprSub dty dtyE hd1 hdR1)) (Or.inr hdRc)
    hdLc hdNo (fun _ => ⟨dtyV, .sort w, hdTr, hdCb, hSortTy1⟩)
    fun r fvSt' dyn' H' m2 hStep hFv7' hSem2 hOk => ?_
  obtain ⟨H2, ext2, td2, pfxNm', hle12, hPres12, hSplit2, hEnv2, hTc2, _, hAr2, hNg2, hPfx2,
    hImpNg2, hFvWf2, hCaches2, hExpr2, hInv2, hFr2, hm2⟩ :=
    v2IndTcEng_tcSem_exit hrtNe henvNe hstNe htcNe htc8 hEnv.2.2.2.2.2.2.2.2.2.2.1 hEnv1 hAr1
      hRawTc hRawRest hExtToRaw hAextSub hFToAext hdSlRest hmEF0 hmRest0 hSem2
  obtain ⟨dS, hdS⟩ := hSent
  have hNgOk2 : v2IndTcEngNgenOk lkKernelFreshName pfxNm' td2.ngIdx.toNat :=
    v2IndTcEngNgenOk_of_exit hNg2 hImpNg2 (hFvWf2 _ dS (hStep.1 _ dS hdS)).2
  have hTdOk2 : v2IndTcEngTdOk budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H2 ed lctxN
      td2 := by
    intro nm hnm _; have hEq := liveNameIn_func hInv2.1.1 hnm hPfx2; subst hEq
    refine ⟨fvSt', hFvWf2, hFv7', fun id tyE hTy2 d hd => ?_, hCaches2⟩
    have hTy1 := s3_lctxFvarTy_back hLc1 hInv2.1.1
      (s3_lctx_lh_reach hLc1 fun q hq => by simp only [bagAdd]; omega) hle12 hTy2
    have hInΔ := s3_lctxFvarTy_in_delta hInv1.1.1 hLctxOk1 hTy1
    exact Option.some.inj ((hStep.2.1 id d hd hInΔ).symm.trans (hAgree1 id tyE hTy1))
  refine ⟨H2, ext2, td2, dyn', hPres12, hSplit2, hEnv2, hTc2, hAr2, hNg2,
    ⟨⟨pfxNm', hPfx2, hNgOk2⟩, hTdOk2⟩, hInv2, hFr2, hm2, fun _ _ _ _ h => h, ?_⟩
  intro rOut teOut H3 m3 hPost3 hP3 h0 hne
  refine ⟨teOut, H3, AllocMap.erase ext2 tcRaw, td2, hPost3, h0, fun hrNe => ?_⟩
  obtain ⟨rfl, rfl, hle23⟩ := hne hrNe
  obtain ⟨uE, huH', hRel⟩ := hOk hrNe
  have hu3 : LiveExprIn H3 rOut (.sort uE) :=
    liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
      (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrNe, bagSingle, ↓reduceIte]; omega))
      (hExpr2 rOut (.sort uE) huH')
  have hCompatB' := v2CtxCompatCastB_of_callStep hStep hCompatB1
  obtain ⟨r', hTrR, _, hDef⟩ :=
    hRel.2.2.2.2.2.2 Δ dtyV (.sort w) (hLctxOk1.1.2.2.2.2 us1 hUs1L hUs1Ok) (fun _ => hCompatB')
      hdTr hdCb hSortTy1
  obtain ⟨uF, huF, rfl⟩ : ∃ uF, lkLevelToVLevel lps uE = some uF ∧ r' = .sort uF := by
    cases hTrR with | sort h => exact ⟨_, h, rfl⟩
  have huWf : uF.WF lps.length := lkLevelToVLevel_wf huF
  have huLe : uF.eval v1 ≤ 8 := by
    have h1 := hEnv.2.2.1.sort_inv (IsDefEqCastB.trans (IsDefEqCastB.symm hDef) hDef); omega
  exact ⟨rfl, ⟨hP3.1, Or.inr hP3.2⟩, uE, uF, hu3, huF, huWf, fun us _ hOkUs => by
    have hEq : us = us1 := hOkUs; subst hEq; exact ⟨huLe, .defeq hwLe hDef hXTy1⟩⟩

/-- **Complete 4-Wrapper Stage-3 Compiled TC-Soundness Package (`v2IndTcEngS3TcSound`):**
packages ALL 4 compiled Stage-3 TC wrappers (`lk_v2_ind_tc_{check,is_def_eq,infer,ensure_sort}`)
on `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` plus `v2IndTcEngTdOk` / `v2IndTcEngTdOkFresh`
structural laws (`5/6` verbatim + strengthened Law 3')! -/
@[expose] def v2IndTcEngS3TcSound (L1Mod L2PlainMod : Module) (semL2Plain : Env → Env)
    (ro : RoState) (rt pool : BitVec 64) (budInd : VBudget) (envInd : Spec.VEnv)
    (lkenvTmp : LkEnv) (lps : List LkName) : Prop :=
  -- 1. Compiled `lk_v2_ind_tc_check` at `Δ = .empty`:
  (∀ {st envRaw stRaw origTy lparams : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {rest : Bag} {ngIdx : BitVec 64} {origTyE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr H ext ed td [] rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed [] td →
    LiveExprIn H origTy origTyE → tcBound8Expr origTyE = true → lkExprLC origTyE →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) origTy →
    LiveLpsIn H lparams lps →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr 1#64) rest))) lparams →
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps (fun i => us.getD i 0) origTyE) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, origTy, lparams, ())
      (fun chk m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw 1#64 0#64 chk tmpErr' H H' ext ext' ed td'
            [] rest F m' ∧
          (chk = 0#64 → tmpErr' ≠ 0#32) ∧
          (chk ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed [] td' ∧
            (∃ rE, LiveExprIn H' chk rE) ∧
            ∃ origTyV : VExpr,
              TrExprS envInd lkenvTmp lps .empty origTyE origTyV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ ty0, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v [] origTyV ty0)) m) ∧
  -- 2. Compiled `lk_v2_ind_tc_is_def_eq` at open `Δ`:
  (∀ {st envRaw stRaw lh ln a b : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
      {aE bE : LkExpr} {aV bV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    ngIdx.toNat ≤ 0xFFFFFFFF →
    v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ →
    v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td →
    LiveExprIn H a aE → tcNoLitProjMData aE = true → v2ObsExprNoLet aE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) a →
    lkExprLC aE → TrExprS envInd lkenvTmp lps Δ aE aV →
    LiveExprIn H b bE → tcNoLitProjMData bE = true → v2ObsExprNoLet bE = true →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) b →
    lkExprLC bE → TrExprS envInd lkenvTmp lps Δ bE bV →
    v2DefEqSortOk lps (fun i => (List.replicate lps.length 1).getD i 0) aE bE →
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      ∃ u1 u2, u1.eval v ≤ 8 ∧ u2.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx aV (.sort u1) ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx bV (.sort u2)) →
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_is_def_eq" [i64, i64, i64]
      [i32] (st, a, b, ()) m
      (fun r m' => ∃ te' H' ext' td',
        v2IndTcPost st rt pool envRaw stRaw lh ln 0#64 te' H H' ext ext' ed td' lctxN rest F m' ∧
        (r.1 = 1#32 → te' = 0#32 ∧
          v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
            ed lctxN td' ∧
          ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
            let v := fun i => us.getD i 0
            ∀ u1 u2,
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV (.sort u1) →
              HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx bV (.sort u2) →
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u1) ∧
              IsDefEqCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
                Δ.toVCtx aV bV (.sort u2)))
      (fun _ _ _ _ => False)) ∧
  -- 3. Compiled `lk_v2_ind_tc_infer` at open `Δ`:
  (∀ {st envRaw stRaw lh ln e : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
      {eE : LkExpr} {eV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    ngIdx.toNat ≤ 0xFFFFFFFF →
    v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ →
    v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td →
    LiveExprIn H e eE → tcNoLitProjMData eE = true → v2ObsExprNoLet eE = true →
    v2Sort6Bound lps (fun i => (List.replicate lps.length 1).getD i 0) eE →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) e →
    lkExprLC eE → TrExprS envInd lkenvTmp lps Δ eE eV →
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      ∃ T, HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx eV T) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_infer" [i64, i64] i64 (st, e, ())
      (fun r m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln r tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (r = 0#64 → tmpErr' ≠ 0#32) ∧
          (r ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed lctxN td' ∧
            ∃ (rE : LkExpr) (rV : VExpr),
              LiveExprIn H' r rE ∧ tcNoLitProjMData rE = true ∧ lkExprLC rE ∧
              v2Sort7Type lps (fun i => (List.replicate lps.length 1).getD i 0) rE ∧
              TrExprS envInd lkenvTmp lps Δ rE rV ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                ∃ r2, vExprLevelEquiv rV r2 ∧
                  HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                    lps.length v Δ.toVCtx eV r2 ∧
                  ((∀ uE, rE ≠ .sort uE) →
                    ∃ u, u.eval v ≤ 8 ∧
                      HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                        lps.length v Δ.toVCtx r2 (.sort u)))) m) ∧
  -- 4. Compiled `lk_v2_ind_tc_ensure_sort` at open `Δ`:
  (∀ {st envRaw stRaw lh ln dty : BitVec 64} {tmpErr : BitVec 32}
      {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
      {lctxN : List (BitVec 64)} {rest : Bag} {ngIdx : BitVec 64} {Δ : VLCtx}
      {dtyE : LkExpr} {xV dtyV : VExpr} {F : Mem 64 → Prop} {m : Mem 64},
    v2IndTcPre st rt pool envRaw stRaw lh ln tmpErr H ext ed td lctxN rest F m →
    V2IndObsEnvTableAligned m ed lkenvTmp →
    v2ObsEnvSlotsMatch H ed lkenvTmp → v2ObsEnvMetaMatch ed lkenvTmp →
    ngIdx.toNat ≤ 0xFFFFFFFF →
    v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
    v2IndTcEngS3LctxOk budInd envInd lkenvTmp lps lkKernelFreshName H lctxN lh Δ →
    v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H envRaw
      ed lctxN td →
    LiveExprIn H dty dtyE → tcNoLitProjMData dtyE = true → v2ObsExprNoLet dtyE = true →
    v2Sort7OrBareSort lps (fun i => (List.replicate lps.length 1).getD i 0) dtyE →
    HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dty →
    lkExprLC dtyE → TrExprS envInd lkenvTmp lps Δ dtyE dtyV →
    (∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      let v := fun i => us.getD i 0
      HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
        Δ.toVCtx xV dtyV ∧
      ∃ w, w.eval v ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length v
          Δ.toVCtx dtyV (.sort w)) →
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_v2_ind_tc_ensure_sort" [i64, i64] i64 (st, dty, ())
      (fun se m' =>
        ∃ tmpErr' H' ext' td',
          v2IndTcPost st rt pool envRaw stRaw lh ln se tmpErr' H H' ext ext' ed td'
            lctxN rest F m' ∧
          (se = 0#64 → tmpErr' ≠ 0#32) ∧
          (se ≠ 0#64 → tmpErr' = 0#32 ∧
            v2IndTcEngS3CacheReady budInd envInd lkenvTmp lps lkKernelFreshName ngIdx H' envRaw
              ed lctxN td' ∧
            ∃ (uE : LkLevel) (uF : VLevel),
              LiveExprIn H' se (.sort uE) ∧ lkLevelToVLevel lps uE = some uF ∧
              uF.WF lps.length ∧
              ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
                let v := fun i => us.getD i 0
                uF.eval v ≤ 8 ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx xV (.sort uF))) m)

/-- **0-TC-Hyp Discharge of ALL 4 Compiled Stage-3 TC Wrappers
(`v2IndTcEng_s3TcSound_discharged`):**
unconditionally proves `v2IndTcEngS3TcSound` directly from compiled `lkSfTcEngineSccMod`
(`v2SemCutAt` on Plain `hooks = 0#64`) for ANY `v2IndTcEngEnvOk` Stage-3 temporary environment! -/
theorem v2IndTcEng_s3TcSound_discharged
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt pool : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budInd : VBudget} {envInd : Spec.VEnv} {lkenvTmp : LkEnv} {lps : List LkName}
    (hEnv : v2IndTcEngEnvOk budInd envInd lkenvTmp) :
    v2IndTcEngS3TcSound L1Mod L2PlainMod semL2Plain ro rt pool budInd envInd lkenvTmp lps :=
  ⟨fun hPre hAl hSlot hMeta hRdy hOrigL hOrigB8 hOrigLc hOrigR hLpsL hLpsR hLvlB =>
     v2IndTcEng_s3_tcCheck_of_engine deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv hPre
       hAl hSlot hMeta hRdy hOrigL hOrigB8 hOrigLc hOrigR hLpsL hLpsR hLvlB,
   fun hPre hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy haL haNo haNl haR haLc haTr hbL hbNo
       hbNl hbR hbLc hbTr hSortOk hTyAll =>
     v2IndTcEng_s3_tcIsDefEq_of_engine deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv hPre
       hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy haL haNo haNl haR haLc haTr hbL hbNo hbNl
       hbR hbLc hbTr hSortOk hTyAll,
   fun hPre hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy heL heNo heNl heS6 heR heLc heTr hTyAll =>
     v2IndTcEng_s3_tcInfer_of_engine deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv hPre
       hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy heL heNo heNl heS6 heR heLc heTr hTyAll,
   fun hPre hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy hdL hdNo hdNl hdS7 hdR hdLc hdTr hTyAll =>
     v2IndTcEng_s3_tcEnsureSort_of_engine deps api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv
       hPre hAl hSlot hMeta hNgLe hFrL hNdL hLctxOk hRdy hdL hdNo hdNl hdS7 hdR hdLc hdTr hTyAll⟩

end

#assert_std3 v2IndTcEng_s3_tcCheck_of_engine
#assert_std3 v2IndTcEng_s3_tcIsDefEq_of_engine
#assert_std3 v2IndTcEng_s3_tcInfer_of_engine
#assert_std3 v2IndTcEng_s3_tcEnsureSort_of_engine
#assert_std3 v2IndTcEngS3TcSound
#assert_std3 v2IndTcEng_s3TcSound_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage3
