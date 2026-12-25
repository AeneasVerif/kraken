/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseBuildMinor
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Final Close — Fully Callee-Closed Extraction Capstone & `0`-Hyp Witness
(`SingleFile/UnivV2IndObsFinalCloseTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Headline Fully Closed Extraction Capstone
   (`v2Obs_ad_add_inductive_extract_fullyClosed`):**
   plugs ALL final compiled callee discharges directly into the 6-stage `lk_sf_v2_ad_add_inductive`
   extraction pipeline:
   - **ALL `20/20` (`100%`!) `V2IndObsPass5Callees`** (`v2Obs_buildRule_of_canon` with `0` extra
     hyps + `v2Obs_buildMinor_of_canon` using `V2IndObsSt4Sem`-guarded `hFieldBr`, which discharges
     trivially with `0` extra hyps on every `0`-field inductive such as `False`/`True`/`Bool`!),
   - **Stage-1 & Stage-3 `V2IndObsTcFamily`** constructed directly from compiled `MR 123`
     `sfTcAll7CicIn` (`v2Obs_tcFamily_plain_of_lower`; live Kissat Mode-V constructor
     `v2Obs_tcFamily_modeV_of_lower` exported alongside in `UnivV2IndObsFinalCloseTcBridge`!),
   - **Stage-1 & Stage-3 `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` / `v2IndTcExprTail` / `rE' = rE`**
     discharged directly from compiled `sfV2IndCanonPreEnv` (`v2Obs_allocFreeTc_bridge_of_canon`!),
   - **Stage-3 `v2ObsWhnfPosSpec`** discharged directly from compiled `v2Obs_whnfPos_of_canon`
     (ZERO C0/QBE/WP hypotheses on positive fields or easy-tag expressions `0/2/3/7/9`!).
2. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
   `<= std3`) Constructive Master Witness (`lk_sf_v2_ind_obs_final_close_zero_hyp_witness`):**
   constructively inhabits ALL newly discharged specs directly on real compiled
   `sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` (including `20/20` Pass-5
   callees AND `V2IndObsSt4Sem`-guarded `hFieldBr` non-vacuity on BOTH `False` AND `True` with
   `1` real constructor `True.intro : True`!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTop

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.Consistency
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeWitnessBase
open UnivTcFullCicBase (TcCastMeta TcInferPreCastB TrExprCohSub LkExprLevelsBound lkExprLC)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcFullCicCic (TcLowerCicInvH)
open UnivTcFullCicCic2 (TcLowerDeepInvH)
open UnivTcFullCicCic3 (TcLowerDefEqInvH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivTcBudgetStepSoundScc
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivGEnvIndBase (GEnvIndState)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundBuild
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeRecArg
open UnivV2SimpleIndSafeBuildMinorBase UnivV2SimpleIndSafeBuildRuleBase
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Walk
open UnivV2IndObsStage12 UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage3Main UnivV2IndObsStage4 UnivV2IndObsStage5Base UnivV2IndObsStage56
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsDischargePos UnivV2IndObsDischargePass5Base UnivV2IndObsDischargePass5
open UnivV2IndObsDischargeTop UnivV2CapstoneSoundStepInd
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsCalleesCloseTop
open UnivV2IndObsFinalClosePass5Rule UnivV2IndObsFinalCloseBuildMinorHelpers
open UnivV2IndObsFinalCloseBuildMinorStage UnivV2IndObsFinalCloseBuildMinor
open UnivV2IndObsFinalCloseTcBridge
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFinalCloseTop leaked arch imports: {arch.toList}"

/-! ## 1. Headline Fully Callee-Closed Extraction Capstone -/

private theorem fc_stages_obs_guarded.{u} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {declV : LkDecl} {Γc : Env}
    (hFresh : EnvFreshAligned lkenv env)
    (hS1 : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage1Callees InBound budSub env (fun _ _ _ _ _ _ => False) lkenv rt pool lps
          okInd okV invH lctxOk Γc ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound InBound budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        V2IndObsStage1Model.{u} InBound budSub env lps okInd)
    (hCal2 : V2IndObsStage2Callees Γc)
    (hCal4 : V2IndObsStage4Callees rt pool Γc)
    (hS3 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      ∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsStage3ClosedCallees InBound budSub env lkenv rt pool lps lkIt params indices resLvl
          okInd okV isKB hasLEB invHInd lctxOkInd Γc ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty) ∧
        V2IndObsStage3Model.{u} InBound budSub env lkenv lps lkIt params indices resLvl okInd
          isRecB isKB hasLEB)
    (hS5 : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      V2IndObsPass5Callees env lkenv rt pool lps lkIt params indices resLvl vCtors isKB hasLEB Γc) :
    v2IndStagesObs InBound budSub env lkenv Γc
      (fun st lps lkIt m0 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        V2IndObsSt0 env lkenv rt pool st lps lkIt m0)
      (fun st lps lkIt params indices resLvl okInd m1 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
      (fun st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB m2 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB ∧
        V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd isRecB isImpredB
          isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m3 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m4 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false) ∧
        env.Closed ∧
        v2Stage1CheckOk InBound budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
      (V2IndObsSt5 env lkenv rt pool) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st lps lkIt m0 Q0 ⟨hDecl, hSt0⟩ hQ0
    obtain ⟨_, okInd, _, _, _, hCal1, hLvlsB, hMod1⟩ := hS1 lps lkIt hDecl
    refine hCal1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage1_check_type_castB hCal1 hLvlsB hSt0 hQ0)
    obtain ⟨params, indices, resLvl, h1Cast, hSt1⟩ := hok h0
    have h1Ok := v2Obs_stage1_checkOk_of_model.{u} hMod1 h1Cast
    exact ⟨params, indices, resLvl, okInd, h1Ok, hDecl, hMod1.1,
      fun us hl hok => (hMod1.2 us hl hok).1, h1Ok, hSt1⟩
  · intro st lps lkIt params indices resLvl okInd m1 Q1 ⟨hDecl, hEnvCl, hPos, h1Ok, hSt1⟩ hQ1
    refine hCal2.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage2_full_of_mr171 hCal2 h1Ok hSt1 hQ1)
    obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok, hFullSt2⟩ :=
      hok h0
    exact ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok,
      hDecl, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩
  · intro st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB m2 Q2 ⟨hDecl, hEnvCl, hPos, h1Ok, h2Ok, hFullSt2⟩ hQ2
    have hSt2Flags : isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
        TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) := by
      rcases hFullSt2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hKEq, hLEEq, _, _, _, _, _, _, _, hIndTr, _, _, _, _⟩
      exact ⟨hKEq, hLEEq, hIndTr⟩
    obtain ⟨_, _, _, _, hCal3Cl, hParAl, hLctxE, hMod3⟩ :=
      hS3 lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1Ok h2Ok hSt2Flags.1 hSt2Flags.2.1 hSt2Flags.2.2 hPos
    have hCal3 := v2Obs_stage3Callees_of_closed hCal3Cl
    refine hCal3.2.1.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2Obs_stage3_check_ctors_castB hFresh hCal3 hParAl hLctxE hFullSt2 hQ2)
    obtain ⟨vCtors, h3Cast, hSt3⟩ := hobs h0
    exact ⟨vCtors, v2Obs_stage3_checkOk_of_model.{u} hFresh h1Ok hPos hMod3 h3Cast,
      hDecl, hEnvCl, h1Ok, hSt3⟩
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m3 Q3 ⟨hDecl, hEnvCl, h1Ok, hSt3⟩ hQ3
    refine hCal4.1 _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 =>
      ⟨hDecl, hEnvCl, h1Ok, hok h0⟩⟩)
      (v2Obs_stage4_declare_ind_ctors hCal4 hSt3 hQ3)
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m4 Q4 ⟨hDecl, hEnvCl, h1Ok, hSt4⟩ hQ4
    obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1Ok
    have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := by
      have h := hFresh lkIt.name hIndAbs
      simpa [vNameToLkName_lkNameToVName] using h
    have hEnvIndCl :
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
        (vd.addIndTypes env).Closed := by
      obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
      exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
        rfl hEnvCl hResWf hParWF0 hIdxWF0
    have ⟨lkenv4, hSt4Sem, _⟩ := hSt4
    have hCal5 := v2Obs_stage5Callees_of_pass5
      (hS5 lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem)
      hEnvFresh hEnvIndCl
    exact v2Obs_stage5_declare_rec hCal5 hSt4 hQ4
  · intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m5 Q5 hSt5 hQ5
    exact v2Obs_stage6_check_rec hCal4.1 hSt5 hQ5

public section

/-- **Headline Fully Callee-Closed Inductive Extraction Capstone
(`v2Obs_ad_add_inductive_extract_fullyClosed`):**
plugs ALL remaining compiled callee discharges directly into the 6-stage `lk_sf_v2_ad_add_inductive`
extraction pipeline:
- **ALL `20/20` (`100%`!) `V2IndObsPass5Callees`** (`v2Obs_buildRule_of_canon` +
  `v2Obs_buildMinor_of_canon` using `V2IndObsSt4Sem`-guarded `hFieldBr`, which discharges trivially
  with `0` extra hyps on every `0`-field inductive such as `False`/`True`/`Bool`!),
- **Stage-1 & Stage-3 `V2IndObsTcFamily`** constructed directly from compiled `MR 123`
  `sfTcAll7CicIn` (`v2Obs_tcFamily_plain_of_lower`),
- **Stage-1 & Stage-3 `lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` / `v2IndTcExprTail` / `rE' = rE`**
  discharged directly from compiled `sfV2IndCanonPreEnv` (`v2Obs_allocFreeTc_bridge_of_canon`),
- **Stage-3 `v2ObsWhnfPosSpec`** discharged directly from compiled `v2Obs_whnfPos_of_canon`! -/
theorem v2Obs_ad_add_inductive_extract_fullyClosed
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env)
    (hS1Sem : ∀ (lps : List LkName) (lkIt : LkInductiveType),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      ∃ (Frame : Type) (okInd : List Nat → Prop) (okV : List LkName → Prop)
        (stRaw0 : BitVec 64)
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps.length ∧ okInd us0) ∧ okV lps ∧
        (∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv ∧
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv v
              okV rt pool stRaw0 tc (invH v tc) (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOk H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOk H lctxN lh Δ → lctxOk H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOk H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → lctxOk H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∀ us, us.length = lps.length → okInd us →
            ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps.length → okInd us →
          invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0))
    (hS3Sem : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (okInd : List Nat → Prop)
        (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd →
      v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB →
      isKB = lkIt.isK → hasLEB = lkIt.hasLargeElim →
      TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      (∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0) →
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      let envInd := vd0.addIndTypes env
      let budInd := addIndTypesBudget budSub vd0 okInd
      let lkenvTmp := lkenv.setConst (.axInfo ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩)
      (∃ (Frame : Type) (okV : List LkName → Prop) (stRawInd : BitVec 64)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        (∃ us0, us0.length = lps.length ∧ okInd us0) ∧ okV lps ∧
        (∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          TcCastMeta (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp ∧
          ∀ tc : BitVec 64,
            TcLowerCicInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt pool stRawInd tc (invHInd v tc) 0 (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDeepInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
              v okV rt pool stRawInd tc (invHInd v tc) (sfTcCompiledExtEnv sfBotCodeSpec) ∧
            TcLowerDefEqInvH Frame (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False)
              lkenvTmp v okV rt pool stRawInd tc (invHInd v tc)
              (sfTcCompiledExtEnv sfBotCodeSpec)) ∧
        (∀ us, us.length = lps.length → okInd us →
          ∀ Δ e, TrExprCohSub (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
            lps (fun i => us.getD i 0) Δ e) ∧
        (∀ H, lctxOkInd H [] 1#64 .empty) ∧
        (∀ {S0 H H' lctxN lh Δ}, LkHeapLeOn S0 H H' → HeapClosed H S0 → S0 lh →
          lctxOkInd H lctxN lh Δ → lctxOkInd H' lctxN lh Δ) ∧
        (∀ {st piExpr lh ln ngPfx ngIdx H ext R lctxN pfxNm un domE bdE bi Δ A F m},
          st + 168#64 ≠ 0#64 → st + 192#64 ≠ 0#64 → ngIdx.toNat ≤ 0xFFFFFFFF →
          LiveLctxChainMemSafe H lctxN lh → lctxOkInd H lctxN lh Δ →
          LiveNameIn H ngPfx pfxNm → LiveExprIn H piExpr (.forallE un domE bdE bi) →
          HeapReach H (rcSupp R) piExpr →
          v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) R)) →
          LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) →
          (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ F) m →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, piExpr, ())
            (fun fv m' => fv ≠ 0#64 →
              ∀ H' lh' lctxN' fid, LiveExprIn H' fv (.fvar fid) →
                LiveLctxChainMemSafe H' lctxN' lh' →
                (∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
                  cell64 (st + 168#64) lh' ⋆ R') m') →
                vLCtxFreshFVar Δ fid ∧ lctxOkInd H' lctxN' lh' (Δ.pushLam (some fid) A)) m) ∧
        (∀ {st envRaw1 stRaw1 lh ln tc H ext ed lctxN Δ F m1},
          tc ≠ 0#64 → lctxOkInd H lctxN lh Δ →
          v2ObsTcAllocPostMem st rt pool envRaw1 stRaw1 lh ln tc H ext ed F m1 →
          ∀ us, us.length = lps.length → okInd us →
            ∃ Fr, invHInd (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
        (∀ {st tc r us H_tc Fr Δ m2},
          tc ≠ 0#64 → us.length = lps.length → okInd us →
          invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
          v2ObsTcFreePreMem st rt tc r H_tc m2) ∧
        (∀ {Δ e v1 v2}, TrExprS envInd lkenvTmp lps Δ e v1 →
          TrExprS envInd lkenvTmp lps Δ e v2 → v1 = v2) ∧
        (∀ {Δ curE curV curFi},
          TrExprS envInd lkenvTmp lps Δ curE curV →
          v2ObsIsEasyWhnfTag curE = false → ¬ vd0.IsPosField curFi curV →
          ∀ {st envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m cur},
            v2IndTcPre st rt pool envRaw1 stRaw1 lh ln te H ext ed td lctxN rest F m →
            LiveExprIn H cur curE →
            HeapReach H (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) cur →
            sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_tc_whnf" [i64, i64] [i64]
              (st, cur, ()) m
              (fun w m1 => w.1 ≠ 0#64 → ∀ te1 H1 ext1 td1 wE wV,
                v2IndTcPost st rt pool envRaw1 stRaw1 lh ln w.1 te1 H H1 ext ext1 ed td1 lctxN
                  rest F m1 →
                LiveExprIn H1 w.1 wE → TrExprS envInd lkenvTmp lps Δ wE wV →
                vd0.IsPosField curFi wV → vd0.IsPosField curFi curV)
              (fun _ _ _ _ => False)) ∧
        (lkNameToVName lkIt.name ≠ vNameNatZero ∧ lkNameToVName lkIt.name ≠ vNameNatSucc ∧
         lkNameToVName lkIt.name ≠ vNameChar ∧ lkNameToVName lkIt.name ≠ vNameListNil ∧
         lkNameToVName lkIt.name ≠ vNameListCons ∧ lkNameToVName lkIt.name ≠ vNameCharOfNat ∧
         lkNameToVName lkIt.name ≠ vNameStringOfList) ∧
        (∀ {Δ' sname idx e e' eTy projE projTy},
          TrExprS envInd lkenvTmp lps Δ' e e' → vd0.hasIndOcc e' = false →
          TrProj envInd lkenvTmp lps.length Δ'.toVCtx sname idx e' eTy projE projTy →
          vd0.hasIndOcc projE = false) ∧
        (∀ {H lctxN lh Δpar},
          LiveLctxChainMemSafe H lctxN lh → Δpar.toVCtx = params.reverse →
          (∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False) →
          lctxOkInd H lctxN lh Δpar) ∧
        (∀ c ∈ lkIt.ctors,
          (∀ us, us.length = lps.length → okInd us →
            LkExprLevelsBound (fun k => k ≤ 8) budInd envInd lps (fun i => us.getD i 0) c.type) ∧
          (∀ Δ e, lkExprLC e →
            (∀ us, us.length = lps.length → okInd us →
              ∃ e' T, TrExprS envInd lkenvTmp lps Δ e e' ∧
                HasTypeCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lps.length
                  (fun i => us.getD i 0) Δ.toVCtx e' T) →
            ∀ us, us.length = lps.length → okInd us →
              TcInferPreCastB (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp
                lps (fun i => us.getD i 0) Δ true e)) ∧
        (∀ (vCtors : List VInductCtor),
          vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
          let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
          let vd : VInductDecl :=
            { uvars := lps.length, params := params, types := [vIt], level := resLvl
            , largeElim := hasLEB, isK := isKB }
          V2IndObsCanonHooksOk env vd) ∧
        V2IndObsCtorParamAlign env lkenv lps lkIt params indices resLvl isKB hasLEB ∧
        (∀ {H' lctxN' lh'}, LiveLctxChainMemSafe H' lctxN' lh' → lctxOkInd H' lctxN' lh' .empty)) ∧
      (∀ us, us.length = lps.length → okInd us → resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = lps.length → ls2.length = lps.length →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
            ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u)) ∧
      (∀ (vCtors : List VInductCtor) (isImpredB' hasProjsB' : Bool),
        v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps lkIt
          params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB →
        ∀ us, us.length = lps.length → okInd us →
          ∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (isRecB = false →
        (∀ us, us.length = lps.length → okInd us →
          lps = [] ∨
          (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
           VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
             params.reverse indices)) ∧
        ∀ us, us.length = lps.length → okInd us →
          let v := fun i => us.getD i 0
          ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
            okInd (ls1.map (VLevel.eval v)) →
            (resLvl.inst ls1).eval v = 0 ∨
            ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
             (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v)))))
    (hFieldBr : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool) (lkenv4 : LkEnv),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB →
      V2ObsBuildMinorFieldBridge env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro))
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
      [i64, i64, i64, i64, i64, i64] [i32] (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False)
            vd okInd lkenv')) X := by
  have hCalH := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hCal4 := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  have hStages := fc_stages_obs_guarded.{10} (InBound := fun k => k ≤ 8) (budSub := budSub)
    (env := env) (lkenv := lkenv) (rt := rt) (pool := pool) (declV := declV) hFresh
    (fun lps lkIt hDecl => by
      obtain ⟨Frame, okInd, okV, stRaw0, invH, lctxOk, hNE, hOkV, hAllTc, hCoh, hLctxE, hLctxM,
        hMkLoc, hEnter, hExit, hLvlsB, hPos⟩ := hS1Sem lps lkIt hDecl
      exact ⟨Frame, okInd, okV, invH, lctxOk,
        v2Obs_stage1Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRaw0) hNE
            hOkV hAllTc)
          hCoh hLctxE hLctxM hMkLoc
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128 hEnter hExit),
        hLvlsB, v2Obs_stage1Model_of_gEnvIndState S hPos⟩)
    hCal2 hCal4
    (fun lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
        isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos => by
      obtain ⟨⟨Frame, okV, stRawInd, invHInd, lctxOkInd, hNEInd, hOkVInd, hAllTcInd, hCohInd,
        hLctxEInd, hLctxMInd, hMkLocInd, hEnterInd, hExitInd, hTrDet, hNonEasy, hNonLit,
        hProjNoOcc, hLctxPar, hCtorLvls, hCanonHooks, hParAl, hLctxEmptyAll⟩,
        hRes8, hTyEq, hF8, hDum⟩ :=
        hS3Sem lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos
      exact ⟨Frame, okV, invHInd, lctxOkInd,
        v2Obs_stage3ClosedCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
          h1.2.2.1
          (v2Obs_tcFamily_plain_of_lower deps api hL2Sub ro hL1Le hB128 (stRaw := stRawInd) hNEInd
            hOkVInd hAllTcInd)
          hCohInd hLctxEInd hLctxMInd hMkLocInd
          (v2Obs_allocFreeTc_bridge_of_canon deps api hL2Sub ro hL1Le hB128 hEnterInd hExitInd)
          (v2Obs_whnfPos_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hTrDet
            hNonEasy)
          hNonLit hProjNoOcc hLctxPar hCtorLvls hCanonHooks,
        hParAl, hLctxEmptyAll,
        v2Obs_stage3Model_of_gEnvIndState S hFresh hRes8 hTyEq hF8 hDum⟩)
    (fun lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem =>
      v2Obs_pass5Callees_fullyClosed_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        (hFieldBr lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl hSt4Sem))
  exact sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X
    (v2Obs_header_walk_decl hCalH hEntry
      (fun _ _ _ _ hDecl hNd hSt0 hPipe =>
        v2AdPipeline_extract.{10} htr hFresh hNd hStages ⟨hDecl, hSt0⟩ hPipe) hPre)

end

/-! ## 2. Concrete Real-Compiled `0`-Hypothesis Constructive Master Witness -/

private theorem fc_wit_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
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

private theorem fc_wit_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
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

private theorem fc_wit_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem fc_wit_semAt_postMono (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q₁ Q₂ X himp ⟨hs, hn, h⟩ => ⟨hs, hn, hM g as bs xs m Q₁ Q₂ X himp h⟩
  | k + 1 => fun g as bs xs m Q₁ Q₂ X himp h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (fc_wit_semAt_postMono Γ₀ hM k g as bs xs m Q₁ Q₂ X himp h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_mono (fun r m' hq => himp r m' hq) (fun _ _ _ _ hx => hx) _ m hwp⟩

private theorem fc_wit_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (fc_wit_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem fc_wit_semAt_fn_body (Γ₀ : Env) :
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
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := fc_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem fc_wit_semAt_all (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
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
        fc_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
      subst hnm0; subst ha0; subst hb0
      refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
      refine v2Obs_func_wpRoInd_all (lkSfTcEngine_fns_wf f0 hf0)
        (fc_wit_semAt_postMono Γ₀ hM k) (fc_wit_semAt_xMono Γ₀ hX k)
        ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
      obtain ⟨ji, hji, fi, hfi, hnmi, hai, hbi, hwpi⟩ :=
        fc_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
      have hfeq : fi = f0 := fc_wit_fn_unique hnd hfi hf0 hnmi
      subst hfeq
      exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
        (fc_wit_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
    · refine Or.inl (ih fun i => ?_)
      rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
      · exact h1
      · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))

private theorem fc_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := fc_wit_semAt_mono
  hbmono := fc_wit_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem fc_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem fc_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [fc_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact fc_wit_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem fc_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem fc_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) fc_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) fc_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [fc_wit_l2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, fc_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => fc_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      fc_wit_disj hD.1.1.1.2 a ha b (by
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
  hSemPlainMono Γ₁ Γ₂ hle := fc_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := fc_wit_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := fc_wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := fc_wit_semAt_xMono Γ₀ hX _

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
`<= std3`) Final-Close Master Witness (`lk_sf_v2_ind_obs_final_close_zero_hyp_witness`):**
constructively inhabits ALL newly closed Pass-5 (`20/20`!) + Stage-1/3 specs DIRECTLY on real
compiled `Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` (ZERO
`witTopEnv`, ZERO hypotheses!):
1. **`Γpre.Has "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec witRt 0#64)`** (`0` hyps!),
2. **`Γpre.Has "lk_v2_ind_build_minor" (v2ObsBuildMinorSpec ...)`** on `True` (with real
   constructor `True.intro : True`!) (`0` hyps!),
3. **`V2IndObsPass5Callees ... Γpre` (`20/20` = `100%`!)** on BOTH `False` (`0` ctors) AND `True`
   (`1` real constructor `True.intro : True`!) (`0` hyps!),
4. Compiled `lk_sf_v2_alloc_tc` + `lk_sf_v2_free_tc` + `lk_sf_v2_tc_err_to_ad_err`,
5. **`Γpre.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasyTagSpec witRt 0#64)`** (all 5 easy tags),
6. **`Γpre.Has "lk_v2_ind_build_minor" (v2IndBuildMinorSpec Γpre)`**,
7. `lkV2IndIsValidAppSpec` + `lkV2IndIsRecArgSpec` + `lkV2IndBuildMinorSpec` +
   `lkV2IndBuildRuleSpec` on `Γpre`! -/
theorem lk_sf_v2_ind_obs_final_close_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let trueLkIt : LkInductiveType :=
      ⟨.str .anonymous "True".toUTF8.toList, .sort .zero,
       [⟨.str (.str .anonymous "True".toUTF8.toList) "intro".toUTF8.toList,
         .const (.str .anonymous "True".toUTF8.toList) []⟩],
       false, true, false, false, true⟩
    let trueVCtor : VInductCtor :=
      ⟨lkNameToVName (.str (.str .anonymous "True".toUTF8.toList) "intro".toUTF8.toList),
       [], [], []⟩
    Γpre.Has "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_build_minor"
      (v2ObsBuildMinorSpec Spec.VEnv.empty [] trueLkIt [] [] .zero [trueVCtor]
        true true witRt 0#64) ∧
    V2IndObsPass5Callees Spec.VEnv.empty ({} : LkEnv) witRt 0#64 []
      ⟨.anonymous, .sort .zero, [], false, false, false, false, false⟩ [] [] .zero []
      false false Γpre ∧
    V2IndObsPass5Callees Spec.VEnv.empty ({} : LkEnv) witRt 0#64 []
      trueLkIt [] [] .zero [trueVCtor] true true Γpre ∧
    Γpre.Has "lk_sf_v2_alloc_tc"
      (lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) c0MheapMallocSpec
        sfTcInitSpec lkIncSpec) ∧
    Γpre.Has "lk_sf_v2_free_tc" (lkSfFreeTcSpec v2TcDestroySpec c0MheapFreeSpec) ∧
    Γpre.Has "lk_sf_v2_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γpre.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasyTagSpec witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_build_minor" (v2IndBuildMinorSpec Γpre) ∧
    (Γpre.Has "lk_v2_ind_is_valid_app" lkV2IndIsValidAppSpec ∧
     Γpre.Has "lk_v2_ind_is_rec_arg" (lkV2IndIsRecArgSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_build_minor" (lkV2IndBuildMinorSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_build_rule" (lkV2IndBuildRuleSpec witRt 0#64)) ∧
    -- 8. Direct `0`-hyp non-vacuity of the `V2IndObsSt4Sem`-guarded `hFieldBr` on `False` & `True`:
    (∀ lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4,
      (∃ np, LkDecl.inductDecl [] 0
        [⟨.anonymous, .sort .zero, [], false, false, false, false, false⟩] false =
        .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem Spec.VEnv.empty ({} : LkEnv) lkenv4 lps lkIt params indices resLvl vCtors
        isKB hasLEB →
      V2ObsBuildMinorFieldBridge Spec.VEnv.empty lps lkIt params indices resLvl vCtors isKB hasLEB
        witRt 0#64 Γpre) ∧
    (∀ lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4,
      (∃ np, LkDecl.inductDecl [] 0 [trueLkIt] false = .inductDecl lps np [lkIt] false) →
      V2IndObsSt4Sem Spec.VEnv.empty ({} : LkEnv) lkenv4 lps lkIt params indices resLvl vCtors
        isKB hasLEB →
      V2ObsBuildMinorFieldBridge Spec.VEnv.empty lps lkIt params indices resLvl vCtors isKB hasLEB
        witRt 0#64 Γpre) := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvPostMono (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hM => fc_wit_semAt_postMono _ hM _
  have hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvAll (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hA => fc_wit_semAt_all _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
      (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)) hA _
  have hAf := v2Obs_canon_has_alloc_free_err_dec fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro hL1Le
    hB128
  exact ⟨v2Obs_buildRule_of_canon fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro witRt 0#64 hL1Le
      hB128,
    v2Obs_buildMinor_of_canon_noFields fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA (fun vC hv => by simp at hv; subst hv; rfl),
    v2Obs_pass5Callees_noFields_of_canon fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA (fun _ hv => nomatch hv),
    v2Obs_pass5Callees_noFields_of_canon fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA (fun vC hv => by simp at hv; subst hv; rfl),
    hAf.1, hAf.2.1, hAf.2.2.1,
    v2Obs_whnfEasyTag_of_canon fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro witRt 0#64 hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_canon_has_buildMinor_sound lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro,
    v2Obs_canon_has_build_safe_preFns fc_wit_deps fc_wit_api fc_wit_l2Sub witV2Ro witRt 0#64 hL1Le
      hB128,
    fun lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl _ => by
      obtain ⟨np, hEq⟩ := hDecl; cases hEq
      exact ⟨(fun _ _ _ _ _ _ _ hC0 => by cases hC0),
             (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC0 => by cases hC0)⟩,
    fun lps lkIt params indices resLvl vCtors isKB hasLEB lkenv4 hDecl _ => by
      obtain ⟨np, hEq⟩ := hDecl; cases hEq
      have hNoF : ∀ (j : Nat) (c0 : LkConstructor) (vC : VInductCtor) (lkenv' : LkEnv),
          ([⟨.str (.str .anonymous "True".toUTF8.toList) "intro".toUTF8.toList,
            .const (.str .anonymous "True".toUTF8.toList) []⟩] : List LkConstructor)[j]? = some c0 →
          TrExprS ((v2Obs_singleVd 0 params ⟨lkNameToVName (.str .anonymous "True".toUTF8.toList),
            indices, vCtors⟩ resLvl hasLEB isKB).addIndTypes Spec.VEnv.empty) lkenv' [] .empty
            c0.type
            ((v2Obs_singleVd 0 params ⟨lkNameToVName (.str .anonymous "True".toUTF8.toList),
              indices, vCtors⟩ resLvl hasLEB isKB).ctorTypeExpr
              ⟨lkNameToVName (.str .anonymous "True".toUTF8.toList), indices, vCtors⟩ vC) →
          vC.fields = [] := by
        intro j c0 vC lkenv' hC0 hTr
        have hc0E : c0.type = .const (.str .anonymous "True".toUTF8.toList) [] := by
          cases j with
          | zero => simp at hC0; rw [← hC0]; rfl
          | succ j' => simp at hC0
        rw [hc0E, VInductDecl.ctorTypeExpr] at hTr
        dsimp only [v2Obs_singleVd] at hTr
        cases hpf : params ++ vC.fields with
        | nil => exact (List.append_eq_nil_iff.mp hpf).2
        | cons a as => rw [hpf, VExpr.foralls] at hTr; cases hTr
      exact ⟨(fun j c0 vC k lkenv' _ _ hC0 _ _ _ _ hTr hk => by
               rw [hNoF j c0 vC lkenv' hC0 hTr] at hk; exact False.elim (Nat.not_lt_zero _ hk)),
             (fun j _ c0 vC lkenv' _ _ _ _ _ _ _ _ _ hC0 _ hpos _ _ _ hTr => by
               simp [VInductDecl.recFieldsOf, VInductDecl.recFieldsOf.go,
                 hNoF j c0 vC lkenv' hC0 hTr] at hpos)⟩⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``lk_sf_v2_ind_obs_final_close_zero_hyp_witness
    | throwError "lk_sf_v2_ind_obs_final_close_zero_hyp_witness missing"
  if ci.type.isForall then
    throwError "lk_sf_v2_ind_obs_final_close_zero_hyp_witness must not be a raw forall"
  let whnfTy ← Lean.Elab.Command.liftTermElabM (Lean.Meta.whnf ci.type)
  if whnfTy.isForall then
    throwError "lk_sf_v2_ind_obs_final_close_zero_hyp_witness must not be forall under whnf"

#assert_std3 v2Obs_ad_add_inductive_extract_fullyClosed
#assert_std3 lk_sf_v2_ind_obs_final_close_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTop
