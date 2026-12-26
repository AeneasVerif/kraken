/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Callees Close — Top-Level Callee-Closed Extraction Capstone & `0`-Hyp Witness
(`SingleFile/UnivV2IndObsCalleesCloseTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Headline Callee-Closed Extraction Capstone
   (`v2Obs_ad_add_inductive_extract_calleesClosed`):**
   plugs ALL discharged compiled callee bundles directly into MR 189's
   `v2Obs_ad_add_inductive_extract_leafClosed`:
   - `17/17` `V2IndObsHeaderCallees` (MR 187),
   - `22/22` `V2IndObsStage2Callees` (MR 187),
   - `13/13` `V2IndObsPosHelperCallees` (MR 189),
   - **`22/22` (`100.0%`!) `V2IndObsStage4Callees`** (`v2Obs_stage4Callees_of_canon` — ZERO
     `hAddAl4`!),
   - **ALL `26` compiled L1/L2/`sfV2IndPreFns` callees (+ `2` env props = `28` conjuncts) of
     `V2IndObsStage1Callees`** (`v2Obs_stage1Callees_of_canon`, including
     `v2ObsMkLocalForValSpec`, `v2ObsWhnfEasySpec`, and `v2ObsEnsureSortEasySpec`),
   - **ALL `19` direct compiled L1/L2/`sfV2IndPreFns` callees + BOTH compiled table-aligned env
     mutators (`hAddAl` + `hErAl`) of `V2IndObsStage3ClosedCallees`**
     (`v2Obs_stage3ClosedCallees_of_canon`),
   - **`18/20` compiled L1/L2/`sfV2IndPreFns` callees (including `22/22` Stage-4, `declare_rec`,
     `v2ObsMkAppNValSpec`, MR 189 `v2ObsRecValFinishSpec`, `v2ObsPass5WhnfSpec`,
     `v2ObsMkLocalForValSpec`, `v2ObsLctxMkCdeclValSpec`, `v2ObsLctxMkPiValSpec`, and
     `v2ObsInferImplicitSpec`) of `V2IndObsPass5Callees`** (`v2Obs_pass5Callees_of_canon`,
     leaving ONLY `v2ObsBuildRuleSpec` and `v2ObsBuildMinorSpec`),
   - `GEnvIndState → V2IndObsStage1Model/Stage3Model` (MR 187),
   leaving ONLY genuine semantic/Layer-1/value-refinement contracts (ZERO L1/L2/`sfV2IndPreFns`
   callee hypotheses, ZERO refutable hypotheses added!).
2. **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
   `<= std3`) Constructive Witness (`lk_sf_v2_ind_obs_callees_close_zero_hyp_witness`):**
   constructively inhabits ALL discharged callee bundles DIRECTLY on real compiled
   `sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` and
   `sfCanonΓL1 lkSfRtLiveMod witV2Ro` (ZERO `witTopEnv`, ZERO hypotheses!):
   - `V2IndObsHeaderCallees Γpre` (`17/17`),
   - `V2IndObsStage2Callees Γpre` (`22/22`, including `v2ObsHasOccValSpec`),
   - `V2IndObsPosHelperCallees Γpre` (`13/13`),
   - `V2IndObsStage4Callees witRt 0#64 Γpre` (**`22/22` = `100.0%`!**),
   - `v2SimpleIndL12ExternsOk Γpre` (**`86/86` = `100.0%`!**),
   - ALL `13` total-safety `lkV2Ind*Spec` specs + ALL `8` soundness-CPS `v2Ind*Spec Γpre` specs
     + `v2ObsMkAppNValSpec` on `Γpre`,
   - ALL `8` newly discharged specs on `Γpre`: `V2IndObsStage2FullSpec` (on a real
     `.inductDecl`), `v2ObsWhnfEasySpec`, `v2ObsEnsureSortEasySpec`, `v2ObsPass5WhnfSpec`,
     `v2ObsMkLocalForValSpec`, `v2ObsLctxMkCdeclValSpec`, `v2ObsLctxMkPiValSpec`, and
     `v2ObsInferImplicitSpec`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseTop

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore Spec.Consistency
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivAddIndSnapWpBase UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeWitnessBase
open UnivTcFullCicBase (TcInferPreCastB TrExprCohSub LkExprLevelsBound lkExprLC)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc
open UnivMetaCrNormEnc UnivMetaCrNormTop
open UnivGEnvIndBase (GEnvIndState)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundCtors UnivV2SimpleIndSoundRec UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeCheckType
open UnivV2SimpleIndSafeCheckCtorsBase UnivV2SimpleIndSafeTop
open UnivV2SimpleIndExtractTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3Walk UnivV2IndObsStage3TeleBase
open UnivV2IndObsStage3Main UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 UnivV2IndObsDischargePos UnivV2IndObsDischargePass5Base
open UnivV2IndObsDischargeTop UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2CapstoneSoundStepInd UnivV2SoundStepLeafCloseInd
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFullyClosedLctx UnivV2IndObsFullyClosedTcEasy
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
    throwError "SingleFile.UnivV2IndObsCalleesCloseTop leaked arch imports: {arch.toList}"

/-! ## 1. Headline Callee-Closed Extraction Capstone -/

public section

/-- **Headline Callee-Closed Extraction Capstone
(`v2Obs_ad_add_inductive_extract_calleesClosed`):**
plugs ALL discharged compiled callee bundles (`17/17` Header, `22/22` Stage-2 +
`V2IndObsStage2FullSpec` **100% discharged!**, `13/13` PosHelper, **`22/22` Stage-4**, ALL `23`
compiled Stage-1 callees + `v2ObsMkLocalForValSpec`/`v2ObsWhnfEasySpec`/`v2ObsEnsureSortEasySpec`,
ALL `19` direct compiled Stage-3Closed callees + BOTH table-aligned env mutators `hAddAl`/`hErAl`,
and `18/20` compiled Pass-5 callees including `v2ObsPass5WhnfSpec`, `v2ObsMkLocalForValSpec`,
`v2ObsLctxMkCdeclValSpec`, `v2ObsLctxMkPiValSpec`, `v2ObsInferImplicitSpec`, `v2ObsMkAppNValSpec`,
& `v2ObsRecValFinishSpec`) directly into `v2Obs_ad_add_inductive_extract_leafClosed`!
**ZERO `V2IndObsStage2FullSpec`**, **ZERO `v2ObsHasOccValSpec`**, **ZERO `v2ObsWhnfEasySpec`**,
**ZERO `v2ObsEnsureSortEasySpec`**, **ZERO `v2ObsPass5WhnfSpec`**,
**ZERO `v2ObsMkLocalForValSpec`**, **ZERO `v2ObsLctxMkCdeclValSpec`**,
**ZERO `v2ObsLctxMkPiValSpec`**, **ZERO `v2ObsInferImplicitSpec`**!
In `hS5Sem`, ONLY `v2ObsBuildRuleSpec` and `v2ObsBuildMinorSpec` remain. -/
theorem v2Obs_ad_add_inductive_extract_calleesClosed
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
        (invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsTcFamily (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps okInd
          okV invH (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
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
        (∀ {st envRaw0 stRaw lh ln H ext envData td lctxN rest Δ F m0},
          v2IndTcPre st rt pool envRaw0 stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
          lctxOk H lctxN lh Δ →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
            (st + 4912#64, envRaw0, st + 168#64, 1#32, ())
            (fun tc m1 =>
              (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
              (tc ≠ 0#64 →
                (∀ us, us.length = lps.length → okInd us →
                  ∃ Fr, invH (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
                ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
                  (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
                    invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
                  ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
                  v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                    "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                    ((r = 0#64 ∨ te ≠ 0#32) →
                      v2IndTcExprTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                        st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
                    (¬ (r = 0#64 ∨ te ≠ 0#32) →
                      ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                        us.length = lps.length → okInd us →
                        invH (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                        ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                          ∀ (H' : LkHeapMap) (rE' : LkExpr),
                            LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0) ∧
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
      (∃ (Frame : Type) (okV : List LkName → Prop)
        (invHInd : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
          Mem 64 → Prop)
        (lctxOkInd : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop),
        V2IndObsTcFamily (fun k => k ≤ 8) budInd envInd (fun _ _ _ _ _ _ => False) lkenvTmp lps
          okInd okV invHInd (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) ∧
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
        (∀ {st envRaw0 stRaw lh ln H ext envData td lctxN rest Δ F m0},
          v2IndTcPre st rt pool envRaw0 stRaw lh ln 0#32 H ext envData td lctxN rest F m0 →
          lctxOkInd H lctxN lh Δ →
          v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
            "lk_sf_v2_alloc_tc" [i64, i64, i64, i32] i64
            (st + 4912#64, envRaw0, st + 168#64, 1#32, ())
            (fun tc m1 =>
              (tc = 0#64 → ∃ v1 R1, (cell (t := i32) (st + 164#64) v1 ⋆ R1) m1) ∧
              (tc ≠ 0#64 →
                (∀ us, us.length = lps.length → okInd us →
                  ∃ Fr, invHInd (fun i => us.getD i 0) tc H Fr Δ lps 128 m1) ∧
                ∀ (r : BitVec 64) (m2 : Mem 64) (errFallback : BitVec 32),
                  (∃ us H_tc Fr, us.length = lps.length ∧ okInd us ∧
                    invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2) →
                  ∃ te R2, (cell (t := i32) (tc + 72#64) te ⋆ R2) m2 ∧
                  v2Call0 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                    "lk_sf_v2_free_tc" [i64] (tc, ()) (fun m3 =>
                    ((r = 0#64 ∨ te ≠ 0#32) →
                      v2IndTcExprTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
                        st r te errFallback (fun r' _ => r'.1 = 0#64) m3) ∧
                    (¬ (r = 0#64 ∨ te ≠ 0#32) →
                      ∀ (us : List Nat) (H_tc : LkHeapMap) (Fr : Frame),
                        us.length = lps.length → okInd us →
                        invHInd (fun i => us.getD i 0) tc H_tc Fr Δ lps 128 m2 →
                        ∀ (rE : LkExpr), LiveExprIn H_tc r rE →
                          ∀ (H' : LkHeapMap) (rE' : LkExpr),
                            LkLiveHeapInv rt H' m3 → LiveExprIn H' r rE' → rE' = rE)) m2)) m0) ∧
        (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_tc_whnf"
          (v2ObsWhnfPosSpec envInd lkenvTmp lps vd0 rt pool) ∧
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
    (hS5Sem : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel) (vCtors : List VInductCtor) (isKB hasLEB : Bool),
      (∃ np, declV = .inductDecl lps np [lkIt] false) →
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
        "lk_v2_ind_build_rule" (v2ObsBuildRuleSpec rt pool) ∧
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_v2_ind_build_minor"
        (v2ObsBuildMinorSpec env lps lkIt params indices resLvl vCtors isKB hasLEB rt pool))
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
  have hCal4 := v2Obs_stage4Callees_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hL1Wf hSemM
    hSemA
  refine v2Obs_ad_add_inductive_extract_leafClosed deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA S htr hFresh ?_ hCal4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ?_ ?_ hEntry hPre
  · intro lps lkIt hDecl
    obtain ⟨Frame, okInd, okV, invH, lctxOk, hTcFam, hCoh, hLctxE, hLctxM, hMkLoc, hAlloc,
      hLvlsB, hPos⟩ := hS1Sem lps lkIt hDecl
    exact ⟨Frame, okInd, okV, invH, lctxOk,
      v2Obs_stage1Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        hTcFam hCoh hLctxE hLctxM hMkLoc hAlloc, hLvlsB, hPos⟩
  · intro lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos
    obtain ⟨⟨Frame, okV, invHInd, lctxOkInd, hTcFamInd, hCohInd, hLctxEInd, hLctxMInd, hMkLocInd,
      hAllocInd, hWhnfPos, hNonLit, hProjNoOcc, hLctxPar, hCtorLvls, hCanonHooks, hParAl,
      hLctxEmptyAll⟩, hRest⟩ := hS3Sem lps lkIt params indices resLvl okInd isRecB isImpredB isKB
        hasProjsB hasEtaB hasLEB isNotZeroB hDecl h1 h2 hKEq hLEEq hIndTr hPos
    have hIndAbs : lkenv.find? lkIt.name = none := h1.2.2.1
    exact ⟨⟨Frame, okV, invHInd, lctxOkInd,
      v2Obs_stage3ClosedCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        hIndAbs hTcFamInd hCohInd hLctxEInd hLctxMInd hMkLocInd hAllocInd hWhnfPos hNonLit
        hProjNoOcc hLctxPar hCtorLvls hCanonHooks,
      hParAl, hLctxEmptyAll⟩, hRest⟩
  · intro lps lkIt params indices resLvl vCtors isKB hasLEB hDecl
    obtain ⟨hBR, hBM⟩ := hS5Sem lps lkIt params indices resLvl vCtors isKB hasLEB hDecl
    exact v2Obs_pass5Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hBR hBM

end

/-! ## 2. Concrete Real-Compiled `0`-Hypothesis Constructive Witness -/

private theorem wit_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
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

private theorem wit_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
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

private theorem wit_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem wit_semAt_postMono (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) :
    ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q₁ Q₂ X himp ⟨hs, hn, h⟩ => ⟨hs, hn, hM g as bs xs m Q₁ Q₂ X himp h⟩
  | k + 1 => fun g as bs xs m Q₁ Q₂ X himp h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (wit_semAt_postMono Γ₀ hM k g as bs xs m Q₁ Q₂ X himp h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_mono (fun r m' hq => himp r m' hq) (fun _ _ _ _ hx => hx) _ m hwp⟩

private theorem wit_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (wit_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem wit_semAt_fn_body (Γ₀ : Env) :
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
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem wit_semAt_all (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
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
        wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
      subst hnm0; subst ha0; subst hb0
      refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
      refine v2Obs_func_wpRoInd_all (lkSfTcEngine_fns_wf f0 hf0)
        (wit_semAt_postMono Γ₀ hM k) (wit_semAt_xMono Γ₀ hX k)
        ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
      obtain ⟨ji, hji, fi, hfi, hnmi, hai, hbi, hwpi⟩ :=
        wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
      have hfeq : fi = f0 := wit_fn_unique hnd hfi hf0 hnmi
      subst hfeq
      exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
        (wit_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
    · refine Or.inl (ih fun i => ?_)
      rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
      · exact h1
      · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))

private theorem wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := wit_semAt_mono
  hbmono := wit_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact wit_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) wit_l2Mod_fns_eq
  hAllNodup := by
    rw [wit_l2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      wit_disj hD.1.1.1.2 a ha b (by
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
  hSemPlainMono Γ₁ Γ₂ hle := wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := wit_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := wit_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := wit_semAt_xMono Γ₀ hX _

public section

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false` raw & `Meta.whnf`,
`<= std3`) Constructive Callee-Closure Master Witness
(`lk_sf_v2_ind_obs_callees_close_zero_hyp_witness`):**
constructively inhabits ALL discharged callee bundles DIRECTLY on real compiled
`sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` (ZERO `witTopEnv`,
ZERO hypotheses!):
1. `V2IndObsHeaderCallees Γpre` (`17/17`),
2. `V2IndObsStage2Callees Γpre` (`22/22`, including `v2ObsHasOccValSpec`),
3. `V2IndObsPosHelperCallees Γpre` (`13/13`),
4. `V2IndObsStage4Callees witRt 0#64 Γpre` (**`22/22` = `100.0%`!**),
5. `v2SimpleIndL12ExternsOk Γpre` (**`86/86` = `100.0%`!**),
6. ALL `13` total-safety `lkV2Ind*Spec` specs on `Γpre`,
7. ALL `8` soundness-CPS `v2Ind*Spec Γpre` specs on `Γpre`,
8. `v2ObsMkAppNValSpec` on `Γpre`,
9. `V2IndObsStage2FullSpec` (on a real `.inductDecl`), `v2ObsWhnfEasySpec`,
   `v2ObsEnsureSortEasySpec`, `v2ObsPass5WhnfSpec`, `v2ObsMkLocalForValSpec`,
   `v2ObsLctxMkCdeclValSpec`, `v2ObsLctxMkPiValSpec`, and `v2ObsInferImplicitSpec` on `Γpre`! -/
theorem lk_sf_v2_ind_obs_callees_close_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    V2IndObsHeaderCallees Γpre ∧
    V2IndObsStage2Callees Γpre ∧
    V2IndObsPosHelperCallees Γpre ∧
    V2IndObsStage4Callees witRt 0#64 Γpre ∧
    v2SimpleIndL12ExternsOk Γpre ∧
    (Γpre.Has "lk_v2_ind_dec_arr" lkV2IndDecArrSpec ∧
     Γpre.Has "lk_v2_ind_mk_short_str" lkV2IndMkShortStrSpec ∧
     Γpre.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameSpec ∧
     Γpre.Has "lk_v2_ind_check_no_mvar_fvar" lkV2IndCheckNoMvarFvarSpec ∧
     Γpre.Has "lk_v2_ind_tc_whnf" (lkV2IndTcWhnfSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_tc_infer" (lkV2IndTcInferSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_tc_check" (lkV2IndTcCheckSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_tc_ensure_sort" (lkV2IndTcEnsureSortSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_tc_is_def_eq" (lkV2IndTcIsDefEqSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_mk_local_for" lkV2IndMkLocalForSpec ∧
     Γpre.Has "lk_v2_ind_check_positivity" (lkV2IndCheckPositivitySpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_check_type" (lkV2IndCheckTypeSpec witRt 0#64) ∧
     Γpre.Has "lk_v2_ind_check_ctors" (lkV2IndCheckCtorsSpec witRt 0#64)) ∧
    (Γpre.Has "lk_v2_ind_tc_whnf" (v2IndTcWhnfSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_tc_infer" (v2IndTcInferSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_tc_check" (v2IndTcCheckSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_tc_ensure_sort" (v2IndTcEnsureSortSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_check_positivity" (v2IndCheckPositivitySpec Γpre) ∧
     Γpre.Has "lk_v2_ind_check_type" (v2IndCheckTypeSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_check_ctors" (v2IndCheckCtorsSpec Γpre) ∧
     Γpre.Has "lk_v2_ind_declare_rec" (v2IndDeclareRecSpec Γpre)) ∧
    Γpre.Has "lk_v2_ind_mk_app_n" v2ObsMkAppNValSpec ∧
    V2IndObsStage2FullSpec (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) witRt 0#64
      (.inductDecl [] 0 [⟨.anonymous, .sort .zero, [], false, false, false, false, false⟩] false)
      Γpre ∧
    Γpre.Has "lk_v2_ind_tc_whnf" (v2ObsWhnfEasySpec witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_tc_ensure_sort" (v2ObsEnsureSortEasySpec witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_tc_whnf"
      (v2ObsPass5WhnfSpec Spec.VEnv.empty [] ⟨.anonymous, .sort .zero, [], false, false, false,
        false, false⟩ [] [] .zero [] false false witRt 0#64) ∧
    Γpre.Has "lk_v2_ind_mk_local_for" v2ObsMkLocalForValSpec ∧
    Γpre.Has "lk_lctx_mk_cdecl_fresh" v2ObsLctxMkCdeclValSpec ∧
    Γpre.Has "lk_lctx_mk_pi" v2ObsLctxMkPiValSpec ∧
    Γpre.Has "lk_expr_infer_implicit" v2ObsInferImplicitSpec := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvPostMono (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hM => wit_semAt_postMono _ hM _
  have hSemA : v2ObsEnvAll (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro) →
      v2ObsEnvAll (witObsSemL2 (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)) :=
    fun hA => wit_semAt_all _ (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
      (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _)) hA _
  have hCal2 := v2Obs_stage2Callees_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128
    lkSfRtLive_fns_wf hSemM hSemA
  exact ⟨v2Obs_headerCallees_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    hCal2,
    v2Obs_posHelperCallees_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_stage4Callees_of_canon wit_deps wit_api wit_l2Sub witV2Ro witRt 0#64 hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_canon_has_l12_wired86 wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128,
    v2Obs_canon_has_safe_preFns wit_deps wit_api wit_l2Sub witV2Ro witRt 0#64 hL1Le hB128,
    v2Obs_canon_has_sound_preFns lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro,
    v2Obs_mkAppNVal_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128,
    v2Obs_stage2Full_of_callees hCal2,
    v2Obs_whnfEasy_of_canon wit_deps wit_api wit_l2Sub witV2Ro witRt 0#64 hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_ensureSortEasy_of_canon wit_deps wit_api wit_l2Sub witV2Ro witRt 0#64 hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_pass5Whnf_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128
      lkSfRtLive_fns_wf hSemM hSemA,
    v2Obs_mkLocalForVal_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128,
    v2Obs_lctxMkCdeclVal_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128,
    v2Obs_lctxMkPiVal_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128,
    v2Obs_inferImplicit_of_canon wit_deps wit_api wit_l2Sub witV2Ro hL1Le hB128⟩

end

-- Compile-time zero-hypothesis (`isForall = false` raw & `Meta.whnf`) guard!
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let some ci := env.find? ``lk_sf_v2_ind_obs_callees_close_zero_hyp_witness
    | throwError "lk_sf_v2_ind_obs_callees_close_zero_hyp_witness missing"
  if ci.type.isForall then
    throwError "lk_sf_v2_ind_obs_callees_close_zero_hyp_witness must not be a raw forall"
  let whnfTy ← Lean.Elab.Command.liftTermElabM (Lean.Meta.whnf ci.type)
  if whnfTy.isForall then
    throwError "lk_sf_v2_ind_obs_callees_close_zero_hyp_witness must not be forall under whnf"

#assert_std3 v2Obs_ad_add_inductive_extract_calleesClosed
#assert_std3 lk_sf_v2_ind_obs_callees_close_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseTop
