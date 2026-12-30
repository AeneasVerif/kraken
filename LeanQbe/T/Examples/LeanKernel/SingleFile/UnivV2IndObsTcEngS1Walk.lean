/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngStage1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 3c: `0`-TC-Hyp Full Compiled Stage-1 `lk_v2_ind_check_type`
  (`SingleFile/UnivV2IndObsTcEngS1Walk`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Discharges full compiled Stage-1 `lk_v2_ind_check_type` (`v2IndTcEng_stage1_check_type_discharged`)
directly on real compiled `sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY
`v2ObsIsPiSort` + `tcBound8Expr` inductive (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`,
`List.{u}`, `Option.{u}`, `MyProd.{u, v}`, `MyEq.{u}`) with **ZERO `hS1` / ZERO TC hypotheses**
by plugging `v2IndTcEng_s1_tcCheck_of_engine` directly into Step 7!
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
    throwError "SingleFile.UnivV2IndObsTcEngS1Walk leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Walk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.FullCert
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
  Spec.TcEnvMetaCastInv
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivTcCicRuntimeWp (lkUnivRtCoreEnv lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivTcFullCicBase (TcCastMeta LkExprLevelsBound lkExprLC lkExprLC_of_live_data_zero)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop (sfV2IndL1L2Base_le_preEnv)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeClean (v2ObsCtorFieldsClean)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_lctxFvarOk_empty)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsS1CloseBase
open UnivV2TcTriadCloseInv (tcBound8Expr)
open UnivV2IndObsTcEngCore (v2IndTcEngEnvOk)
open UnivV2IndObsTcEngStage1 (v2IndTcEng_cachesValidB_monoOn v2IndTcEngS1CacheReady
  v2IndTcEng_s1_tcCheck_of_engine v2IndTcEngWireSt0Ready)
open UnivV2IndObsTcEngS1Loop
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Direct Full Compiled Stage-1 Walk (`v2IndTcEng_stage1_check_type_discharged`) -/

private theorem s1w_steps7_10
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
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    (hmE : TcCastMeta (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv)
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0 :
      BitVec 64}
    {rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)} {H0 H2 : LkHeapMap} {ext0 : AllocMap}
    {envData : LkDecodeEnvData} {td0 : LkDecodeTcStateData} {rest : Bag}
    {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop} {m0 m5 : Mem 64}
    (hLpsToLvls : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_lparams_to_levels" v2LparamsToLevelsSpec)
    (hTag : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_obj_tag" lkObjTagSpec)
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hInc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_inc" lkIncSpec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hNZ : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hMkConst : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_mk_const" v2ExprMkConstSpec)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hMetaSt0 : v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : params0.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngB0 : ngIdx0.toNat + 5000032 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt) (hrnm0 : rnm ≠ 0#64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name) (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx0 : LiveNameIn H0 ngPfx lkKernelFreshName)
    (hRkeep0 : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H0 (rcSupp Rk) lparams ∧ HeapReach H0 (rcSupp Rk) indType ∧
      HeapReach H0 (rcSupp Rk) indName ∧ HeapReach H0 (rcSupp Rk) origTy ∧
      HeapReach H0 (rcSupp Rk) ctors)
    (hRnmL2 : LiveNameIn H2 rnm (LkName.str lkIt.name "rec".toUTF8.toList))
    (hOrig2 : LiveExprIn H2 origTy lkIt.type) (hOrigLc : lkExprLC lkIt.type)
    (_hNoFvar : lkIt.type.structHasFVar = false) (_hNoEMv : lkIt.type.structHasExprMVar = false)
    (_hNoLMv : lkIt.type.structHasLevelMVar = false)
    (hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw envData)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
    (hm0 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
      m0)
    (hAl0 : V2IndObsEnvTableAligned m0 envData lkenv)
    (hAl5 : V2IndObsEnvTableAligned m5 envData lkenv)
    (hSlot0 : v2ObsEnvSlotsMatch H0 envData lkenv) (hMeta0 : v2ObsEnvMetaMatch envData lkenv)
    (hTdNg0 : ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hB8 : tcBound8Expr lkIt.type = true)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hCache0 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw envData H0 td0)
    (hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
           cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
           cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
           cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
      m5) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q := v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt
    v2Rd64 (st + 72#64) (fun oty3 =>
      v2Rd64 (st + 40#64) (fun lps0 =>
        v2Call1 Γc "lk_v2_ind_tc_check" [i64, i64, i64] i64 (st, oty3, lps0, ()) fun chk m8 =>
          if chk = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m8
          else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ m9 =>
            v2Rd64 (st + 40#64) (fun lps1 =>
              v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lps1, ())
                fun lvls m10 =>
                  if lvls = 0#64 then Q (15#32, ()) m10
                  else v2Wr64 (st + 96#64) lvls (fun m11 =>
                    v2Rd64 (st + 72#64) (fun oty4 =>
                      v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, oty4, ())
                        fun cur0 m12 =>
                          if cur0 = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m12
                          else ∃ k, v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                            k cur0 0#64 0#64 0#64 0#64 0#32 m12) m11) m10) m9) m8)) m5 := by
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hrt0 := hPre5.1; have hCtx0 := hPre5.2.1; have hLctx0 := hPre5.2.2.1
  have hm5Oty : (cell64 (st + 72#64) origTy ⋆
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
       td0.mem (H2, ext0) stRaw rt pool envRaw ⋆ envData.mem (H2, ext0) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
       array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
       cell64 (st + 40#64) lparams ⋆ cell64 (st + 96#64) 0#64 ⋆
       cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
       cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest)) m5 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm5⟩ := hPre5
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5; fperm hm5
  refine ⟨origTy, _, hm5Oty, ⟨lparams, _, by fperm hm5Oty, ?_⟩⟩
  dsimp only
  have hLe02Rk : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H0 H2 :=
    hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega
  have hLps2 : LiveLpsIn H2 lparams lps :=
    liveLpsIn_mono_on hLe02Rk (heapClosed_reach H0 _) hRkeep0.1 hLps0
  have hLpsR2 : HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk
        (fun _ hq => TwoZoneReach.root hq) lparams hRkeep0.1)
  have hOrigR2' : HeapReach H2 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) origTy :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02Rk
        (fun _ hq => TwoZoneReach.root hq) origTy hRkeep0.2.2.2.1)
  have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd td0.bag (bagAdd (v2BagOfOptPtr 1#64)
    (bagAdd (v2BagOfOptPtr ngPfx) rest))) hEnv0 hPre5.2.2.2.2.2.2.2.2.1.1.1
    (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
      simp only [rcSupp, bagAdd] at hq ⊢; omega) hSlot0
  have hTdNg2 : ∀ tdPfxNm, LiveNameIn H2 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName := by
    intro tdPfxNm hNm2
    obtain ⟨nm0a, _, hNm0a⟩ := hTc0.2.2.1
    have hLeT : LkHeapLeOn (HeapReach H0 (rcSupp (bagSingle td0.ngPfx))) H0 H2 :=
      hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
        simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd] at hq ⊢; omega
    have hNm0a2 := liveNameIn_mono_on hLeT (heapClosed_reach H0 _)
      (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm0a
    exact (liveNameIn_func hPre5.2.2.2.2.2.2.2.2.1.1.1 hNm2 hNm0a2) ▸ hTdNg0 nm0a hNm0a
  have hCache2 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw envData H2 td0 :=
    hCache0.imp_right fun ⟨pfx0, hPfx0, hAll0⟩ => by
      have hLeTd : LkHeapLeOn (HeapReach H0 (rcSupp td0.bag)) H0 H2 :=
        hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega
      have hPfx2 : LiveNameIn H2 td0.ngPfx pfx0 :=
        liveNameIn_mono_on hLeTd (heapClosed_reach H0 _) (TwoZoneReach.root (by
          simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hPfx0
      exact ⟨pfx0, hPfx2, fun us hL hOk =>
        v2IndTcEng_cachesValidB_monoOn hTc0 hPre5.2.2.2.2.2.2.2.2.1.1.1 hLeTd (hAll0 us hL hOk)⟩
  -- Step 7: `lk_v2_ind_tc_check(st, origTy, lparams)` via compiled `lkSfTcEngineSccMod` (`0` hyps!)
  refine v2Call1_mono (v2IndTcEng_s1_tcCheck_of_engine deps api hL2Sub ro rt pool hL1Le hB128
    hMonoSemAt hEnv hPre5 hAl5 hSlot2 hMeta0 hOrig2 hB8 hOrigLc hOrigR2' hLps2 hLpsR2 hLvlB
    hTdNg2 hCache2)
    fun chk m8 ⟨te8, H8, ext8, td8, hPost8, hchk0, hchkNe⟩ => ?_
  by_cases hchk : chk = 0#64
  · rw [ite_eq_left hchk]
    have hte8Ne : te8 ≠ 0#32 := hchk0 hchk
    have hPre8 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost8
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm8⟩ := hPre8
    exact ⟨te8, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8; fperm hm8,
      fun h0 => absurd h0 hte8Ne⟩
  · rw [ite_eq_right hchk]
    obtain ⟨_, _, hTdNg8, _, origTyV, hOrigTr, hOrigTyAll⟩ := hchkNe hchk
    have hPre8 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost8
    have hPre8_ := hPre8
    obtain ⟨_, _, _, _, _, _, _, _, hInv8, _, hFr8, hm8⟩ := hPre8_
    have hInv8D : v2HeapInv H8 (rcAdd1 (bagAdd td8.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk) := by
      have hEq : rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk =
          bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr chk) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hchk, bagSingle]
        split <;> omega
      exact hEq ▸ hInv8
    refine ⟨_, hDec (rt, chk, ()) m8 _ _ (v2HeapInv_dec hFr8 hInv8D hm8
      fun _ H9 m9 hle89 _ hInv9 hm9 => ?_), fun _ _ h => h⟩
    have hPre9 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H9 ext8 envData td8
        [] (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))
        (Fst 0#64 rnm) m9 :=
      v2Obs_tcPre_of_heapStep_s1 hPre8
        (hle89.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv9 hm9
    have hPre9_ := hPre9
    obtain ⟨_, _, _, _, _, _, _, _, hInv9', _, hFr9, hm9'⟩ := hPre9_
    have hLe29 := v2IndTcEng_s1_leOn_trans hPost8.1.2 hle89
      (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
    have hLps9 : LiveLpsIn H9 lparams lps :=
      liveLpsIn_mono_on hLe29 (heapClosed_reach H2 _) hLpsR2 hLps2
    have hLpsR9 : HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lparams :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe29
          (fun _ hq => TwoZoneReach.root hq) lparams hLpsR2)
    refine ⟨lparams, _, by
        unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm9'
        fperm hm9', ?_⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun lvls m10 => ∃ H10,
        LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H9 H10 ∧
        v2HeapInv H10 (if lvls = 0#64 then
          bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
          else rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls) ∧
        (lvls ≠ 0#64 → LiveLevelsIn H10 lvls (lps.map LkLevel.param)) ∧
        (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
         v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te8 H9 ext8 envData td8
           (Fst 0#64 rnm)) m10)
      hLpsToLvls ⟨H9, ext8, _, lps, _, hInv9', hFr9, hLps9, hLpsR9, hm9',
        fun lvls H10 m10 hle910 hInv10 hLvlsL hm10 => ⟨H10, hle910, hInv10, hLvlsL, hm10⟩⟩)
      fun lvls m10 ⟨H10, hle910, hInv10, hLvlsL, hm10⟩ => ?_
    by_cases hlvls0 : lvls = 0#64
    · rw [ite_eq_left hlvls0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hlvls0]
      have hInv10' : v2HeapInv H10 (bagAdd td8.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
        rw [ite_eq_right hlvls0] at hInv10
        have hEq : bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))) =
            rcAdd1 (bagAdd td8.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hlvls0, bagSingle]
          split <;> omega
        exact hEq ▸ hInv10
      have hPre10 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 envData td8 []
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst 0#64 rnm) m10 :=
        v2Obs_tcPre_of_heapStep_s1 hPre9
          (hle910.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv10' hm10
      refine ⟨0#64, _, by
          have hm10' := hPre10.2.2.2.2.2.2.2.2.2.2.2
          unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm10'
          fperm hm10', fun m11 hm11 => ?_⟩
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp10, _, _⟩ := hPre10
      have hSp11 : v2ExtFramedSplit ext8 0#64 stRaw envRaw envData td8
          (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te8 (Fst lvls rnm)) :=
        v2Obs_extSplit_dom_eq hSp10 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 96#64) 0#64 lvls
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
              cell (t := i32) (st + 164#64) te8 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
              cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
              sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
              array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
              cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
              cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
              cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest) mx
            (by unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
            fun mA hmA => h1 mA (by
              unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
      have hPre11 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 envData td8 []
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst lvls rnm) m11 :=
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hSp11,
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
            hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
          by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm11⟩
      refine ⟨origTy, _, by fperm hm11, ?_⟩
      dsimp only
      have hLe210 := v2IndTcEng_s1_leOn_trans hLe29 hle910
        (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      have hOrig10 : LiveExprIn H10 origTy lkIt.type :=
        liveExprIn_mono_on hLe210 (heapClosed_reach H2 _) hOrigR2' hOrig2
      have hOrigR10 : HeapReach H10 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H2 _) hLe210
            (fun _ hq => TwoZoneReach.root hq) origTy hOrigR2')
      refine ⟨_, v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre11
        hOrig10 hPiSort hOrigR10
        (fun cur0 te12 H12 ext12 td12 m12 hPost12 hNgEq12 hLeNg12 hc0 hcNe => ?_),
        fun _ _ h => h⟩
      dsimp only
      have hPre12 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost12
      by_cases hcur0 : cur0 = 0#64
      · rw [ite_eq_left hcur0]
        have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨te12, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm12; fperm hm12,
          fun h0 => absurd h0 (hc0 hcur0)⟩
      · rw [ite_eq_right hcur0]
        obtain ⟨_, _, hCur0L⟩ := hcNe hcur0
        have hLe212 := v2IndTcEng_s1_leOn_trans hLe210 hPost12.1.2
          (R3 := bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLe012Rk := v2IndTcEng_s1_leOn_trans hLe02Rk hLe212
          (R3 := bagAdd (v2BagOfOptPtr ngPfx) rest)
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
        have hLe012Env := v2IndTcEng_s1_leOn_trans hLe02 hLe212
          (R3 := envData.bag) (fun q => by simp only [bagAdd]; omega)
          (fun q => by simp only [bagAdd]; omega)
        have hAl12 : V2IndObsEnvTableAligned m12 envData lkenv := by
          obtain ⟨_, _, _, _, _, _, _, _, hInv12, _, _, hm12⟩ := hPre12
          have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
            funext q; simp only [bagAdd]; omega
          exact v2Obs_envTableAligned_of_leOn hEnv0 hLe012Env
            (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInv12)
            (by unfold v2IndTcSliceMem at hm0; fperm hm0)
            (by unfold v2IndTcSliceMem at hm12; fperm hm12) hAl0
        have hSlot12 := v2Obs_envSlotsMatch_mono (R := bagEmpty) hEnv0
          hPre12.2.2.2.2.2.2.2.2.1.1.1 (hLe012Env.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hSlot0
        have hTdNg12 : v2ObsTdNgenFresh lkKernelFreshName H12 [] td12 := by
          obtain ⟨nm8, _, hNm8⟩ := hPost8.2.2.1.2.2.1
          have hNm9 := liveNameIn_mono_on hle89 (heapClosed_reach H8 _) (TwoZoneReach.root (by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hNm8
          have hNm10 := liveNameIn_mono_on hle910 (heapClosed_reach H9 _) (TwoZoneReach.root (by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)) hNm9
          have hNm12 : LiveNameIn H12 td12.ngPfx nm8 :=
            hNgEq12 ▸ liveNameIn_mono_on hLeNg12 (heapClosed_reach H10 _)
              (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hNm10
          exact ⟨v2ObsWire_lkKernelFreshName_ne_num, v2ObsWire_lctxAllFvarPfx_nil, nm8, hNm12,
            hTdNg8 nm8 hNm8⟩
        have hPre12' : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te12 H12 ext12
            envData td12 [] (bagAdd (v2BagOfOptPtr cur0)
              (if (0#32 : BitVec 32) ≠ 0#32 then bagAdd (v2BagOfOptPtr 0#64)
                (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                  (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                    (bagAdd (v2BagOfOptPtr ngPfx) rest))))
               else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
            (Fst lvls rnm) m12 := by
          have hEq : bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))) =
              bagAdd (v2BagOfOptPtr cur0) (if (0#32 : BitVec 32) ≠ 0#32 then
                bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat
                  params0) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                    (bagAdd (v2BagOfOptPtr ngPfx) rest))))
               else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                  (bagAdd (v2BagOfOptPtr ngPfx) rest)))) := by
            funext q
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, BitVec.toNat_ofNat,
              Nat.reducePow, Nat.zero_mod, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
          exact hEq ▸ hPre12
        obtain ⟨hLps12, hIndT12, hIndNm12, hOrig12, hCtors12, hPfx12, hRk12⟩ :=
          v2IndTcEng_s1_lift_keep hLe012Rk hLps0 hIndT0 hIndNm0 hOrig0 hCtors0 hPfx0 hRkeep0
        refine ⟨nparams.toNat + 16 + 1, v2IndTcEng_s1_loop_walk deps api hL2Sub ro hL1Le hB128
          hL1Wf hSemM
          hSemA hmE hTag hGet hInst1 hInc hDec hNZ hMkConst hLpsNd hPiSort hMetaSt0 hst192 hst2352
          hst2480 hnpLe hncEq hncLe htaL hseenL haddL hidxL hminL hFr1 hFr2 hHook hrnm0 hlvls0
          (nparams.toNat + 16 + 1)
          (ngIdx := ngIdx0) (lh := 1#64) (ln := 0#64) (cur := cur0) (i := 0#64)
          (nidx := 0#64) (sh := 0#64) (sn := 0#64) (hs := 0#32) (te := te12)
          (par := params0) (H := H12) (ext := ext12) (td := td12) (lctxN := [])
          (lctxNSav := []) (Δ := .empty) (curE := lkIt.type) (curV := origTyV)
          (parFids := []) (parDomEs := []) (params := []) (indices := []) (m := m12)
          ⟨by simp, by simp; omega, by simp, by decide, hparL, rfl, rfl, rfl, rfl,
           List.nodup_nil, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl,
           hCur0L, hOrigLc, ⟨hPiSort, hMetaSt0.2.2.1, hOrigLc, hMetaSt0.2.2.2.1, fun _ h => h⟩,
           hOrigTr, hcur0, hOrigTr, hOrigTyAll, fun _ _ _ => ⟨trivial, trivial⟩,
           by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact .nil,
           ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
           ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩, fun _ h => h,
           (fun _ h => nomatch h), (fun _ h => nomatch h),
           (fun _ h => nomatch h), (fun _ h => nomatch h),
           (fun _ hj _ _ _ _ => False.elim (by simp at hj)),
           hLps12, hIndT12, hIndNm12, hOrig12, hCtors12, hPfx12,
           liveNameIn_mono_on hLe212 (heapClosed_reach H2 _) (TwoZoneReach.root (by
             simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle, ↓reduceIte]
             omega)) hRnmL2,
           v2Obs_listRealizes_monoOn_s1 (P := fun H p u => LiveLevelIn H u p)
             hPost12.1.2 (heapClosed_reach H10 _)
             (fun _ _ hS hl => liveLevelIn_mono_on hPost12.1.2 (heapClosed_reach H10 _) hS hl)
             (TwoZoneReach.root (by
               simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hlvls0, bagSingle, ↓reduceIte]
               omega)) (hLvlsL hlvls0),
           hRk12, hAl12, hSlot12, hMeta0, hTdNg12, v2Obs_lctxFvarOk_empty H12, hPre12'⟩⟩

public section

/-- **0-TC-Hyp Compiled Stage-1 Walk (`v2IndTcEng_stage1_check_type_discharged`):**
lifts `v2IndTcEngWireSt0Ready` → `v2Stage1CheckOkCastB ∧ V2IndObsWireSt1` directly on real compiled
`sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro` for EVERY `v2ObsIsPiSort` + `tcBound8Expr`
inductive (`Nat`, `False`, `True`, `PUnit.{u}`, `And`, `Or`, `List.{u}`, `Option.{u}`,
`MyProd.{u, v}`, `MyEq.{u}`) with **ZERO `hS1` / ZERO TC hypotheses**! -/
theorem v2IndTcEng_stage1_check_type_discharged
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
    (hMonoSemAt : ∀ {k'}, k' ≤ maxB → ∀ g a b xs m P Q E,
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv RoState.empty sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod RoState.empty)
        lkSfAccHookMod.fns) k' g a b xs m Q E)
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {m0 : Mem 64} {Q0 : Post [i32]}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hB8 : tcBound8Expr lkIt.type = true)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hSt0 : v2IndTcEngWireSt0Ready budSub env lkenv rt pool st lps lkIt m0)
    (hQ0 : sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 Q0 (fun _ _ _ _ => False)) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0
      (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
        ∃ params indices resLvl,
          v2Stage1CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
            lkIt params indices resLvl (v2Obs_okInd1 lps) ∧
          V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl
            (v2Obs_okInd1 lps) m1))
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hChk : Γc "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (v2IndSemS1DirectPost budSub env lkenv rt pool st lps lkIt) (fun _ _ _ _ => False) := by
    have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
    obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
    have hChkTyC := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.1
    have liftL1 : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
        (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S → Γc.Has nm S := fun {nm as bs S} h xs m Q X hs => by
      have hBoth : nm ∈ lkSfRtLiveMod.fns.map Fn.name ∧
          sfCanonΓL1 lkSfRtLiveMod ro nm as bs xs m Q (fun _ _ _ _ => False) := by
        have h0 := h xs m Q X hs
        unfold sfCanonΓL1 at h0 ⊢; generalize lkSfRtLiveMod.fns = fns at h0 ⊢
        have h1 := foldFnEnv_xFree ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns
          nm as bs xs m Q X (fun _ _ _ _ => False) h0
        have hDom : EnvDomSub (foldFnEnv ro sfBotCodeSpec (fun _ _ _ _ _ _ _ => False) fns)
            (fns.map Fn.name) := by
          simpa only [List.append_nil] using
            envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
        exact ⟨hDom nm as bs xs m Q _ h1, h1⟩
      exact sfV2IndPreEnv_l1l2_le_canon deps api hL2Sub ro hL1Le hB128 nm as bs xs m Q X
        (sfV2IndL1L2Base_le_preEnv ro sfBotCodeSpec nm as bs xs m Q X (Or.inl hBoth))
    have hEnvCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
      liftL1 (sfCanonΓL1_has_env_contains_local ro hnd)
    have hNZ : Γc.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
      liftL1 (by
        have hSig : (sfTcReachL1Fns.map Fn.sig).contains
            ("lk_level_is_never_zero", [i64, i64], [i32]) = true := by t_kernel_rfl
        have hndU : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
          have h1 : (lkCoreFullCertSpecs.map SpecEntry.name).Nodup := lkCoreFullCertSpecs_nodup
          have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by
            change (["lk_nat_size_in_bytes", "lk_nat_to_u64_sat"] : List Sym).Nodup; decide
          rw [lkUnivRtCoreSpecsTable, List.map_append]
          refine List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => ?_⟩
          have hb' : b = "lk_nat_size_in_bytes" ∨ b = "lk_nat_to_u64_sat" := by
            simpa [lkUnivRtCoreExtraSpecs] using hb
          rcases hb' with rfl | rfl <;> exact absurd (hab ▸ ha) (by decide)
        have hSp : ∀ {Γ : Env} {l1 l2 : List SpecEntry},
            Γ.Sat (l1 ++ l2) → Γ.Sat l1 ∧ Γ.Sat l2 := fun {Γ l1 l2} h =>
          ⟨fun e he => h e (List.mem_append_left l2 he),
           fun e he => h e (List.mem_append_right l1 he)⟩
        have hsatUniv : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable := Env.Sat.ofTable_self hndU
        obtain ⟨hsatFull, _⟩ := hSp hsatUniv; obtain ⟨hF0, _⟩ := hSp hsatFull
        obtain ⟨hF1, _⟩ := hSp hF0; obtain ⟨hF2, _⟩ := hSp hF1
        obtain ⟨hsatCore, _⟩ := hSp hF2; obtain ⟨_, hsatStr⟩ := hSp hsatCore
        have hIn : (⟨"lk_level_is_never_zero", [i64, i64], [i32], lkLevelIsNeverZeroSpec, false⟩ :
            SpecEntry) ∈ Core.Cert.lkCoreStrUpdatersSpecs := by
          dsimp only [Core.Cert.lkCoreStrUpdatersSpecs]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        have hCoreHas : lkUnivRtCoreEnv.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
          Env.Sat.has_of_noExit_false hsatStr hIn rfl
        intro xs m Q X hs
        obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hSig)
        cases f with
        | mk fn fa fr fb =>
          dsimp only [Fn.sig] at hEq
          rcases Prod.mk.inj hEq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          exact sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1 (Ψ := sfBotCodeSpec) ro
            (fun _ _ _ _ _ _ _ _ _ h => h.elim) hf
            (sfMpzBoundLe_lift_asm (Ψ := sfBotCodeSpec)
              (fun xs' m' Q' X' hs' =>
                Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCoreHas xs' m' Q' X' hs'))))))
              xs m Q X hs))
    have hNoMf := v2ObsWire_checkNoMvarFvar_of_canon deps api hL2Sub ro hL1Le hB128
    have hChkStr := hEL.2.2.2.2.2.2.2.2.2.2.1
    have hLoose := hEL.2.2.2.2.2.2.2.2.1
    have hLpsToLvls := hEL.2.2.1
    have hTag := hRt.2.2.2.1
    have hGet := hRt.2.2.2.2.1
    have hInst1 := hEL.2.2.2.2.2.2.2.2.2.2.2.1
    have hInc := hRt.2.2.2.2.2.1
    have hDec := hRt.2.2.2.2.2.2.1
    have hMkConst := hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMkRec : ∀ (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
        (indName : BitVec 64) (indNm : LkName) (F : Mem 64 → Prop),
        v2HeapInv H R → LkExtFramed ext F → LiveNameIn H indName indNm →
        HeapReach H (rcSupp R) indName → (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m →
        v2Call1 Γc "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
          (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
            LiveNameIn H' rnm (LkName.str indNm "rec".toUTF8.toList) ∧
            (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m := by
      intro m H ext R indName indNm F hInv hFr hNm hNmR hm
      obtain ⟨P, hP, hK⟩ := sfCanonΓL1_has_v2Obs_mkRecName ro hnd hInv hFr hNm hNmR hm
      have hX : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
        unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
      exact ⟨P, liftL1 (S := fun xs m0 Q _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_mk_rec_name"
        [i64, i64] [i64] xs m0 Q (fun _ _ _ _ => False))
        (fun _ _ _ _ h => hX _ _ _ _ _ _ _ _ h) _ m P _ hP, hK⟩
    have hmE := hEnv.2.2.1
    refine hChkTyC (st, ()) m0 _ _ ?_
    obtain ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
      nctors, ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
      params0, ta, seen0, added0, idx0, min0, H0, ext0, envData, td0, pfxNm, rest, F,
      hst192, hst2352, hst2480, hnpLe, hncEq, hncLe, hparL, htaL, hseenL, haddL, hidxL, hminL,
      hngB0, hLps0, hLpsR0, hIndT0, hIndTR0, hIndNm0, hIndNmR0, hUpIndNm0,
      hOrig0, hOrigR0, hCtors0, hCtorsR0, hPfx0, hPre0, hAl0, hHook⟩ := hSt0.1.1
    have hPre0_ := hPre0
    obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩ := hPre0_
    have hLh0 : LkLiveHeapInv rt H0 m0 :=
      lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
    have ⟨hSlot0, hMeta0⟩ := hSt0.1.2.2.1 envRaw H0 ext0 envData _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0) hLh0 hEnv0
      (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    have ⟨hPfxKf0, hTdNg0⟩ := hSt0.1.2.2.2 envRaw stRaw ngPfx H0 ext0 td0 _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem v2IndPosExtraMem sfNameGenMem at hm0
          fperm hm0) hLh0 hTc0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    have hCache0 := hSt0.2 envRaw stRaw H0 ext0 envData td0 _ _ _
      (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm0; fperm hm0) hLh0 hEnv0 hTc0
      (by unfold v2IndTcSliceMem at hm0; fperm hm0)
      (by unfold v2IndTcSliceMem at hm0; fperm hm0)
    have hPfxEq : pfxNm = lkKernelFreshName := hPfxKf0 pfxNm hPfx0
    subst hPfxEq
    let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
      cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    let Fst (lvV rnV : BitVec 64) :=
      v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
    have hRkeep0 : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
        HeapReach H0 (rcSupp Rk) lparams ∧ HeapReach H0 (rcSupp Rk) indType ∧
        HeapReach H0 (rcSupp Rk) indName ∧ HeapReach H0 (rcSupp Rk) origTy ∧
        HeapReach H0 (rcSupp Rk) ctors :=
      ⟨hLpsR0, hIndTR0,
       heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0,
       hOrigR0, hCtorsR0⟩
    unfold v2IndCheckTypeSpec
    have hm0Rd : (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
        cell64 (st + 64#64) indName ⋆
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
         td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
         cell (t := i32) (st + 164#64) tmpErr0 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 48#64) nparams ⋆ cell64 (st + 104#64) 0#64 ⋆
         sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
         array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64 Frest)) m0 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0
    refine ⟨rt, _, by fperm hm0Rd, ⟨pool, _, by fperm hm0Rd,
      ⟨envRaw, _, by fperm hm0Rd, ⟨indName, _, by fperm hm0Rd, ?_⟩⟩⟩⟩
    dsimp only
    refine v2Call1_mono (v2Obs_call1_of_has
      (k := fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none))
      hEnvCont (v2Obs_env_contains_aligned hEnv0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
        hUpIndNm0 hAl0)) fun c0 m1 ⟨hm1Eq, hFr1Of⟩ => ?_
    cases hm1Eq
    by_cases hc0 : c0 ≠ 0#32
    · rw [ite_eq_left hc0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hc0]
      have hFr1 : lkenv.find? lkIt.name = none := hFr1Of (Classical.not_not.mp hc0)
      refine ⟨indName, _, by fperm hm0Rd, ?_⟩
      dsimp only
      have hIndNmRall0 : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) indName :=
        heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0
      refine v2Call1_mono (hMkRec m0 H0 ext0 _ indName lkIt.name _ hInv0 hFr0 hIndNm0 hIndNmRall0
        hm0) fun rnm m2 hRnmPost => ?_
      by_cases hrnm0 : rnm = 0#64
      · rw [ite_eq_left hrnm0]; intro h0; exact absurd h0 (by decide)
      · rw [ite_eq_right hrnm0]
        obtain ⟨H2, hSub02, hInv2, hRnmL2, hm2⟩ := hRnmPost hrnm0
        have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2 :=
          hSub02.anti fun _ _ => trivial
        have hInv2' : v2HeapInv H2 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
          have hEq : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
              rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))) rnm := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle]
            split <;> omega
          exact hEq ▸ hInv2
        have hPre2 := v2Obs_tcPre_of_heapStep_s1 hPre0
          (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv2' hm2
        refine ⟨0#64, _, by
            have hm2' := hPre2.2.2.2.2.2.2.2.2.2.2.2
            unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2'
            fperm hm2', fun m3 hm3 => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp2, _, _⟩ := hPre2
        have hSp3 : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
            (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 (Fst 0#64 rnm)) :=
          v2Obs_extSplit_dom_eq hSp2 fun q mx hmx h1 =>
            v2Obs_cell64_dom_eq (st + 128#64) 0#64 rnm
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                cell (t := i32) (st + 164#64) tmpErr0 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
                sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
                array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
                cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
                cell64 (st + 96#64) 0#64 ⋆ cell64 (st + 112#64) 0#64 ⋆
                cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest) mx
              (by unfold Fst v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
              fun mA hmA => h1 mA (by
                unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
        have hPre3 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m3 :=
          ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp3,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool)
              hSp3 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
            by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm3⟩
        have hAl3 : V2IndObsEnvTableAligned m3 envData lkenv := by
          obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, _, hm3'⟩ := hPre3
          have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
            funext q; simp only [bagAdd]; omega
          exact v2Obs_envTableAligned_of_leOn hEnv0
            (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInv3)
            (by unfold v2IndTcSliceMem at hm0; fperm hm0)
            (by unfold v2IndTcSliceMem at hm3'; fperm hm3') hAl0
        refine ⟨pool, _, by fperm hm3, ⟨envRaw, _, by fperm hm3, ?_⟩⟩
        dsimp only
        have hUpRnm3 : Env.ProofsUpstreamBase.UpNameAt m3 rnm
            (LkName.str lkIt.name "rec".toUTF8.toList) := by
          obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, _, hm3'⟩ := hPre3
          exact v2Obs_upNameAt_of_twoZone hInv3 (by fperm hm3') hRnmL2 (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle, ↓reduceIte]
            omega))
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun c1 m4 => m4 = m3 ∧
            (c1 = 0#32 → lkenv.find? (LkName.str lkIt.name "rec".toUTF8.toList) = none))
          hEnvCont (v2Obs_env_contains_aligned hPre3.2.2.2.1
            (by have hm3' := hPre3.2.2.2.2.2.2.2.2.2.2.2
                unfold v2IndTcSliceMem at hm3'; fperm hm3')
            hUpRnm3 hAl3)) fun c1 m4 ⟨hm4Eq, hFr2Of⟩ => ?_
        cases hm4Eq
        by_cases hc1 : c1 ≠ 0#32
        · rw [ite_eq_left hc1]; intro h0; exact absurd h0 (by decide)
        · rw [ite_eq_right hc1]
          have hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none := by
            rw [← lkMkRecName_eq_vNameMkRec]; exact hFr2Of (Classical.not_not.mp hc1)
          refine ⟨origTy, _, by fperm hm3, ?_⟩
          dsimp only
          have hOrig2 : LiveExprIn H2 origTy lkIt.type :=
            liveExprIn_mono_on hLe02 (heapClosed_reach H0 _)
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hOrigR0) hOrig0
          have hOrigR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd envData.bag
              (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
            heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02
                (fun _ hq => TwoZoneReach.root hq) origTy
                (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  hOrigR0))
          have hPre3_ := hPre3
          obtain ⟨_, _, _, _, _, _, _, _, hInv3, _, hFr3, hm3'⟩ := hPre3_
          refine v2Call1_mono (v2Obs_call1_of_has
            (k := fun _ m5 => (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0
                (Fst 0#64 rnm)) m5)
            hChkStr ⟨H2, ext0, _, lkIt.type, _, hInv3, hOrig2, hOrigR2, hFr3, hm3',
              fun _ _ hm5 => hm5⟩) fun sr m5 hm5 => ?_
          by_cases hsr : sr ≠ 0#32
          · rw [ite_eq_left hsr]; intro h0; by_cases h15 : sr = 15#32 <;> simp [h15] at h0
          · rw [ite_eq_right hsr]
            have hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 envData td0 []
                (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm)
                m5 := by
              obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, _⟩ := hPre3
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hm5⟩
            have hAl5 : V2IndObsEnvTableAligned m5 envData lkenv := by
              have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
                fun a b c => by funext q; simp only [bagAdd]; omega
              exact v2Obs_envTableAligned_of_leOn hEnv0
                (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega)
                (hSw _ _ _ ▸ hInv0) (hSw _ _ _ ▸ hInv3)
                (by unfold v2IndTcSliceMem at hm0; fperm hm0)
                (by unfold v2IndTcSliceMem at hm5; fperm hm5) hAl0
            have hm5Oty : (cell64 (st + 72#64) origTy ⋆
                (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
                 td0.mem (H2, ext0) stRaw rt pool envRaw ⋆ envData.mem (H2, ext0) envRaw ⋆
                 cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
                 sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
                 sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
                 cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
                 cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
                 sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
                 array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
                 cell64 (st + 40#64) lparams ⋆ cell64 (st + 96#64) 0#64 ⋆
                 cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
                 cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest)) m5 := by
              unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5
              fperm hm5
            refine ⟨origTy, _, hm5Oty, ?_⟩
            dsimp only
            have hLh5 : LkLiveHeapInv rt H2 m5 :=
              lkTwoZoneExt_to_liveHeapInv (by fperm hm5) hInv3.1.2.2.2.2.2.1
            obtain ⟨hdrO, RO, hmO⟩ := v2_liveExpr_objDataAt hLh5 hOrig2
            refine v2Call1_mono (v2Obs_call1_of_has
              (k := fun lb m6 => m6 = m5 ∧ (lb = 0#32 → lkDataLooseBVarRange lkIt.type.data = 0))
              hLoose ⟨hdrO, lkIt.type.data, RO, hmO, rfl, fun h0 => by
                by_cases hz : lkDataLooseBVarRange lkIt.type.data = 0
                · exact hz
                · rw [ite_eq_left hz] at h0; exact absurd h0 (by decide)⟩)
              fun lb m6 ⟨hm6Eq, hLb0⟩ => ?_
            cases hm6Eq
            by_cases hlb : lb ≠ 0#32
            · rw [ite_eq_left hlb]; intro h0; exact absurd h0 (by decide)
            · rw [ite_eq_right hlb]
              have hOrigLc : lkExprLC lkIt.type :=
                lkExprLC_of_live_data_zero hOrig2 (hLb0 (Classical.not_not.mp hlb))
              refine ⟨origTy, _, hm5Oty, ?_⟩
              dsimp only
              refine v2Call1_mono (v2Obs_call1_of_has
                (k := fun nf m7 => m7 = m5 ∧
                  (nf = 0#32 → lkIt.type.structHasFVar = false ∧
                    lkIt.type.structHasExprMVar = false ∧ lkIt.type.structHasLevelMVar = false))
                hNoMf ⟨rt, H2, lkIt.type, hLh5, hOrig2, fun rc hF _ => ⟨rfl, hF⟩⟩)
                fun nf m7 ⟨hm7Eq, hNfF⟩ => ?_
              cases hm7Eq
              by_cases hnf : nf ≠ 0#32
              · rw [ite_eq_left hnf]; intro h0; exact absurd h0 hnf
              · rw [ite_eq_right hnf]
                obtain ⟨hNoFv, hNoEMv, hNoLMv⟩ := hNfF (Classical.not_not.mp hnf)
                exact s1w_steps7_10 deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hmE
                  hLpsToLvls hTag hGet hInst1 hInc hDec hNZ hMkConst hLpsNd hPiSort hSt0.1.2.1
                  hst192 hst2352 hst2480 hnpLe hncEq hncLe hparL htaL hseenL haddL hidxL hminL
                  hngB0 hFr1 hFr2 hHook hrnm0 hLps0 hIndT0 hIndNm0 hOrig0 hCtors0 hPfx0 hRkeep0
                  hRnmL2 hOrig2 hOrigLc hNoFv hNoEMv hNoLMv hLe02 hEnv0 hTc0 hInv0 hm0 hAl0 hAl5
                  hSlot0 hMeta0 hTdNg0 hMonoSemAt hEnv hB8 hLvlB hCache0 hPre5
  exact hConj hQ0 hChk

end

#assert_std3 v2IndTcEng_stage1_check_type_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Walk
