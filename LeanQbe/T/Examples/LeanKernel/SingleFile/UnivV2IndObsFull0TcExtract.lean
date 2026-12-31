/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcStage3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Walk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Walk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropStage3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStages02
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireTcVer
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage4Qi
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsLiveCoreStage5
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeL1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsDischargeTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 12: Zero-TC-Hyp, Zero-`hPreInd` 6-Stage Extraction
  (`SingleFile/UnivV2IndObsFull0TcExtract`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Wires:
- MR 216's `0`-TC-hyp compiled Stage 1 (`v2IndTcEng_stage1_check_type_discharged`),
- Shards 1–11's `0`-TC-hyp compiled Stage 3 (`v2IndFull0Tc_stage3_check_ctors_castB`) +
  header/Stage-1/2 bridge (`f0_header_lift_s1Ready`, `f0_s1_pureParChain_of_canon`,
  `f0_s2_preserves_pureParChain`, `f0_pureParChain_to_stage3ParChainOk`), AND
- MR 213's `0`-`hPreInd` Stages 4–6 + Fin + live `SfEnvLiveCore`
  (`v2ObsWire_stage4_declare_ind_ctors`,
  `v2LiveCore_stage4_qiBit_of_canon`, `v2LiveCore_stage5_declare_rec_of_canon`,
  `lcp_stage6_fin_of_expose`)

into **`v2IndFull0Tc_ad_add_inductive_extract`**: full 6-stage compiled inductive extraction
(`v2IndExtractOutcome.{10}` + live `SfEnvLiveCore rt H4 envRaw lkenv'`) on real compiled
`sfV2IndCanonΓ` with **ZERO `hS1`, ZERO `hS3`, ZERO `hPreInd`, ZERO `hRep`!**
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
    throwError "SingleFile.UnivV2IndObsFull0TcExtract leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcExtract

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge Env.DeclCicBridge
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Spec.TcEnvMetaCastInv
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivGEnvIndBase (GEnvIndState)
open UnivV2CapstoneSoundStepInd (v2Obs_headerCallees_of_canon v2Obs_stage2Callees_of_canon
  v2Obs_stage1Model_of_gEnvIndState)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeStOps (lkV2IndDestroySpec)
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1 UnivV2SimpleIndSafeAddIndBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase UnivV2IndObsStage5Base
open UnivV2IndObsDischargeL1 (v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsDischargeTop (v2Obs_stage1_checkOk_of_model)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1 v2Obs_okInd1_pos v2Obs_noStructProj
  v2Obs_noStructProj_setConst_ax v2Obs_not_trProj_of_noStructProj)
open UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2IndObsWireBase (V2IndObsWireEntryInv V2IndObsWireSt0 V2IndObsWireSt1)
open UnivV2IndObsWireTcVer (v2ObsWireNgenInitKfSpec v2ObsWire_ngenInit_kf_of_canon)
open UnivV2IndObsWireStages02 (v2ObsWire_stage2_check_flags_and_elim)
open UnivV2IndObsWireStage4 (v2ObsWire_stage4_declare_ind_ctors)
open UnivV2IndObsSemCloseTdOk (v2IndSemNotLitName v2IndSem_nonLit_of_bool
  v2IndSemLeadForallDomsEqv v2IndSem_ctorParamAlign_of_eqv)
open UnivV2IndObsPolyPropMeta (v2IndSem_header_walk_np_decl)
open UnivV2IndObsPolyPropStage3 (v2IndSem_stage3_checkOk_polyProp)
open UnivV2IndObsLiveCoreStage4Qi UnivV2IndObsLiveCoreStage5 UnivV2IndObsLiveCorePipe
open UnivV2TcTriadCloseInv (tcBound8Expr v2TcKernelHookRoots vNameRootStr)
open UnivV2IndObsTcEngCore (v2IndTcEngEnvOk v2IndTcEngNgenOk)
open UnivV2IndObsTcEngEnv (v2IndTcEng_stage3_envOk)
open UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady)
open UnivV2IndObsTcEngS1Walk (v2IndTcEng_stage1_check_type_discharged)
open UnivV2IndObsFull0TcStage3a (f0PosWhnfAllFields)
open UnivV2IndObsFull0TcStage3 (v2IndFull0Tc_stage3_check_ctors_castB)
open UnivV2IndObsFull0TcS1Bridge
open UnivV2IndObsFull0TcS1Walk (f0_s1_pureParChain_of_canon)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Stage-1 `nparams` / `envCell`, Stage-2 `envCell`, & Nonzero Continuation Helpers -/

private theorem f0e_s1_preserves_nparams
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {np : Nat} {m0 : Mem 64}
    (hLoad0 : loadVal m0 i64 (st + 48#64) = some (BitVec.ofNat 64 np))
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun _ m1 => loadVal m1 i64 (st + 48#64) = some (BitVec.ofNat 64 np))
      (fun _ _ _ _ => False) := by
  have hChkTyS := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le
    hB128).2.2.2.2.2.2.2.2.2.2.2.1
  rcases hSt0.2.2 with ⟨envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
    params0, ta, seen0, added0, idx0, min0, H0, ext0, envData, td0, pfxNm, rest, F,
    hst192, _, _, hnpLe, _, _, hparL, htaL, _, _, _, _, hngB, hLpsL, hLpsR,
    _, _, hIndNm, hIndNmR, _, hOrigL, hOrigR, _, _, hPfxL, hTcPre, _, _⟩
  have hNpEq : nparams = BitVec.ofNat 64 np := by
    have hm0 := hTcPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
    exact Option.some.inj ((loadVal_cell64 (by fperm hm0)).symm.trans hLoad0)
  have hSubR : ∀ p, HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) p →
      HeapReach H0 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))) p :=
    fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  refine hChkTyS (st, ()) m0 _ _ ⟨envRaw, stRaw, lparams, nparams, indName, origTy, ngPfx, ngIdx0,
    isNz0, tmpErr0, params0, ta, H0, ext0, envData, td0, lps, lkIt.name, pfxNm, lkIt.type, rest,
    _, hst192, hnpLe, hparL, htaL, by omega, hLpsL, hSubR _ hLpsR, hIndNm, hIndNmR,
    hOrigL, hSubR _ hOrigR, hPfxL, hTcPre, fun _ m1 hPost => ?_⟩
  rcases hPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc1⟩
  have hm1 := hTc1.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
  rw [← hNpEq]; exact loadVal_cell64 (by fperm hm1)

private theorem f0e_s2_preserves_envAndNp {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {okInd : List Nat → Prop} {m1 : Mem 64}
    (hFlags : Γc.Has "lk_v2_ind_check_flags_and_elim" lkV2IndCheckFlagsSpec)
    (hLoad1 : loadVal m1 i64 (st + 16#64) = some envRaw)
    (hNp1 : loadVal m1 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length))
    (hSt1 : V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1) :
    Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1
      (fun _ m2 => loadVal m2 i64 (st + 16#64) = some envRaw ∧
        loadVal m2 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length))
      (fun _ _ _ _ => False) := by
  obtain ⟨hLpsNd, _, envRaw1, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx', lh', ln', ic', nindices, lv', rl', rn', isNz, isImp0, isK0, hasPrj0, hasEta0,
    hasLE0, isRec0, tmpErr', par', ta, seen0, added0, idx0, min0, H1, ext1, ed1, td1, lctxN',
    pfxNm, uRes, parFids, Δpar, rest, F, h1⟩ := hSt1.1
  rcases h1 with ⟨_, _, _, _, _, hncEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hLps1, hLpsR1, hIndT1, _, hIndNm1, hIndNmR1, _, _, hCtors1, hCtorsR1, _, _, _, _, _, _,
    hRl1, hRlR1, _, _, _, _, _, _, _, _, _, hPre1, _, _⟩
  have hm1 := hPre1.2.2.2.2.2.2.2.2.2.2.2
  have hEnvEq : envRaw1 = envRaw := Option.some.inj
    ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm1; fperm hm1)).symm.trans
      hLoad1)
  have hNpEq : nparams = BitVec.ofNat 64 params.length := Option.some.inj
    ((loadVal_cell64 (by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
                         fperm hm1)).symm.trans hNp1)
  subst envRaw1; subst hNpEq
  let Rall := bagAdd td1.bag (bagAdd ed1.bag (bagAdd (v2BagOfOptPtr lh')
    (bagAdd (v2CtOwnedBag par' (BitVec.ofNat 64 params.length) rn' rl' ic' lv' ngPfx) rest)))
  have hLift : ∀ p, HeapReach H1 (rcSupp (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2CtOwnedBag par' (BitVec.ofNat 64 params.length) rn' rl' ic' lv' ngPfx) rest))) p →
      HeapReach H1 (rcSupp Rall) p := fun _ =>
    heapReach_mono_roots fun q hq => by simp only [Rall, rcSupp, bagAdd] at hq ⊢; omega
  let Frest := ed1.mem (H1, ext1) envRaw ⋆ td1.mem (H1, ext1) stRaw rt pool envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
    cell (t := i32) (st + 164#64) tmpErr' ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64
      0#32 0#32 ⋆ cell64 (st + 104#64) ic' ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
    array64 (st + 272#64) par' ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) lv' ⋆ cell64 (st + 128#64) rn' ⋆
    cell64 (st + 208#64) (BitVec.ofNat 64 params.length) ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  have hEqMem : ∀ mx, (v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' tmpErr' H1 ext1 ed1 td1
      (v2IndPosExtraMem st pool (BitVec.ofNat 64 params.length) indName ic' ngPfx ngIdx' nindices
        par' ta (v2CtExtraMem st lparams origTy lv' rl' rn' isNz (BitVec.ofNat 64 params.length)
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))) mx ↔
      (v2CfSliceMem st rt pool lparams (BitVec.ofNat 64 params.length) indType indName ctors
        nctors rl' 0#64 isNz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 nindices Frest) mx :=
    fun mx => by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem v2CfSliceMem
      dsimp only [Frest]; constructor <;> intro h <;> fperm h
  refine hFlags (st, ()) m1 _ _ ⟨rt, pool, lparams, BitVec.ofNat 64 params.length, indType, indName,
    ctors, nctors, rl', isNz, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, nindices, H1, ext1,
    Rall, lps, lkIt, lkIt.name, uRes, Frest, hLpsNd, hncEq, hLps1, hLift _ hLpsR1, hIndT1, hIndNm1,
    hLift _ hIndNmR1, hCtors1, hLift _ hCtorsR1, hRl1, hLift _ hRlR1, hPre1.2.2.2.2.2.2.2.2.1,
    fun q c hq mx hmx => hPre1.2.2.2.2.2.2.2.2.2.2.1 q c hq mx ((hEqMem mx).mpr hmx),
    sep_mono_r (fun mx hmx => (hEqMem mx).mp hmx) hm1,
    fun _ el2 isI2 isK2 hp2 he2 hl2 ir2 H2 m2 _ _ _ hm2 =>
      ⟨loadVal_cell64 (by
         unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2
         fperm hm2 :
         (cell64 (st + 16#64) envRaw ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
           cell64 (st + 40#64) lparams ⋆ cell64 (st + 48#64) (BitVec.ofNat 64 params.length) ⋆
           cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) rl' ⋆ cell64 (st + 120#64) el2 ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isI2 ⋆
           cell (t := i32) (st + 144#64) isK2 ⋆ cell (t := i32) (st + 148#64) hp2 ⋆
           cell (t := i32) (st + 152#64) he2 ⋆ cell (t := i32) (st + 156#64) hl2 ⋆
           cell (t := i32) (st + 160#64) ir2 ⋆ cell64 (st + 216#64) nindices ⋆
           td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed1.mem (H1, ext1) envRaw ⋆
           cell (t := i32) (st + 164#64) tmpErr' ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 104#64) ic' ⋆
           sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ array64 (st + 272#64) par' ⋆
           array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆
           cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) (BitVec.ofNat 64 params.length) ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)) m2),
       loadVal_cell64 (by
         unfold v2CfSliceMem at hm2; dsimp only [Frest] at hm2
         fperm hm2 :
         (cell64 (st + 48#64) (BitVec.ofNat 64 params.length) ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
           cell64 (st + 40#64) lparams ⋆ cell64 (st + 16#64) envRaw ⋆
           cell64 (st + 56#64) indType ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 80#64) ctors ⋆
           cell64 (st + 88#64) nctors ⋆ cell64 (st + 112#64) rl' ⋆ cell64 (st + 120#64) el2 ⋆
           cell (t := i32) (st + 136#64) isNz ⋆ cell (t := i32) (st + 140#64) isI2 ⋆
           cell (t := i32) (st + 144#64) isK2 ⋆ cell (t := i32) (st + 148#64) hp2 ⋆
           cell (t := i32) (st + 152#64) he2 ⋆ cell (t := i32) (st + 156#64) hl2 ⋆
           cell (t := i32) (st + 160#64) ir2 ⋆ cell64 (st + 216#64) nindices ⋆
           td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ ed1.mem (H1, ext1) envRaw ⋆
           cell (t := i32) (st + 164#64) tmpErr' ⋆ sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 104#64) ic' ⋆
           sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ array64 (st + 272#64) par' ⋆
           array64 (st + 2096#64) ta ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lv' ⋆
           cell64 (st + 128#64) rn' ⋆ cell64 (st + 208#64) (BitVec.ofNat 64 params.length) ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)) m2)⟩⟩

private theorem f0e_expose_to_canon_nz
    {Γc : Env} {rt pool st envRaw outErr : BitVec 64} {Q_safe Q_live : Post [i32]}
    (hDestSafe : Γc.Has "lk_v2_ind_destroy" lkV2IndDestroySpec)
    (hNz : ∀ rc m', rc ≠ 0#32 → Q_safe (rc, ()) m' → Q_live (rc, ()) m') :
    (∀ rc m, rc ≠ 0#32 →
      v2AdStage6 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage6 Γc st rt envRaw outErr Q_live rc m) ∧
    (∀ rc m, rc ≠ 0#32 →
      v2AdStage5 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage5 Γc st rt envRaw outErr Q_live rc m) ∧
    (∀ rc m, rc ≠ 0#32 →
      v2AdStage4 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage4 Γc st rt envRaw outErr Q_live rc m) ∧
    (∀ rc m, rc ≠ 0#32 →
      v2AdStage3 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage3 Γc st rt envRaw outErr Q_live rc m) ∧
    (∀ rc m, rc ≠ 0#32 →
      v2AdStage2 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage2 Γc st rt envRaw outErr Q_live rc m) := by
  have hFin : ∀ rc m, rc ≠ 0#32 →
      v2AdFin (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdFin Γc st rt envRaw outErr Q_live rc m := fun rc m hne hf => by
    unfold v2AdFin at hf ⊢; rw [ite_eq_right hne] at hf ⊢
    obtain ⟨Q_d, hD_e, hkD⟩ := hf
    dsimp only [lcp_exposeEnv] at hD_e
    rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_left ⟨rfl, rfl, rfl⟩] at hD_e
    refine ⟨Q_d, hDestSafe (st, 1#32, ()) m Q_d (fun _ _ _ _ => False) hD_e, fun r m' hq => ?_⟩
    have hr := hkD r m' hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
    by_cases hoe : outErr ≠ 0#64
    · rw [ite_eq_left hoe] at hr ⊢
      obtain ⟨old, R, hm, hk⟩ := hr; exact ⟨old, R, hm, fun m4 hm4 => hNz rc m4 hne (hk m4 hm4)⟩
    · rw [ite_eq_right hoe] at hr ⊢; exact hNz rc m' hne hr
  have h6 : ∀ rc m, rc ≠ 0#32 →
      v2AdStage6 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage6 Γc st rt envRaw outErr Q_live rc m := fun rc m hne hs => by
    unfold v2AdStage6 at hs ⊢; rw [ite_eq_right hne] at hs ⊢; exact hFin rc m hne hs
  have h5 : ∀ rc m, rc ≠ 0#32 →
      v2AdStage5 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage5 Γc st rt envRaw outErr Q_live rc m := fun rc m hne hs => by
    unfold v2AdStage5 at hs ⊢; rw [ite_eq_right hne] at hs ⊢; exact h6 rc m hne hs
  have h4 : ∀ rc m, rc ≠ 0#32 →
      v2AdStage4 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage4 Γc st rt envRaw outErr Q_live rc m := fun rc m hne hs => by
    unfold v2AdStage4 at hs ⊢; rw [ite_eq_right hne] at hs ⊢; exact h5 rc m hne hs
  have h3 : ∀ rc m, rc ≠ 0#32 →
      v2AdStage3 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage3 Γc st rt envRaw outErr Q_live rc m := fun rc m hne hs => by
    unfold v2AdStage3 at hs ⊢; rw [ite_eq_right hne] at hs ⊢; exact h4 rc m hne hs
  have h2 : ∀ rc m, rc ≠ 0#32 →
      v2AdStage2 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc m →
      v2AdStage2 Γc st rt envRaw outErr Q_live rc m := fun rc m hne hs => by
    unfold v2AdStage2 at hs ⊢; rw [ite_eq_right hne] at hs ⊢; exact h3 rc m hne hs
  exact ⟨h6, h5, h4, h3, h2⟩

/-! ## 2. Full `0`-TC-Hyp 6-Stage + Fin `SfEnvLiveCore` Pipeline (`f0e_pipeline_full0Tc`) -/

private theorem f0e_pipeline_full0Tc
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
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw outErr st : BitVec 64} {declV : LkDecl}
    {lps : List LkName} {lkIt : LkInductiveType} {np : Nat}
    {m43 : Mem 64} {Q_safe : Post [i32]}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env) (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hDeclMeta :
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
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
        declV = .inductDecl lps' params.length [lkIt'] false →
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
    (hSafeOut : ∀ m4, Q_safe (0#32, ()) m4 →
      ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
        (F_s : Mem 64 → Prop),
        sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧
        v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
        (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr 0#32) ⋆ F_s) m4)
    (hDeclEq : declV = .inductDecl lps np [lkIt] false) (hNpLe : np ≤ 16)
    (hNpLd0 : loadVal m43 i64 (st + 48#64) = some (BitVec.ofNat 64 np))
    (hEnv43 : loadVal m43 i64 (st + 16#64) = some envRaw)
    (hLpsNd : lps.Nodup) (hSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m43)
    (hRdy43 : f0S1EntryReadyAt budSub env lkenv rt pool st lps m43)
    (hPipe_e : v2AdPipeline
      (lcp_exposeEnv (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) rt pool)
      st rt envRaw outErr Q_safe m43) :
    v2AdPipeline (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt envRaw outErr
      (fun r m4 => Q_safe r m4 ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
          (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
            vd.uvars = lps'.length ∧
            ∀ it ∈ tys', ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
          (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
            let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
            declV = .inductDecl lps' params.length [lkIt'] false ∧
            vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                 , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
            v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
              okInd ∧
            TrExprS env lkenv lps' .empty lkIt'.type
              (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
            v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
              lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
            v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices
              resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB lkIt'.hasLargeElim) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)) m43 := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Γe := lcp_exposeEnv Γc rt pool
  have hConst : DefEqsConstInvB budSub env := hEnv.2.2.2.1
  have hNoStruct : v2Obs_noStructProj lkenv := fun nm iv hf =>
    False.elim (hEnv.2.2.2.2.2.2.2.2.2.2.1 nm (.inductInfo iv) hf)
  have hConj : v2ObsEnvConj Γc :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have ⟨_, hFlags, hDestSafe, _, _⟩ :=
    lcp_canon_has_extra_safe deps api hL2Sub ro rt pool hL1Le hB128
  have ⟨h6Nz, h5Nz, h4Nz, h3Nz, h2Nz⟩ := f0e_expose_to_canon_nz (rt := rt) (pool := pool)
    (st := st) (envRaw := envRaw) (outErr := outErr) (Q_safe := Q_safe)
    (Q_live := fun r m4 => Q_safe r m4 ∧ (r.1 = 0#32 →
      ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
        v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
          (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
        (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
          vd.uvars = lps'.length ∧
          ∀ it ∈ tys', ∃ vit ∈ vd.types,
            vit.name = lkNameToVName it.name ∧
            ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
        (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
          let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
          declV = .inductDecl lps' params.length [lkIt'] false ∧
          vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
               , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
          v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
            okInd ∧
          TrExprS env lkenv lps' .empty lkIt'.type
            (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
          v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
            lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
          v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices
            resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB lkIt'.hasLargeElim) ∧
        ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4))
    hDestSafe (fun rc _ hne hq => ⟨hq, fun h0 => absurd h0 hne⟩)
  obtain ⟨hB8It, hLcIt, hLvlsB, hB8Ctors, hNoShInd⟩ := hDeclMeta.1 lps np lkIt hDeclEq
  -- Stage 1 (`0`-TC-hyp `v2IndTcEng_stage1_check_type_discharged` ⊓ `f0_s1_pureParChain_of_canon`!)
  unfold v2AdPipeline at hPipe_e ⊢
  obtain ⟨Q1, hQ1_e, hk1⟩ := hPipe_e
  dsimp only [Γe, lcp_exposeEnv] at hQ1_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ1_e
  have hMod1 := v2Obs_stage1Model_of_gEnvIndState S (v2Obs_okInd1_pos lps)
  have hDir1 := v2IndTcEng_stage1_check_type_discharged deps api hL2Sub ro hL1Le hB128 hL1Wf
    hSemM hSemA hMonoSemAt hEnv hB8It hLvlsB (f0_s1EntryReady_to_wireSt0Ready hSt0 hRdy43) hQ1_e
  have hPure1 := f0_s1_pureParChain_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hMonoSemAt hEnv hB8It hLvlsB hSt0 hRdy43
  have hPresNp := f0e_s1_preserves_nparams deps api hL2Sub ro hL1Le hB128 hNpLd0 hSt0.1
  refine ⟨_, hConj (hConj hDir1 hPure1) hPresNp,
    fun ⟨rc1, ()⟩ m1 ⟨⟨⟨⟨hEnv1Eq, hq1⟩, h1Ok⟩, hPureOk1⟩, hNpLd1⟩ => ?_⟩
  have hS2_e := hk1 (rc1, ()) m1 hq1
  by_cases hrc1 : rc1 ≠ 0#32
  · exact h2Nz rc1 m1 hrc1 hS2_e
  have hrc1z : rc1 = 0#32 := Classical.not_not.mp hrc1
  subst hrc1z
  have hEnv1 : loadVal m1 i64 (st + 16#64) = some envRaw := hEnv1Eq.trans hEnv43
  obtain ⟨params, indices, resLvl, h1Cast, hSt1⟩ := h1Ok rfl
  have h1Chk := v2Obs_stage1_checkOk_of_model.{10} hMod1 h1Cast
  have hParLenEq : params.length = np := by
    rcases hSt1.1.2.2 with ⟨_, _, _, nparams1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
    rcases hBody with ⟨_, _, _, hNp1Eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc1, _, _⟩
    have hm1 := hTc1.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
    have hEqBv : nparams1 = BitVec.ofNat 64 np :=
      Option.some.inj ((loadVal_cell64 (by fperm hm1)).symm.trans hNpLd1)
    rw [← hNp1Eq, hEqBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hDeclP : declV = .inductDecl lps params.length [lkIt] false := hParLenEq ▸ hDeclEq
  have hNp1P : loadVal m1 i64 (st + 48#64) = some (BitVec.ofNat 64 params.length) :=
    hParLenEq ▸ hNpLd1
  -- Stage 2 (preserving `envRaw`, `nparams`, AND `f0S1PureParChain`!)
  dsimp only at hS2_e ⊢
  unfold v2AdStage2 at hS2_e ⊢; rw [ite_eq_left rfl] at hS2_e ⊢
  obtain ⟨Q2, hQ2_e, hk2⟩ := hS2_e
  have hQ2_c : Γc "lk_v2_ind_check_flags_and_elim" [i64] [i32] (st, ()) m1 Q2
      (fun _ _ _ _ => False) := by
    rwa [lcp_exposeEnv_eq_of_ne (by decide) (by decide) (by decide) (by decide)
      (by decide)] at hQ2_e
  have hW2 := v2ObsWire_stage2_check_flags_and_elim hCal2 h1Chk hSt1 hQ2_c
  have hEnvPres2 := f0e_s2_preserves_envAndNp hFlags hEnv1 hNp1P hSt1
  have hPure2 := f0_s2_preserves_pureParChain hFlags hSt1 (hPureOk1 rfl)
  refine ⟨_, hConj (hConj hW2 hEnvPres2) hPure2,
    fun ⟨rc2, ()⟩ m2 ⟨⟨⟨hq2, h2Ok⟩, ⟨hEnv2, hNp2⟩⟩, hPureOk2⟩ => ?_⟩
  have hS3_e := hk2 (rc2, ()) m2 hq2
  by_cases hrc2 : rc2 ≠ 0#32
  · exact h3Nz rc2 m2 hrc2 hS3_e
  have hrc2z : rc2 = 0#32 := Classical.not_not.mp hrc2
  subst hrc2z
  obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ := h2Ok rfl
  -- Stage 3 (`0`-TC-hyp `v2IndFull0Tc_stage3_check_ctors_castB` + built-in `qiBit`!)
  dsimp only at hS3_e ⊢
  unfold v2AdStage3 at hS3_e ⊢; rw [ite_eq_left rfl] at hS3_e ⊢
  obtain ⟨Q3, hQ3_e, hk3⟩ := hS3_e
  dsimp only [Γe, lcp_exposeEnv] at hQ3_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ3_e
  have hSt2Info : isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧ hasEtaB = lkIt.hasEta ∧
      TrExprS env lkenv lps .empty lkIt.type
        (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
      V2IndObsHookGuard env lkenv lps params.length lkIt := by
    rcases hSt2.1.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
    rcases h with ⟨_, _, _, _, hNpEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hKEq, hLEEq, _, _, hEtaEq, _, _, _, _, hIndTr, _, _, hHook⟩
    exact ⟨hKEq, hLEEq, hEtaEq, hIndTr, hNpEq ▸ hHook⟩
  obtain ⟨hNlTy, hNotLitB, hCanonHooks, hLeadEqv, hRes8, hCtorMeta⟩ :=
    hDeclMeta.2 lps lkIt params indices resLvl hDeclP h1Chk hSt2Info.2.2.2.1 hSt2Info.2.2.2.2
  have hNoTmp := v2Obs_noStructProj_setConst_ax
    (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hNoStruct
  have hEnv3 := v2IndTcEng_stage3_envOk (isKB := isKB) (hasLEB := hasLEB) hEnv S hFresh hNoShInd
    hLpsNd h1Chk hSt2Info.2.2.2.1 ⟨hB8It, hLcIt, hNlTy⟩ hRes8
  have hParChain := f0_pureParChain_to_stage3ParChainOk (isKB := isKB) (hasLEB := hasLEB) hFresh
    hNoStruct h1Chk (by omega) hNp2 (hPureOk2 rfl)
  have hW3 := v2IndFull0Tc_stage3_check_ctors_castB deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA hMonoSemAt hFresh hEnv3 (v2IndSem_nonLit_of_bool hNotLitB)
    (fun _ _ hProj => False.elim (v2Obs_not_trProj_of_noStructProj hNoTmp hProj))
    hB8Ctors (hCtorMeta isKB hasLEB).1
    (fun vCtors hMap => hCanonHooks vCtors isKB hasLEB hMap)
    (v2IndSem_ctorParamAlign_of_eqv hNoStruct hNlTy hSt2Info.2.2.2.1 hLeadEqv)
    (hCtorMeta isKB hasLEB).2 hSt2 hParChain hQ3_e
  refine ⟨_, hW3, fun ⟨rc3, ()⟩ m3 ⟨⟨hEnv3Eq, hq3⟩, h3Ok⟩ => ?_⟩
  have hS4_e := hk3 (rc3, ()) m3 hq3
  by_cases hrc3 : rc3 ≠ 0#32
  · exact h4Nz rc3 m3 hrc3 hS4_e
  have hrc3z : rc3 = 0#32 := Classical.not_not.mp hrc3
  subst hrc3z
  have hEnv3Cell : loadVal m3 i64 (st + 16#64) = some envRaw := hEnv3Eq.trans hEnv2
  obtain ⟨⟨vCtorsRaw, h3Cast, hSt3Raw⟩, hMeta3Out⟩ := h3Ok rfl
  obtain ⟨vCtors, h3Chk, hSt3⟩ :=
    v2IndSem_stage3_checkOk_polyProp S hConst hFresh h1Chk hRes8 h3Cast hSt3Raw
  -- Stage 4 (+ Stage4Qi) — reused verbatim from MR 213!
  dsimp only at hS4_e ⊢
  unfold v2AdStage4 at hS4_e ⊢; rw [ite_eq_left rfl] at hS4_e ⊢
  obtain ⟨Q4, hQ4_e, hk4⟩ := hS4_e
  dsimp only [Γe, lcp_exposeEnv] at hQ4_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ4_e
  have hW4 := v2ObsWire_stage4_declare_ind_ctors deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hSt3 hQ4_e
  have hQi4 := v2LiveCore_stage4_qiBit_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
    hSt3 hMeta3Out
  refine ⟨_, hConj hW4 hQi4, fun ⟨rc4, ()⟩ m4 ⟨⟨⟨hEnv4Eq, hq4⟩, h4Ok⟩, hMeta4Out⟩ => ?_⟩
  have hS5_e := hk4 (rc4, ()) m4 hq4
  by_cases hrc4 : rc4 ≠ 0#32
  · exact h5Nz rc4 m4 hrc4 hS5_e
  have hrc4z : rc4 = 0#32 := Classical.not_not.mp hrc4
  subst hrc4z
  have hEnv4 : loadVal m4 i64 (st + 16#64) = some envRaw := hEnv4Eq.trans hEnv3Cell
  have hSt4 := h4Ok rfl
  -- Stage 5 (LiveCoreStage5) — reused verbatim from MR 213!
  dsimp only at hS5_e ⊢
  unfold v2AdStage5 at hS5_e ⊢; rw [ite_eq_left rfl] at hS5_e ⊢
  obtain ⟨Q5, hQ5_e, hk5⟩ := hS5_e
  dsimp only [Γe, lcp_exposeEnv] at hQ5_e
  rw [dite_eq_right (by decide), dite_eq_right (by decide), dite_eq_right (by decide),
    ite_eq_right (by decide), dite_eq_left ⟨by decide, rfl, rfl⟩] at hQ5_e
  have ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, _, _, _, hTeleAll⟩ := h1Chk
  have hEnvFreshInd : env.constants (lkNameToVName lkIt.name) = none := by
    simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name h1Chk.2.2.1
  have hEnvIndCl :
      let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
      let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
      (vd.addIndTypes env).Closed := by
    obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
    exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
      rfl hMod1.1 hResWf hParWF0 hIdxWF0
  have hW5 := v2LiveCore_stage5_declare_rec_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM
    hSemA hEnvFreshInd hEnvIndCl hSt4 (hMeta4Out rfl) hQ5_e
  refine ⟨_, hW5, fun ⟨rc5, ()⟩ m5 ⟨⟨hEnv5Eq, hq5⟩, h5Ok⟩ => ?_⟩
  have hS6_e := hk5 (rc5, ()) m5 hq5
  by_cases hrc5 : rc5 ≠ 0#32
  · exact h6Nz rc5 m5 hrc5 hS6_e
  have hrc5z : rc5 = 0#32 := Classical.not_not.mp hrc5
  subst hrc5z
  have hEnv5 : loadVal m5 i64 (st + 16#64) = some envRaw := hEnv5Eq.trans hEnv4
  obtain ⟨lkenv5, h6Decl, hAt5⟩ := h5Ok rfl
  -- Stage 6 + Clean + Destroy + RetErr — reused verbatim from MR 213!
  have hOut := v2Ind_extract_sound_all_regimes.{10} lps lkIt params indices resLvl vCtors
    isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB (v2Obs_okInd1 lps)
    htr hFresh hLpsNd h1Chk h2Chk h3Chk h6Decl
  dsimp only at hS6_e ⊢
  have hS6 := lcp_stage6_fin_of_expose deps api hL2Sub ro hL1Le hB128 hSafeOut hDestSafe hConj
    hEnv5 hAt5 hS6_e
  have hPostS6 : ∀ r m4, (Q_safe r m4 ∧
      (r.1 = 0#32 → ∃ H4 F4, (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m4)) →
      Q_safe r m4 ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
          (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
            vd.uvars = lps'.length ∧
            ∀ it ∈ tys', ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
          (∃ lps' lkIt' params' indices' resLvl' vCtors' isRecB' isImpredB' hasProjsB' isNotZeroB',
            let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices', vCtors'⟩
            declV = .inductDecl lps' params'.length [lkIt'] false ∧
            vd = { uvars := lps'.length, params := params', types := [vIt], level := resLvl'
                 , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
            v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params' indices' resLvl'
              okInd ∧
            TrExprS env lkenv lps' .empty lkIt'.type
              (VExpr.foralls (params' ++ indices') (.sort resLvl')) ∧
            v2Stage2CheckOk lkIt' indices' resLvl' isRecB' isImpredB' lkIt'.isK hasProjsB'
              lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB' ∧
            v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params' indices'
              resLvl' vCtors' okInd isRecB' isImpredB' lkIt'.isK hasProjsB' lkIt'.hasLargeElim) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) := by
    intro r m4 ⟨hq, hcore⟩
    refine ⟨hq, fun h0 => ?_⟩
    let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
    let vd : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    refine ⟨vd, v2Obs_okInd1 lps, lkenv5, hOut.2, fun lps' np' tys' isU' hD => ?_,
      ⟨lps, lkIt, params, indices, resLvl, vCtors, isRecB, isImpredB, hasProjsB, isNotZeroB,
       hDeclP, by dsimp only [vd]; rw [hSt2Info.1, hSt2Info.2.1], h1Chk, hSt2Info.2.2.2.1,
       by rw [← hSt2Info.1, ← hSt2Info.2.1, ← hSt2Info.2.2.1]; exact h2Chk,
       by rw [← hSt2Info.1, ← hSt2Info.2.1]; exact h3Chk⟩, hcore h0⟩
    rw [hDeclEq] at hD; injection hD with h1 _ h3 _; subst h1; subst h3
    refine ⟨rfl, fun it hit => ?_⟩
    rcases List.mem_singleton.mp hit with rfl
    refine ⟨vIt, List.mem_cons_self, rfl, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hMap := h3Chk.1
    have hLenV : vCtors.length = it.ctors.length := by
      have h := congrArg List.length hMap; simpa only [List.length_map] using h
    refine ⟨vCtors[i]'(by omega), by dsimp only [vIt]; exact List.getElem_mem (by omega), ?_⟩
    have hg := congrArg (fun xs => xs[i]?) hMap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < vCtors.length),
      List.getElem?_eq_getElem hi, Option.map_some] at hg
    exact Option.some.inj hg
  have hFinMono : ∀ {rc mx},
      v2AdFin Γc st rt envRaw outErr
        (fun r m4 => Q_safe r m4 ∧
          (r.1 = 0#32 → ∃ H4 F4, (SfEnvLiveCore rt H4 envRaw lkenv5 ⋆ F4) m4)) rc mx →
      v2AdFin Γc st rt envRaw outErr
        (fun r m4 => Q_safe r m4 ∧ (r.1 = 0#32 →
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
            (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
              vd.uvars = lps'.length ∧
              ∀ it ∈ tys', ∃ vit ∈ vd.types,
                vit.name = lkNameToVName it.name ∧
                ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
            (∃ lps' lkIt' params' indices' resLvl' vCtors' isRecB' isImpredB' hasProjsB'
              isNotZeroB',
              let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices', vCtors'⟩
              declV = .inductDecl lps' params'.length [lkIt'] false ∧
              vd = { uvars := lps'.length, params := params', types := [vIt], level := resLvl'
                   , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
              v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params' indices' resLvl'
                okInd ∧
              TrExprS env lkenv lps' .empty lkIt'.type
                (VExpr.foralls (params' ++ indices') (.sort resLvl')) ∧
              v2Stage2CheckOk lkIt' indices' resLvl' isRecB' isImpredB' lkIt'.isK hasProjsB'
                lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB' ∧
              v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params' indices'
                resLvl' vCtors' okInd isRecB' isImpredB' lkIt'.isK hasProjsB' lkIt'.hasLargeElim) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)) rc mx := by
    intro rc mx hf; unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call_mono h2 fun _ _ h3 =>
          let ⟨Qd, hQd, hkd⟩ := h3
          ⟨Qd, hQd, fun r8 m8 hq => by
            have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
            by_cases hoe : outErr ≠ 0#64
            · rw [ite_eq_left hoe] at hr ⊢
              obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hPostS6 _ _ (hk m' hm')⟩
            · rw [ite_eq_right hoe] at hr ⊢; exact hPostS6 _ _ hr⟩
    · rw [ite_eq_right h0] at hf ⊢
      let ⟨Qd, hQd, hkd⟩ := hf
      exact ⟨Qd, hQd, fun r8 m8 hq => by
        have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
        by_cases hoe : outErr ≠ 0#64
        · rw [ite_eq_left hoe] at hr ⊢
          obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hPostS6 _ _ (hk m' hm')⟩
        · rw [ite_eq_right hoe] at hr ⊢; exact hPostS6 _ _ hr⟩
  unfold v2AdStage6 at hS6 ⊢; rw [ite_eq_left rfl] at hS6 ⊢
  exact v2Call1_mono hS6 fun _ _ hf => hFinMono hf

/-! ## 3. Switch-Environment Header Bridge & Public `0`-TC-Hyp Extraction Theorem -/

private def f0e_swEnv (Γc : Env) (budSub : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (rt pool envRaw outErr : BitVec 64) (declV : LkDecl) (Q_safe Q_live : Post [i32]) : Env :=
  fun f as bs xs m Q _ =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      let K : Post [i32] := h.2.2 ▸ Q
      loadVal m i64 (st + 16#64) = some envRaw ∧
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
        f0S1EntryReadyAt budSub env lkenv rt pool st lps' m) ∧
      v2AdPipeline (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe m ∧
      (¬ K (0#32, ()) ∅ → v2AdPipeline Γc st rt envRaw outErr Q_live m)
    else if h : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      let K : Post [i32] := h.2.2 ▸ Q
      let mR : Mem 64 :=
        ((scalarToBytes i64 0#64).At (st + 8#64)).union ((scalarToBytes i64 0#64).At (st + 256#64))
      K (0#32, ()) mR
    else if h : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
        f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
        f = "lk_env_update_clean_induct_block") ∧ bs = [i32] then
      (h.2 ▸ Q) (0#32, ()) ∅
    else if h : f = "lk_v2_ind_destroy" ∧ bs = [] then
      let mD : Mem 64 := if outErr = 0#64 then ∅ else (scalarToBytes i32 0#32).At outErr
      (h.2 ▸ Q) () mD
    else Γc f as bs xs m Q (fun _ _ _ _ => False)

private theorem f0e_swEnv_hdr_eq {Γc : Env} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw outErr : BitVec 64} {declV : LkDecl} {Q_safe Q_live : Post [i32]} {f : Sym}
    (h1 : f ≠ "lk_v2_ind_check_type") (h2 : f ≠ "lk_v2_ind_check_flags_and_elim")
    (h3 : f ≠ "lk_v2_ind_check_ctors") (h4 : f ≠ "lk_v2_ind_declare_ind_ctors")
    (h5 : f ≠ "lk_v2_ind_declare_rec") (h6 : f ≠ "lk_v2_ind_check_rec")
    (h7 : f ≠ "lk_env_update_clean_induct_block") (h8 : f ≠ "lk_v2_ind_destroy") :
    ∀ as bs xs m Q,
      f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live f as bs xs m Q
        (fun _ _ _ _ => False) = Γc f as bs xs m Q (fun _ _ _ _ => False) := by
  intro as bs xs m Q; unfold f0e_swEnv
  rw [dite_eq_right (fun hc => h1 hc.1), dite_eq_right (fun hc => h6 hc.1),
    dite_eq_right (fun hc => by rcases hc.1 with h | h | h | h | h <;> contradiction),
    dite_eq_right (fun hc => h8 hc.1)]

private theorem f0e_swEnv_callees {Γc : Env} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool envRaw outErr : BitVec 64} {declV : LkDecl} {Q_safe Q_live : Post [i32]}
    (hXFree : EnvXFree Γc) (hCal : V2IndObsHeaderCallees Γc) :
    V2IndObsHeaderCallees
      (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live) := by
  obtain ⟨hM, hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hCal
  have hPostM : v2ObsEnvPostMono (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe
      Q_live) := by
    intro f as bs xs m Q1 Q2 X hle h; unfold f0e_swEnv at h ⊢
    by_cases ha : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left ha] at h ⊢; rcases ha with ⟨rfl, rfl, rfl⟩
      exact ⟨h.1, h.2.1, h.2.2.1, fun hnot => h.2.2.2 fun h1 => hnot (hle (0#32, ()) ∅ h1)⟩
    · rw [dite_eq_right ha] at h ⊢
      by_cases hb : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32]
      · rw [dite_eq_left hb] at h ⊢; rcases hb with ⟨rfl, rfl, rfl⟩; exact hle _ _ h
      · rw [dite_eq_right hb] at h ⊢
        by_cases hc : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
            f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
            f = "lk_env_update_clean_induct_block") ∧ bs = [i32]
        · rw [dite_eq_left hc] at h ⊢; rcases hc with ⟨_, rfl⟩; exact hle _ _ h
        · rw [dite_eq_right hc] at h ⊢
          by_cases hd : f = "lk_v2_ind_destroy" ∧ bs = []
          · rw [dite_eq_left hd] at h ⊢; rcases hd with ⟨_, rfl⟩; exact hle _ _ h
          · rw [dite_eq_right hd] at h ⊢; exact hM f as bs xs m Q1 Q2 _ hle h
  have hConj : v2ObsEnvConj (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe
      Q_live) := by
    intro f as bs xs m Q1 Q2 X h1 h2; unfold f0e_swEnv at h1 h2 ⊢
    by_cases ha : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left ha] at h1 h2 ⊢; rcases ha with ⟨rfl, rfl, rfl⟩
      refine ⟨h1.1, h1.2.1, h1.2.2.1, fun hnot => ?_⟩
      by_cases hq1 : Q1 (0#32, ()) ∅
      · exact h2.2.2.2 fun hq2 => hnot ⟨hq1, hq2⟩
      · exact h1.2.2.2 hq1
    · rw [dite_eq_right ha] at h1 h2 ⊢
      by_cases hb : f = "lk_v2_ind_check_rec" ∧ as = [i64] ∧ bs = [i32]
      · rw [dite_eq_left hb] at h1 h2 ⊢; rcases hb with ⟨rfl, rfl, rfl⟩; exact ⟨h1, h2⟩
      · rw [dite_eq_right hb] at h1 h2 ⊢
        by_cases hc : (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
            f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
            f = "lk_env_update_clean_induct_block") ∧ bs = [i32]
        · rw [dite_eq_left hc] at h1 h2 ⊢; rcases hc with ⟨_, rfl⟩; exact ⟨h1, h2⟩
        · rw [dite_eq_right hc] at h1 h2 ⊢
          by_cases hd : f = "lk_v2_ind_destroy" ∧ bs = []
          · rw [dite_eq_left hd] at h1 h2 ⊢; rcases hd with ⟨_, rfl⟩; exact ⟨h1, h2⟩
          · rw [dite_eq_right hd] at h1 h2 ⊢; exact hC h1 h2
  have hL : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      Γc.Has f S →
      (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live).Has f S :=
    by
      intro f as bs S a1 a2 a3 a4 a5 a6 a7 a8 hG xs m Q X hs
      have h0 : f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live
          f as bs xs m Q X = f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live
          f as bs xs m Q (fun _ _ _ _ => False) := rfl
      rw [h0, f0e_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8]
      exact hXFree _ _ _ _ _ _ _ _ (hG xs m Q X hs)
  have hLd : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs},
      decide (f ≠ "lk_v2_ind_check_type" ∧ f ≠ "lk_v2_ind_check_flags_and_elim" ∧
        f ≠ "lk_v2_ind_check_ctors" ∧ f ≠ "lk_v2_ind_declare_ind_ctors" ∧
        f ≠ "lk_v2_ind_declare_rec" ∧ f ≠ "lk_v2_ind_check_rec" ∧
        f ≠ "lk_env_update_clean_induct_block" ∧ f ≠ "lk_v2_ind_destroy") = true →
      Γc.Has f S →
      (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live).Has f S :=
    fun hd =>
      let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := of_decide_eq_true hd
      hL a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨hPostM, hConj,
    hLd rfl h1, hLd rfl h2, hLd rfl h3, hLd rfl h4, hLd rfl h5, hLd rfl h6, hLd rfl h7,
    hLd rfl h8, hLd rfl h9, hLd rfl h10, hLd rfl h11, hLd rfl h12, hLd rfl h13, hLd rfl h14,
    hLd rfl h15⟩

private theorem f0e_sw_stage2_in {Γc : Env} {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {st rt pool envRaw outErr : BitVec 64} {declV : LkDecl} {Q_safe Q_live : Post [i32]} :
    v2AdStage2 (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live)
      st rt envRaw outErr (fun r m' => r.1 = 0#32 ∨ Q_safe r m') 0#32 ∅ := by
  let Γs := f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live
  have hStep : ∀ (f : Sym) (k : BitVec 32 → Mem 64 → Prop),
      (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
       f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec") →
      k 0#32 ∅ → v2Call1 Γs f [i64] i32 (st, ()) k ∅ := fun f k hf hk => by
    refine ⟨fun r m' => k r.1 m', ?_, fun _ _ h => h⟩
    dsimp only [Γs, f0e_swEnv]
    rw [dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_left ⟨by rcases hf with h | h | h | h <;> simp [h], rfl⟩]
    exact hk
  unfold v2AdStage2; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inl rfl) ?_
  unfold v2AdStage3; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inl rfl)) ?_
  unfold v2AdStage4; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inr (Or.inl rfl))) ?_
  unfold v2AdStage5; rw [ite_eq_left rfl]; refine hStep _ _ (Or.inr (Or.inr (Or.inr rfl))) ?_
  unfold v2AdStage6; rw [ite_eq_left rfl]
  let mA : Mem 64 := (scalarToBytes i64 0#64).At (st + 8#64)
  let mB : Mem 64 := (scalarToBytes i64 0#64).At (st + 256#64)
  have hDisjAB : mA.inter mB = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨ha, hb⟩; dsimp only [mA, mB] at ha hb
    rw [mem_At_iff, scalarToBytes_length] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, heq⟩ := hb; change i < 8 at hi; change j < 8 at hj
    have hSub := congrArg (fun x => (x - (st + 8#64)).toNat) heq
    have hL : ((st + 8#64 + BitVec.ofNat 64 i) - (st + 8#64)).toNat = i := by
      have : st + 8#64 + BitVec.ofNat 64 i - (st + 8#64) = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hR : ((st + 256#64 + BitVec.ofNat 64 j) - (st + 8#64)).toNat = 248 + j := by
      have : st + 256#64 + BitVec.ofNat 64 j - (st + 8#64) = BitVec.ofNat 64 (248 + j) := by
        have h1 : 248#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (248 + j) :=
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
        bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hDisjBA : mB.inter mA = ∅ := by
    simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hb, ha⟩; have hi : p ∈ mA.inter mB := ExtHashMap.mem_inter_iff.mpr ⟨ha, hb⟩
    rw [hDisjAB] at hi; exact absurd hi (by simp)
  have hUcomm : mB.union mA = mA.union mB := by
    rw [ExtHashMap.union_eq, ExtHashMap.union_eq]
    apply ExtHashMap.ext_getElem?; intro p
    rw [ExtHashMap.getElem?_union, ExtHashMap.getElem?_union]
    cases ha : mA[p]? with
    | none => rw [Option.or_none, Option.none_or]
    | some a =>
      have hnb : p ∉ mB := fun hpb => by
        have hi : p ∈ mA.inter mB :=
          ExtHashMap.mem_inter_iff.mpr ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [ha]), hpb⟩
        rw [hDisjAB] at hi; exact absurd hi (by simp)
      rw [ExtHashMap.getElem?_eq_none hnb, Option.none_or, Option.or_none]
  refine ⟨fun r m' => v2AdFin Γs st rt envRaw outErr
      (fun r m' => r.1 = 0#32 ∨ Q_safe r m') r.1 m', ?_, fun _ _ h => h⟩
  dsimp only [Γs, f0e_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_left ⟨rfl, rfl, rfl⟩]
  unfold v2AdFin; rw [ite_eq_left rfl]
  refine ⟨0#64, Eq mB, sep_iff.mpr ⟨mA, mB, rfl, hDisjAB, rfl, rfl⟩,
    ⟨0#64, Eq mA, sep_iff.mpr ⟨mB, mA, hUcomm, hDisjBA, rfl, rfl⟩, ?_⟩⟩
  refine ⟨fun r m' => v2Call0 Γs "lk_v2_ind_destroy" [i64, i32] (st, 0#32, ())
      (v2AdRetErr outErr 0#32 (fun r m' => r.1 = 0#32 ∨ Q_safe r m')) m', ?_, fun _ _ h => h⟩
  dsimp only [Γs, f0e_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_left ⟨by simp, rfl⟩]
  refine ⟨fun _ m' => v2AdRetErr outErr 0#32 (fun r m' => r.1 = 0#32 ∨ Q_safe r m') m', ?_,
    fun _ _ h => h⟩
  dsimp only [Γs, f0e_swEnv]
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_right (by intro hc; rcases hc.1 with h | h | h | h | h <;> cases h),
    dite_eq_left ⟨rfl, rfl⟩]
  unfold v2AdRetErr
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_right hoe, ite_eq_left hoe]
    exact ⟨0#32, emp, by rw [sep_emp]; rfl, fun _ _ => Or.inl rfl⟩
  · have h0 : outErr = 0#64 := Classical.not_not.mp hoe
    rw [ite_eq_left h0, ite_eq_right hoe]; exact Or.inl rfl

private theorem f0e_sw_stage2_out_false {Γc : Env} {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {st rt pool envRaw outErr : BitVec 64} {declV : LkDecl}
    {Q_safe Q_live : Post [i32]} :
    ¬ v2AdStage2 (f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live)
      st rt envRaw outErr (fun r m' => (r.1 = 0#32 ∨ Q_safe r m') ∧ (r.1 = 0#32 → False))
      0#32 ∅ := by
  let Γs := f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live
  intro h
  have hStep : ∀ {f : Sym} {k : BitVec 32 → Mem 64 → Prop} {mx : Mem 64},
      (f = "lk_v2_ind_check_flags_and_elim" ∨ f = "lk_v2_ind_check_ctors" ∨
       f = "lk_v2_ind_declare_ind_ctors" ∨ f = "lk_v2_ind_declare_rec" ∨
       f = "lk_env_update_clean_induct_block") →
      v2Call1 Γs f [i64] i32 (st, ()) k mx → k 0#32 ∅ := by
    intro f k mx hf ⟨Q0, hQ0, hk0⟩
    dsimp only [Γs, f0e_swEnv] at hQ0
    rw [dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_right (fun hc => by rcases hf with rfl | rfl | rfl | rfl | rfl <;> cases hc.1),
      dite_eq_left ⟨hf, rfl⟩] at hQ0
    exact hk0 (0#32, ()) ∅ hQ0
  unfold v2AdStage2 at h; rw [ite_eq_left rfl] at h
  have h3 := hStep (Or.inl rfl) h; unfold v2AdStage3 at h3; rw [ite_eq_left rfl] at h3
  have h4 := hStep (Or.inr (Or.inl rfl)) h3; unfold v2AdStage4 at h4; rw [ite_eq_left rfl] at h4
  have h5 := hStep (Or.inr (Or.inr (Or.inl rfl))) h4
  unfold v2AdStage5 at h5; rw [ite_eq_left rfl] at h5
  have h6 := hStep (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h5
  unfold v2AdStage6 at h6; rw [ite_eq_left rfl] at h6
  obtain ⟨Q6, hQ6, hk6⟩ := h6; dsimp only [Γs, f0e_swEnv] at hQ6
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ6
  have hf := hk6 (0#32, ()) _ hQ6
  dsimp only at hf; unfold v2AdFin at hf; rw [ite_eq_left rfl] at hf
  obtain ⟨_, _, _, _, _, _, Qcl, hQcl, hkcl⟩ := hf; dsimp only [Γs, f0e_swEnv] at hQcl
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_left ⟨by simp, rfl⟩] at hQcl
  obtain ⟨Qd, hQd, hkd⟩ := hkcl (0#32, ()) ∅ hQcl; dsimp only [Γs, f0e_swEnv] at hQd
  rw [dite_eq_right (by intro hc; cases hc.1), dite_eq_right (by intro hc; cases hc.1),
    dite_eq_right (by intro hc; rcases hc.1 with h | h | h | h | h <;> cases h),
    dite_eq_left ⟨rfl, rfl⟩] at hQd
  have hr := hkd () _ hQd; dsimp only at hr; unfold v2AdRetErr at hr
  by_cases hoe : outErr ≠ 0#64
  · rw [ite_eq_left hoe] at hr
    obtain ⟨old, R, hm0, hk⟩ := hr; obtain ⟨mO, mR, _, hd0, hmO, hmR⟩ := sep_iff.mp hm0
    let mN : Mem 64 := (Int.toBytes 4 ((toBits i32 (0#32 : BitVec 32)).setWidth 32).toInt).At outErr
    have hDisj : mN.inter mR = ∅ := by
      simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
        ExtHashMap.mem_inter_iff]
      intro p ⟨hn, hrm⟩
      have ho : p ∈ mO := by
        unfold cell at hmO; rw [hmO.symm, mem_At_iff, Int.toBytes_length]; dsimp only [mN] at hn
        rwa [mem_At_iff, Int.toBytes_length] at hn
      have hi : p ∈ mO.inter mR := ExtHashMap.mem_inter_iff.mpr ⟨ho, hrm⟩
      rw [hd0] at hi; exact absurd hi (by simp)
    exact (hk (mN.union mR) (sep_iff.mpr ⟨mN, mR, rfl, hDisj, rfl, hmR⟩)).2 rfl
  · rw [ite_eq_right hoe] at hr; exact hr.2 rfl

private theorem f0e_header_map {Γ1 Γ2 : Env}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {Q1 Q2 : Post [i32]} {m : Mem 64}
    (hHdr : ∀ f as bs xs mx Qx Xx,
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      Γ1 f as bs xs mx Qx Xx → Γ2 f as bs xs mx Qx Xx)
    (hRet : ∀ rc mx, rc ≠ 0#32 → Q1 (rc, ()) mx → Q2 (rc, ()) mx)
    (hPipe : ∀ st mx, v2AdPipeline Γ1 st rt envRaw outErr Q1 mx →
      v2AdPipeline Γ2 st rt envRaw outErr Q2 mx)
    (hPre : v2AdAddInductiveSpec Γ1 (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q1
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γ2 (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q2
      (fun _ _ _ _ => False) := by
  have hRE : ∀ {rc mx}, rc ≠ 0#32 → v2AdRetErr outErr rc Q1 mx → v2AdRetErr outErr rc Q2 mx := by
    intro rc mx hne hr; unfold v2AdRetErr at hr ⊢
    by_cases hoe : outErr ≠ 0#64
    · rw [ite_eq_left hoe] at hr ⊢
      obtain ⟨old, R, hm, hk⟩ := hr; exact ⟨old, R, hm, fun m' hm' => hRet rc m' hne (hk m' hm')⟩
    · rw [ite_eq_right hoe] at hr ⊢; exact hRet rc mx hne hr
  have hC1 : ∀ {f : Sym} {as : List Ty} {b : Ty} {xs mx} {k1 k2 : Val b → Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      v2Call1 Γ1 f as b xs k1 mx → (∀ r m', k1 r m' → k2 r m') → v2Call1 Γ2 f as b xs k2 mx :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 ⟨Q0, hQ0, hk0⟩ hi =>
      ⟨Q0, hHdr _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 hQ0, fun r m' hq => hi r.1 m' (hk0 r m' hq)⟩
  have hC0 : ∀ {f : Sym} {as : List Ty} {xs mx} {k1 k2 : Mem 64 → Prop},
      f ≠ "lk_v2_ind_check_type" → f ≠ "lk_v2_ind_check_flags_and_elim" →
      f ≠ "lk_v2_ind_check_ctors" → f ≠ "lk_v2_ind_declare_ind_ctors" →
      f ≠ "lk_v2_ind_declare_rec" → f ≠ "lk_v2_ind_check_rec" →
      f ≠ "lk_env_update_clean_induct_block" → f ≠ "lk_v2_ind_destroy" →
      v2Call0 Γ1 f as xs k1 mx → (∀ m', k1 m' → k2 m') → v2Call0 Γ2 f as xs k2 mx :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 ⟨Q0, hQ0, hk0⟩ hi =>
      ⟨Q0, hHdr _ _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 hQ0, fun r m' hq => hi m' (hk0 r m' hq)⟩
  have hW64 : ∀ {a v mx} {k1 k2 : Mem 64 → Prop},
      v2Wr64 a v k1 mx → (∀ m', k1 m' → k2 m') → v2Wr64 a v k2 mx :=
    fun ⟨o, R, hm, hk⟩ hi => ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  have hW32 : ∀ {a v mx} {k1 k2 : Mem 64 → Prop},
      v2Wr32 a v k1 mx → (∀ m', k1 m' → k2 m') → v2Wr32 a v k2 mx :=
    fun ⟨o, R, hm, hk⟩ hi => ⟨o, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  have hR64 : ∀ {a mx} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi v hk⟩
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  refine v2Obs_if_mono hPre (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun hne h => hRE hne h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h fun _ _ h => hC1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ _ h =>
    v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hR64 h fun _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  refine hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) h fun st _ h => v2Obs_if_mono h (fun _ h => hRE (by decide) h) fun _ h => ?_
  unfold v2AdInitFields at h ⊢
  refine hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hR64 h fun _ h =>
    hW64 h fun _ h => hR64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h fun _ _ h => hW64 h fun _ h => hC1 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h fun _ _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW32 h fun _ h => hW32 h fun _ h =>
    hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h => hW32 h fun _ h =>
    hW32 h fun _ h => ?_
  unfold v2AdInitTail at h ⊢
  refine hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hR64 h fun _ h => hW64 h fun _ h =>
    hW64 h fun _ h => hW64 h fun _ h => hW64 h fun _ h => hW32 h fun _ h => hW32 h fun _ h =>
    hC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) h fun _ h => hC1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h fun _ _ h => v2Obs_if_mono h
        (fun _ h => hC0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) h fun _ h => hC0 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) h fun _ h => hRE (by decide) h)
        (fun _ h => hPipe st _ h)

private theorem f0e_pipeline_mono {Γc : Env} {st rt envRaw outErr : BitVec 64}
    {Q1 Q2 : Post [i32]} {m43 : Mem 64}
    (hM : ∀ r m4, Q1 r m4 → Q2 r m4)
    (hP : v2AdPipeline Γc st rt envRaw outErr Q1 m43) :
    v2AdPipeline Γc st rt envRaw outErr Q2 m43 := by
  have hFin : ∀ rc mx, v2AdFin Γc st rt envRaw outErr Q1 rc mx →
      v2AdFin Γc st rt envRaw outErr Q2 rc mx := fun rc mx hf => by
    unfold v2AdFin at hf ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hf ⊢
      exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Call_mono h2 fun _ _ h3 =>
          let ⟨Qd, hQd, hkd⟩ := h3
          ⟨Qd, hQd, fun r8 m8 hq => by
            have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
            by_cases hoe : outErr ≠ 0#64
            · rw [ite_eq_left hoe] at hr ⊢
              obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hM _ _ (hk m' hm')⟩
            · rw [ite_eq_right hoe] at hr ⊢; exact hM _ _ hr⟩
    · rw [ite_eq_right h0] at hf ⊢
      let ⟨Qd, hQd, hkd⟩ := hf
      exact ⟨Qd, hQd, fun r8 m8 hq => by
        have hr := hkd r8 m8 hq; dsimp only at hr ⊢; unfold v2AdRetErr at hr ⊢
        by_cases hoe : outErr ≠ 0#64
        · rw [ite_eq_left hoe] at hr ⊢
          obtain ⟨o, R, hm, hk⟩ := hr; exact ⟨o, R, hm, fun m' hm' => hM _ _ (hk m' hm')⟩
        · rw [ite_eq_right hoe] at hr ⊢; exact hM _ _ hr⟩
  have h6 : ∀ rc mx, v2AdStage6 Γc st rt envRaw outErr Q1 rc mx →
      v2AdStage6 Γc st rt envRaw outErr Q2 rc mx := fun rc mx hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => hFin _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact hFin _ _ hs
  have h5 : ∀ rc mx, v2AdStage5 Γc st rt envRaw outErr Q1 rc mx →
      v2AdStage5 Γc st rt envRaw outErr Q2 rc mx := fun rc mx hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h6 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h6 _ _ hs
  have h4 : ∀ rc mx, v2AdStage4 Γc st rt envRaw outErr Q1 rc mx →
      v2AdStage4 Γc st rt envRaw outErr Q2 rc mx := fun rc mx hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h5 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h5 _ _ hs
  have h3 : ∀ rc mx, v2AdStage3 Γc st rt envRaw outErr Q1 rc mx →
      v2AdStage3 Γc st rt envRaw outErr Q2 rc mx := fun rc mx hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h4 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h4 _ _ hs
  have h2 : ∀ rc mx, v2AdStage2 Γc st rt envRaw outErr Q1 rc mx →
      v2AdStage2 Γc st rt envRaw outErr Q2 rc mx := fun rc mx hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h3 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h3 _ _ hs
  exact v2Call1_mono hP fun _ _ hs => h2 _ _ hs

public section

/-- **Full `0`-TC-Hyp, `0`-`hPreInd`, `0`-`hRep` 6-Stage Compiled Inductive Extraction + Live
`SfEnvLiveCore` (`v2IndFull0Tc_ad_add_inductive_extract`):**
eliminates BOTH `hS1` AND `hS3` (all Stage-1 & Stage-3 TC wrappers discharged directly from
compiled C0 `lkSfTcEngineSccMod`), PLUS `hPreInd` AND `hRep`, delivering:
1. Full 3-regime `v2IndExtractOutcome.{10}` + decl-name match + Stage-1–3 check witnesses, AND
2. Live heap-backed `∃ H4 F4, (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4` on real compiled
   `sfV2IndCanonΓ`! -/
theorem v2IndFull0Tc_ad_add_inductive_extract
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
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl} {m : Mem 64} {X : XPost}
    (S : GEnvIndState boundedHierarchy8 budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env) (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hDeclMeta :
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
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
        declV = .inductDecl lps' params.length [lkIt'] false →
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
    (hS1Ready0 : ∀ stRaw H0 ext0 ed0 td0 R_c R_e R_t,
      (cell64 tcCtx stRaw ⋆ R_c) m →
      LkLiveHeapInv rt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
      sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
      (ed0.mem (H0, ext0) envRaw ⋆ R_e) m →
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ R_t) m →
      (∀ lps' np' lkIt', declV = .inductDecl lps' np' [lkIt'] false →
        v2IndTcEngS1CacheReady budSub env lkenv lps' envRaw ed0 H0 td0) ∧
      ∃ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat)
    (hEntry : V2IndObsWireEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro
      "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m4 => r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
          (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
            vd.uvars = lps'.length ∧
            ∀ it ∈ tys', ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
          (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
            let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
            declV = .inductDecl lps' params.length [lkIt'] false ∧
            vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                 , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
            v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
              okInd ∧
            TrExprS env lkenv lps' .empty lkIt'.type
              (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
            v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
              lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
            v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices
              resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB lkIt'.hasLargeElim) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) X := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hMono := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hXFree : EnvXFree Γc := by
    unfold Γc sfV2IndCanonPreEnv sfV2IndPreEnv; exact foldFnEnv_xFree _ _ _ _
  have hHdr := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hNgenKf := v2ObsWire_ngenInit_kf_of_canon deps api hL2Sub ro hL1Le hB128
  let Q_safe : Post [i32] := fun (rc, ()) m4 =>
    ∃ (H_s : LkHeapMap) (ext_s : AllocMap) (ed_s : LkDecodeEnvData) (R_s : Bag)
      (F_s : Mem 64 → Prop),
      sfSafeEnvInv (H_s, ext_s) envRaw ed_s ∧
      v2HeapInv H_s (bagAdd ed_s.bag R_s) ∧
      (LkTwoZoneExtInv rt H_s LkPersistMap.empty ext_s ⋆ ed_s.mem (H_s, ext_s) envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr rc) ⋆ F_s) m4
  let Q_live : Post [i32] := fun r m4 => Q_safe r m4 ∧ (r.1 = 0#32 →
    ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
      v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
        (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
      (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
        vd.uvars = lps'.length ∧
        ∀ it ∈ tys', ∃ vit ∈ vd.types,
          vit.name = lkNameToVName it.name ∧
          ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
      (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
        let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
        declV = .inductDecl lps' params.length [lkIt'] false ∧
        vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
             , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
          okInd ∧
        TrExprS env lkenv lps' .empty lkIt'.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
        v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
          lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
        v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices
          resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB lkIt'.hasLargeElim) ∧
      ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
        (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
  have hSafeSpec : lkSfV2AdAddInductiveSpec rt pool
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_safe (fun _ _ _ _ => False) := by
    obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
      hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, _, _,
      hDecl0, hDeclR0, hInv0, hSp0, hFr0, hm0, _, _⟩ := hEntry.1
    refine ⟨rfl, rfl, stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, declV, R0, F,
      hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hDecl0, hDeclR0, hInv0,
      hSp0, hFr0, hm0, fun rc H' ext' ed' td' m' _ _ hEnv' _ _ _ hInv' ⟨mF', hmF', _, _, hm'⟩ => ?_⟩
    have hInvE : v2HeapInv H' (bagAdd ed'.bag (bagAdd td'.bag R0)) :=
      (show bagAdd ed'.bag (bagAdd td'.bag R0) = bagAdd td'.bag (bagAdd ed'.bag R0) from by
        funext q; simp only [bagAdd]; omega) ▸ hInv'
    have hm4 : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ ed'.mem (H', ext') envRaw ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr rc) ⋆
        (td'.mem (H', ext') stRaw rt pool envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ F)) m' := by
      have h0 := sep_mono_r (fun _ hx => hx ▸ hmF') (by fperm hm' :
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆
          td'.mem (H', ext') stRaw rt pool envRaw ⋆ ed'.mem (H', ext') envRaw) ⋆ Eq mF') m')
      fperm h0
    exact ⟨H', ext', ed', bagAdd td'.bag R0, _, hEnv', hInvE, hm4⟩
  have hExp0 := lcp_expose_adAddIndSpec deps api hL2Sub ro hL1Le hB128 hSafeSpec
  have hExp1 := f0_header_lift_s1Ready hHdr hEntry.1 hS1Ready0 hExp0
  let Γs := f0e_swEnv Γc budSub env lkenv rt pool envRaw outErr declV Q_safe Q_live
  let Q_in : Post [i32] := fun r m' => r.1 = 0#32 ∨ Q_safe r m'
  have hPreSw : v2AdAddInductiveSpec Γs (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_in
      (fun _ _ _ _ => False) := by
    refine f0e_header_map (fun f as bs xs mx Qx Xx a1 a2 a3 a4 a5 a6 a7 a8 h => ?_)
      (fun _ _ _ hq => Or.inr hq) (fun st m43 ⟨Q0, hQ0, hk0⟩ => ?_) hExp1
    · dsimp only [f0_s1HdrEnv, lcp_exposeEnv] at h
      rw [dite_eq_right (fun hc => a1 hc.1), dite_eq_right (fun hc => a6 hc.1),
        dite_eq_right (fun hc => a7 hc.1), dite_eq_right (fun hc => a8 hc.1)] at h
      have h0 : Γs f as bs xs mx Qx Xx = Γs f as bs xs mx Qx (fun _ _ _ _ => False) := rfl
      rw [h0]; dsimp only [Γs]; rw [f0e_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8]
      by_cases hro : lcp_roFn f = true
      · rw [ite_eq_left hro] at h
        exact hXFree _ _ _ _ _ _ _ _ (hMono _ _ _ _ _ _ _ _ (fun _ _ hx => hx.2) h)
      · rw [ite_eq_right hro] at h
        have hnc : lcp_envCellFn f = false := by unfold lcp_envCellFn; simp [a1, a3, a4, a5]
        rw [dite_eq_right (fun hc => by simp [hnc] at hc)] at h; exact hXFree _ _ _ _ _ _ _ _ h
    · dsimp only [f0_s1HdrEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
      have hDropS2 : ∀ {rc mx},
          v2AdStage2 (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw declV)
            st rt envRaw outErr Q_safe rc mx →
          v2AdStage2 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
        have hNe : ∀ {f : Sym} {as bs : List Ty} {xs mx Qx Xx},
            f ≠ "lk_v2_ind_check_type" →
            f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw declV
              f as bs xs mx Qx Xx →
            lcp_exposeEnv Γc rt pool f as bs xs mx Qx Xx := fun hne h => by
          dsimp only [f0_s1HdrEnv] at h; rwa [dite_eq_right (fun hc => hne hc.1)] at h
        have hFin : ∀ rc mx,
            v2AdFin (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw declV)
              st rt envRaw outErr Q_safe rc mx →
            v2AdFin (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
          intro rc mx hf; unfold v2AdFin at hf ⊢
          by_cases h0 : rc = 0#32
          · rw [ite_eq_left h0] at hf ⊢
            exact v2Rd64_mono hf fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
              let ⟨Qa, hQa, hka⟩ := h2
              ⟨Qa, hNe (by decide) hQa, fun r m' hq =>
                let ⟨Qb, hQb, hkb⟩ := hka r m' hq; ⟨Qb, hNe (by decide) hQb, hkb⟩⟩
          · rw [ite_eq_right h0] at hf ⊢
            let ⟨Qb, hQb, hkb⟩ := hf; exact ⟨Qb, hNe (by decide) hQb, hkb⟩
        have h6 : ∀ rc mx,
            v2AdStage6 (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw
              declV) st rt envRaw outErr Q_safe rc mx →
            v2AdStage6 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
          intro rc mx hs; unfold v2AdStage6 at hs ⊢
          by_cases h0 : rc = 0#32
          · rw [ite_eq_left h0] at hs ⊢
            let ⟨Qa, hQa, hka⟩ := hs
            exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => hFin r.1 m' (hka r m' hq)⟩
          · rw [ite_eq_right h0] at hs ⊢; exact hFin rc mx hs
        have h5 : ∀ rc mx,
            v2AdStage5 (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw
              declV) st rt envRaw outErr Q_safe rc mx →
            v2AdStage5 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
          intro rc mx hs; unfold v2AdStage5 at hs ⊢
          by_cases h0 : rc = 0#32
          · rw [ite_eq_left h0] at hs ⊢
            let ⟨Qa, hQa, hka⟩ := hs
            exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h6 r.1 m' (hka r m' hq)⟩
          · rw [ite_eq_right h0] at hs ⊢; exact h6 rc mx hs
        have h4 : ∀ rc mx,
            v2AdStage4 (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw
              declV) st rt envRaw outErr Q_safe rc mx →
            v2AdStage4 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
          intro rc mx hs; unfold v2AdStage4 at hs ⊢
          by_cases h0 : rc = 0#32
          · rw [ite_eq_left h0] at hs ⊢
            let ⟨Qa, hQa, hka⟩ := hs
            exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h5 r.1 m' (hka r m' hq)⟩
          · rw [ite_eq_right h0] at hs ⊢; exact h5 rc mx hs
        have h3 : ∀ rc mx,
            v2AdStage3 (f0_s1HdrEnv (lcp_exposeEnv Γc rt pool) budSub env lkenv rt pool envRaw
              declV) st rt envRaw outErr Q_safe rc mx →
            v2AdStage3 (lcp_exposeEnv Γc rt pool) st rt envRaw outErr Q_safe rc mx := by
          intro rc mx hs; unfold v2AdStage3 at hs ⊢
          by_cases h0 : rc = 0#32
          · rw [ite_eq_left h0] at hs ⊢
            let ⟨Qa, hQa, hka⟩ := hs
            exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h4 r.1 m' (hka r m' hq)⟩
          · rw [ite_eq_right h0] at hs ⊢; exact h4 rc mx hs
        intro rc mx hs; unfold v2AdStage2 at hs ⊢
        by_cases h0 : rc = 0#32
        · rw [ite_eq_left h0] at hs ⊢
          let ⟨Qa, hQa, hka⟩ := hs
          exact ⟨Qa, hNe (by decide) hQa, fun r m' hq => h3 r.1 m' (hka r m' hq)⟩
        · rw [ite_eq_right h0] at hs ⊢; exact h3 rc mx hs
      refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr Q_in r.1 m', ?_, fun _ _ h => h⟩
      dsimp only [Γs, f0e_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨hQ0.1, hQ0.2.1, ⟨Q0, hQ0.2.2, fun r m' hq => hDropS2 (hk0 r m' hq)⟩,
        fun hnot => absurd f0e_sw_stage2_in hnot⟩
  have hNgenSw : Γs.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec := by
    intro xs mx Qx Xx h
    have h0 : Γs "lk_ngen_init_kernel_fresh" [i64, i64] [i32] xs mx Qx Xx =
        Γs "lk_ngen_init_kernel_fresh" [i64, i64] [i32] xs mx Qx (fun _ _ _ _ => False) := rfl
    rw [h0]; dsimp only [Γs]
    rw [f0e_swEnv_hdr_eq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    exact hXFree _ _ _ _ _ _ _ _ (hNgenKf xs mx Qx Xx h)
  have hOutSw := v2IndSem_header_walk_np_decl (PRes := False) (f0e_swEnv_callees hXFree hHdr)
    hNgenSw hEntry (fun st lps lkIt m43 ⟨np, hDecl, hNpLe, hNpLd⟩ hNd hSt0 hPipeSw => by
      obtain ⟨Q0, hQ0, _⟩ := hPipeSw
      dsimp only [Γs, f0e_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
      have hPipeLive := f0e_pipeline_full0Tc deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        hMonoSemAt S htr hFresh hEnv hDeclMeta (fun m4 hq => hq) hDecl hNpLe hNpLd
        hQ0.1 hNd hSt0 (hQ0.2.1 lps np lkIt hDecl) hQ0.2.2.1
      refine ⟨fun r m' => v2AdStage2 Γs st rt envRaw outErr
          (fun r m' => Q_in r m' ∧ (r.1 = 0#32 → False)) r.1 m', ?_, fun _ _ h => h⟩
      dsimp only [Γs, f0e_swEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨hQ0.1, hQ0.2.1, hQ0.2.2.1, fun _ => hPipeLive⟩) hPreSw
  have hFinal : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q_live
      (fun _ _ _ _ => False) := by
    refine f0e_header_map (fun f as bs xs mx Qx Xx a1 a2 a3 a4 a5 a6 a7 a8 h => by
        change Γs f as bs xs mx Qx Xx at h
        have h0 : Γs f as bs xs mx Qx Xx = Γs f as bs xs mx Qx (fun _ _ _ _ => False) := rfl
        rw [h0] at h; dsimp only [Γs] at h
        rw [f0e_swEnv_hdr_eq a1 a2 a3 a4 a5 a6 a7 a8] at h
        exact hXFree _ _ _ _ _ _ _ _ h)
      (fun rc mx hne ⟨hin, _⟩ => ⟨hin.resolve_left hne, fun h0 => absurd h0 hne⟩)
      (fun st m43 ⟨Q0, hQ0, hk0⟩ => by
        dsimp only [Γs, f0e_swEnv] at hQ0; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQ0
        exact hQ0.2.2.2 fun hq0 => f0e_sw_stage2_out_false (hk0 (0#32, ()) ∅ hq0)) hOutSw
  have hFinalDrop : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m4 => r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
          (∀ lps' np' tys' isU', declV = .inductDecl lps' np' tys' isU' →
            vd.uvars = lps'.length ∧
            ∀ it ∈ tys', ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name) ∧
          (∃ lps' lkIt' params indices resLvl vCtors isRecB isImpredB hasProjsB isNotZeroB,
            let vIt : VInductType := ⟨lkNameToVName lkIt'.name, indices, vCtors⟩
            declV = .inductDecl lps' params.length [lkIt'] false ∧
            vd = { uvars := lps'.length, params := params, types := [vIt], level := resLvl
                 , largeElim := lkIt'.hasLargeElim, isK := lkIt'.isK } ∧
            v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices resLvl
              okInd ∧
            TrExprS env lkenv lps' .empty lkIt'.type
              (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
            v2Stage2CheckOk lkIt' indices resLvl isRecB isImpredB lkIt'.isK hasProjsB
              lkIt'.hasEta lkIt'.hasLargeElim isNotZeroB ∧
            v2Stage3CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt' params indices
              resLvl vCtors okInd isRecB isImpredB lkIt'.isK hasProjsB lkIt'.hasLargeElim) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4) (fun _ _ _ _ => False) :=
    f0e_header_map (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun _ _ _ hq => hq.2)
      (fun _ _ hP => f0e_pipeline_mono (fun _ _ h => h.2) hP) hFinal
  exact sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X hFinalDrop

end

#assert_std3 v2IndFull0Tc_ad_add_inductive_extract

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcExtract
