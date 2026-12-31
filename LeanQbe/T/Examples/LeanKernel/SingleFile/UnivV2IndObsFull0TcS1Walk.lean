/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Bridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Tail
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseStages
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngS1Loop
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
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 11: Lightweight Pure-Data Stage-1 Walk
  (`SingleFile/UnivV2IndObsFull0TcS1Walk`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Proves **`f0_s1_pureParChain_of_canon`**, a lightweight pure-data Stage-1 walk run in parallel
with `v2IndTcEng_stage1_check_type_discharged` via `hConj` that tracks:
1. Exact reverse-cons parameter `lctx` linked-list correspondence (`f0LiveParChainExact`),
2. Exact parameter fvar names (`parFids[k] = .num lkKernelFreshName n < ngIdx.toNat`) and
   clean/bounded parameter domain expressions (`lkExprLC ∧ tcNoLitProjMData ∧ v2ObsExprNoLet ∧
   v2Sort6Bound`), AND
3. Rotation-compatible `v2IndTcEngNgenOk` on `td` through Step 7
   (`UnivV2IndObsFull0TcS1Check.f0_s1_tcCheck_ngenOk_of_engine`) and Steps 8–10
   (`v2ObsWire_whnfEasy_ngPfx_of_canon` & `v2ObsWire_ensureSortEasy_ngPfx_of_canon`)!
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
    throwError "SingleFile.UnivV2IndObsFull0TcS1Walk leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Walk

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone Core.FullCert
open Core.ProofsCoreAlgLevel (lkLevelIsNeverZeroSpec)
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.EngineWpState
open Spec Spec.Model
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcDefEqStructWpBase (lc_of_open_fvar)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundL1 (sfTcReachL1Fns)
open UnivTcCicRuntimeWp (lkUnivRtCoreEnv lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs)
open UnivMpzBoundLeEnv (sfMpzBoundLe_lift_asm)
open UnivV2Layer1bGlue (sfMpzBoundLeCompiledEnv_reachL1_le_sfCanonΓL1)
open UnivTcFullCicBase (LkExprLevelsBound lkExprLC lkExprLC_of_live_data_zero)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop (sfV2IndL1L2Base_le_preEnv)
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage1Loop
open UnivV2IndObsCalleesCloseSafe UnivV2IndObsCalleesCloseStages
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 (v2Obs_mkLocalForExact_of_canon)
open UnivV2IndObsStage13SemProps (v2Obs_okInd1)
open UnivV2IndObsWireBase UnivV2IndObsWireTcVer
open UnivV2IndObsTcEngCore
open UnivV2IndObsTcEngStage1 (v2IndTcEngS1CacheReady)
open UnivV2IndObsTcEngS1Loop (v2IndTcEng_s1_leOn_trans)
open UnivV2TcTriadCloseInv (tcBound8Expr)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData tc_bound8Expr_noLitProjMData)
open UnivV2Tc4Part2Meta (v2Sort6Bound v2Sort6Bound_of_tcBound8 v2Sort6Bound_instPure)
open UnivV2IndObsFull0TcPlan
open UnivTcDefEqDeltaWpBase (liveLevelsIn_mono_on)
open UnivV2IndObsFull0TcPosHasOcc (v2IndFull0Tc_noLit_instFvar v2IndFull0Tc_noLet_instFvar)
open UnivV2IndObsFull0TcS1Bridge
open UnivV2IndObsFull0TcS1Tail
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

private theorem sw_loop_mkLoc_step {Γc : Env}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm ngIdx lh ln cur i : BitVec 64}
    {te isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {Rrest0 : Bag} {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hMkLoc : Γc.Has "lk_v2_ind_mk_local_for" UnivV2IndObsFieldBridgeC1.v2ObsMkLocalForExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hngLt : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hCurL : LiveExprIn H cur (.forallE un domE bdE bi))
    (hCurR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag Rrest0))) cur)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m) :
    let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
      cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
      cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
      cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
      cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
      v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun pfv m3 =>
      ∃ lh1 ln1 ngIdx1 H1 lctxN1,
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))))) H H1 ∧
        v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
          (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx1 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m3 ∧
        (pfv ≠ 0#64 → ngIdx1 = ngIdx + 1#64 ∧
          LiveExprIn H1 pfv (.fvar (.num lkKernelFreshName ngIdx.toNat)) ∧
          lctxN1 = lh1 :: lctxN ∧
          v2ObsLctxFvarTy H1 lctxN1 (.num lkKernelFreshName ngIdx.toNat) domE ∧
          v2ObsLctxFreshAt lkKernelFreshName ngIdx1 H1 lctxN1 ∧
          v2ObsLctxNoDup H1 lctxN1)) m := by
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)
  obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩ := hPre
  have hmMk : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      (td.mem (H, ext) stRaw rt pool envRaw ⋆ ed.mem (H, ext) envRaw ⋆
       cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆
       cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0
  exact v2Obs_call1_of_has hMkLoc ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext,
    bagAdd td.bag (bagAdd ed.bag Rrest0),
    lctxN, lkKernelFreshName, un, domE, bdE, bi, _, hLctx0, hst192, hngLt, hLctxC0, hPfx,
    hFr, hNdL, hCurL, hCurR,
    (by funext q; simp only [bagAdd]; omega :
      bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd td.bag (bagAdd ed.bag Rrest0))) =
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) ▸ hInv0,
    fun q c hq mx hmx => hFr0 q c hq mx (by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem; fperm hmx), hmMk,
    fun pfv lh1 ln1 ngIdx1 H1 lctxN1 m3 hLe01 _ hLc1 hFr1 hNd1 hInv1 _ hFvNe hm3 =>
      let Fch : Mem 64 → Prop :=
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        cell64 (st + 184#64) pool ⋆ sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 216#64) 0#64 ⋆
        array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest
      have hSp1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
          (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te (Flp ngIdx1)) :=
        v2Obs_extSplit_dom_eq hSp0 (fun q mx hmx h0 =>
          v2Obs_cell64_dom_eq (st + 168#64) lh lh1
            (F := cell64 (st + 176#64) ln1 ⋆ cell64 (st + 200#64) ngIdx1 ⋆ Fch) mx
            (by dsimp only [Flp, Fch] at hmx ⊢
                unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem at hmx
                rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                  BitVec.add_assoc st 192#64 8#64,
                  show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                  show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                  show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmx; fperm hmx)
            fun mA hmA =>
            v2Obs_cell64_dom_eq (st + 176#64) ln ln1
              (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 200#64) ngIdx1 ⋆ Fch) mA
              (by fperm hmA) fun mB hmB =>
              v2Obs_cell64_dom_eq (st + 200#64) ngIdx ngIdx1
                (F := cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ Fch) mB
                (by fperm hmB) fun mC hmC => h0 mC (by
                  dsimp only [Fch, Frest] at hmC ⊢
                  unfold v2IndTcOuterMem v2IndPosExtraMem sfLocalCtxMem sfNameGenMem
                  rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                    BitVec.add_assoc st 192#64 8#64,
                    show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                    show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                    show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC))
      ⟨lh1, ln1, ngIdx1, H1, lctxN1,
        hLe01.anti (fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega),
        ⟨hrt0, hCtx0, hLctx0,
         sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv0
           (lkDecodePreservesOn_of_heapLeOn (hLe01.anti fun _ => heapReach_mono_roots
             fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h))
           hInv1.1.1,
         sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc0
           (lkDecodePreservesOn_of_heapLeOn (hLe01.anti fun _ => heapReach_mono_roots
             fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) (fun _ _ _ h => h)),
         v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv0 hAr0 hInv1.1.1
           (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
             simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega),
         hNg0, hLc1,
         (by funext q; simp only [bagAdd]; omega :
           bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
             (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0)))) =
           bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr lh1)
             (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd td.bag (bagAdd ed.bag Rrest0))))) ▸ hInv1,
         hSp1,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
           hSp1 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by
           have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H1))
             (by dsimp only [Flp]; unfold v2IndTcOuterMem v2IndPosExtraMem; fperm hm3 :
               (td.mem (H, ext) stRaw rt pool envRaw ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te (Flp ngIdx1))) m3)
           have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H1))
             (by fperm h1 :
               (ed.mem (H, ext) envRaw ⋆
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
                 td.mem (H1, ext) stRaw rt pool envRaw ⋆
                 v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te (Flp ngIdx1))) m3)
           unfold v2IndTcSliceMem; fperm h2⟩,
        fun hne => let ⟨a, b, c, _, d, _⟩ := hFvNe hne; ⟨a, b, c, d, hFr1, hNd1⟩⟩⟩

private theorem sw_loop_param_arr_set {rt pool st envRaw stRaw lparams nparams indType indName
    origTy ctors nctors ngPfx lvls rnm ngIdx1 lh1 ln1 cur i pfv : BitVec 64}
    {te isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxN1 : List (BitVec 64)}
    {H1 : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {F : Mem 64 → Prop} {m3 : Mem 64} {P : Mem 64 → Prop}
    (hiPar : i.toNat < par.length) (hi1Nat : (i + 1#64).toNat = i.toNat + 1)
    (hPre1 : v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
      (bagAdd (v2BagOfOptPtr pfv) (bagAdd (v2BagOfOptPtr ngPfx)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest))))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx1 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m3)
    (hCont : ∀ m5, v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te H1 ext ed td lctxN1
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix (i + 1#64).toNat (par.set i.toNat pfv))
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx1 0#64 (par.set i.toNat pfv) ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 (i + 1#64)
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m5 →
      P m5) :
    v2Wr64 (st + 272#64 + i * 8#64) pfv (v2Wr64 (st + 208#64) (i + 1#64) P) m3 := by
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  obtain ⟨Rarr, hArr1, hArr2⟩ := v2Obs_array64_split_idx par (st + 272#64) i.toNat hiPar pfv
  have hOffEq : st + 272#64 + i * 8#64 = st + 272#64 + BitVec.ofNat 64 (i.toNat * 8) := rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, a12⟩ := hPre1
  refine ⟨par[i.toNat]'hiPar, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at a12
      rw [hArr1, ← hOffEq] at a12; fperm a12, fun m4 hm4 => ?_⟩
  refine ⟨i, _, by unfold v2CtExtraMem at hm4; fperm hm4, fun m5 hm5 => hCont m5 ?_⟩
  let par1 := par.set i.toNat pfv; let i1 := i + 1#64
  let Fpar : Mem 64 → Prop :=
    cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfLocalCtxMem (st + 168#64) lh1 ln1 pool ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
    cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
    sfNameGenMem (st + 192#64) ngPfx ngIdx1 ⋆ cell64 (st + 216#64) 0#64 ⋆ Rarr ⋆
    array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆
    cell64 (st + 96#64) lvls ⋆ cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
    cell (t := i32) (st + 136#64) isNz0 ⋆ Frest
  have hSp5 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh1 ln1 te
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx1 0#64 par1 ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i1 Frest))) :=
    v2Obs_extSplit_dom_eq a10 fun q mx hmx h0 =>
      v2Obs_cell64_dom_eq (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) pfv
        (F := cell64 (st + 208#64) i1 ⋆ Fpar) mx
        (by dsimp only [par1, Fpar] at hmx ⊢
            unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx
            rw [hArr2, ← hOffEq] at hmx; fperm hmx) fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 208#64) i i1
          (F := cell64 (st + 272#64 + i * 8#64) (par[i.toNat]'hiPar) ⋆ Fpar) mA
          (by fperm hmA) fun mB hmB => h0 mB (by
            dsimp only [Fpar] at hmB ⊢
            unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
            rw [hArr1, ← hOffEq]; fperm hmB)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8,
    (by dsimp only [par1, i1]; rw [hi1Nat]; funext q; simp only [bagAdd]
        rw [v2_bagOfArrPrefix_set_append hiPar]; simp only [bagAdd]; omega :
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfArrPrefix i1.toNat par1) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) =
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr pfv)
        (bagAdd (v2BagOfOptPtr ngPfx) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) rest))))))))) ▸ a9,
    hSp5, fun q c hq mx hmx => v2ExtFramed_of_split (H := H1) (rt := rt) (pool := pool)
      hSp5 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
    by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
       rw [hArr2, ← hOffEq]; fperm hm5⟩

private theorem sw_loop_save_sh {Γc : Env}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm ngIdx lh ln cur i : BitVec 64}
    {te isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxN : List (BitVec 64)}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {parFids : List LkName} {parDomEs : List LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {P : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hExact : f0LiveParChainExact H lh lctxN parFids.reverse parDomEs.reverse)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m)
    (hCont : ∀ ms,
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H (H.incAtN lh 1) →
      LiveLctxChainMemSafe (H.incAtN lh 1) lctxN lh →
      f0LiveParChainExact (H.incAtN lh 1) lh lctxN parFids.reverse parDomEs.reverse →
      v2IndTcPre st rt pool envRaw stRaw lh ln te (H.incAtN lh 1) ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
             cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
             cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
             cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
          ms → P lh ln ms) :
    v2Rd64 (st + 168#64) (fun sh1 => v2Rd64 (st + 176#64) (fun sn1 =>
      v2Call0 Γc "lk_inc" [i64] (sh1, ()) (P sh1 sn1))) m := by
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  have hPre_ := hPre
  obtain ⟨_, _, _, _, _, _, _, hLctxC0, hInv0, _, _, hm0⟩ := hPre_
  have hmSp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt pool envRaw ⋆
       ed.mem (H, ext) envRaw ⋆ cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
       cell (t := i32) (st + 164#64) te ⋆ cell64 (st + 184#64) pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
         (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
           (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
            cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
            cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
            cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
            cell (t := i32) (st + 160#64) isRec0 ⋆
            v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
      m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm0
    rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
      show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
      show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm0; fperm hm0
  refine ⟨lh, _, by fperm hmSp, ⟨ln, _, by fperm hmSp, ?_⟩⟩
  dsimp only
  have hLhObj : LkLiveObjAtH H lh := by
    cases hLctxC0 with
    | nil => exact Or.inr (Or.inl (by decide))
    | cons _ hc _ _ =>
      rcases hc.2.2 with ⟨o, ho, _⟩ | ⟨_, hp, _⟩; exact Or.inr (Or.inr ⟨o, ho⟩); cases hp
  have hLhReach : lh = 0#64 ∨ isTaggedScalar lh = true ∨
      HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rown))))) lh := by
    cases hLctxC0 with
    | nil => exact Or.inr (Or.inl (by decide))
    | cons _ hc _ _ =>
      exact Or.inr (Or.inr (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
        omega)))
  refine ⟨_, hInc (lh, ()) m _ _ (v2HeapInv_inc hInv0 hLhObj hLhReach hm0
    fun ms hLe0s hInvS hms => ?_), fun _ _ h => h⟩
  have hLe0sOn : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown)))))) H (H.incAtN lh 1) :=
    hLe0s.anti fun _ _ => trivial
  have hLhNe : lh ≠ 0#64 := by cases hLctxC0 with | nil => decide | cons _ hc _ _ => exact hc.1
  have hInvS' : v2HeapInv (H.incAtN lh 1) (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh) Rown))))) :=
    (by funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hLhNe, bagSingle]
        split <;> omega :
      bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
        (bagAdd (v2BagOfOptPtr lh) Rown)))) =
      rcAdd1 (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) Rown)))) lh) ▸ hInvS
  have hPreS := v2Obs_tcPre_of_heapStep_s1 hPre (hLe0sOn.anti fun _ => heapReach_mono_roots
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hInvS' hms
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rown))))) lh :=
    pl_lctx_lh_reach hLctxC0 fun q hq => by simp only [bagAdd]; omega
  exact hCont ms hLe0sOn hPreS.2.2.2.2.2.2.2.1 (sw_parChain_mono hLe0sOn hLhR hExact) hPreS

private theorem sw_loop_idx_step
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm ngIdx lh ln cur i nidx sh1 sn1 : BitVec 64}
    {hs hs1 te isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {par ta seen0 added0 idx0 min0 lctxN lctxNSav : List (BitVec 64)}
    {H Hs : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {rest : Bag} {lps parFids : List LkName} {parDomEs : List LkExpr} {lkIt : LkInductiveType}
    {un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo} {k : Nat}
    {F : Mem 64 → Prop} {ms : Mem 64}
    (hGet : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_ctor_get" lkCtorGetSpec)
    (hInst1 : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_expr_instantiate1" v2ExprInst1Spec)
    (hDec : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has "lk_dec" lkDecExtCoreSpec)
    (hMkLoc : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_v2_ind_mk_local_for" UnivV2IndObsFieldBridgeC1.v2ObsMkLocalForExactSpec)
    (hst192 : st + 192#64 ≠ 0#64) (hngB : ngIdx.toNat + (16 - nidx.toNat) ≤ 0xFFFFFFFF)
    (hCurNe : cur ≠ 0#64) (hCurL : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiS : v2ObsIsPiSort (.forallE un domE bdE bi) = true)
    (hPfx : LiveNameIn H ngPfx lkKernelFreshName)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hIndNmR : HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hLctxC0 : LiveLctxChainMemSafe H lctxN lh)
    (hFr : v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN) (hNdL : v2ObsLctxNoDup H lctxN)
    (hParF : ∀ j (hj : j < parFids.length) (hjl : j < par.length),
      LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hj)))
    (hFidsL : parFids.length = i.toNat)
    (hParRng : ∀ j (hj : j < parFids.length),
      ∃ n, parFids[j]'hj = .num lkKernelFreshName n ∧ n < ngIdx.toNat)
    (hTdNgOk : ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat)
    (hhs1 : hs1 ≠ 0#32)
    (hLe0s : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
      (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        else bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H Hs)
    (hSavS : LiveLctxChainMemSafe Hs lctxNSav sh1)
    (hExS : f0LiveParChainExact Hs sh1 lctxNSav parFids.reverse parDomEs.reverse)
    (hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext ed td lctxN
      (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
        (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
          (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
        (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) ms)
    (hRec : ∀ (lh1 ln1 ngIdx1 cur' : BitVec 64) (te' : BitVec 32) (lctxN1 : List (BitVec 64))
      (H5 : LkHeapMap) (ext4 : AllocMap) (td4 : LkDecodeTcStateData) (m10 : Mem 64),
      nidx.toNat < 16 → ngIdx1.toNat = ngIdx.toNat + 1 → cur' ≠ 0#64 →
      LiveExprIn H5 cur'
        (bdE.instantiatePure 0 [.fvar (.num lkKernelFreshName ngIdx.toNat)] false) →
      LiveNameIn H5 ngPfx lkKernelFreshName → LiveNameIn H5 indName lkIt.name →
      HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName →
      LiveLevelsIn H5 lvls (lps.map LkLevel.param) →
      v2ObsLctxFreshAt lkKernelFreshName ngIdx1 H5 lctxN1 → v2ObsLctxNoDup H5 lctxN1 →
      (∀ j (hj : j < parFids.length) (hjl : j < par.length),
        LiveExprIn H5 (par[j]'hjl) (.fvar (parFids[j]'hj))) →
      (∀ j (hj : j < parFids.length),
        ∃ n, parFids[j]'hj = .num lkKernelFreshName n ∧ n < ngIdx1.toNat) →
      LiveLctxChainMemSafe H5 lctxNSav sh1 →
      f0LiveParChainExact H5 sh1 lctxNSav parFids.reverse parDomEs.reverse →
      (∃ tdPfxNm, LiveNameIn H5 td4.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td4.ngIdx.toNat) →
      v2IndTcPre st rt pool envRaw stRaw lh1 ln1 te' H5 ext4 ed td4 lctxN1
        (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr sh1)
          (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx1 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
             cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
             cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
             cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m10 →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1))
        k cur' i (nidx + 1#64) sh1 sn1 hs1 m10) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q : Post [i32] := fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1
    (if ¬ (nidx.ult 16#64 = true) then
      v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 13#32 ms
     else v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ()) (fun lfv m4 =>
      if lfv = 0#64 then v2IndCheckTypeTail Γc st rt Q cur i nidx sh1 sn1 hs1 15#32 m4
      else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m5 =>
        v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, lfv, ()) (fun inst m6 =>
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, lfv, ()) (fun _ m7 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ m8 =>
              if inst = 0#64 then v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 15#32 m8
              else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
                v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
                  if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' =>
                    v2IndCheckTypeTail Γc st rt Q 0#64 i nidx sh1 sn1 hs1 te') m10
                  else v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                    k cur' i (nidx + 1#64) sh1 sn1 hs1 m10) m9) m8) m7) m6) m5) m4) ms) := by
  let Q : Post [i32] := fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
    (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Rbase := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown
  by_cases hni16 : ¬ (nidx.ult 16#64 = true)
  · rw [ite_eq_left hni16]
    exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
      (by simpa only [ite_eq_left hhs1] using hPreS)
  · rw [ite_eq_right hni16]
    have hniLt : nidx.toNat < 16 := by
      have h := Classical.not_not.mp hni16; simpa [BitVec.ult, decide_eq_true_eq] using h
    have hPreS_ := hPreS; obtain ⟨_, _, _, _, _, _, _, _, b9, _, _, _⟩ := hPreS_
    let RrestS := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1)
      (bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) rest))))
    have hCurS : LiveExprIn Hs cur (.forallE un domE bdE bi) :=
      liveExprIn_mono_on hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle, ↓reduceIte]
        omega)) hCurL
    have hPfxS : LiveNameIn Hs ngPfx lkKernelFreshName :=
      liveNameIn_mono_on hLe0s (heapClosed_reach H _) (TwoZoneReach.root (by
        have hne := v2_pos_liveName_ne_zero hPfx
        split <;>
        · simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)) hPfx
    have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur) Rbase))))) lh :=
      pl_lctx_lh_reach hLctxC0 fun q hq => by simp only [bagAdd]; omega
    have hFrS := v2ObsLctxFreshAt_mono hLe0s b9.1.1 hLctxC0 hLhR0 (Nat.le_refl _) hFr
    have hNdS := v2ObsLctxNoDup_mono hLe0s b9.1.1 hLctxC0 hLhR0 hNdL
    have hPreSR := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr ngPfx) RrestS)
      (fun q => by simp only [RrestS, bagAdd]; omega) hPreS
    refine v2Call1_mono (sw_loop_mkLoc_step hMkLoc hst192 (by omega) hPfxS hFrS hNdS hCurS
        (TwoZoneReach.root (by
          simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
            ↓reduceIte]; omega)) hPreSR)
      fun lfv m4 ⟨lh1, ln1, ngIdx1, H1, lctxN1, hLeS1, hPre1R, hFvNe⟩ => ?_
    have hPre1 := v2_pos_tcPre_rebag (R2 := bagAdd (v2BagOfOptPtr cur)
      (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr sh1) Rown)))
      (fun q => by simp only [RrestS, Rown, bagAdd]; omega) hPre1R
    by_cases hlfv0 : lfv = 0#64
    · rw [ite_eq_left hlfv0]; subst hlfv0
      exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec
        (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) (by
          have hB : bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr 0#64)
              (bagAdd (v2BagOfOptPtr sh1) Rown)) =
              bagAdd (v2BagOfOptPtr cur) (if hs1 ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown
                else Rown) := by
            funext q; rw [ite_eq_left hhs1]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
              bagEmpty]; omega
          exact hB ▸ hPre1)
    · rw [ite_eq_right hlfv0]
      obtain ⟨hNg1Eq, hFvL1, _, _, hFr1, hNd1⟩ := hFvNe hlfv0
      have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
        liveExprIn_mono_on hLeS1 (heapClosed_reach Hs _) (TwoZoneReach.root (by
          simp only [RrestS, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
            ↓reduceIte]; omega)) hCurS
      have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur)
            (bagAdd (v2BagOfOptPtr lfv) (bagAdd (v2BagOfOptPtr sh1) Rown))))))) lfv :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hlfv0, bagSingle, ↓reduceIte]
          omega)
      refine sw_open_whnf_pure (decFv := true) deps api hL2Sub ro hL1Le hB128
        hGet hInst1 hDec hCurNe hlfv0 hCurL1 hFvL1 hPiS hFvR1 hPre1
        (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1)
          (nidx := nidx) hDec (by decide : (15#32 : BitVec 32) ≠ 0#32)
          (fun _ h0 => absurd h0 (by decide)) (by
            have hB : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                bagAdd (v2BagOfOptPtr sh1) Rown else Rown) = bagAdd (v2BagOfOptPtr sh1) Rown := by
              funext q; rw [ite_eq_left hhs1]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
                bagEmpty]; omega
            rw [hB]; exact hP3))
        (fun te' H5 ext4 td4 m10 hteNe hP5 =>
          v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn1) (nidx := nidx) hDec hteNe
            (fun _ h0 => absurd h0 hteNe) (by
              have hB : bagAdd (v2BagOfOptPtr 0#64) (if hs1 ≠ 0#32 then
                  bagAdd (v2BagOfOptPtr sh1) Rown else Rown) =
                  bagAdd (v2BagOfOptPtr sh1) Rown := by
                funext q; rw [ite_eq_left hhs1]; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte,
                  bagEmpty]; omega
              rw [hB]; exact hP5))
        (fun cur' te' H5 ext4 td4 m10 hcur'Ne hLe15 hNgEq5 hLeNg15 hCur'L5 hPre10 => ?_)
      have hNg1Nat : ngIdx1.toNat = ngIdx.toNat + 1 := by
        rw [hNg1Eq, BitVec.toNat_add]; simp; omega
      have hWf5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
      have hLeS5 : LkHeapLeOn (HeapReach Hs (rcSupp (bagAdd (v2BagOfOptPtr sh1) Rown))) Hs H5 :=
        v2IndTcEng_s1_leOn_trans (hLeS1.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [RrestS, Rown, rcSupp, bagAdd] at hq ⊢; omega) hLe15
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      have hLe05Own : LkHeapLeOn (HeapReach H (rcSupp Rown)) H H5 :=
        v2IndTcEng_s1_leOn_trans (hLe0s.anti fun _ => heapReach_mono_roots fun q hq => by
          split <;> (simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)) hLeS5
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      have hLe05R : LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
        hLe05Own.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega
      have hLeNg05 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H5 :=
        v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans
          (hLe0s.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
          (hLeS1.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
          (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hLeNg15
          (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
      have hTdNg5 : ∃ tdPfxNm, LiveNameIn H5 td4.ngPfx tdPfxNm ∧
          v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td4.ngIdx.toNat := by
        obtain ⟨p0, hP0, hOk0⟩ := hTdNgOk
        exact ⟨p0, hNgEq5 ▸ liveNameIn_mono_on hLeNg05 (heapClosed_reach H _)
          (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hP0,
          pl_ngenOk_any_idx hOk0⟩
      have hShRS : sh1 ≠ 1#64 → HeapReach Hs (rcSupp (bagAdd (v2BagOfOptPtr sh1) Rown)) sh1 :=
        pl_lctx_lh_reach hSavS fun q hq => by simp only [bagAdd]; omega
      have hSav5 : LiveLctxChainMemSafe H5 lctxNSav sh1 := by
        cases hSavS with
        | nil => exact .nil
        | cons hnin hc hent htl =>
          exact liveLctxChainMemSafe_mono_on hLeS5 (heapClosed_reach Hs _) (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
            omega)) (.cons hnin hc hent htl)
      have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag
          (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr sh1) Rown)))) lh1 :=
        pl_lctx_lh_reach hPre1.2.2.2.2.2.2.2.1 fun q hq => by simp only [bagAdd]; omega
      exact hRec lh1 ln1 ngIdx1 cur' te' lctxN1 H5 ext4 td4 m10 hniLt hNg1Nat hcur'Ne hCur'L5
        (liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)) hPfx)
        (liveNameIn_mono_on hLe05R (heapClosed_reach H _) hIndNmR hIndNm)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05R
          (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
        (UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hLe05Own (heapClosed_reach H _)
          (TwoZoneReach.root (by
            simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
              ↓reduceIte]; omega)) hLvls)
        (v2ObsLctxFreshAt_mono hLe15 hWf5 hPre1.2.2.2.2.2.2.2.1 hLhR1 (Nat.le_refl _) hFr1)
        (v2ObsLctxNoDup_mono hLe15 hWf5 hPre1.2.2.2.2.2.2.2.1 hLhR1 hNd1)
        (fun j hj hjl => liveExprIn_mono_on hLe05Own (heapClosed_reach H _) (TwoZoneReach.root (by
          have hne := (v2Obs_liveExpr_ctor_s1 (hParF j hj hjl)).1
          have hp := sw_bagOfArrPrefix_pos i.toNat j par (by omega) hjl hne
          simp only [Rown, rcSupp, bagAdd]; omega)) (hParF j hj hjl))
        (fun j hj => let ⟨n, hn, hlt⟩ := hParRng j hj; ⟨n, hn, by omega⟩)
        hSav5 (sw_parChain_mono hLeS5 hShRS hExS) hTdNg5 hPre10

private theorem sw_loop_pure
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
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx
      lvls rnm : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 : BitVec 32}
    {ta seen0 added0 idx0 min0 : List (BitVec 64)} {ed : LkDecodeEnvData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop}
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
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16)
    (hRnmNe : rnm ≠ 0#64) (hLvlsNe : lvls ≠ 0#64) :
    ∀ (k : Nat) {ngIdx lh ln cur i nidx sh sn : BitVec 64} {hs te : BitVec 32}
      {par : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap} {td : LkDecodeTcStateData}
      {lctxN lctxNSav : List (BitVec 64)} {curE : LkExpr}
      {parFids : List LkName} {parDomEs : List LkExpr} {m : Mem 64},
      let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
        cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
        cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
        cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
        cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
        v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
        (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      let Rbase := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
      k ≥ (nparams.toNat - i.toNat) + (16 - nidx.toNat) + 1 →
      ngIdx.toNat + (nparams.toNat - i.toNat) + (16 - nidx.toNat) ≤ 0xFFFFFFFF →
      i.toNat ≤ nparams.toNat → nidx.toNat ≤ 16 → par.length = 16 →
      parFids.length = i.toNat → parDomEs.length = i.toNat → parFids.Nodup →
      (hs = 0#32 → lctxNSav = lctxN ∧ nidx = 0#64) →
      (hs ≠ 0#32 → i = nparams) →
      cur ≠ 0#64 → LiveExprIn H cur curE →
      v2ObsIsPiSort curE = true → lkExprLC curE → tcNoLitProjMData curE = true →
      v2ObsExprNoLet curE = true →
      v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) curE →
      LiveNameIn H ngPfx lkKernelFreshName →
      LiveNameIn H indName lkIt.name →
      HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName →
      LiveLevelsIn H lvls (lps.map LkLevel.param) →
      v2ObsLctxFreshAt lkKernelFreshName ngIdx H lctxN → v2ObsLctxNoDup H lctxN →
      (∀ j (hj : j < parFids.length) (hjl : j < par.length),
        LiveExprIn H (par[j]'hjl) (.fvar (parFids[j]'hj))) →
      (∀ j (hj : j < parFids.length),
        ∃ n, parFids[j]'hj = .num lkKernelFreshName n ∧ n < ngIdx.toNat) →
      (∀ j (hj : j < parDomEs.length),
        lkExprLC (parDomEs[j]'hj) ∧ tcNoLitProjMData (parDomEs[j]'hj) = true ∧
        v2ObsExprNoLet (parDomEs[j]'hj) = true ∧
        v2Sort6Bound lps (fun q => (List.replicate lps.length 1).getD q 0) (parDomEs[j]'hj)) →
      LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh) →
      f0LiveParChainExact H (if hs ≠ 0#32 then sh else lh) lctxNSav
        parFids.reverse parDomEs.reverse →
      (∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧
        v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td.ngIdx.toNat) →
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
        (bagAdd (v2BagOfOptPtr cur) Rbase)
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m →
      v2IndCheckTypeLoop (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
        (v2IndCheckTypeTail (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) st rt
          (fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1))
        k cur i nidx sh sn hs m := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  let Q : Post [i32] := fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Flp (ngV iV : BitVec 64) (parV : List (BitVec 64)) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngV 0#64 parV ta
      (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 iV Frest)
  have hMkLoc := v2Obs_mkLocalForExact_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; dsimp only; intro hk; omega
  | succ k ih =>
    intro ngIdx lh ln cur i nidx sh sn hs te par H ext td lctxN lctxNSav curE parFids parDomEs m
    dsimp only
    intro hk hngB hiLe hniLe hparL hFidsL hDomsL hFidsNd hHs0 hHsNe hCurNe hCurL hPiS hCurLc hNoL
      hNlL hS6L hPfx hIndNm hIndNmR hLvls hFr hNdL hParF hParRng hDomProps hSavLc hExact hTdNgOk
      hPre
    let Rown := bagAdd (v2BagOfArrPrefix i.toNat par) (bagAdd (v2BagOfOptPtr rnm)
      (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
    let Rbase := if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown
    have hPre_ := hPre
    obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩ := hPre_
    have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
    unfold v2IndCheckTypeLoop
    refine v2Call1_mono (v2Obs_obj_tag_liveExpr hTag hLh0 hCurL) fun tag m1 ⟨hm1, hTag7⟩ => ?_
    cases hm1
    by_cases ht7 : tag = 7#32
    · rw [ite_eq_left ht7]
      obtain ⟨un, domE, bdE, bi, rfl⟩ := hTag7.mp ht7
      have hDomLc : lkExprLC domE := by
        unfold lkExprLC at hCurLc ⊢; simp [LkExpr.structLooseBVarRange] at hCurLc; exact hCurLc.1
      have hBdBv : bdE.structLooseBVarRange ≤ 1 := by
        unfold lkExprLC at hCurLc; simp [LkExpr.structLooseBVarRange] at hCurLc; omega
      have hNo' := (Bool.and_eq_true _ _).mp hNoL
      have hNl' := (Bool.and_eq_true _ _).mp hNlL
      have hS6' : v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) domE ∧
          v2Sort6Bound lps (fun j => (List.replicate lps.length 1).getD j 0) bdE := hS6L
      refine ⟨nparams, _, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
                             fperm hm0, ?_⟩
      dsimp only
      by_cases hUlt : i.ult nparams = true
      · -- Case A: Parameter (`i < nparams`)
        rw [ite_eq_left hUlt]
        have hiLt : i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hUlt
        have hhs0 : hs = 0#32 := Classical.byContradiction fun hne => by
          have := congrArg BitVec.toNat (hHsNe hne); omega
        subst hhs0
        obtain ⟨hSavEq, hnidx0⟩ := hHs0 rfl; subst lctxNSav; subst nidx
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at Rbase hSavLc hExact hPre hInv0 hm0
        let Rrest0 := bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfArrPrefix i.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls) rest)))
        have hCurR0 : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))))) cur := TwoZoneReach.root (by
          simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
            ↓reduceIte]; omega)
        have hPreR0 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
            (bagAdd (v2BagOfOptPtr ngPfx) Rrest0) (Flp ngIdx i par) m :=
          v2_pos_tcPre_rebag (fun q => by simp only [Rrest0, bagAdd]; omega) hPre
        refine v2Call1_mono (sw_loop_mkLoc_step hMkLoc hst192 (by omega) hPfx hFr hNdL hCurL
            (TwoZoneReach.root (by
              simp only [Rrest0, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hCurNe, bagSingle,
                ↓reduceIte]; omega)) hPreR0)
          fun pfv m3 ⟨lh1, ln1, ngIdx1, H1, lctxN1, hLe01, hPre1, hFvNe⟩ => ?_
        by_cases hpfv0 : pfv = 0#64
        · rw [ite_eq_left hpfv0]; subst hpfv0
          exact v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64) hDec
            (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) (by
              have hB : bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0) =
                  bagAdd (v2BagOfOptPtr cur) (if (0#32 : BitVec 32) ≠ 0#32 then
                    bagAdd (v2BagOfOptPtr sh) Rown else Rown) := by
                funext q; simp only [Rrest0, Rown, bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
                  ↓reduceIte, bagEmpty]; omega
              exact hB ▸ hPre1)
        · rw [ite_eq_right hpfv0]
          obtain ⟨hNg1Eq, hFvL1, hLcN1Eq, hFvTy1, hFr1, hNd1⟩ := hFvNe hpfv0
          have hiPar : i.toNat < par.length := by omega
          let par1 := par.set i.toNat pfv; let i1 := i + 1#64
          have hi1Nat : i1.toNat = i.toNat + 1 := by
            dsimp only [i1]; rw [BitVec.toNat_add]; simp; omega
          let Rown1 := bagAdd (v2BagOfArrPrefix i1.toNat par1) (bagAdd (v2BagOfOptPtr rnm)
            (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          have a8 := hPre1.2.2.2.2.2.2.2.1
          refine sw_loop_param_arr_set hiPar hi1Nat hPre1 fun m5 hPre5 => ?_
          have hCurL1 : LiveExprIn H1 cur (.forallE un domE bdE bi) :=
            liveExprIn_mono_on hLe01 (heapClosed_reach H _) hCurR0 hCurL
          have hFvR1 : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh1) (bagAdd (v2BagOfOptPtr cur) Rown1))))) pfv :=
            TwoZoneReach.root (by
              have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
                rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
                simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle, ↓reduceIte]; omega
              simp only [Rown1, rcSupp, bagAdd]; omega)
          refine sw_open_whnf_pure (decFv := false) deps api hL2Sub ro hL1Le hB128
            hGet hInst1 hDec hCurNe hpfv0 hCurL1 hFvL1 hPiS hFvR1 hPre5
            (fun H3 m8 hP3 => v2Obs_checkTypeTail_err (Q := Q) (i := i1) (sn := sn) (nidx := 0#64)
              hDec (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide))
              (by have hB : bagAdd (v2BagOfOptPtr 0#64) (if (0#32 : BitVec 32) ≠ 0#32 then
                    bagAdd (v2BagOfOptPtr sh) Rown1 else Rown1) = Rown1 := by
                    funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
                      ↓reduceIte, bagEmpty]; omega
                  rw [hB]; exact hP3))
            (fun te' H5 ext4 td4 m10 hteNe hP5 =>
              v2Obs_checkTypeTail_err (Q := Q) (i := i) (sn := sn) (nidx := 0#64) hDec hteNe
                (fun _ h0 => absurd h0 hteNe) (by
                  have hB : bagAdd (v2BagOfOptPtr 0#64) (if (0#32 : BitVec 32) ≠ 0#32 then
                    bagAdd (v2BagOfOptPtr sh) Rown1 else Rown1) = Rown1 := by
                    funext q; simp only [bagAdd, v2BagOfOptPtr, ne_eq, not_true_eq_false,
                      ↓reduceIte, bagEmpty]; omega
                  rw [hB]; exact hP5))
            (fun cur' te' H5 ext4 td4 m10 hcur'Ne hLe15 hNgEq5 hLeNg15 hCur'L5 hPre10 => ?_)
          let fidNew := LkName.num lkKernelFreshName ngIdx.toNat
          have hNg1Nat : ngIdx1.toNat = ngIdx.toNat + 1 := by
            rw [hNg1Eq, BitVec.toNat_add]; simp; omega
          have hWf1 := hPre1.2.2.2.2.2.2.2.2.1.1.1
          have hWf5 := hPre10.2.2.2.2.2.2.2.2.1.1.1
          have hLhR0 : lh ≠ 1#64 → HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rrest0))))) lh :=
            pl_lctx_lh_reach hLctxC0 fun q hq => by simp only [bagAdd]; omega
          have hExact1 : f0LiveParChainExact H1 lh1 lctxN1 (fidNew :: parFids.reverse)
              (domE :: parDomEs.reverse) :=
            hLcN1Eq ▸ sw_parChain_push_exact hLe01 hWf1 hLctxC0 (hLcN1Eq ▸ a8) hLhR0 hFr
              (hLcN1Eq ▸ hFvTy1) rfl hExact
          have hLhR1 : lh1 ≠ 1#64 → HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh1)
              Rown1))) lh1 := pl_lctx_lh_reach a8 fun q hq => by simp only [bagAdd]; omega
          have hExact5 : f0LiveParChainExact H5 lh1 lctxN1 (parFids ++ [fidNew]).reverse
              (parDomEs ++ [domE]).reverse := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.reverse_append, List.reverse_singleton, List.singleton_append]
            exact sw_parChain_mono hLe15 hLhR1 hExact1
          have hLe05R :
              LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest))) H H5 :=
            v2IndTcEng_s1_leOn_trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rrest0, rcSupp, bagAdd] at hq ⊢; omega) hLe15
              (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
          have hLe05Own : LkHeapLeOn (HeapReach H (rcSupp Rown)) H H5 :=
            v2IndTcEng_s1_leOn_trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [Rrest0, Rown, rcSupp, bagAdd] at hq ⊢; omega) hLe15
              (fun _ => Nat.le_refl _) (fun q => by
                simp only [Rown, par1, hi1Nat, v2_bagOfArrPrefix_set_append hiPar, bagAdd]
                omega)
          have hLeNg05 : LkHeapLeOn (HeapReach H (rcSupp (bagSingle td.ngPfx))) H H5 :=
            v2IndTcEng_s1_leOn_trans (hLe01.anti fun _ => heapReach_mono_roots fun q hq => by
              simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
              hLeNg15 (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
          have hTdNg5 : ∃ tdPfxNm, LiveNameIn H5 td4.ngPfx tdPfxNm ∧
              v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td4.ngIdx.toNat := by
            obtain ⟨p0, hP0, hOk0⟩ := hTdNgOk
            exact ⟨p0, hNgEq5 ▸ liveNameIn_mono_on hLeNg05 (heapClosed_reach H _)
              (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hP0,
              pl_ngenOk_any_idx hOk0⟩
          have hParNd1 : (parFids ++ [fidNew]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hFidsNd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb hEq => ?_⟩
            rcases List.mem_singleton.mp hb with rfl; subst hEq
            obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ha
            obtain ⟨n, hn, hlt⟩ := hParRng j hj
            rw [hn] at hget; injection hget with _ hnn; omega
          refine ih (ngIdx := ngIdx1) (lh := lh1) (ln := ln1) (cur := cur') (i := i1) (nidx := 0#64)
            (sh := sh) (sn := sn) (hs := 0#32) (te := te') (par := par1) (H := H5) (ext := ext4)
            (td := td4) (lctxN := lctxN1) (lctxNSav := lctxN1)
            (curE := bdE.instantiatePure 0 [.fvar fidNew] false)
            (parFids := parFids ++ [fidNew]) (parDomEs := parDomEs ++ [domE]) (m := m10)
            (by rw [hi1Nat]; simp at hk ⊢; omega) (by rw [hi1Nat, hNg1Nat]; simp at hngB ⊢; omega)
            (by rw [hi1Nat]; omega) (by simp) (by simp [par1, hparL])
            (by simp [hFidsL, hi1Nat]) (by simp [hDomsL, hi1Nat]) hParNd1
            (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) hcur'Ne hCur'L5
            (v2Obs_isPiSort_instPure hPiS) (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
            (v2IndFull0Tc_noLit_instFvar fidNew bdE 0 hNo'.2)
            (v2IndFull0Tc_noLet_instFvar fidNew bdE 0 hNl'.2)
            (v2Sort6Bound_instPure [.fvar fidNew] false
              (fun _ hx => by simp at hx; subst hx; trivial) 0 hS6'.2)
            (liveNameIn_mono_on hLe05R (heapClosed_reach H _) (TwoZoneReach.root (by
              have hne := v2_pos_liveName_ne_zero hPfx
              simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
              omega)) hPfx)
            (liveNameIn_mono_on hLe05R (heapClosed_reach H _) hIndNmR hIndNm)
            (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05R
              (fun _ hq => TwoZoneReach.root hq) indName hIndNmR)
            (liveLevelsIn_mono_on hLe05Own (heapClosed_reach H _) (TwoZoneReach.root (by
              simp only [Rown, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hLvlsNe, bagSingle,
                ↓reduceIte]; omega)) hLvls)
            (v2ObsLctxFreshAt_mono hLe15 hWf5 a8 hLhR1 (Nat.le_refl _) hFr1)
            (v2ObsLctxNoDup_mono hLe15 hWf5 a8 hLhR1 hNd1)
            (fun j hj hjl => by
              by_cases hjOld : j < parFids.length
              · rw [List.getElem_append_left hjOld]; dsimp only [par1]
                rw [List.getElem_set_ne (by omega)]
                exact liveExprIn_mono_on hLe05Own (heapClosed_reach H _) (TwoZoneReach.root (by
                  have hne := (v2Obs_liveExpr_ctor_s1 (hParF j hjOld (by omega))).1
                  have hp := sw_bagOfArrPrefix_pos i.toNat j par (by omega) (by omega) hne
                  simp only [Rown, rcSupp, bagAdd]; omega)) (hParF j hjOld (by omega))
              · have hjEq : j = i.toNat := by simp at hj; omega
                subst hjEq; dsimp only [par1]; rw [List.getElem_set_self, List.getElem_append_right
                  (by omega)]
                simp only [show i.toNat - parFids.length = 0 by omega, List.getElem_cons_zero]
                exact liveExprIn_mono_on hLe15 (heapClosed_reach H1 _) (TwoZoneReach.root (by
                  have hpos : 0 < v2BagOfArrPrefix i1.toNat par1 pfv := by
                    rw [hi1Nat, v2_bagOfArrPrefix_set_append hiPar]
                    simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hpfv0, bagSingle, ↓reduceIte]
                    omega
                  simp only [rcSupp, bagAdd]; omega)) hFvL1)
            (fun j hj => by
              by_cases hjOld : j < parFids.length
              · rw [List.getElem_append_left hjOld]
                obtain ⟨n, hn, hlt⟩ := hParRng j hjOld; exact ⟨n, hn, by omega⟩
              · have hjEq : j = parFids.length := by simp at hj; omega
                subst hjEq; rw [List.getElem_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                exact ⟨ngIdx.toNat, rfl, by omega⟩)
            (fun j hj => by
              by_cases hjOld : j < parDomEs.length
              · rw [List.getElem_append_left hjOld]; exact hDomProps j hjOld
              · have hjEq : j = parDomEs.length := by simp at hj; omega
                subst hjEq; rw [List.getElem_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                exact ⟨hDomLc, hNo'.1, hNl'.1, hS6'.1⟩)
            (by rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
                exact hPre10.2.2.2.2.2.2.2.1)
            (by rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; exact hExact5) hTdNg5
            (by rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]; exact hPre10)
      · -- Case B: Index (`i = nparams`)
        rw [ite_eq_right hUlt]
        have hiEq : i = nparams := BitVec.eq_of_toNat_eq (by
          have : ¬ i.toNat < nparams.toNat := by simpa [BitVec.ult, decide_eq_true_eq] using hUlt
          omega)
        -- Helper after saving `(sh1, sn1)` on `hs = 0`:
        have hIdxStep := fun {sh1 sn1 : BitVec 64} {hs1 : BitVec 32} {Hs : LkHeapMap} {ms : Mem 64}
            (hhs1 : hs1 ≠ 0#32)
            (hLe0s : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag
              (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
                (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh1) Rown else Rown))))))) H Hs)
            (hSavS : LiveLctxChainMemSafe Hs lctxNSav sh1)
            (hExS : f0LiveParChainExact Hs sh1 lctxNSav parFids.reverse parDomEs.reverse)
            (hPreS : v2IndTcPre st rt pool envRaw stRaw lh ln te Hs ext ed td lctxN
              (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr sh1) Rown))
              (Flp ngIdx i par) ms) =>
          sw_loop_idx_step deps api hL2Sub ro hL1Le hB128 hGet hInst1 hDec hMkLoc hst192
            (by omega) hCurNe hCurL hPiS hPfx hIndNm hIndNmR hLvls hLvlsNe hLctxC0 hFr hNdL hParF
            hFidsL hParRng hTdNgOk hhs1 hLe0s hSavS hExS hPreS
            (fun lh1 ln1 ngIdx1 cur' te' lctxN1 H5 ext4 td4 m10 hniLt hNg1Nat hcur'Ne hCur'L5
              hPfx5 hIndNm5 hIndNmR5 hLvls5 hFr5 hNd5 hParF5 hParRng5 hSav5 hEx5 hTdNg5 hPre10 =>
              have hNi1Nat : (nidx + 1#64).toNat = nidx.toNat + 1 := by
                rw [BitVec.toNat_add]; simp; omega
              ih (ngIdx := ngIdx1) (lh := lh1) (ln := ln1) (cur := cur') (i := i)
                (nidx := nidx + 1#64) (sh := sh1) (sn := sn1) (hs := hs1) (te := te') (par := par)
                (H := H5) (ext := ext4) (td := td4) (lctxN := lctxN1) (lctxNSav := lctxNSav)
                (curE := bdE.instantiatePure 0 [.fvar (.num lkKernelFreshName ngIdx.toNat)] false)
                (parFids := parFids) (parDomEs := parDomEs) (m := m10)
                (by rw [hNi1Nat]; omega) (by rw [hNg1Nat, hNi1Nat]; omega) hiLe
                (by rw [hNi1Nat]; omega) hparL hFidsL hDomsL hFidsNd (fun h => absurd h hhs1)
                (fun _ => hiEq) hcur'Ne hCur'L5 (v2Obs_isPiSort_instPure hPiS)
                (Nat.le_zero.mp (lc_of_open_fvar (off := 0) hBdBv))
                (v2IndFull0Tc_noLit_instFvar _ bdE 0 hNo'.2)
                (v2IndFull0Tc_noLet_instFvar _ bdE 0 hNl'.2)
                (v2Sort6Bound_instPure [.fvar (.num lkKernelFreshName ngIdx.toNat)] false
                  (fun _ hx => by simp at hx; subst hx; trivial) 0 hS6'.2)
                hPfx5 hIndNm5 hIndNmR5 hLvls5 hFr5 hNd5 hParF5 hParRng5 hDomProps
                (by simpa only [ite_eq_left hhs1] using hSav5)
                (by simpa only [ite_eq_left hhs1] using hEx5) hTdNg5
                (by simpa only [ite_eq_left hhs1] using hPre10))
        by_cases hhs0 : hs = 0#32
        · rw [ite_eq_left hhs0]
          obtain ⟨hSavEq, _⟩ := hHs0 hhs0; subst lctxNSav
          have hNotHs : ¬ (hs ≠ 0#32) := fun h => h hhs0
          rw [ite_eq_right hNotHs] at hExact
          have hPre0 : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN
              (bagAdd (v2BagOfOptPtr cur) Rown) (Flp ngIdx i par) m := by
            rwa [ite_eq_right hNotHs] at hPre
          exact sw_loop_save_sh hInc hExact hPre0 fun ms hLe0sOn hLcS hExS hPreS =>
            hIdxStep (by decide : (1#32 : BitVec 32) ≠ 0#32)
              (by rw [ite_eq_right hNotHs]; exact hLe0sOn) hLcS hExS hPreS
        · rw [ite_eq_right hhs0]
          exact hIdxStep hhs0 (LkHeapLeOn.refl _ H)
            (by rwa [ite_eq_left hhs0] at hSavLc) (by rwa [ite_eq_left hhs0] at hExact)
            (by simpa only [Rbase, ite_eq_left hhs0] using hPre)
    · rw [ite_eq_right ht7]
      have hSort : ∃ u0, curE = .sort u0 := by
        cases curE with
        | sort u0 => exact ⟨u0, rfl⟩
        | forallE un d b bi => exact False.elim (ht7 (hTag7.mpr ⟨un, d, b, bi, rfl⟩))
        | _ => cases hPiS
      obtain ⟨u0, rfl⟩ := hSort
      exact sw_tail_pure deps api hL2Sub ro hL1Le hB128 hGet hInc hDec hNZ hMkConst hnpLe hparL
        hFidsL hDomsL hFidsNd hCurNe hCurL hIndNm hLvls hIndNmR hLvlsNe hRnmNe hParF hParRng
        hDomProps hSavLc hExact (fun h => (hHs0 h).1) hTdNgOk hPre

private theorem sw_canon_liftL1 {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has nm S := fun xs m Q X hs => by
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

private theorem sw_canon_has_level_is_never_zero
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB) :
    (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
  sw_canon_liftL1 deps api hL2Sub ro hL1Le hB128 (by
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

private theorem sw_canon_mkRecName
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (rt : BitVec 64)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (m : Mem 64) (H : LkHeapMap) (ext : AllocMap) (R : Bag)
    (indName : BitVec 64) (indNm : LkName) (F : Mem 64 → Prop)
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F) (hNm : LiveNameIn H indName indNm)
    (hNmR : HeapReach H (rcSupp R) indName)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      "lk_mk_rec_name" [i64, i64] i64 (rt, indName, ())
      (fun rnm m' => rnm ≠ 0#64 → ∃ H', H ⊆_heap H' ∧ v2HeapInv H' (rcAdd1 R rnm) ∧
        LiveNameIn H' rnm (LkName.str indNm "rec".toUTF8.toList) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') m := by
  obtain ⟨P, hP, hK⟩ := UnivV2IndObsCalleesCloseEnv.sfCanonΓL1_has_v2Obs_mkRecName ro
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup hInv hFr hNm hNmR hm
  have hX : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  exact ⟨P, sw_canon_liftL1 deps api hL2Sub ro hL1Le hB128
    (S := fun xs m0 Q _ => sfCanonΓL1 lkSfRtLiveMod ro "lk_mk_rec_name"
      [i64, i64] [i64] xs m0 Q (fun _ _ _ _ => False))
    (fun _ _ _ _ h => hX _ _ _ _ _ _ _ _ h) _ m P _ hP, hK⟩

private theorem sw_s1_after_tcCheck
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
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0
      rnm chk : BitVec 64} {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te8 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {H0 H2 H8 : LkHeapMap} {ext8 : AllocMap} {ed0 : LkDecodeEnvData} {td8 : LkDecodeTcStateData}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType} {F : Mem 64 → Prop} {m8 : Mem 64}
    (hNZ : (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro).Has
      "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hPiSort : v2ObsIsPiSort lkIt.type = true) (hB8 : tcBound8Expr lkIt.type = true)
    (hNoLet : v2ObsExprNoLet lkIt.type = true) (hOrigLc : lkExprLC lkIt.type)
    (hst192 : st + 192#64 ≠ 0#64) (hnpLe : nparams.toNat ≤ 16) (hparL : params0.length = 16)
    (hngB0 : ngIdx0.toNat + 2800000 ≤ 0xFFFFFFFF) (hrnm0 : rnm ≠ 0#64) (hchkZ : chk ≠ 0#64)
    (hLps0 : LiveLpsIn H0 lparams lps)
    (hLpsR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) lparams)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hIndNmR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) indName)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hOrigR0 : HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) origTy)
    (hPfx0 : LiveNameIn H0 ngPfx lkKernelFreshName)
    (hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))))
      H0 H2)
    (hLe28 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H2 H8)
    (hNgOk8 : ∃ tdPfxNm, LiveNameIn H8 td8.ngPfx tdPfxNm ∧
      v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td8.ngIdx.toNat)
    (hPre8 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H8 ext8 ed0 td8 []
      (bagAdd (v2BagOfOptPtr chk) (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 rnm isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m8) :
    let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
    let Q : Post [i32] := fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1
    v2Call Γc "lk_dec" [i64, i64] [i32] (rt, chk, ()) (fun _ =>
      v2Rd64 (st + 40#64) (fun lparams0 =>
        v2Call1 Γc "lk_level_lparams_to_levels" [i64, i64] i64 (rt, lparams0, ()) (fun lvls m9 =>
          if lvls = 0#64 then Q (15#32, ()) m9
          else v2Wr64 (st + 96#64) lvls (v2Rd64 (st + 72#64) (fun origTy0 =>
            v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, origTy0, ()) (fun cur0 m10 =>
              if cur0 = 0#64 then v2Rd32 (st + 164#64) (fun te => Q (te, ())) m10
              else ∃ k, v2IndCheckTypeLoop Γc st rt (v2IndCheckTypeTail Γc st rt Q)
                k cur0 0#64 0#64 0#64 0#64 0#32 m10))) m9))) m8 := by
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hLpsToLvls := hEL.2.2.1; have hTag := hRt.2.2.2.1; have hGet := hRt.2.2.2.2.1
  have hInst1 := hEL.2.2.2.2.2.2.2.2.2.2.2.1; have hInc := hRt.2.2.2.2.2.1
  have hDec := hRt.2.2.2.2.2.2.1; have hMkConst := hEL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have hInv8D : v2HeapInv H8 (rcAdd1 (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk) := by
    have hB : rcAdd1 (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) chk =
        bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr chk)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
      funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hchkZ, bagSingle]
      split <;> omega
    exact hB ▸ hPre8.2.2.2.2.2.2.2.2.1
  refine ⟨_, hDec (rt, chk, ()) m8 _ _ (v2HeapInv_dec hPre8.2.2.2.2.2.2.2.2.2.2.1
    hInv8D hPre8.2.2.2.2.2.2.2.2.2.2.2 fun _ H9 m9 hLe89 _ hInv9 hm9 => ?_), fun _ _ h => h⟩
  have hPre9 := v2Obs_tcPre_of_heapStep_s1 hPre8 (hLe89.anti fun _ => heapReach_mono_roots
    fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv9 hm9
  have hLe09 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H0 H9 :=
    v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans hLe02 hLe28 (fun _ => Nat.le_refl _)
      (fun q => by simp only [bagAdd]; omega)) hLe89 (fun _ => Nat.le_refl _)
      (fun q => by simp only [bagAdd]; omega)
  have hm9' := hPre9.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨lparams, _, by
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm9'
      fperm hm9', ?_⟩; dsimp only
  have hLps9 := liveLpsIn_mono_on hLe09 (heapClosed_reach H0 _) (heapReach_mono_roots
    (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR0) hLps0
  have hLpsR9 : HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
      (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) lparams :=
    heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
      (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe09 (fun _ hq => TwoZoneReach.root hq)
        lparams (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          hLpsR0))
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun lvls m10 => ∃ H10,
      LkHeapLeOn (HeapReach H9 (rcSupp (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))))) H9 H10 ∧
      v2HeapInv H10 (if lvls = 0#64 then
        bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))
        else rcAdd1 (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls) ∧
      (lvls ≠ 0#64 → LiveLevelsIn H10 lvls (lps.map LkLevel.param)) ∧
      (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext8 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 ed0 td8 (Fst 0#64 rnm)) m10)
    hLpsToLvls ⟨H9, ext8, _, lps, _, hInv9, hPre9.2.2.2.2.2.2.2.2.2.2.1, hLps9, hLpsR9, hm9',
      fun lv H10 m10 hSub hInv10 hLvL hm10 => ⟨H10, hSub, hInv10, hLvL, sep_mono_r (fun mx hmx => by
        unfold v2IndTcSliceMem at hmx ⊢
        exact sep_mono (fun my hmy => sep_mono_r (fun _ =>
          v2_pos_tc_mem_mono (HA := H9) (HB := H10)) hmy)
          (sep_mono_r (fun _ => v2_pos_env_mem_mono (HA := H9) (HB := H10)) hmx)) hm10⟩⟩)
    fun lvls m10 ⟨H10, hLe910, hInv10, hLvlsL, hm10⟩ => ?_
  by_cases hlv0 : lvls = 0#64
  · rw [ite_eq_left hlv0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hlv0]
    have hInv10' : v2HeapInv H10 (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) := by
      rw [ite_eq_right hlv0] at hInv10
      have hB : bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest))))) =
          rcAdd1 (bagAdd td8.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lvls := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hlv0, bagSingle]
        split <;> omega
      exact hB ▸ hInv10
    have hPre10 := v2Obs_tcPre_of_heapStep_s1 hPre9 (hLe910.anti fun _ => heapReach_mono_roots
      fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv10' hm10
    have hPre10_ := hPre10; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hSp10, _, hm10'⟩ := hPre10_
    refine ⟨0#64, _, by
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm10'
        fperm hm10', fun m11 hm11 => ?_⟩
    let Flv : Mem 64 → Prop :=
      cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te8 ⋆
      sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
      sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
      cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
      array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
      cell64 (st + 72#64) origTy ⋆ cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) rnm ⋆
      cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest
    have hSp11 : v2ExtFramedSplit ext8 0#64 stRaw envRaw ed0 td8
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 te8 (Fst lvls rnm)) :=
      v2Obs_extSplit_dom_eq hSp10 fun q mx hmx h1 =>
        v2Obs_cell64_dom_eq (st + 96#64) 0#64 lvls (F := Flv) mx
          (by dsimp only [Fst, Flv] at hmx ⊢
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
          fun mA hmA => h1 mA (by
            dsimp only [Fst, Flv] at hmA ⊢
            unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
    have hPre11 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te8 H10 ext8 ed0 td8 []
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest))) (Fst lvls rnm) m11 :=
      ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hSp11,
       fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
         hSp11 q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
       by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm11⟩
    have hLe010 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr ngPfx) rest)))) H0 H10 :=
      v2IndTcEng_s1_leOn_trans hLe09 hLe910 (fun _ => Nat.le_refl _)
        (fun q => by simp only [bagAdd]; omega)
    have hOrig10 := liveExprIn_mono_on hLe010 (heapClosed_reach H0 _) (heapReach_mono_roots
      (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigR0) hOrig0
    have hOrigR10 : HeapReach H10 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe010 (fun _ hq => TwoZoneReach.root hq)
          origTy (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            hOrigR0))
    refine ⟨origTy, _, by fperm hm11, ?_⟩; dsimp only
    refine ⟨_, v2ObsWire_whnfEasy_ngPfx_of_canon deps api hL2Sub ro rt pool hL1Le hB128 hPre11
      hOrig10 hPiSort hOrigR10
      (fun cur0 te12 H12 ext12 td12 m12 hPost12 hNgEq12 hLeNg12 hcur0 hcurNe => ?_),
      fun _ _ h => h⟩
    dsimp only
    have hPre12 := v2Obs_tcPost_to_tcPre hPre8.1 hPre8.2.1 hPre8.2.2.1 hPost12
    by_cases hc0 : cur0 = 0#64
    · rw [ite_eq_left hc0]
      have hm12 := hPre12.2.2.2.2.2.2.2.2.2.2.2
      exact ⟨te12, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm12; fperm hm12,
        fun h0 => absurd h0 (hcur0 hc0)⟩
    · rw [ite_eq_right hc0]
      obtain ⟨_, _, hCur0L⟩ := hcurNe hc0
      have hLe012 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)))
          H0 H12 :=
        v2IndTcEng_s1_leOn_trans (hLe010.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hPost12.1.2
          (fun _ => Nat.le_refl _) (fun q => by simp only [bagAdd]; omega)
      have hLeNg812 : LkHeapLeOn (HeapReach H8 (rcSupp (bagSingle td8.ngPfx))) H8 H12 :=
        v2IndTcEng_s1_leOn_trans (v2IndTcEng_s1_leOn_trans
          (hLe89.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
          (hLe910.anti fun _ => heapReach_mono_roots fun q hq => by
            simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle] at hq ⊢; omega)
          (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) hLeNg12
          (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)
      have hTdNg12 : ∃ tdPfxNm, LiveNameIn H12 td12.ngPfx tdPfxNm ∧
          v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td12.ngIdx.toNat := by
        obtain ⟨p8, hP8, hOk8⟩ := hNgOk8
        exact ⟨p8, hNgEq12 ▸ liveNameIn_mono_on hLeNg812 (heapClosed_reach H8 _)
          (TwoZoneReach.root (by simp only [rcSupp, bagSingle, ↓reduceIte]; omega)) hP8,
          pl_ngenOk_any_idx hOk8⟩
      have hHv3 : ∀ j, (List.replicate lps.length 1).getD j 0 ≤ 3 := fun j => by
        simp only [List.getD]; by_cases hj : j < lps.length <;> simp [hj]
      have hPre12' : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 te12 H12 ext12 ed0 td12 []
          (bagAdd (v2BagOfOptPtr cur0) (if (0#32 : BitVec 32) ≠ 0#32 then
            bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
            else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))) (Fst lvls rnm) m12 := by
        have hB : bagAdd (v2BagOfOptPtr cur0) (if (0#32 : BitVec 32) ≠ 0#32 then
            bagAdd (v2BagOfOptPtr 0#64) (bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
            else bagAdd (v2BagOfArrPrefix (0#64 : BitVec 64).toNat params0)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
            bagAdd (v2BagOfOptPtr cur0) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr lvls) (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
          funext q; simp only [ne_eq, not_true_eq_false, ↓reduceIte, BitVec.toNat_ofNat,
            Nat.reducePow, Nat.zero_mod, v2BagOfArrPrefix, bagAdd, bagEmpty]; omega
        exact hB ▸ hPre12
      refine ⟨nparams.toNat + 16 + 1, sw_loop_pure deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
        hTag hGet hInst1 hInc hDec hNZ hMkConst hst192 hnpLe hrnm0 hlv0 (nparams.toNat + 16 + 1)
        (ngIdx := ngIdx0) (lh := 1#64) (ln := 0#64) (cur := cur0) (i := 0#64) (nidx := 0#64)
        (sh := 0#64) (sn := 0#64) (hs := 0#32) (te := te12) (par := params0) (H := H12)
        (ext := ext12) (td := td12) (lctxN := []) (lctxNSav := []) (curE := lkIt.type)
        (parFids := []) (parDomEs := []) (m := m12)
        (by simp) (by simp; omega) (by simp) (by decide) hparL rfl rfl List.nodup_nil
        (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) hc0 hCur0L hPiSort hOrigLc
        (tc_bound8Expr_noLitProjMData hB8) hNoLet (v2Sort6Bound_of_tcBound8 hHv3 hB8)
        (liveNameIn_mono_on hLe012 (heapClosed_reach H0 _) (TwoZoneReach.root (by
          have hne := v2_pos_liveName_ne_zero hPfx0
          simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hne, bagSingle, ↓reduceIte]
          omega)) hPfx0)
        (liveNameIn_mono_on hLe012 (heapClosed_reach H0 _) (heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0) hIndNm0)
        (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe012 (fun _ hq => TwoZoneReach.root hq)
          indName (heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0))
        (UnivTcDefEqDeltaWpBase.liveLevelsIn_mono_on hPost12.1.2 (heapClosed_reach H10 _)
          (TwoZoneReach.root (by
            simp only [bagAdd, v2BagOfOptPtr, ite_eq_right hlv0, bagSingle, ↓reduceIte]; omega))
          (hLvlsL hlv0))
        (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; exact .nil)
        (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rfl) hTdNg12 hPre12'⟩

public section

/-- **Lightweight Pure-Data Stage-1 Walk (`f0_s1_pureParChain_of_canon`, `0` TC hyps!):**
run in parallel with `v2IndTcEng_stage1_check_type_discharged` via `hConj`, producing
`f0S1PureParChain lps rt pool st m1` (exact reverse-cons parameter `lctx` chain +
`v2IndTcEngNgenOk` on `td`) directly on real compiled `sfV2IndCanonPreEnv`! -/
theorem f0_s1_pureParChain_of_canon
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
    {rt pool st : BitVec 64} {lps : List LkName} {lkIt : LkInductiveType} {m0 : Mem 64}
    (hEnv : v2IndTcEngEnvOk budSub env lkenv)
    (hB8 : tcBound8Expr lkIt.type = true)
    (hLvlB : ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
      LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type)
    (hSt0 : V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0)
    (hRdy0 : f0S1EntryReadyAt budSub env lkenv rt pool st lps m0) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32]
      (st, ()) m0 (fun r m1 => r.1 = 0#32 → f0S1PureParChain lps rt pool st m1)
      (fun _ _ _ _ => False) := by
  let Γc := sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro
  have hnd := UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  obtain ⟨hRt, hEL, _, _⟩ := v2Obs_canon_has_l12_wired86 deps api hL2Sub ro hL1Le hB128
  have hChkTyC := (v2Obs_canon_has_sound_preFns L1Mod L2PlainMod semL2Plain ro).2.2.2.2.2.1
  have hEnvCont : Γc.Has "lk_env_contains" lkSfEnvContainsLocalSpec :=
    sw_canon_liftL1 deps api hL2Sub ro hL1Le hB128 (sfCanonΓL1_has_env_contains_local ro hnd)
  have hNZ := sw_canon_has_level_is_never_zero deps api hL2Sub ro hL1Le hB128
  have hNoMf := v2ObsWire_checkNoMvarFvar_of_canon deps api hL2Sub ro hL1Le hB128
  have hChkStr := hEL.2.2.2.2.2.2.2.2.2.2.1; have hLoose := hEL.2.2.2.2.2.2.2.2.1
  have hMkRec := sw_canon_mkRecName deps api hL2Sub ro rt hL1Le hB128
  refine hChkTyC (st, ()) m0 _ _ ?_
  obtain ⟨hLpsNd, hPiSort, envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors,
    nctors, ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
    params0, ta, seen0, added0, idx0, min0, H0, ext0, ed0, td0, pfxNm, rest, F,
    hst192, _, _, hnpLe, _, _, hparL, _, _, _, _, _, hngB0, hLps0, hLpsR0, _, _,
    hIndNm0, hIndNmR0, hUpIndNm0, hOrig0, hOrigR0, _, _, hPfx0, hPre0, hAl0, _⟩ := hSt0.1
  have hPre0_ := hPre0
  obtain ⟨hrt0, hCtx0, hLctx0, hEnv0, hTc0, hAr0, hNg0, hLctxC0, hInv0, hSp0, hFr0, hm0⟩ := hPre0_
  have hLh0 := lkTwoZoneExt_to_liveHeapInv (by fperm hm0) hInv0.1.2.2.2.2.2.1
  have ⟨hSlot0, hMeta0⟩ := hSt0.2.2.1 envRaw H0 ext0 ed0 _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem at hm0; fperm hm0) hLh0 hEnv0
    (by unfold v2IndTcSliceMem at hm0; fperm hm0)
  have ⟨hPfxKf0, _⟩ := hSt0.2.2.2 envRaw stRaw ngPfx H0 ext0 td0 _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem v2IndPosExtraMem sfNameGenMem at hm0
        fperm hm0) hLh0 hTc0 (by unfold v2IndTcSliceMem at hm0; fperm hm0)
  have ⟨hCache0, hNgOk0⟩ := hRdy0 envRaw stRaw H0 ext0 ed0 td0 _ _ _
    (by unfold v2IndTcSliceMem v2IndTcOuterMem sfCtxMem at hm0; fperm hm0) hLh0 hEnv0 hTc0
    (by unfold v2IndTcSliceMem at hm0; fperm hm0) (by unfold v2IndTcSliceMem at hm0; fperm hm0)
  have hPfxEq : pfxNm = lkKernelFreshName := hPfxKf0 pfxNm hPfx0; subst hPfxEq
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Fst (lvV rnV : BitVec 64) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
      (v2CtExtraMem st lparams origTy lvV 0#64 rnV isNz0 0#64 Frest)
  have ⟨R_rd, hm0Rd⟩ : ∃ R, (cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envRaw ⋆
      cell64 (st + 64#64) indName ⋆ R) m0 :=
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0; fperm hm0⟩
  unfold v2IndCheckTypeSpec
  refine ⟨rt, _, by fperm hm0Rd, ⟨pool, _, by fperm hm0Rd,
    ⟨envRaw, _, by fperm hm0Rd, ⟨indName, _, by fperm hm0Rd, ?_⟩⟩⟩⟩
  dsimp only
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun c0 m1 => m1 = m0 ∧ (c0 = 0#32 → lkenv.find? lkIt.name = none)) hEnvCont
    (v2Obs_env_contains_aligned hEnv0 (by unfold v2IndTcSliceMem at hm0; fperm hm0) hUpIndNm0 hAl0))
    fun c0 m1 ⟨hm1Eq, _⟩ => ?_
  cases hm1Eq
  by_cases hc0 : c0 ≠ 0#32
  · rw [ite_eq_left hc0]; intro h0; exact absurd h0 (by decide)
  · rw [ite_eq_right hc0]
    refine ⟨indName, _, by fperm hm0Rd, ?_⟩; dsimp only
    have hIndNmRall0 : HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
        (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) indName :=
      heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hIndNmR0
    refine v2Call1_mono (hMkRec m0 H0 ext0 _ indName lkIt.name _ hInv0 hFr0 hIndNm0 hIndNmRall0
      hm0) fun rnm m2 hRnmPost => ?_
    by_cases hrnm0 : rnm = 0#64
    · rw [ite_eq_left hrnm0]; intro h0; exact absurd h0 (by decide)
    · rw [ite_eq_right hrnm0]
      obtain ⟨H2, hSub02, hInv2, hRnmL2, hm2⟩ := hRnmPost hrnm0
      have hLe02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
          (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H0 H2 :=
        hSub02.anti fun _ _ => trivial
      have hInv2' : v2HeapInv H2 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
        have hB : bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
            rcAdd1 (bagAdd td0.bag (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))) rnm := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0, bagSingle]
          split <;> omega
        exact hB ▸ hInv2
      have hPre2 := v2Obs_tcPre_of_heapStep_s1 hPre0
        (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega) hInv2' hm2
      refine ⟨0#64, _, by
          have hm2' := hPre2.2.2.2.2.2.2.2.2.2.2.2
          unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2'
          fperm hm2', fun m3 hm3 => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp2, _, _⟩ := hPre2
      let Frn : Mem 64 → Prop :=
        cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
        sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ cell64 (st + 8#64) pool ⋆
        cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
        sfNameGenMem (st + 192#64) ngPfx ngIdx0 ⋆ cell64 (st + 216#64) 0#64 ⋆
        array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
        cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆ cell64 (st + 112#64) 0#64 ⋆
        cell (t := i32) (st + 136#64) isNz0 ⋆ cell64 (st + 208#64) 0#64 ⋆ Frest
      have hSp3 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0
          (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 (Fst 0#64 rnm)) :=
        v2Obs_extSplit_dom_eq hSp2 fun q mx hmx h1 =>
          v2Obs_cell64_dom_eq (st + 128#64) 0#64 rnm (F := Frn) mx
            (by dsimp only [Fst, Frn] at hmx ⊢
                unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hmx; fperm hmx)
            fun mA hmA => h1 mA (by
              dsimp only [Frn, Frest] at hmA ⊢
              unfold v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmA)
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 ed0 td0 []
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m3 :=
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp3,
         fun q c hq mx hmx => v2ExtFramed_of_split (H := H2) (rt := rt) (pool := pool) hSp3 q c hq
           mx (by unfold v2IndTcSliceMem at hmx; fperm hmx),
         by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm3⟩
      have hAl3 : V2IndObsEnvTableAligned m3 ed0 lkenv := by
        have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) := fun a b c => by
          funext q; simp only [bagAdd]; omega
        exact v2Obs_envTableAligned_of_leOn hEnv0 (hLe02.anti fun _ => heapReach_mono_roots
          fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) (hSw _ _ _ ▸ hInv0)
          (hSw _ _ _ ▸ hPre3.2.2.2.2.2.2.2.2.1) (by unfold v2IndTcSliceMem at hm0; fperm hm0)
          (by fperm hm3) hAl0
      refine ⟨pool, _, by fperm hm3, ⟨envRaw, _, by fperm hm3, ?_⟩⟩; dsimp only
      have hUpRnm3 := v2Obs_upNameAt_of_twoZone hPre3.2.2.2.2.2.2.2.2.1 (by fperm hm3) hRnmL2
        (TwoZoneReach.root (by simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hrnm0,
          bagSingle, ↓reduceIte]; omega))
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun c1 m4 => m4 = m3 ∧
          (c1 = 0#32 → lkenv.find? (LkName.str lkIt.name "rec".toUTF8.toList) = none))
        hEnvCont (v2Obs_env_contains_aligned hPre3.2.2.2.1 (by fperm hm3)
          hUpRnm3 hAl3)) fun c1 m4 ⟨hm4Eq, _⟩ => ?_
      cases hm4Eq
      by_cases hc1 : c1 ≠ 0#32
      · rw [ite_eq_left hc1]; intro h0; exact absurd h0 (by decide)
      · rw [ite_eq_right hc1]
        refine ⟨origTy, _, by fperm hm3, ?_⟩; dsimp only
        have hOrig2 : LiveExprIn H2 origTy lkIt.type :=
          liveExprIn_mono_on hLe02 (heapClosed_reach H0 _) (heapReach_mono_roots (fun q hq => by
            simp only [rcSupp, bagAdd] at hq ⊢; omega) hOrigR0) hOrig0
        have hOrigR2 : HeapReach H2 (rcSupp (bagAdd td0.bag (bagAdd ed0.bag
            (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr rnm)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) origTy :=
          heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02
              (fun _ hq => TwoZoneReach.root hq) origTy
              (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                hOrigR0))
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun _ m5 =>
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext0 ⋆
              v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 ed0 td0
                (Fst 0#64 rnm)) m5)
          hChkStr ⟨H2, ext0, _, lkIt.type, _, hPre3.2.2.2.2.2.2.2.2.1, hOrig2, hOrigR2,
            hPre3.2.2.2.2.2.2.2.2.2.2.1, hPre3.2.2.2.2.2.2.2.2.2.2.2, fun _ _ hm5 => hm5⟩)
          fun sr m5 hm5 => ?_
        by_cases hsr : sr ≠ 0#32
        · rw [ite_eq_left hsr]; intro h0; by_cases h15 : sr = 15#32 <;> simp [h15] at h0
        · rw [ite_eq_right hsr]
          have hPre5 : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H2 ext0 ed0 td0 []
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest)) (Fst 0#64 rnm) m5 :=
            ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hSp3, hPre3.2.2.2.2.2.2.2.2.2.2.1, hm5⟩
          have hAl5 : V2IndObsEnvTableAligned m5 ed0 lkenv := by
            have hSw : ∀ a b c : Bag, bagAdd a (bagAdd b c) = bagAdd b (bagAdd a c) :=
              fun a b c => by funext q; simp only [bagAdd]; omega
            exact v2Obs_envTableAligned_of_leOn hEnv0 (hLe02.anti fun _ => heapReach_mono_roots
              fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) (hSw _ _ _ ▸ hInv0)
              (hSw _ _ _ ▸ hPre5.2.2.2.2.2.2.2.2.1) (by unfold v2IndTcSliceMem at hm0; fperm hm0)
              (by unfold v2IndTcSliceMem at hm5; fperm hm5) hAl0
          refine ⟨origTy, _, by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                  v2CtExtraMem at hm5; fperm hm5, ?_⟩; dsimp only
          have hLh5 := lkTwoZoneExt_to_liveHeapInv (by fperm hm5)
            hPre5.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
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
            refine ⟨origTy, _, by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                    v2CtExtraMem at hm5; fperm hm5, ?_⟩; dsimp only
            refine v2Call1_mono (v2Obs_call1_of_has (k := fun _ m7 => m7 = m5) hNoMf
              ⟨rt, H2, lkIt.type, hLh5, hOrig2, fun _ _ _ => rfl⟩) fun nf m7 hm7Eq => ?_
            cases hm7Eq
            by_cases hnf : nf ≠ 0#32
            · rw [ite_eq_left hnf]; intro h0; exact absurd h0 hnf
            · rw [ite_eq_right hnf]
              -- Step 7: `f0_s1_tcCheck_ngenOk_of_engine` preserves `v2IndTcEngNgenOk`!
              refine ⟨origTy, _, by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                      v2CtExtraMem at hm5; fperm hm5,
                ⟨lparams, _, by unfold Fst v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
                                  v2CtExtraMem at hm5; fperm hm5, ?_⟩⟩; dsimp only
              have hCache2 : v2IndTcEngS1CacheReady budSub env lkenv lps envRaw ed0 H2 td0 := by
                rcases hCache0 with hStale | ⟨p0, hP0, hVal0⟩
                · exact Or.inl hStale
                · refine Or.inr ⟨p0, liveNameIn_mono_on hLe02 (heapClosed_reach H0 _)
                    (TwoZoneReach.root (by
                      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]
                      omega)) hP0, fun us hl hok =>
                    UnivV2IndObsTcEngStage1.v2IndTcEng_cachesValidB_monoOn hTc0
                      hPre5.2.2.2.2.2.2.2.2.1.1.1
                      (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                        simp only [rcSupp, bagAdd] at hq ⊢; omega) (hVal0 us hl hok)⟩
              have hNgOk2 : ∃ tdPfxNm, LiveNameIn H2 td0.ngPfx tdPfxNm ∧
                  v2IndTcEngNgenOk lkKernelFreshName tdPfxNm td0.ngIdx.toNat := by
                obtain ⟨p0, hP0, hOk0⟩ := hNgOk0
                exact ⟨p0, liveNameIn_mono_on hLe02 (heapClosed_reach H0 _) (TwoZoneReach.root (by
                  simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]
                  omega)) hP0, hOk0⟩
              have hSlot2 := v2Obs_envSlotsMatch_mono (R := bagAdd (v2BagOfOptPtr 1#64)
                (bagAdd (v2BagOfOptPtr ngPfx) rest)) hEnv0 hPre5.2.2.2.2.2.2.2.2.1.1.1
                (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega) hSlot0
              have hLps2 := liveLpsIn_mono_on hLe02 (heapClosed_reach H0 _) (heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hLpsR0) hLps0
              have hLe02E : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed0.bag
                  (bagAdd (v2BagOfOptPtr 1#64) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) H0 H2 :=
                hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                  simp only [rcSupp, bagAdd] at hq ⊢; omega
              have hLpsR2 : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                  (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) lparams :=
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02E
                    (fun _ hq => TwoZoneReach.root hq) lparams
                    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      hLpsR0))
              have hOrigR2' : HeapReach H2 (rcSupp (bagAdd ed0.bag (bagAdd (v2BagOfOptPtr 1#64)
                  (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) origTy :=
                heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  (heapReach_mono_leOn_sub (heapClosed_reach H0 _) hLe02E
                    (fun _ hq => TwoZoneReach.root hq) origTy
                    (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                      hOrigR0))
              refine v2Call1_mono (UnivV2IndObsFull0TcS1Check.f0_s1_tcCheck_ngenOk_of_engine deps
                api hL2Sub ro rt pool hL1Le hB128 hMonoSemAt hEnv hPre5 hAl5 hSlot2 hMeta0 hOrig2
                hB8 hOrigLc hOrigR2' hLps2 hLpsR2 hLvlB hNgOk2 hCache2)
                fun chk m8 ⟨te8, H8, ext8, td8, hPost8, hchk0, hchkNe⟩ => ?_
              have hPre8 := v2Obs_tcPost_to_tcPre hrt0 hCtx0 hLctx0 hPost8
              by_cases hchkZ : chk = 0#64
              · rw [ite_eq_left hchkZ]
                have hm8 := hPre8.2.2.2.2.2.2.2.2.2.2.2
                exact ⟨te8, _, by unfold v2IndTcSliceMem v2IndTcOuterMem at hm8; fperm hm8,
                  fun h0 => absurd h0 (hchk0 hchkZ)⟩
              · rw [ite_eq_right hchkZ]
                obtain ⟨_, hNgOk8⟩ := hchkNe hchkZ
                exact sw_s1_after_tcCheck (ngIdx0 := ngIdx0) (ed0 := ed0) (rest := rest) deps api
                  hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hNZ hPiSort hB8 hSt0.2.1.2.2.1 hOrigLc
                  hst192 hnpLe hparL (by omega) hrnm0 hchkZ hLps0
                  (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    hLpsR0)
                  hIndNm0
                  (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    hIndNmR0)
                  hOrig0
                  (heapReach_mono_roots (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
                    hOrigR0)
                  hPfx0
                  (hLe02.anti fun _ => heapReach_mono_roots fun q hq => by
                    simp only [rcSupp, bagAdd] at hq ⊢; omega)
                  hPost8.1.2 hNgOk8 hPre8

end

#assert_std3 f0_s1_pureParChain_of_canon

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcS1Walk
