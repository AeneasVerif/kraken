/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Full Compiled Stage 1 Walk (`SingleFile/UnivV2IndObsStage1Loop`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`,
`0` `maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev .*Hyp`) full compiled walk of
**Stage 1 (`lk_v2_ind_check_type`)** from `V2IndObsSt0` to `v2Stage1CheckOk ∧ V2IndObsSt1`:

1. **Zero `V2IndObsStage1TcRun` & Zero `hSpecTriv`**:
   - Steps EVERY operation of `v2IndCheckTypeSpec` directly from `V2IndObsStage1Callees` +
     `V2IndObsSt0`:
     `lk_env_contains(indName)` → `lk_mk_rec_name` → `lk_env_contains(rnm)` →
     `lk_expr_check_structural` → `lk_expr_has_loose_bvars` (`lkExprLC_of_live_data_zero`) →
     `lk_v2_ind_check_no_mvar_fvar` → `lk_v2_ind_tc_check` (`v2Obs_indTcCheck_step`) → `lk_dec` →
     `lk_level_lparams_to_levels` → `lk_v2_ind_tc_whnf` (`v2Obs_indTcWhnf_step`) →
     bounded `v2IndCheckTypeLoop` (`k = nparams.toNat + 16 + 1 ≤ 33`) Pi-peeling
     (`lk_obj_tag`, `lk_v2_ind_mk_local_for`, `lk_ctor_get`, `lk_expr_instantiate1`,
     `trExprS_open_fvar`, `lc_of_open_fvar`, `v2Obs_teleWFCastB_pi_step`,
     `v2Obs_teleWFCastB_append`, `v2Obs_indTcWhnf_step`) →
     `v2IndCheckTypeTail` (`lk_v2_ind_tc_ensure_sort` via `V2IndObsEnsureSortSound`,
     `lk_level_is_never_zero` via `lkLevel_isNeverZero_to_vLevel`, lctx restore,
     `v2IndCheckTypeFinish`).
2. **Direct Plug-in into `v2IndStagesObs.1`**:
   - `v2Obs_stage1_check_type_castB` & `v2Obs_stage1_check_type` conjoin the full compiled
     `v2IndCheckTypeSpec` walk with the caller's `Q0` via `v2ObsEnvConj`, matching
     `v2IndStagesObs.1` directly without any `hSpecTriv` or `V2IndObsStage1TcRun`.
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.X86" || s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "architecture-specific import leaked into UnivV2IndObsStage1Loop: {arch}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Loop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName
open Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsDeclCtors
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (VLCtxDefEqCastB)
open TypeChecker.EngineProofs
open Kernel SimpleInductV2 Wp
open FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivAddDeclIndWpBase
open UnivAlgLevelWpBase (lkTwoZoneExt_split_ro lkTwoZoneExt_level_is_never_zero)
open UnivTcCicRuntimeWpBase (lkHeapObjsMem_to_levelMemAt)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn LiveFootprint BorrowStepH FreshOwnedH
  liveFootprint_reach liveFootprint_mono_on liveExprIn_liveObjAtH)
open UnivTcDefEqStructWpBase (vLCtxFreshFVar trExprS_open_fvar lc_of_open_fvar)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcFullCicBase (TcCastMeta TcInferPostCastB TrExprCohSub denVOfHC denVOfHC_mono_on
  lkExprLC LkExprLevelsBound lkExprLC_of_live_data_zero)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivTcCicEnvWpBase (liveNameIn_to_upNameAt liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le heapReach_mono_le_sub
  heapReach_mono_leOn_sub lkNatPairCompat_of_liveHeapInv_sub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcWhnfDeepWpBase (LkLiveObjAtH rcAdd1 rcSupp)
open UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers UnivV2SimpleIndSoundChecks
open UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeStOps
open UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeTop
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1

/-! ## 1. Verified Stage-1 Tail Restore & Ensure-Sort Walk -/

private theorem v2Obs_checkTypeTail_restore_ok {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lh ln lvls rnm cur rlP nidx sh sn : BitVec 64}
    {hs nz isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te2 : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H H5 H9 : LkHeapMap} {ext2 : AllocMap}
    {envData : LkDecodeEnvData} {td2 : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {uE : LkLevel} {resLvl : VLevel} {params indices : List VExpr}
    {okInd : List Nat → Prop} {F : Mem 64 → Prop} {m m8 m9 : Mem 64} {Γc : Env}
    (hInc : Γc.Has "lk_inc" lkIncSpec)
    (hDec : Γc.Has "lk_dec" lkDecExtCoreSpec)
    (hMkConst : Γc.Has "lk_expr_mk_const" v2ExprMkConstSpec)
    (hNonEmpty : ∃ us0, us0.length = lps.length ∧ okInd us0)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : nparams.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = nparams.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < nparams.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (nparams.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hResWf : resLvl.WF lps.length) (hResTr : lkLevelToVLevel lps uE = some resLvl)
    (hResBAll : ∀ us, us.length = lps.length → okInd us →
      InBound (resLvl.eval (fun j => us.getD j 0)))
    (hNzSound : nz ≠ 0#32 → resLvl.IsNotZero)
    (hIndTr : TrExprS env lkenv lps .empty lkIt.type
      (VExpr.foralls (params ++ indices) (.sort resLvl)))
    (hTeleAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hParFvars : ∀ k (_hk : k < nparams.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRlLive5 : LiveLevelIn H5 rlP uE)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
      v2HeapInv H (bagAdd envData.bag R0) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
      V2IndObsEnvTableAligned m envData lkenv)
    (hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
        (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfArrPrefix nparams.toNat par)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
           else bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m8)
    (hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest))))
         else bagAdd (v2BagOfArrPrefix nparams.toNat par)
          (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
            (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))) H H5)
    (hle89 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfArrPrefix nparams.toNat par)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
           else bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))) H5 H9)
    (hInv9 : v2HeapInv H9 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlP)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
            (bagAdd (v2BagOfArrPrefix nparams.toNat par)
              (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
                (bagAdd (v2BagOfOptPtr ngPfx) rest))))
           else bagAdd (v2BagOfArrPrefix nparams.toNat par)
            (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
              (bagAdd (v2BagOfOptPtr ngPfx) rest)))))))))
    (hm9 : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
          (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
            (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
               cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
               cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
               cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
               v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
        m9) :
    if hs ≠ 0#32 then
      v2Rd64 (st + 168#64) (fun oldH =>
        v2Wr64 (st + 168#64) sh (v2Wr64 (st + 176#64) sn
          (v2Call Γc "lk_dec" [i64, i64] [i32] (rt, oldH, ())
            (fun _ => v2IndCheckTypeFinish Γc st rt nidx 0#32
              (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd))))) m9
    else
      v2IndCheckTypeFinish Γc st rt nidx 0#32
        (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd) m9 := by
  let Rown := bagAdd (v2BagOfArrPrefix nparams.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail := v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
    (v2CtExtraMem st lparams origTy lvls rlP rnm nz nparams Frest)
  obtain ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hInv5', hSp5, hFr8, hm8⟩ := hPre5
  have hLe09 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) H H9 :=
    LkHeapLeOn.trans hLe05
      (hle89.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe05
          (fun _ hq => TwoZoneReach.root hq) p hp))
  by_cases hhs : hs ≠ 0#32
  · rw [ite_eq_left hhs]
    have hm9Sp : (cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆
        (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
         td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail)) m9 := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm9
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm9; unfold Ftail; fperm hm9
    refine ⟨lh, _, by fperm hm9Sp, ⟨lh, _, by fperm hm9Sp, fun m9a hm9a => ?_⟩⟩
    have hm9a' : (cell64 (st + 176#64) ln ⋆
        (cell64 (st + 168#64) sh ⋆ LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
         td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
         cell64 (st + 184#64) pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail)) m9a := by
      fperm hm9a
    refine ⟨ln, _, hm9a', fun m9b hm9b => ?_⟩
    have hLhNe : lh ≠ 0#64 := by
      cases hLctxC5 with
      | nil => decide
      | cons _ hc _ _ => exact hc.1
    have hInv9D : v2HeapInv H9 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh) := by
      rw [ite_eq_left hhs] at hInv9
      have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh)
          (bagAdd (v2BagOfOptPtr rlP) Rown)))) lh =
          bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr sh) Rown)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hLhNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv9
    have hDomLctx : ∀ q m2,
        v2IndTcOuterMem st rt pool envRaw stRaw sh sn te2 Ftail m2 →
        (∀ m1, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 Ftail m1 → q ∈ m1) →
        q ∈ m2 := fun q m2 hm2 h1 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh sh
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
          cell64 (st + 176#64) sn ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail) m2
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hm2
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hm2; fperm hm2)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln sn
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail) mA
          (by fperm hmA) fun mB hmB => h1 mB (by
            unfold v2IndTcOuterMem sfLocalCtxMem
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hmB)
    have hSp9b : v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
        (v2IndTcOuterMem st rt pool envRaw stRaw sh sn te2 Ftail) :=
      v2Obs_extSplit_dom_eq hSp5 hDomLctx
    have hFr9b : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H5 ext2
        envData td2 Ftail) :=
      fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
        hSp9b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hm9bTz : (LkTwoZoneExtInv rt H9 LkPersistMap.empty ext2 ⋆
        v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H5 ext2 envData td2 Ftail) m9b := by
      unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem
      rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
        show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
        show (168#64 : BitVec 64) + 16#64 = 184#64 by decide]; fperm hm9b
    refine ⟨_, hDec (rt, lh, ()) m9b _ _ (v2HeapInv_dec hFr9b hInv9D hm9bTz
      fun _ H10 m10 hle910 _ hInv10 hm10 => ?_), fun _ _ h => h⟩
    have hLe010 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr sh) Rown)))) H H10 :=
      LkHeapLeOn.trans
        (hLe09.anti fun p hp => heapReach_mono_roots
          (fun q hq => by rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hle910.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe09.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by rw [ite_eq_left hhs]; simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe510 : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd (v2BagOfOptPtr rlP) Rown)))
        H5 H10 :=
      LkHeapLeOn.trans
        (hle89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hle910.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H5 _)
            (hle89.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by
                rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hSavSh : LiveLctxChainMemSafe H lctxNSav sh := by rwa [ite_eq_left hhs] at hSavLctx
    have hSav10 : LiveLctxChainMemSafe H10 lctxNSav sh := by
      cases hSavSh with
      | nil => exact .nil
      | cons hnin hc hEnt hRest =>
        have hS : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr sh) Rown))) sh :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
            simp only [bagSingle, ↓reduceIte]; omega)
        exact liveLctxChainMemSafe_mono_on hLe010 (heapClosed_reach H _) hS
          (.cons hnin hc hEnt hRest)
    have hPre10 : v2IndTcPre st rt pool envRaw stRaw sh sn te2 H10 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown) Ftail m10 := by
      have hLe510All : LkHeapLeOn (HeapReach H5 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr sh) (bagAdd (v2BagOfOptPtr rlP) Rown)))))) H5 H10 :=
        LkHeapLeOn.trans
          (hle89.anti fun p hp => heapReach_mono_roots
            (fun q hq => by
              rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hle910.anti fun p hp => heapReach_mono_leOn_sub (heapClosed_reach H5 _)
            (hle89.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by
                rw [ite_eq_left hhs]; simp only [Rown, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp)
      have hEnv10 : sfSafeEnvInv (H10, ext2) envRaw envData :=
        sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv5
          (lkDecodePreservesOn_of_heapLeOn
            (hLe510All.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            fun _ _ _ h => h) hInv10.1.1
      have hTc10 : sfSafeTcInv (H10, ext2) stRaw envRaw td2 :=
        sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc5
          (lkDecodePreservesOn_of_heapLeOn
            (hLe510All.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            fun _ _ _ h => h)
      have hAr10 : v2EnvRecArityOk (H10, ext2) envData :=
        v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv5 hAr5
          hInv10.1.1 (hLe510All.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
      have hm10' : (LkTwoZoneExtInv rt H10 LkPersistMap.empty ext2 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw sh sn te2 H10 ext2 envData td2 Ftail) m10 := by
        have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H5) (HB := H10))
          (by unfold v2IndTcSliceMem at hm10; fperm hm10)
        have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H5) (HB := H10))
          (by fperm h1)
        unfold v2IndTcSliceMem; fperm h2
      exact ⟨hrt5, hCtx5, hLctx5, hEnv10, hTc10, hAr10, hNg5, hSav10, hInv10, hSp9b,
        fun q c hq mx hmx => v2ExtFramed_of_split (H := H10) (rt := rt) (pool := pool)
          hSp9b q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm10'⟩
    exact v2Obs_checkTypeFinish_ok hInc hMkConst hNonEmpty hLpsNd hPiSort hst192 hst2352 hst2480
      hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe hFr1 hFr2 hHook hParLen
      hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf hResTr hResBAll hNzSound hIndTr
      hTeleAll hSavSh hParFvars hParLctx hFreshAt hLctxNd hLps hIndT hIndNm hOrig hCtors hPfx
      hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach hAlH hLe010 hLe510 hPre10
  · rw [ite_eq_right hhs]
    rw [ite_eq_right hhs] at hInv5' hInv9 hLe09 hSavLctx hle89
    have hPre9 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H9 ext2 envData td2 lctxNSav
        (bagAdd (v2BagOfOptPtr rlP) Rown) Ftail m9 := by
      have hP5' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxNSav
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur) Rown)) Ftail m8 := by
        have hSav5 : LiveLctxChainMemSafe H5 lctxNSav lh := by
          cases hSavLctx with
          | nil => exact .nil
          | cons hnin hc hEnt hRest =>
            have hS : HeapReach H (rcSupp (bagAdd envData.bag
                (bagAdd (v2BagOfOptPtr lh)
                  (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) lh :=
              TwoZoneReach.root (by
                simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
                simp only [bagSingle, ↓reduceIte]; omega)
            exact liveLctxChainMemSafe_mono_on hLe05 (heapClosed_reach H _) hS
              (.cons hnin hc hEnt hRest)
        exact ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hSav5, hInv5', hSp5, hFr8, hm8⟩
      exact v2Obs_tcPre_of_heapStep_s1 hP5'
        (hle89.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv9 hm9
    exact v2Obs_checkTypeFinish_ok hInc hMkConst hNonEmpty hLpsNd hPiSort hst192 hst2352 hst2480
      hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe hFr1 hFr2 hHook hParLen
      hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf hResTr hResBAll hNzSound hIndTr
      hTeleAll hSavLctx hParFvars hParLctx hFreshAt hLctxNd hLps hIndT hIndNm hOrig hCtors hPfx
      hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach hAlH hLe09
      (hle89.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
      hPre9

/-- Step `v2IndCheckTypeTail` when `rc0 = 0#32`: runs `lk_v2_ind_tc_ensure_sort`
(`V2IndObsEnsureSortSound`), `lk_ctor_get`, `lk_inc`, `lk_dec`, `lk_level_is_never_zero`
(`lkLevel_isNeverZero_to_vLevel`!), restores `lctx` to the parameter-only chain `lctxNSav`, and
invokes `v2Obs_checkTypeFinish_ok`, directly delivering `v2Stage1CheckOkCastB ∧ V2IndObsSt1`! -/
public theorem v2Obs_checkTypeTail_ok {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx :
      BitVec 64}
    {lh ln lvls rnm cur i nidx sh sn : BitVec 64}
    {hs isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 te : BitVec 32}
    {par ta seen0 added0 idx0 min0 : List (BitVec 64)} {H : LkHeapMap} {ext : AllocMap}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData} {lctxN lctxNSav : List (BitVec 64)}
    {pfxNm : LkName} {parFids : List LkName} {Δpar : VLCtx}
    {rest : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {Δ : VLCtx} {u0 : LkLevel} {curV : VExpr} {params indices : List VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64)
    (hnpLe : nparams.toNat ≤ 16) (hncEq : nctors.toNat = lkIt.ctors.length)
    (hncLe : lkIt.ctors.length ≤ 64) (hniLe : nidx.toNat ≤ 16)
    (hparL : par.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hngLe : ngIdx.toNat + 5000000 ≤ 0xFFFFFFFF)
    (hFr1 : lkenv.find? lkIt.name = none)
    (hFr2 : lkenv.find? (vNameToLkName (lkNameToVName lkIt.name).mkRec) = none)
    (hHook : V2IndObsHookGuard env lkenv lps nparams.toNat lkIt)
    (hParLen : i.toNat = params.length) (hIdxLen : nidx.toNat = indices.length)
    (hParFidsLen : parFids.length = i.toNat)
    (hΔparCtx : Δpar.toVCtx = params.reverse)
    (hΔparLu : ∀ k (_hk : k < i.toNat) (hkf : k < parFids.length),
      Δpar.lookupFVar (parFids[k]'hkf) = some (.bvar (i.toNat - 1 - k)))
    (hΔparLam : ∀ entry ∈ Δpar.entries, match entry.2 with | .vlam _ => True | .vlet _ _ => False)
    (hCurLive : LiveExprIn H cur (.sort u0))
    (hCurTr : TrExprS env lkenv lps Δ (.sort u0) curV) (hCurNe : cur ≠ 0#64)
    (hCurV0 : TrExprS env lkenv lps .empty lkIt.type (VExpr.foralls (params ++ indices) curV))
    (hCurTy : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      ∃ A, HasTypeCastB InBound budSub env oc lps.length v Δ.toVCtx curV A)
    (hTeleAll : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v [] params ∧
      V2IndObsTeleWFCastB InBound budSub env oc lps.length v params.reverse indices)
    (hSavLctx : LiveLctxChainMemSafe H lctxNSav (if hs ≠ 0#32 then sh else lh))
    (hParFvars : ∀ k (_hk : k < i.toNat) (hkl : k < par.length) (hkf : k < parFids.length),
      LiveExprIn H (par[k]'hkl) (.fvar (parFids[k]'hkf)) ∧
      v2FvarInLctx H lctxNSav (parFids[k]'hkf))
    (hParLctx : V2IndObsParLctxOk env lkenv lps params H lctxNSav par)
    (hFreshAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxNSav)
    (hLctxNd : v2ObsLctxNoDup H lctxNSav)
    (hLps : LiveLpsIn H lparams lps)
    (hIndT : LkInductiveType.Realizes H LkPersistMap.empty lkIt indType)
    (hIndNm : LiveNameIn H indName lkIt.name)
    (hOrig : LiveExprIn H origTy lkIt.type)
    (hCtors : LkListRealizes H LkPersistMap.empty (LkConstructor.Realizes H LkPersistMap.empty)
      lkIt.ctors ctors)
    (hPfx : LiveNameIn H ngPfx pfxNm)
    (hRnm : LiveNameIn H rnm (LkName.str lkIt.name "rec".toUTF8.toList)) (hRnmNe : rnm ≠ 0#64)
    (hLvls : LiveLevelsIn H lvls (lps.map LkLevel.param)) (hLvlsNe : lvls ≠ 0#64)
    (hRkeepReach : let Rk := bagAdd (v2BagOfOptPtr ngPfx) rest
      HeapReach H (rcSupp Rk) lparams ∧ HeapReach H (rcSupp Rk) indType ∧
      HeapReach H (rcSupp Rk) indName ∧ HeapReach H (rcSupp Rk) origTy ∧
      HeapReach H (rcSupp Rk) ctors)
    (hAl : V2IndObsEnvTableAligned m envData lkenv)
    (hPre :
      let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
        (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
          (bagAdd (v2BagOfOptPtr ngPfx) rest)))
      v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
        (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
        (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
          (v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
             cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
             cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
             cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
             cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
             v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F)))
        m) :
    v2IndCheckTypeTail Γc st rt
      (v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
      cur i nidx sh sn hs 0#32 m := by
  have hCal' := hCal
  obtain ⟨_, _, ⟨hNonEmpty, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hGet, _, _, hInc, hDec, hNZ, hMkConst, _, _, _, _, _⟩ := hCal'
  let Rown := bagAdd (v2BagOfArrPrefix i.toNat par)
    (bagAdd (v2BagOfOptPtr rnm) (bagAdd (v2BagOfOptPtr lvls)
      (bagAdd (v2BagOfOptPtr ngPfx) rest)))
  let Frest := cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
    cell64 (st + 88#64) nctors ⋆ cell64 (st + 120#64) 0#64 ⋆
    cell (t := i32) (st + 140#64) isImp0 ⋆ cell (t := i32) (st + 144#64) isK0 ⋆
    cell (t := i32) (st + 148#64) hasPrj0 ⋆ cell (t := i32) (st + 152#64) hasEta0 ⋆
    cell (t := i32) (st + 156#64) hasLE0 ⋆ cell (t := i32) (st + 160#64) isRec0 ⋆
    v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Ftail (rlV : BitVec 64) (nzV : BitVec 32) :=
    v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx 0#64 par ta
      (v2CtExtraMem st lparams origTy lvls rlV rnm nzV i Frest)
  have hDomFtail : ∀ rl1 rl2 nz1 nz2 q m2,
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail rl2 nz2) m2 →
      (∀ m1, v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail rl1 nz1) m1 →
        q ∈ m1) → q ∈ m2 := by
    intro rl1 rl2 nz1 nz2 q m2 hm2 h1
    refine v2Obs_cell64_dom_eq (st + 112#64) rl1 rl2
      (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
        sfLocalCtxMem (st + 168#64) lh ln pool ⋆
        sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
        cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
        cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
        cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
        cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
        cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) nz2 ⋆ cell64 (st + 208#64) i ⋆
        Frest) m2
      (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm2; fperm hm2)
      fun mA hmA =>
      v2Obs_cell_dom_eq (t := i32) (st + 136#64) nz1 nz2
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          sfLocalCtxMem (st + 168#64) lh ln pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
          cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
          cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
          cell64 (st + 40#64) lparams ⋆ cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
          cell64 (st + 112#64) rl1 ⋆ cell64 (st + 128#64) rnm ⋆ cell64 (st + 208#64) i ⋆ Frest)
        mA (by fperm hmA) fun mB hmB =>
        h1 mB (by unfold Ftail v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hmB)
  unfold v2IndCheckTypeTail; rw [ite_eq_left rfl]
  have hmNp : (cell64 (st + 48#64) nparams ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
       cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
       sfLocalCtxMem (st + 168#64) lh ln pool ⋆
       sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
       cell64 (st + 8#64) pool ⋆ cell64 (st + 64#64) indName ⋆ cell64 (st + 104#64) 0#64 ⋆
       sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ cell64 (st + 216#64) 0#64 ⋆
       array64 (st + 272#64) par ⋆ array64 (st + 2096#64) ta ⋆
       v2CtExtraMem st lparams origTy lvls 0#64 rnm isNz0 i Frest)) m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm; fperm hm
  refine ⟨nparams, _, hmNp, ?_⟩
  dsimp only
  by_cases hiNp : i ≠ nparams
  · rw [ite_eq_left hiNp]
    have hErr := v2Obs_checkTypeTail_err
      (Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
      (i := i) (sn := sn) (nidx := nidx) hDec
      (by decide : (13#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre
    unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
    rw [ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32),
        ite_eq_right (by decide : (13#32 : BitVec 32) ≠ 0#32)] at hErr
    exact hErr
  · rw [ite_eq_right hiNp, ite_eq_left rfl]
    have hiEq : i = nparams := Classical.not_not.mp hiNp
    subst hiEq
    have hCurR : HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown
          else Rown))))) cur :=
      TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle, ↓reduceIte]; omega)
    refine v2Call1_mono (v2Obs_indTcEnsureSort_sort_step hCal hPre hCurLive hCurR
      hCurTr hCurTy) fun se m2 ⟨te2, H2, ext2, td2, hPost2, hse0, hseNe⟩ => ?_
    by_cases hse : se = 0#64
    · rw [ite_eq_left hse]
      have hteNe : te2 ≠ 0#32 := hse0 hse
      have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
      have hmTe2 : (cell (t := i32) (st + 164#64) te2 ⋆
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
           td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ envData.mem (H2, ext2) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           Ftail 0#64 isNz0)) m2 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm⟩ := hPre2
        unfold v2IndTcSliceMem v2IndTcOuterMem at hm; unfold Ftail; fperm hm
      refine ⟨te2, _, hmTe2, ?_⟩
      dsimp only
      subst hse
      have hPre2' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H2 ext2 envData td2 lctxN
          (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))
          (Ftail 0#64 isNz0) m2 := by
        have hEq : bagAdd (v2BagOfOptPtr 0#64)
            (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)) =
            bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown) := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hEq ▸ hPre2
      have hErr := v2Obs_checkTypeTail_err
        (Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
        (i := i) (sn := sn) (nidx := nidx) hDec hteNe
        (fun _ h0 => absurd h0 hteNe) hPre2'
      unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
      rw [ite_eq_right hteNe, ite_eq_right hteNe] at hErr; exact hErr
    · rw [ite_eq_right hse]
      obtain ⟨_, resLvl, hCurVEq, hSeLive, hResTr, hResWf, hResBAll⟩ := hseNe hse
      have hIndTr : TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) := hCurVEq ▸ hCurV0
      have hPre2 := v2Obs_tcPost_to_tcPre hPre.1 hPre.2.1 hPre.2.2.1 hPost2
      obtain ⟨hrt2, hCtx2, hLctx2, hEnv2, hTc2, hAr2, hNg2, hLctxC2, hInv2, hSp2, hFr2Ext, hm2⟩ :=
        hPre2
      have hLe02 := hPost2.1.2
      rcases hSeLive with ⟨rlP, hcSe, hRlLive2, _⟩
      have hLh2 : LkLiveHeapInv rt H2 m2 :=
        lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hInv2.1.2.2.2.2.2.1
      have ⟨eRl, _, _, hGetRl⟩ := v2_ctor_obj_cell64 (rt := rt) hcSe (k := 0) (by simp) (by simp)
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun rl m' => rl = rlP ∧ m' = m2) hGet
        (hGetRl (by decide) m2 hLh2 (fun r m' => r.1 = rlP ∧ m' = m2)
          (fun _ _ _ _ => False) ⟨rfl, rfl⟩))
        fun rl m3 ⟨hrlEq, hm3Eq⟩ => ?_
      cases hrlEq; cases hm3Eq
      have hRlNe2 : rlP ≠ 0#64 := (v2_liveLevel_liveObj hRlLive2).1
      have hRlObj2 : LkLiveObjAtH H2 rlP := (v2_liveLevel_liveObj hRlLive2).2
      have hRlR2 : HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))) rlP :=
        TwoZoneReach.step (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hse]
          simp only [bagSingle, ↓reduceIte]; omega)) eRl
      refine v2Call_mono (v2Obs_call0_of_has hInc
        (v2HeapInv_inc hInv2 hRlObj2 (Or.inr (Or.inr hRlR2)) hm2
          (fun m4 hle34 hInv4 hm4 => And.intro hle34 (And.intro hInv4 hm4))))
        fun _ m4 ⟨hle34, hInv4, hm4⟩ => ?_
      have hle34On : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))))
          H2 (H2.incAtN rlP 1) := hle34.anti fun _ _ => trivial
      let R4 := bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
          (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))
      have hInv4' : v2HeapInv (H2.incAtN rlP 1) (rcAdd1 R4 se) := by
        have hEq : rcAdd1 R4 se =
            rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr se) (bagAdd (v2BagOfOptPtr cur)
                (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))))) rlP := by
          funext q; simp only [R4, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hRlNe2, ite_eq_right hse]; simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv4
      refine ⟨_, hDec (rt, se, ()) m4 _ _ (v2HeapInv_dec hFr2Ext hInv4' hm4
        fun _ H5 m5 hle45 _ hInv5 hm5 => ?_), fun _ _ h => h⟩
      have hLe25 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd td2.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))))) H2 H5 :=
        LkHeapLeOn.trans
          (hle34On.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          (hle45.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [R4, rcSupp, bagAdd] at hq ⊢; omega)
            (heapReach_mono_leOn_sub (heapClosed_reach H2 _)
              (hle34On.anti fun p' hp' => heapReach_mono_roots
                (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
              (fun _ hq => TwoZoneReach.root hq) p hp))
      have hRlR2' : HeapReach (H2.incAtN rlP 1) (rcSupp R4) rlP :=
        TwoZoneReach.root (by
          simp only [R4, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hRlNe2]
          simp only [bagSingle, ↓reduceIte]; omega)
      have hRlLive5 : LiveLevelIn H5 rlP u0 :=
        liveLevelIn_mono_on hle45 (heapClosed_reach (H2.incAtN rlP 1) _) hRlR2'
          (liveLevelIn_mono_on hle34On (heapClosed_reach H2 _) hRlR2 hRlLive2)
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
          (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
          (Ftail 0#64 isNz0) m5 :=
        v2Obs_tcPre_of_heapStep_s1
          ⟨hrt2, hCtx2, hLctx2, hEnv2, hTc2, hAr2, hNg2, hLctxC2, hInv2, hSp2, hFr2Ext, hm2⟩
          (hLe25.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
          hInv5 hm5
      obtain ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hInv5', hSp5, _, hm5⟩ := hPre5
      have hm5Wr : (cell64 (st + 112#64) 0#64 ⋆
          (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
           td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
           cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
           sfLocalCtxMem (st + 168#64) lh ln pool ⋆
           sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
           cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆
           cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
           cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
           array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
           cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
           cell64 (st + 128#64) rnm ⋆ cell (t := i32) (st + 136#64) isNz0 ⋆
           cell64 (st + 208#64) i ⋆ Frest)) m5 := by
        unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm5; fperm hm5
      refine ⟨0#64, _, hm5Wr, fun m6 hm6 => ?_⟩
      have hm6Tz : (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
          v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
            (Ftail rlP isNz0)) m6 := by
        unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm6
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun nz m7 =>
          (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
           v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2
             (Ftail rlP isNz0)) m7 ∧
          (nz = (if u0.isNeverZero then 1#32 else 0#32) ∨ nz = 2#32))
        hNZ
        (v2Obs_twoZoneExt_level_is_never_zero hm6Tz hRlLive5 fun nz m7 hm7 hnz =>
          And.intro hm7 hnz))
        fun nz m7 ⟨hm7, hnz⟩ => ?_
      have hSpOf : ∀ rlV nzV,
          v2ExtFramedSplit ext2 0#64 stRaw envRaw envData td2
            (v2IndTcOuterMem st rt pool envRaw stRaw lh ln te2 (Ftail rlV nzV)) :=
        fun rlV nzV =>
          v2Obs_extSplit_dom_eq hSp5 (fun q mx hmx h1 =>
            v2Obs_cell_dom_eq (t := i32) (st + 164#64) te te2
              (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail rlV nzV) mx
              (by unfold v2IndTcOuterMem at hmx; fperm hmx) fun mA hmA =>
              hDomFtail 0#64 rlV isNz0 nzV q mA
                (by unfold v2IndTcOuterMem; fperm hmA) fun mB hmB =>
                v2Obs_cell_dom_eq (t := i32) (st + 164#64) te2 te
                  (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆
                    sfLocalCtxMem (st + 168#64) lh ln pool ⋆
                    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Ftail 0#64 isNz0)
                  mB (by unfold v2IndTcOuterMem at hmB; fperm hmB) fun mC hmC =>
                  h1 mC (by unfold v2IndTcOuterMem; fperm hmC))
      by_cases hnz2 : nz = 2#32
      · rw [ite_eq_left hnz2]
        have hPre7 : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
            (bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
              (bagAdd (v2BagOfOptPtr rlP) Rown) else bagAdd (v2BagOfOptPtr rlP) Rown))
            (Ftail rlP isNz0) m7 := by
          have hEqB : bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)) =
              bagAdd (v2BagOfOptPtr cur) (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh)
                (bagAdd (v2BagOfOptPtr rlP) Rown) else bagAdd (v2BagOfOptPtr rlP) Rown) := by
            funext q; by_cases hhs : hs ≠ 0#32 <;> simp [hhs, bagAdd] <;> omega
          exact ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hEqB ▸ hInv5',
            hSpOf rlP isNz0,
            fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
              (hSpOf rlP isNz0) q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm7⟩
        have hErr := v2Obs_checkTypeTail_err
          (Q := v2ObsStage1TargetPost InBound budSub env oc lkenv rt pool st lps lkIt okInd)
          (i := i) (sn := sn) (nidx := nidx) hDec
          (by decide : (15#32 : BitVec 32) ≠ 0#32) (fun _ h0 => absurd h0 (by decide)) hPre7
        unfold v2IndCheckTypeTail at hErr; dsimp only at hErr
        rw [ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32),
            ite_eq_right (by decide : (15#32 : BitVec 32) ≠ 0#32)] at hErr
        exact hErr
      · rw [ite_eq_right hnz2]
        have hNzSound : nz ≠ 0#32 → resLvl.IsNotZero := fun hne => by
          rcases hnz with rfl | rfl
          · cases hu : u0.isNeverZero
            · simp [hu] at hne
            · exact lkLevel_isNeverZero_to_vLevel hResTr hu
          · exact absurd rfl hnz2
        have hm7Wr : (cell (t := i32) (st + 136#64) isNz0 ⋆
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext2 ⋆
             td2.mem (H5, ext2) stRaw rt pool envRaw ⋆ envData.mem (H5, ext2) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te2 ⋆
             sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) i ⋆ cell64 (st + 64#64) indName ⋆
             cell64 (st + 104#64) 0#64 ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
             cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par ⋆
             array64 (st + 2096#64) ta ⋆ cell64 (st + 40#64) lparams ⋆
             cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) lvls ⋆
             cell64 (st + 112#64) rlP ⋆ cell64 (st + 128#64) rnm ⋆
             cell64 (st + 208#64) i ⋆ Frest)) m7 := by
          unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem at hm7
          fperm hm7
        refine ⟨isNz0, _, hm7Wr, fun m8 hm8 => ?_⟩
        dsimp only
        rw [ite_eq_left hCurNe]
        have hInv8C : v2HeapInv H5 (rcAdd1 (bagAdd td2.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr rlP)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) cur) := by
          have hEq : rcAdd1 (bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr rlP)
                (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) cur =
              bagAdd td2.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
                  (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) := by
            funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
            simp only [bagSingle]; split <;> omega
          exact hEq ▸ hInv5'
        have hFr8 : LkExtFramed ext2 (v2IndTcSliceMem st rt pool envRaw stRaw lh ln te2 H5 ext2
            envData td2 (Ftail rlP nz)) :=
          fun q c hq mx hmx => v2ExtFramed_of_split (H := H5) (rt := rt) (pool := pool)
            (hSpOf rlP nz) q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx)
        refine ⟨_, hDec (rt, cur, ()) m8 _ _ (v2HeapInv_dec hFr8 hInv8C
          (by unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem; fperm hm8)
          fun _ H9 m9 hle89 _ hInv9 hm9 => ?_), fun _ _ h => h⟩
        have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))))) H H5 :=
          LkHeapLeOn.trans
            (hLe02.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                by_cases hhs : hs ≠ 0#32 <;>
                  simp only [hhs, ↓reduceIte, Rown, rcSupp, bagAdd] at hq ⊢ <;> omega) hp)
            (hLe25.anti fun p hp => heapReach_mono_roots
              (fun q hq => by
                by_cases hhs : hs ≠ 0#32 <;>
                  simp only [hhs, ↓reduceIte, Rown, rcSupp, bagAdd] at hq ⊢ <;> omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe02.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by
                    by_cases hhs : hs ≠ 0#32 <;>
                      simp only [hhs, ↓reduceIte, Rown, rcSupp, bagAdd] at hq ⊢ <;> omega) hp')
                (fun _ hq => TwoZoneReach.root hq) p hp))
        have hAlH : ∃ ext0 R0 F0, sfSafeEnvInv (H, ext0) envRaw envData ∧
            v2HeapInv H (bagAdd envData.bag R0) ∧
            (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ envData.mem (H, ext0) envRaw ⋆ F0) m ∧
            V2IndObsEnvTableAligned m envData lkenv := by
          obtain ⟨_, _, _, hEnv0, _, _, _, _, hInv0, _, _, hm0⟩ := hPre
          refine ⟨ext, bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
            (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown))),
            td.mem (H, ext) stRaw rt pool envRaw ⋆
              v2IndTcOuterMem st rt pool envRaw stRaw lh ln te (Ftail 0#64 isNz0),
            hEnv0, ?_, ?_, hAl⟩
          · have hEq : bagAdd envData.bag (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh)
                (bagAdd (v2BagOfOptPtr cur)
                  (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) =
                bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
                  (bagAdd (v2BagOfOptPtr cur)
                    (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))) := by
              funext q; simp only [bagAdd]; omega
            exact hEq ▸ hInv0
          · unfold v2IndTcSliceMem at hm0; fperm hm0
        have hPre5' : v2IndTcPre st rt pool envRaw stRaw lh ln te2 H5 ext2 envData td2 lctxN
            (bagAdd (v2BagOfOptPtr rlP) (bagAdd (v2BagOfOptPtr cur)
              (if hs ≠ 0#32 then bagAdd (v2BagOfOptPtr sh) Rown else Rown)))
            (Ftail rlP nz) m8 :=
          ⟨hrt5, hCtx5, hLctx5, hEnv5, hTc5, hAr5, hNg5, hLctxC5, hInv5',
           hSpOf rlP nz, hFr8,
           by unfold Ftail v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem v2CtExtraMem
              fperm hm8⟩
        exact v2Obs_checkTypeTail_restore_ok hInc hDec hMkConst hNonEmpty hLpsNd hPiSort hst192
          hst2352 hst2480 hnpLe hncEq hncLe hniLe hparL htaL hseenL haddL hidxL hminL hngLe
          hFr1 hFr2 hHook hParLen hIdxLen hParFidsLen hΔparCtx hΔparLu hΔparLam hResWf hResTr
          hResBAll hNzSound hIndTr hTeleAll hSavLctx hParFvars hParLctx hFreshAt hLctxNd hLps
          hIndT hIndNm hOrig hCtors hPfx hRnm hRnmNe hLvls hLvlsNe hRlLive5 hRkeepReach hAlH
          hPre5' hLe05 hle89 hInv9 hm9

/-! ## 2. Loop Step Helpers (`lk_obj_tag`, `lk_v2_ind_mk_local_for`, Open + WHNF) -/

/-- Read `lk_obj_tag` on a live expression and deduce `.forallE` when `tag = 7#32`. -/
public theorem v2Obs_obj_tag_liveExpr {Γc : Env} {rt cur : BitVec 64} {H : LkHeapMap}
    {curE : LkExpr} {m : Mem 64}
    (hTag : Γc.Has "lk_obj_tag" lkObjTagSpec)
    (hLh : LkLiveHeapInv rt H m) (hCur : LiveExprIn H cur curE) :
    v2Call1 Γc "lk_obj_tag" [i64] i32 (cur, ())
      (fun tag m1 => m1 = m ∧
        (tag = 7#32 ↔ ∃ un dom bd bi, curE = .forallE un dom bd bi)) m := by
  obtain ⟨hNe, hNs, tg, objs, sc, hc⟩ := v2Obs_liveExpr_ctor_s1 hCur
  rcases hc with ⟨h1, h2, ⟨o, ho, htg, hch, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hLh ho
    refine v2Obs_call1_of_has hTag ?_
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hNs]; decide)]
    refine ⟨o.hdr, F ⋆ _, by dsimp only [LkHeapObj.atPtr] at hm; fperm hm, rfl, ?_, ?_⟩
    · intro h7
      have htg7 : tg = 7 := by
        have h7n := congrArg BitVec.toNat h7
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h7n
        have ho8 : o.hdr.tag.toNat < 256 := o.hdr.tag.isLt
        omega
      subst htg7
      exact v2Obs_liveExprIn_tag7_s1 hCur ⟨h1, h2, Or.inl ⟨o, ho, htg, hch, hpay⟩⟩
    · rintro ⟨un, dom, bd, bi, rfl⟩
      rcases hCur with ⟨_, _, _, ⟨_, _, ⟨o', ho', htg', _, _⟩ | ⟨_, hp', _⟩⟩, _, _, _⟩
      · rw [ho] at ho'; cases ho'
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg']
      · cases hp'
  · cases hp

/-- Conjoin `lk_v2_ind_mk_local_for` with `V2IndObsStage1Callees` `lctxOk` freshness. -/
public theorem v2Obs_mkLocalFor_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln ngPfx ngIdx cur : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {pfxNm un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {rest : Bag} {lps : List LkName} {Δ : VLCtx} {A : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {Fbody : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hngLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag rest))) cur)
    (hLctx : lctxOk H lctxN lh Δ)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest) (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Fbody) m) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun fv m' =>
        ∃ (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64) (lctxN' : List (BitVec 64)),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' ∧
          (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
            (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
            (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' ∧
          (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
          (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ vLCtxFreshFVar Δ fid ∧
            lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A))) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkL,
    _, _, _, _, _, _, _, _, hLctxMk, _⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctxC, hInv, hSp, hFr, hm⟩ := hPre
  let Rbody := bagAdd td.bag (bagAdd envData.bag rest)
  have hInvEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbody) =
      bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
    funext q; simp only [Rbody, bagAdd]; omega
  have hInv' : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbody)) :=
    hInvEq ▸ hInv
  let Frest := td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fbody
  have hFr' : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Frest) := fun q c hq mx hmx =>
    hFr q c hq mx (by unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Frest] at hmx; fperm hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      Frest) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Frest]; fperm hm
  have hSafe : Γc "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, cur, ()) m
      (fun r m' =>
        ∃ H' lh' ln' ngIdx' lctxN',
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbody)))) H H' ∧
          (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) ∧
          LiveLctxChainMemSafe H' lctxN' lh' ∧
          v2HeapInv H' (bagAdd (v2BagOfOptPtr r.1)
            (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rbody))) ∧
          ((r.1 = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
           (r.1 ≠ 0#64 → ∃ fid dp, LiveExprIn H' r.1 (.fvar fid) ∧
            lctxN' = lh' :: lctxN ∧
            LkTwoZoneCtor H' LkPersistMap.empty lh' 0 [dp, lh] (scalarToBytes i64 fid.hash) ∧
            LiveLctxEntryMemSafe H' dp fid)) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
           Frest) m')
      (fun _ _ _ _ => False) :=
    hMkL.1 (st, cur, ()) m _ _
      ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rbody, lctxN, pfxNm, un, domE, bdE, bi, Frest,
       hLctxNe, hst192, hngLe, hLctxC, hPfx, hPi, hPiR, hInv', hFr', hm',
       fun fv H' lh' ln' ngIdx' lctxN' m' hle hng hlc' hinv' hfv hm2 =>
         ⟨H', lh', ln', ngIdx', lctxN', hle, hng, hlc', hinv', hfv, hm2⟩⟩
  have hSem := hLctxMk (A := A) hLctxNe hst192 (Nat.le_of_lt hngLe) hLctxC hLctx hPfx hPi hPiR
    hInv' hFr' hm'
  obtain ⟨Qsem, hSemG, hSemImp⟩ := hSem
  refine ⟨_, hMono _ _ _ _ _ _ _ _ (fun r m' ⟨hS, hLq⟩ => ?_) (hConj hSafe hSemG),
    fun _ _ h => h⟩
  have hL := hSemImp r m' hLq
  obtain ⟨H', lh', ln', ngIdx', lctxN', hle, hng', hLctxC', hInv2, ⟨hfv0, hfvNe⟩, hm2⟩ := hS
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hInvEq ▸ hle
  have hInv2' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr ngPfx) Rbody)) := by
      funext q; simp only [Rbody, bagAdd]; omega
    exact hEq ▸ hInv2
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv2'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv2'.1.1
      (hle'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) :=
    v2Obs_extSplit_dom_eq hSp fun q mx hmx h1 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln ln'
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mA (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 200#64) ngIdx ngIdx'
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 192#64) ngPfx ⋆ Fbody) mB
            (by unfold sfNameGenMem at hmB
                rw [BitVec.add_assoc st 192#64 8#64,
                  show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
            fun mC hmC => h1 mC (by
              unfold v2IndTcOuterMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                BitVec.add_assoc st 192#64 8#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hm2' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext envData td
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm2; fperm hm2 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H'))
      (by fperm h1 : (envData.mem (H, ext) envRaw ⋆ _) m')
    unfold v2IndTcSliceMem v2IndTcOuterMem; fperm h2
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
      (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' :=
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctxC', hInv2', hSp',
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSp' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2'⟩
  refine ⟨H', lh', ln', ngIdx', lctxN', hle', hng', hPre', hfv0, fun hne => ?_⟩
  obtain ⟨fid, dp, hfvL, hlctxEq, hcLh', hEnt⟩ := hfvNe hne
  have hFvMem : v2FvarInLctx H' lctxN' fid :=
    ⟨lh', dp, lh, by rw [hlctxEq]; exact List.mem_cons_self .., hcLh', hEnt⟩
  have hMemLh' : ∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      cell64 (st + 168#64) lh' ⋆ R') m' :=
    ⟨cell64 st rt ⋆ cell64 (st + 168#64 + 8#64) ln' ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Frest,
     by unfold sfLocalCtxMem at hm2; fperm hm2⟩
  obtain ⟨hFresh, hLctx'⟩ := hL hne H' lh' lctxN' fid hfvL hLctxC' hMemLh'
  exact ⟨fid, hfvL, hlctxEq, hFvMem, hFresh, hLctx'⟩

/-- Value-tracking `lk_v2_ind_mk_local_for` stepper using `v2ObsMkLocalForValSpec` (recording
`v2ObsLctxFvarTy`, `v2ObsLctxFreshAt`, and `v2ObsLctxNoDup` alongside `lctxOk` freshness!). -/
public theorem v2Obs_mkLocalFor_val_step {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln ngPfx ngIdx cur : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {pfxNm un : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {rest : Bag} {lps : List LkName} {Δ : VLCtx} {A : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {Fbody : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hst192 : st + 192#64 ≠ 0#64) (hngLe : ngIdx.toNat < 0xFFFFFFFF)
    (hPfx : LiveNameIn H ngPfx pfxNm) (hPi : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag rest))) cur)
    (hLctx : lctxOk H lctxN lh Δ)
    (hFrAt : v2ObsLctxFreshAt pfxNm ngIdx H lctxN) (hNdLctx : v2ObsLctxNoDup H lctxN)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr ngPfx) rest) (sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Fbody) m) :
    v2Call1 Γc "lk_v2_ind_mk_local_for" [i64, i64] i64 (st, cur, ())
      (fun fv m' =>
        ∃ (H' : LkHeapMap) (lh' ln' ngIdx' : BitVec 64) (lctxN' : List (BitVec 64)),
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' ∧
          (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) ∧
          v2ObsLctxFreshAt pfxNm ngIdx' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
          v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
            (bagAdd (v2BagOfOptPtr fv) (bagAdd (v2BagOfOptPtr ngPfx) rest))
            (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' ∧
          (fv = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
          (fv ≠ 0#64 → ∃ fid, LiveExprIn H' fv (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid) ∧
            vLCtxFreshFVar Δ fid ∧ lctxOk H' lctxN' lh' (Δ.pushLam (some fid) A))) m := by
  have hCal' := hCal
  obtain ⟨hMono, hAll, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMkL,
    _, _, _, _, _, _, _, _, hLctxMk, _⟩ := hCal'
  have hConj : v2ObsEnvConj Γc := v2ObsEnvAll_to_conj hMono hAll
  obtain ⟨hrtNe, hCtxNe, hLctxNe, hEnv, hTc, hAr, hNg, hLctxC, hInv, hSp, hFr, hm⟩ := hPre
  let Rbody := bagAdd td.bag (bagAdd envData.bag rest)
  have hInvEq : bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbody) =
      bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr ngPfx) rest))) := by
    funext q; simp only [Rbody, bagAdd]; omega
  have hInv' : v2HeapInv H (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) Rbody)) :=
    hInvEq ▸ hInv
  let Frest := td.mem (H, ext) stRaw rt pool envRaw ⋆ envData.mem (H, ext) envRaw ⋆
    cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
    sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ Fbody
  have hFr' : LkExtFramed ext (cell64 st rt ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆ Frest) := fun q c hq mx hmx =>
    hFr q c hq mx (by unfold v2IndTcSliceMem v2IndTcOuterMem; dsimp only [Frest] at hmx; fperm hmx)
  have hm' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 st rt ⋆
      sfLocalCtxMem (st + 168#64) lh ln pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx ⋆
      Frest) m := by
    unfold v2IndTcSliceMem v2IndTcOuterMem at hm; dsimp only [Frest]; fperm hm
  have hSafe : Γc "lk_v2_ind_mk_local_for" [i64, i64] [i64] (st, cur, ()) m
      (fun r m' =>
        ∃ H' lh' ln' ngIdx' lctxN',
          LkHeapLeOn (HeapReach H (rcSupp (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr ngPfx) Rbody)))) H H' ∧
          (ngIdx' = ngIdx ∨ ngIdx' = ngIdx + 1#64) ∧
          LiveLctxChainMemSafe H' lctxN' lh' ∧
          v2ObsLctxFreshAt pfxNm ngIdx' H' lctxN' ∧ v2ObsLctxNoDup H' lctxN' ∧
          v2HeapInv H' (bagAdd (v2BagOfOptPtr r.1)
            (bagAdd (v2BagOfOptPtr lh') (bagAdd (v2BagOfOptPtr ngPfx) Rbody))) ∧
          (r.1 = 0#64 → lh' = lh ∧ lctxN' = lctxN) ∧
          (r.1 ≠ 0#64 → ∃ fid, LiveExprIn H' r.1 (.fvar fid) ∧ lctxN' = lh' :: lctxN ∧
            v2FvarInLctx H' lctxN' fid ∧ v2ObsLctxFvarTy H' lctxN' fid domE ∧
            (∀ fid' ty', v2ObsLctxFvarTy H lctxN fid' ty' → fid' ≠ fid)) ∧
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ cell64 st rt ⋆
           sfLocalCtxMem (st + 168#64) lh' ln' pool ⋆ sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆
           Frest) m')
      (fun _ _ _ _ => False) :=
    hMkL.2.1 (st, cur, ()) m _ _
      ⟨rt, lh, ln, pool, ngPfx, ngIdx, H, ext, Rbody, lctxN, pfxNm, un, domE, bdE, bi, Frest,
       hLctxNe, hst192, hngLe, hLctxC, hPfx, hFrAt, hNdLctx, hPi, hPiR, hInv', hFr', hm',
       fun fv lh' ln' ngIdx' H' lctxN' m' hle hng hlc' hfr' hnd' hinv' hfv0 hfvNe hm2 =>
         ⟨H', lh', ln', ngIdx', lctxN', hle, hng, hlc', hfr', hnd', hinv', hfv0, hfvNe, hm2⟩⟩
  have hSem := hLctxMk (A := A) hLctxNe hst192 (Nat.le_of_lt hngLe) hLctxC hLctx hPfx hPi hPiR
    hInv' hFr' hm'
  obtain ⟨Qsem, hSemG, hSemImp⟩ := hSem
  refine ⟨_, hMono _ _ _ _ _ _ _ _ (fun r m' ⟨hS, hLq⟩ => ?_) (hConj hSafe hSemG),
    fun _ _ h => h⟩
  have hL := hSemImp r m' hLq
  obtain ⟨H', lh', ln', ngIdx', lctxN', hle, hng', hLctxC', hFrAt', hNdLctx', hInv2, hfv0,
    hfvNe, hm2⟩ := hS
  have hle' : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
      (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr ngPfx) rest)))))) H H' :=
    hInvEq ▸ hle
  have hInv2' : v2HeapInv H' (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
      (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest))))) := by
    have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh')
        (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest)))) =
        bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr lh')
          (bagAdd (v2BagOfOptPtr ngPfx) Rbody)) := by
      funext q; simp only [Rbody, bagAdd]; omega
    exact hEq ▸ hInv2
  have hEnv' : sfSafeEnvInv (H', ext) envRaw envData :=
    sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnv
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h) hInv2'.1.1
  have hTc' : sfSafeTcInv (H', ext) stRaw envRaw td :=
    sfSafeTcInv_preserve (KeepRaw := fun _ => True) hTc
      (lkDecodePreservesOn_of_heapLeOn
        (hle'.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
        fun _ _ _ h => h)
  have hAr' : v2EnvRecArityOk (H', ext) envData :=
    v2_pos_envRecArityOk_mono (R := bagEmpty) hEnv hAr hInv2'.1.1
      (hle'.anti fun p hp => heapReach_mono_roots
        (fun q hq => by simp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hp)
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envRaw envData td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh' ln' te
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) :=
    v2Obs_extSplit_dom_eq hSp fun q mx hmx h1 =>
      v2Obs_cell64_dom_eq (st + 168#64) lh lh'
        (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
          cell64 (st + 176#64) ln' ⋆ cell64 (st + 184#64) pool ⋆
          sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
          sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mx
        (by unfold v2IndTcOuterMem sfLocalCtxMem at hmx
            rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
              show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
              show (168#64 : BitVec 64) + 16#64 = 184#64 by decide] at hmx; fperm hmx)
        fun mA hmA =>
        v2Obs_cell64_dom_eq (st + 176#64) ln ln'
          (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
            cell64 (st + 168#64) lh ⋆ cell64 (st + 184#64) pool ⋆
            sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
            sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) mA (by fperm hmA) fun mB hmB =>
          v2Obs_cell64_dom_eq (st + 200#64) ngIdx ngIdx'
            (F := cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) te ⋆
              cell64 (st + 168#64) lh ⋆ cell64 (st + 176#64) ln ⋆ cell64 (st + 184#64) pool ⋆
              sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
              cell64 (st + 192#64) ngPfx ⋆ Fbody) mB
            (by unfold sfNameGenMem at hmB
                rw [BitVec.add_assoc st 192#64 8#64,
                  show (192#64 : BitVec 64) + 8#64 = 200#64 by decide] at hmB; fperm hmB)
            fun mC hmC => h1 mC (by
              unfold v2IndTcOuterMem sfLocalCtxMem sfNameGenMem
              rw [BitVec.add_assoc st 168#64 8#64, BitVec.add_assoc st 168#64 16#64,
                BitVec.add_assoc st 192#64 8#64,
                show (168#64 : BitVec 64) + 8#64 = 176#64 by decide,
                show (168#64 : BitVec 64) + 16#64 = 184#64 by decide,
                show (192#64 : BitVec 64) + 8#64 = 200#64 by decide]; fperm hmC)
  have hm2' : (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      v2IndTcSliceMem st rt pool envRaw stRaw lh' ln' te H' ext envData td
        (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody)) m' := by
    have h1 := sep_mono (fun _ => v2_pos_tc_mem_mono (HA := H) (HB := H'))
      (by dsimp only [Frest] at hm2; fperm hm2 : (td.mem (H, ext) stRaw rt pool envRaw ⋆ _) m')
    have h2 := sep_mono (fun _ => v2_pos_env_mem_mono (HA := H) (HB := H'))
      (by fperm h1 : (envData.mem (H, ext) envRaw ⋆ _) m')
    unfold v2IndTcSliceMem v2IndTcOuterMem; fperm h2
  have hPre' : v2IndTcPre st rt pool envRaw stRaw lh' ln' te H' ext envData td lctxN'
      (bagAdd (v2BagOfOptPtr r.1) (bagAdd (v2BagOfOptPtr ngPfx) rest))
      (sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Fbody) m' :=
    ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg, hLctxC', hInv2', hSp',
     fun q c hq mx hmx => v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool)
       hSp' q c hq mx (by unfold v2IndTcSliceMem at hmx; fperm hmx), hm2'⟩
  refine ⟨H', lh', ln', ngIdx', lctxN', hle', hng', hFrAt', hNdLctx', hPre', hfv0, fun hne => ?_⟩
  obtain ⟨fid, hfvL, hlctxEq, hFvMem, hTyDom, hFreshDom⟩ := hfvNe hne
  have hMemLh' : ∃ R', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
      cell64 (st + 168#64) lh' ⋆ R') m' :=
    ⟨cell64 st rt ⋆ cell64 (st + 168#64 + 8#64) ln' ⋆ cell64 (st + 168#64 + 16#64) pool ⋆
      sfNameGenMem (st + 192#64) ngPfx ngIdx' ⋆ Frest,
     by unfold sfLocalCtxMem at hm2; fperm hm2⟩
  obtain ⟨hFresh, hLctx'⟩ := hL hne H' lh' lctxN' fid hfvL hLctxC' hMemLh'
  exact ⟨fid, hfvL, hlctxEq, hFvMem, hTyDom, hFreshDom, hFresh, hLctx'⟩

/-- Shared Pi-body opening + WHNF step used by BOTH the parameter phase (`decFv = false`) and
the index phase (`decFv = true`) of `v2IndCheckTypeLoop`: steps `lk_ctor_get(cur, 2)` →
`lk_expr_instantiate1(rt, bd, fv)` → optional `lk_dec(rt, fv)` → `lk_dec(rt, cur)` →
`lk_v2_ind_tc_whnf(st, inst)` → `lk_dec(rt, inst)`. -/
public theorem v2Obs_loop_open_whnf {Frame : Type} {InBound : Nat → Prop} {budSub : VBudget}
    {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {rt pool st envRaw stRaw lh ln cur fv : BitVec 64} {te : BitVec 32}
    {H : LkHeapMap} {ext : AllocMap} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {un fid : LkName} {domE bdE : LkExpr} {bi : LkBinderInfo}
    {Rrest : Bag} {lps : List LkName} {Δ : VLCtx} {domV bdV : VExpr}
    {okInd : List Nat → Prop} {okV : List LkName → Prop}
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    {lctxOk : LkHeapMap → List (BitVec 64) → BitVec 64 → VLCtx → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} {Γc : Env}
    (decFv : Bool)
    {kErr15 : Mem 64 → Prop} {kErrTe : BitVec 32 → Mem 64 → Prop}
    {kNext : BitVec 64 → Mem 64 → Prop}
    (hCal : V2IndObsStage1Callees InBound budSub env oc lkenv rt pool lps okInd okV invH lctxOk Γc)
    (hPi : LiveExprIn H cur (.forallE un domE bdE bi))
    (hPiSort : v2ObsIsPiSort (.forallE un domE bdE bi) = true)
    (hCurLc : lkExprLC (.forallE un domE bdE bi)) (hCurNe : cur ≠ 0#64)
    (hTrBd : TrExprS env lkenv lps (Δ.pushLam none domV) bdE bdV)
    (hBdTy : ∀ us, us.length = lps.length → okInd us →
      let v := fun j => us.getD j 0
      ∃ uB, HasTypeCastB InBound budSub env oc lps.length v (domV :: Δ.toVCtx) bdV (.sort uB))
    (hFvLive : LiveExprIn H fv (.fvar fid)) (hFvNe : fv ≠ 0#64)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd (v2BagOfOptPtr cur)
        (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest)))))) fv)
    (hFresh : vLCtxFreshFVar Δ fid)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext envData td lctxN
      (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))
      F m)
    (hOnErr15 : ∀ H3 m3,
      v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN Rrest F m3 → kErr15 m3)
    (hOnErrTe : ∀ te' H5 ext4 td4 m5, te' ≠ 0#32 →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN Rrest F m5 →
      kErrTe te' m5)
    (hOnOk : ∀ cur' te' H5 ext4 td4 m5,
      cur' ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest))))
        H H5 →
      LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) →
      lkExprLC (bdE.instantiatePure 0 [.fvar fid] false) →
      v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true →
      TrExprS env lkenv lps (Δ.pushLam (some fid) domV)
        (bdE.instantiatePure 0 [.fvar fid] false) bdV →
      (∀ us, us.length = lps.length → okInd us →
        let v := fun j => us.getD j 0
        ∃ ty', HasTypeCastB InBound budSub env oc lps.length v (domV :: Δ.toVCtx) bdV ty') →
      v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
        (bagAdd (v2BagOfOptPtr cur') Rrest) F m5 →
      kNext cur' m5) :
    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 2#32, ()) (fun bd m6 =>
      v2Call1 Γc "lk_expr_instantiate1" [i64, i64, i64] i64 (rt, bd, fv, ()) (fun inst m7 =>
        let afterDec := fun m8 =>
          if inst = 0#64 then kErr15 m8
          else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
              if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kErrTe te') m10
              else kNext cur' m10) m9) m8
        if decFv then
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, fv, ()) (fun _ m7a =>
            v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m7a) m7
        else
          v2Call Γc "lk_dec" [i64, i64] [i32] (rt, cur, ()) (fun _ => afterDec) m7) m6) m := by
  have hCal' := hCal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGet, hMkL, hInst1, _, hDec,
    _, _, _, _, _, _, _⟩ := hCal'
  have hPre_ := hPre
  obtain ⟨hrtNe, hCtxNe, hLctxNe, _, _, _, _, _, hInv, _, hFr, hm⟩ := hPre_
  rcases hPi with ⟨unP, domP, bdP, hcPi, _, _, hBdLive⟩
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
  have ⟨eBd, _, _, hGetBd⟩ := v2_ctor_obj_cell64 (rt := rt) hcPi (k := 2) (by simp) (by simp)
  refine v2Call1_mono (v2Obs_call1_of_has (k := fun bd m6 => bd = bdP ∧ m6 = m) hGet
    (hGetBd (by decide) m hLh (fun r m' => r.1 = bdP ∧ m' = m)
      (fun _ _ _ _ => False) ⟨rfl, rfl⟩)) fun bd m6 ⟨hbdEq, hm6Eq⟩ => ?_
  cases hbdEq; cases hm6Eq
  let R0 := bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
    (bagAdd (v2BagOfOptPtr cur) (if decFv then bagAdd (v2BagOfOptPtr fv) Rrest else Rrest))))
  have hBdR : HeapReach H (rcSupp R0) bdP :=
    TwoZoneReach.step (TwoZoneReach.root (by
      simp only [R0, rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
      simp only [bagSingle, ↓reduceIte]; omega)) eBd
  refine v2Call1_mono (v2Obs_call1_of_has
    (k := fun inst m7 => ∃ H1, H ⊆_heap H1 ∧
      v2HeapInv H1 (if inst = 0#64 then R0 else rcAdd1 R0 inst) ∧
      (inst ≠ 0#64 → LiveExprIn H1 inst (bdE.instantiatePure 0 [.fvar fid] false)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F) m7)
    hInst1
    ⟨H, ext, R0, bdE, .fvar fid, _, hInv, hFr, hBdLive, hBdR, hFvLive, hFvR, hm,
      fun inst H1 m7 hSub1 hInv1 hInstL hm7 => ⟨H1, hSub1, hInv1, hInstL, hm7⟩⟩)
    fun inst m7 ⟨H1, hSub1, hInv1, hInstL, hm7⟩ => ?_
  have hLe01 : LkHeapLeOn (HeapReach H (rcSupp R0)) H H1 := hSub1.anti fun _ _ => trivial
  have hAfterDecs : ∀ (H3 : LkHeapMap) (m8 : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H3 →
      v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
        (bagAdd (v2BagOfOptPtr inst) Rrest)))) →
      (inst ≠ 0#64 → LiveExprIn H3 inst (bdE.instantiatePure 0 [.fvar fid] false)) →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       v2IndTcSliceMem st rt pool envRaw stRaw lh ln te H ext envData td F) m8 →
      (if inst = 0#64 then kErr15 m8
       else v2Call1 Γc "lk_v2_ind_tc_whnf" [i64, i64] i64 (st, inst, ()) (fun cur' m9 =>
         v2Call Γc "lk_dec" [i64, i64] [i32] (rt, inst, ()) (fun _ m10 =>
           if cur' = 0#64 then v2Rd32 (st + 164#64) (fun te' => kErrTe te') m10
           else kNext cur' m10) m9) m8) := by
    intro H3 m8 hLe03 hInv3 hInst3 hm8
    by_cases hinst0 : inst = 0#64
    · rw [ite_eq_left hinst0]
      have hInv3' : v2HeapInv H3 (bagAdd td.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) Rrest))) := by
        subst hinst0
        have hEq : bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh) Rrest)) =
            bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr 0#64) Rrest))) := by
          funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
        exact hEq ▸ hInv3
      exact hOnErr15 H3 m8 (v2Obs_tcPre_of_heapStep_s1 hPre
        (hLe03.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv3' hm8)
    · rw [ite_eq_right hinst0]
      have hPre3 : v2IndTcPre st rt pool envRaw stRaw lh ln te H3 ext envData td lctxN
          (bagAdd (v2BagOfOptPtr inst) Rrest) F m8 :=
        v2Obs_tcPre_of_heapStep_s1 hPre
          (hLe03.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv3 hm8
      have hbv : bdE.structLooseBVarRange ≤ 1 := by
        unfold lkExprLC LkExpr.structLooseBVarRange at hCurLc
        simp only [Nat.max_def] at hCurLc; split at hCurLc <;> omega
      have hInstLc : lkExprLC (bdE.instantiatePure 0 [.fvar fid] false) :=
        Nat.le_zero.mp (lc_of_open_fvar (off := 0) hbv)
      have hInstPiSort : v2ObsIsPiSort (bdE.instantiatePure 0 [.fvar fid] false) = true :=
        v2Obs_isPiSort_instPure hPiSort
      have hInstTr : TrExprS env lkenv lps (Δ.pushLam (some fid) domV)
          (bdE.instantiatePure 0 [.fvar fid] false) bdV :=
        trExprS_open_fvar hFresh hbv hTrBd
      have hInstR : HeapReach H3 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) inst :=
        TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
          simp only [bagSingle, ↓reduceIte]; omega)
      have hInstTy : ∀ us, us.length = lps.length → okInd us →
          let v := fun j => us.getD j 0
          ∃ A, HasTypeCastB InBound budSub env oc lps.length v
            (domV :: Δ.toVCtx) bdV A := fun us hlen hok => by
        obtain ⟨uB, huB⟩ := hBdTy us hlen hok
        exact ⟨.sort uB, huB⟩
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun cur' m9 => ∃ te' H4 ext4 td4,
          v2IndTcPost st rt pool envRaw stRaw lh ln cur' te' H3 H4 ext ext4 envData td4 lctxN
            (bagAdd (v2BagOfOptPtr inst) Rrest) F m9 ∧
          (cur' = 0#64 → te' ≠ 0#32) ∧
          (cur' ≠ 0#64 → te' = 0#32 ∧ cur' = inst ∧
            LiveExprIn H4 cur' (bdE.instantiatePure 0 [.fvar fid] false)))
        hMkL.2.2.1 ⟨envRaw, stRaw, lh, ln, te, H3, ext, envData, td, lctxN,
          bagAdd (v2BagOfOptPtr inst) Rrest, bdE.instantiatePure 0 [.fvar fid] false, F,
          hPre3, hInst3 hinst0, hInstPiSort, hInstR,
          fun cur' te' H4 ext4 td4 m9 hp h0 hne => ⟨te', H4, ext4, td4, hp, h0, hne⟩⟩)
        fun cur' m9 ⟨te', H4, ext4, td4, hPost4, hcur0, hcurNe⟩ => ?_
      have hPre4 := v2Obs_tcPost_to_tcPre hrtNe hCtxNe hLctxNe hPost4
      have hPre4_ := hPre4
      obtain ⟨_, _, _, _, _, _, _, _, hInv4, _, hFr4, hm4⟩ := hPre4_
      have hInv4D : v2HeapInv H4 (rcAdd1 (bagAdd td4.bag (bagAdd envData.bag
          (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst) := by
        have hEq : rcAdd1 (bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur') Rrest)))) inst =
            bagAdd td4.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
              (bagAdd (v2BagOfOptPtr cur') (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
          funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hinst0]
          simp only [bagSingle]; split <;> omega
        exact hEq ▸ hInv4
      refine ⟨_, hDec (rt, inst, ()) m9 _ _ (v2HeapInv_dec hFr4 hInv4D hm4
        fun _ H5 m5 hle45 _ hInv5 hm5 => ?_), fun _ _ h => h⟩
      have hPre5 : v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
          (bagAdd (v2BagOfOptPtr cur') Rrest) F m5 :=
        v2Obs_tcPre_of_heapStep_s1 hPre4
          (hle45.anti fun p hp => heapReach_mono_roots
            (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp) hInv5 hm5
      by_cases hc'0 : cur' = 0#64
      · rw [ite_eq_left hc'0]
        have hteNe : te' ≠ 0#32 := hcur0 hc'0
        have hPre5' : v2IndTcPre st rt pool envRaw stRaw lh ln te' H5 ext4 envData td4 lctxN
            Rrest F m5 := by
          subst hc'0
          have hEq : bagAdd (v2BagOfOptPtr 0#64) Rrest = Rrest := by
            funext q; simp only [bagAdd, v2BagOfOptPtr, ↓reduceIte, bagEmpty]; omega
          exact hEq ▸ hPre5
        have hmTe : (cell (t := i32) (st + 164#64) te' ⋆
            (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext4 ⋆
             td4.mem (H5, ext4) stRaw rt pool envRaw ⋆ envData.mem (H5, ext4) envRaw ⋆
             cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ sfLocalCtxMem (st + 168#64) lh ln pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆ F)) m5 := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm5'⟩ := hPre5'
          unfold v2IndTcSliceMem v2IndTcOuterMem at hm5'; fperm hm5'
        refine ⟨te', _, hmTe, hOnErrTe te' H5 ext4 td4 m5 hteNe hPre5'⟩
      · rw [ite_eq_right hc'0]
        obtain ⟨_, _, hCur'L4⟩ := hcurNe hc'0
        have hCur'R4 : HeapReach H4 (rcSupp (bagAdd td4.bag (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur') Rrest))))) cur' :=
          TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hc'0]
            simp only [bagSingle, ↓reduceIte]; omega)
        have hCur'L5 : LiveExprIn H5 cur' (bdE.instantiatePure 0 [.fvar fid] false) :=
          liveExprIn_mono_on hle45 (heapClosed_reach H4 _) hCur'R4 hCur'L4
        have hLe04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) Rrest)))) H H4 :=
          LkHeapLeOn.trans
            (hLe03.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp)
            (hPost4.1.2.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _)
                (hLe03.anti fun p' hp' => heapReach_mono_roots
                  (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega) hp')
                (fun _ hq => TwoZoneReach.root hq) p hp))
        have hLe05 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd envData.bag
            (bagAdd (v2BagOfOptPtr lh) Rrest)))) H H5 :=
          LkHeapLeOn.trans hLe04
            (hle45.anti fun p hp => heapReach_mono_roots
              (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
              (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe04
                (fun _ hq => TwoZoneReach.root hq) p hp))
        exact hOnOk cur' te' H5 ext4 td4 m5 hc'0 hLe05 hCur'L5 hInstLc hInstPiSort hInstTr
          hInstTy hPre5
  cases decFv
  · simp only [Bool.false_eq_true, ↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1D : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0
          simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr, bagEmpty]
          rw [ite_eq_right hCurNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]
          simp only [R0, Bool.false_eq_true, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hi0, ite_eq_right hCurNe]; simp only [bagSingle]
          by_cases hqc : q = cur <;> by_cases hqi : q = inst <;>
            simp only [hqc, hqi, ↓reduceIte] <;> omega
      exact hEq ▸ hInv1
    refine ⟨_, hDec (rt, cur, ()) m7 _ _ (v2HeapInv_dec hFr hInv1D hm7
      fun _ H3 m8 hle13 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H3 :=
      LkHeapLeOn.trans
        (hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by
            simp only [R0, Bool.false_eq_true, ↓reduceIte, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hle13.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe01.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by
                simp only [R0, Bool.false_eq_true, ↓reduceIte, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hInst3 : inst ≠ 0#64 → LiveExprIn H3 inst (bdE.instantiatePure 0 [.fvar fid] false) :=
      fun hi0 => liveExprIn_mono_on hle13 (heapClosed_reach H1 _)
        (TwoZoneReach.root (by
          simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hi0]
          simp only [bagSingle, ↓reduceIte]; omega)) (hInstL hi0)
    exact hAfterDecs H3 m8 hLe03 hInv3 hInst3 hm8
  · simp only [↓reduceIte] at R0 hLe01 hInv1 ⊢
    have hInv1D : v2HeapInv H1 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr cur)
          (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest))))) fv =
          if inst = 0#64 then R0 else rcAdd1 R0 inst := by
        funext q; by_cases hi0 : inst = 0#64
        · subst hi0; simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr, bagEmpty]
          rw [ite_eq_right hFvNe]; simp only [bagSingle]; split <;> omega
        · rw [ite_eq_right hi0]
          simp only [R0, ↓reduceIte, rcAdd1, bagAdd, v2BagOfOptPtr]
          rw [ite_eq_right hi0, ite_eq_right hFvNe]; simp only [bagSingle]
          by_cases hqf : q = fv <;> by_cases hqi : q = inst <;>
            simp only [hqf, hqi, ↓reduceIte] <;> omega
      exact hEq ▸ hInv1
    refine ⟨_, hDec (rt, fv, ()) m7 _ _ (v2HeapInv_dec hFr hInv1D hm7
      fun _ H2 m7a hle12 _ hInv2 hm7a => ?_), fun _ _ h => h⟩
    have hInv2D : v2HeapInv H2 (rcAdd1 (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur) := by
      have hEq : rcAdd1 (bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
          (bagAdd (v2BagOfOptPtr inst) Rrest)))) cur =
          bagAdd td.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr lh)
            (bagAdd (v2BagOfOptPtr cur) (bagAdd (v2BagOfOptPtr inst) Rrest)))) := by
        funext q; simp only [rcAdd1, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hCurNe]
        simp only [bagSingle]; split <;> omega
      exact hEq ▸ hInv2
    refine ⟨_, hDec (rt, cur, ()) m7a _ _ (v2HeapInv_dec hFr hInv2D hm7a
      fun _ H3 m8 hle23 _ hInv3 hm8 => ?_), fun _ _ h => h⟩
    have hLe02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H2 :=
      LkHeapLeOn.trans
        (hLe01.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [R0, ↓reduceIte, rcSupp, bagAdd] at hq ⊢; omega) hp)
        (hle12.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _)
            (hLe01.anti fun p' hp' => heapReach_mono_roots
              (fun q hq => by simp only [R0, ↓reduceIte, rcSupp, bagAdd] at hq ⊢; omega) hp')
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hLe03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd td.bag (bagAdd envData.bag
        (bagAdd (v2BagOfOptPtr lh) Rrest))))) H H3 :=
      LkHeapLeOn.trans hLe02
        (hle23.anti fun p hp => heapReach_mono_roots
          (fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega)
          (heapReach_mono_leOn_sub (heapClosed_reach H _) hLe02
            (fun _ hq => TwoZoneReach.root hq) p hp))
    have hInst3 : inst ≠ 0#64 → LiveExprIn H3 inst (bdE.instantiatePure 0 [.fvar fid] false) :=
      fun hi0 =>
        have h1 : LiveExprIn H2 inst (bdE.instantiatePure 0 [.fvar fid] false) :=
          liveExprIn_mono_on hle12 (heapClosed_reach H1 _)
            (TwoZoneReach.root (by
              simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hi0]
              simp only [bagSingle, ↓reduceIte]; omega)) (hInstL hi0)
        liveExprIn_mono_on hle23 (heapClosed_reach H2 _)
          (TwoZoneReach.root (by
            simp only [rcSupp, bagAdd, v2BagOfOptPtr]; rw [ite_eq_right hi0]
            simp only [bagSingle, ↓reduceIte]; omega)) h1
    exact hAfterDecs H3 m8 hLe03 hInv3 hInst3 hm8


#assert_std3 v2Obs_checkTypeTail_ok
#assert_std3 v2Obs_obj_tag_liveExpr
#assert_std3 v2Obs_mkLocalFor_step
#assert_std3 v2Obs_mkLocalFor_val_step
#assert_std3 v2Obs_loop_open_whnf

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage1Loop
