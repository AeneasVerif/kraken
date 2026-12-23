/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3a
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 Unified `lk_sf_v2_accel_cb` & Live-Hook `lk_tc_accel_dispatch` Total Safety
(`SingleFile/UnivV2AccelTcSafeDispatch`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **Unified `lk_sf_v2_accel_cb` (`lkSfV2AccelCb_total_safe`):**
   - Composes 4-arg NativeBin → 5-arg NativeBin → Mode-V/JIT directly inside
     `sfV2AccelCbEnv ro Ψ Γbase` over `SfV2AccelCtxInv`!
2. **Live-Hook `lk_cpp0_try_reduce_accel_gated` & `lk_tc_accel_dispatch` over `SfV2AccelExtInv`:**
   - `SfV2MemSafeAccelReachExtEnvOk` (pinned `cb = pAccelCb`, `cb_ctx = actx`,
     `extInv := SfV2AccelExtInv` with `extMono := sfV2AccelExtInv_mono`,
     `extFramed := sfV2AccelExtInv_framed`, exposing `envData.mem st envP`)
   - `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok`
   - `lkTcAccelDispatch_v2_reachExtEnv_ok`
3. **Direct MR 128 `SfMemSafeAccelReachExtOk` Miss-Only Bridge
   (`sfMemSafeAccelReachExtOk_v2Ext_of_cb`):**
   - Takes `hCbMiss` (zero-side-effect miss-only callback over `SfV2AccelExtInv`) to discharge
     MR 128's `SfMemSafeAccelReachExtOk cfg Ψ rawBase (SfV2AccelExtInv ...)` for direct plug-in
     into `UnivV2AccelTcSafeTopBridge.lkSfV2Ad{Check,EnsureSort,IsProp,IsDefEq}_budgetApi_rawExt`.
   - Live hit/miss `lk_sf_v2_accel_cb` goes through `SfV2MemSafeAccelReachExtEnvOk` /
     `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok` (5-arg `lk_sf_v2_native_bin5_cb` total safety
     and env-exposing MR 128 plug-in land in immediate follow-up `S2-D-Plug`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeDispatch

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open TypeChecker.LiveAccelWp (lkTcAccelDispatchSpec lk_tc_accel_dispatch_wpRoInd lkWhnfErrToTcErr)
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL2Plain
open UnivSafeAddIndGlueProofGate (SfDeqAfterChkSafe)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeSnapPrepBase UnivTcTotalTermBase
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo (lkDecodeInv_split_mObj lkDecodeObjsRo_ctor_ro lkDecodeObjsRo_roExpr)
open UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcBudgetStepMemSafeBase (leanObjHdr_tag_det)
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open UnivMpzBoundLeBase UnivMpzBoundLeReach UnivMpzBoundLePart3a
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes UnivV2AccelTcSafeCbGates
open UnivV2AccelTcSafeCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeDispatch leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem disp_tcSetErr_zero {tc curE1 curE2 curNm : BitVec 64} {curErr curPad : BitVec 32}
    {ec : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hm : (lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆ R) m)
    (hK : ∀ err' m', (lkKernelDiagMem (tc + 72#64) err' curPad curE1 curE2 curNm ⋆ R) m' →
      Q () m') :
    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  refine ⟨curErr, curPad, curE1, curE2, curNm, R, hm, ?_⟩
  by_cases h0 : curErr ≠ 0#32
  · rw [ite_eq_left h0]; exact hK curErr m hm
  · rw [ite_eq_right h0]; intro m' hm'
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact hK ec m' hm'

private theorem disp_env_preserve_mem {st st' : DecodeSt} {envP : BitVec 64}
    {envData : LkDecodeEnvData} {R : Mem 64 → Prop} {m : Mem 64}
    (hraw : ∀ q sz tk, lkDecodeModel.rawLive st q sz tk → lkDecodeModel.rawLive st' q sz tk)
    (hm : (envData.mem st envP ⋆ R) m) : (envData.mem st' envP ⋆ R) m :=
  sep_mono (P := envData.mem st envP) (P' := envData.mem st' envP)
    (fun _ h => envMem_mono_gl hraw h) hm

public section

/-! ## 1. Unified V2 Accelerator Callback (`lk_sf_v2_accel_cb`) over `SfV2AccelCtxInv` -/

/-- **Unified V2 Accelerator Callback Total Safety (`lkSfV2AccelCb_total_safe`):**
composes 4-arg NativeBin (`lk_sf_v2_native_bin_cb`) → 5-arg NativeBin (`lk_sf_v2_native_bin5_cb`)
→ Mode-V/JIT (`lk_sf_v2_mode_v_cb`) directly inside `sfV2AccelCbEnv ro Ψ Γbase` over
`SfV2AccelCtxInv` (`0` leaks, `LkDecodePreservesOn`, `sfSafeEnvInv` preservation allowing
`qi`/`upGen` updates, `XPost := False`, `0` new `structure`s)! -/
theorem lkSfV2AccelCb_total_safe (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    {S_nb4 : Spec [i64, i64, i64, i64] [i64]}
    {S_nb5 : Spec [i64, i64, i64, i64, i64] [i64]}
    {S_mv : Spec [i64, i64, i64, i64] [i64]}
    (hN4M : SpecMono S_nb4) (hN5M : SpecMono S_nb5) (hMvM : SpecMono S_mv)
    (hNb4Has : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb" S_nb4)
    (hNb5Has : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin5_cb" S_nb5)
    (hMvHas : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb" S_mv)
    {bins : List VerifiedNativeBin}
    {rt wctx e actx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hNb4Safe : ∀ (st0 : DecodeSt) (hBag0 : Bag) (envD0 : LkDecodeEnvData)
        (m0 : Mem 64) (Q0 : Post [i64]),
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st0 envP envD0 ∧
        sfEnvDepthOk st0 envD0) →
      (lkDecodeModel.inv rt st0
          (bagAdd (if envP = 0#64 then bagEmpty else envD0.bag) (bagAdd hBag0 roots)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD0.mem st0 envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st0 hBag0 ⋆ F) m0 →
      (∀ (rawR : BitVec 64) (werr' : BitVec 32) (envD' : LkDecodeEnvData)
          (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st0 st' roots
          (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
        (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
          sfEnvDepthOk st' envD' ∧ envD'.bag = envD0.bag) →
        (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
          isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
        (werr' ≠ 0#32 → rawR = 0#64) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
              (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots)))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
            uc pi cpi cenv cver ⋆
          (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
        Q0 (rawR, ()) m') →
      S_nb4 (rt, wctx, e, nbCtx, ()) m0 Q0 (fun _ _ _ _ => False))
    (hNb5Safe : ∀ (st0 : DecodeSt) (ex0 hBag0 : Bag) (envD0 : LkDecodeEnvData)
        (m0 : Mem 64) (Q0 : Post [i64]),
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st0 envP envD0 ∧
        sfEnvDepthOk st0 envD0) →
      (lkDecodeModel.inv rt st0
          (bagAdd (if envP = 0#64 then bagEmpty else envD0.bag)
            (bagAdd hBag0 (bagAdd ex0 roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD0.mem st0 envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st0 hBag0 ⋆ F) m0 →
      (∀ (rawR : BitVec 64) (werr' : BitVec 32) (envD' : LkDecodeEnvData)
          (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st0 st' roots
          (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
        (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
          sfEnvDepthOk st' envD' ∧ envD'.bag = envD0.bag) →
        (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
          isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
        (werr' ≠ 0#32 → rawR = 0#64) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
              (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
                (bagAdd hBag' (bagAdd ex0 roots))))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
            uc pi cpi cenv cver ⋆
          (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
        Q0 (rawR, ()) m') →
      S_nb5 (rt, wctx, e, nbCtx, ev, ()) m0 Q0 (fun _ _ _ _ => False))
    (hMvSafe : ∀ (st0 : DecodeSt) (ex0 hBag0 : Bag) (envD0 : LkDecodeEnvData)
        (m0 : Mem 64) (Q0 : Post [i64]),
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st0 envP envD0 ∧
        sfEnvDepthOk st0 envD0) →
      (lkDecodeModel.inv rt st0
          (bagAdd (if envP = 0#64 then bagEmpty else envD0.bag)
            (bagAdd hBag0 (bagAdd ex0 roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD0.mem st0 envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st0 hBag0 ⋆ F) m0 →
      (∀ (rawR : BitVec 64) (werr' : BitVec 32) (envD' : LkDecodeEnvData)
          (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st0 st' roots
          (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
        (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
          sfEnvDepthOk st' envD' ∧ envD'.bag = envD0.bag) →
        (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
          isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
        (werr' ≠ 0#32 → rawR = 0#64) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
              (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
                (bagAdd hBag' (bagAdd ex0 roots))))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
            uc pi cpi cenv cver ⋆
          (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
        Q0 (rawR, ()) m') →
      S_mv (rt, wctx, e, mctx, ()) m0 Q0 (fun _ _ _ _ => False))
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
             rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  apply sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb hN4M hN5M hMvM hNb4Has hNb5Has hMvHas
  dsimp only [lkSfV2AccelCbSpec]
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ actx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hOut 0#64 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (Or.inl rfl) (fun h => absurd rfl h)
      (by simp only [↓reduceIte, bagAdd_empty_left]; exact hm)
  rw [ite_eq_right h0]
  have hUnp : ∀ {stX : DecodeSt} {hBagX : Bag} {R : Mem 64 → Prop} {mX : Mem 64},
      (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX hBagX ⋆ R) mX →
      mctx ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧
      (∃ R1, (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
        cell64 (mctx + 8#64) hkCfg ⋆ cell64 (hkCfg + 8#64) ev ⋆ R1) mX) := by
    intro stX hBagX R mX hX
    obtain ⟨mC, mR, hu, hd, hC, hR⟩ := sep_iff.mp hX
    rcases hC with ⟨_, _, hHk, _, hMc, _, hNb, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hmC⟩
    have h0 := sep_iff.mpr ⟨mC, mR, hu, hd, hmC, hR⟩
    unfold lkSfV2AccelCtxMem lkSfModeVCtxMem lkSfHookCfgMem at h0
    refine ⟨hMc, hNb, hHk, _, by framecalc using h0⟩
  obtain ⟨hMcNe, hNbNe, hHkNe, _, hmPtr0⟩ := hUnp (by fperm hm)
  refine ⟨nbCtx, _, by fperm hmPtr0, ?_⟩; rw [ite_eq_right hNbNe]
  refine hNb4Safe st hBag envData m _ hEnvSafe hm
    fun res4 werr1 envD1 st1 ex1 hBag1 m1 hpr1 hEnv1 hRes4 hw1 hm1 => ?_
  refine ⟨werr1, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm1; fperm hm1, ?_⟩
  by_cases hr4 : res4 ≠ 0#64 ∨ werr1 ≠ 0#32
  · rw [ite_eq_left hr4]
    exact hOut res4 werr1 envD1 st1 ex1 hBag1 m1 hpr1 hEnv1 hRes4 hw1 hm1
  rw [ite_eq_right hr4]
  have hr40 : res4 = 0#64 := Classical.not_not.mp (fun h => hr4 (Or.inl h))
  have hw10 : werr1 = 0#32 := Classical.not_not.mp (fun h => hr4 (Or.inr h))
  subst hr40; subst hw10
  obtain ⟨_, _, _, _, hmPtr1⟩ := hUnp (by fperm hm1)
  refine ⟨mctx, _, by fperm hmPtr1, ?_⟩; rw [ite_eq_right hMcNe]
  refine ⟨hkCfg, _, by fperm hmPtr1, ?_⟩; rw [ite_eq_right hHkNe]
  refine ⟨nbCtx, ev, _, by fperm hmPtr1, ?_⟩
  have hbg1 : bagAdd ex1 (bagAdd (if (0#64 : BitVec 64) = 0#64 then bagEmpty else bagSingle 0#64)
        (bagAdd (if envP = 0#64 then bagEmpty else envD1.bag) (bagAdd hBag1 roots))) =
      bagAdd (if envP = 0#64 then bagEmpty else envD1.bag) (bagAdd hBag1 (bagAdd ex1 roots)) := by
    simp only [↓reduceIte, bagAdd_empty_left]; funext q; simp only [bagAdd]; omega
  rw [hbg1] at hm1
  have hFallbackMv : ∀ (envD2 : LkDecodeEnvData) (st2 : DecodeSt) (ex12 hBag2 : Bag) (m2 : Mem 64),
      LkDecodePreservesOn st st2 roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st2 envP envD2 ∧
        sfEnvDepthOk st2 envD2 ∧ envD2.bag = envData.bag) →
      (lkDecodeModel.inv rt st2
          (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 (bagAdd ex12 roots)))
            ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD2.mem st2 envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st2 hBag2 ⋆ F) m2 →
      ∃ (mctx' : BitVec 64) (Rm : Mem 64 → Prop), (cell64 actx mctx' ⋆ Rm) m2 ∧
        if mctx' = 0#64 then Q (0#64, ()) m2 else S_mv (rt, wctx, e, mctx', ()) m2 Q (fun _ _ _ _ =>
          False) := by
    intro envD2 st2 ex12 hBag2 m2 hpr12 hEnv12 hm2
    obtain ⟨_, _, _, _, hmPtr2⟩ := hUnp (by fperm hm2)
    refine ⟨mctx, _, by fperm hmPtr2, ?_⟩; rw [ite_eq_right hMcNe]
    refine hMvSafe st2 ex12 hBag2 envD2 m2 Q (fun h => let ⟨a, b, _⟩ := hEnv12 h; ⟨a, b⟩) hm2
      fun resM werrM envD3 st3 ex3 hBag3 m3 hpr3 hEnv3 hResM hwM hm3 => ?_
    have hbg3 : bagAdd ex3 (bagAdd (if resM = 0#64 then bagEmpty else bagSingle resM)
          (bagAdd (if envP = 0#64 then bagEmpty else envD3.bag) (bagAdd hBag3 (bagAdd ex12 roots))))
            =
        bagAdd (bagAdd ex3 ex12) (bagAdd (if resM = 0#64 then bagEmpty else bagSingle resM)
          (bagAdd (if envP = 0#64 then bagEmpty else envD3.bag) (bagAdd hBag3 roots))) := by
      funext q; simp only [bagAdd]; omega
    rw [hbg3] at hm3
    exact hOut resM werrM envD3 st3 (bagAdd ex3 ex12) hBag3 m3 (hpr12.trans hpr3)
      (fun h => let ⟨a, b, c⟩ := hEnv3 h; ⟨a, b, c.trans (hEnv12 h).2.2⟩) hResM hwM hm3
  refine hNb5Safe st1 ex1 hBag1 envD1 m1 _ (fun h => let ⟨a, b, _⟩ := hEnv1 h; ⟨a, b⟩) hm1
    fun res5 werr2 envD2 st2 ex2 hBag2 m2 hpr2 hEnv2 hRes5 hw2 hm2 => ?_
  have hpr12 := hpr1.trans hpr2
  have hEnv12 : envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st2 envP envD2 ∧
      sfEnvDepthOk st2 envD2 ∧ envD2.bag = envData.bag :=
    fun h => let ⟨a, b, c⟩ := hEnv2 h; ⟨a, b, c.trans (hEnv1 h).2.2⟩
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases hr5 : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left hr5]
    have hbg2 : bagAdd ex2 (bagAdd (if res5 = 0#64 then bagEmpty else bagSingle res5)
          (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 (bagAdd ex1 roots))))
            =
        bagAdd (bagAdd ex2 ex1) (bagAdd (if res5 = 0#64 then bagEmpty else bagSingle res5)
          (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 roots))) := by
      funext q; simp only [bagAdd]; omega
    rw [hbg2] at hm2
    exact hOut res5 werr2 envD2 st2 (bagAdd ex2 ex1) hBag2 m2 hpr12 hEnv12 hRes5 hw2 hm2
  rw [ite_eq_right hr5]
  have hr50 : res5 = 0#64 := Classical.not_not.mp (fun h => hr5 (Or.inl h))
  have hw20 : werr2 = 0#32 := Classical.not_not.mp (fun h => hr5 (Or.inr h))
  subst hr50; subst hw20
  have hbg2 : bagAdd ex2 (bagAdd (if (0#64 : BitVec 64) = 0#64 then bagEmpty else bagSingle 0#64)
        (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 (bagAdd ex1 roots)))) =
      bagAdd (if envP = 0#64 then bagEmpty else envD2.bag)
        (bagAdd hBag2 (bagAdd (bagAdd ex2 ex1) roots)) := by
    simp only [↓reduceIte, bagAdd_empty_left]; funext q; simp only [bagAdd]; omega
  rw [hbg2] at hm2
  exact hFallbackMv envD2 st2 (bagAdd ex2 ex1) hBag2 m2 hpr12 hEnv12 hm2

/-! ## 2. Live-Hook `lk_cpp0_try_reduce_accel_gated` & `lk_tc_accel_dispatch` over `SfV2AccelExtInv`
  -/

/-- **Environment-Exposing Pinned-Hook V2 Accelerator Contract
(`SfV2MemSafeAccelReachExtEnvOk`):**
matches MR 128's `SfMemSafeAccelReachExtOk` with pinned `cb = pAccelCb`, `cb_ctx = actx`,
and `SfV2AccelExtInv` (`extMono := sfV2AccelExtInv_mono`, `extFramed := sfV2AccelExtInv_framed`),
PLUS exposing `envData.mem st envP` alongside `SfV2AccelCtxInv` so real compiled V2 callbacks
(`lk_sf_v2_accel_cb`) can read `env->upstream_env` and update `env->pins_cache` (`qi`/`upGen`)
while preserving `sfSafeEnvInv` and `envData'.bag = envData.bag`! -/
@[expose] def SfV2MemSafeAccelReachExtEnvOk (ro : RoState) (bins : List VerifiedNativeBin)
    (Ψ : CodeSpecEnv)
    (rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob) (shWords : List (BitVec 64))
    (restExt : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop) : Prop :=
  let v2Ext := SfV2AccelExtInv ro bins rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
    pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords restExt rawOuter
    F_outer
  (∀ H R_ext A_ext mExt, v2Ext H R_ext A_ext mExt →
    ∃ hits misses rej F_ext,
      (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆ F_ext) mExt ∧
      ∀ rj' mExt',
        (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rj' ⋆ F_ext) mExt' →
        v2Ext H R_ext A_ext mExt') ∧
  ∀ (envP envVer raw e fuel0 : BitVec 64) (envData : LkDecodeEnvData) (st : DecodeSt)
    (R_rest : Bag) (hBag : Bag) (F_rest : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
    hooks ≠ 0#64 → pAccelCb ≠ 0#64 → raw ≠ 0#64 →
    (e ≠ 0#64 → isTaggedScalar e = false → ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE)) →
    (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧
      sfEnvDepthOk st envData) →
    (lkDecodeModel.inv rt st
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
          (bagAdd hBag (bagAdd restExt R_rest))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32
        1#32 1#32
        envP envVer ⋆
      (if envP = 0#64 then emp else envData.mem st envP) ⋆
      (fun mH => ∃ hits misses rej,
        lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej mH) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords (bagAdd restExt R_rest) st hBag ⋆
      F_outer ⋆ F_rest) m →
    (∀ (r : BitVec 64) (werr : BitVec 32) (envData' : LkDecodeEnvData) (st' : DecodeSt)
        (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' (bagAdd restExt R_rest)
        (fun q => q = tcSt ∨ q = raw ∨ (envP ≠ 0#64 ∧ q = envP) ∨
          ∀ mF, (F_outer ⋆ F_rest) mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (werr ≠ 0#32 → r = 0#64) →
      (r = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' r (.expr outE) ∧
        isTaggedScalar r = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
              (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr 0#32
          1#32 1#32
          envP envVer ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (fun mH => ∃ hits' misses' rej',
          lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits' misses' rej' mH) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st' hBag' ⋆
        F_outer ⋆ F_rest) m' →
      Q (r, ()) m') →
    lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m Q (fun _ _ _ _ => False)

/-- **Live-Hook `lk_cpp0_try_reduce_accel_gated` Discharge over `SfV2AccelExtInv`
(`lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok`):**
proves `SfV2MemSafeAccelReachExtEnvOk` for real compiled `lk_sf_v2_accel_cb` pinned at `pAccelCb`
in `Ψ` with `extInv := SfV2AccelExtInv` (`extMono := sfV2AccelExtInv_mono`,
`extFramed := sfV2AccelExtInv_framed`)! -/
theorem lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok (ro : RoState) (bins : List VerifiedNativeBin)
    (Ψ : CodeSpecEnv)
    {rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {restExt : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hCbSafe : ∀ (envP envVer raw e fuel0 : BitVec 64) (envData : LkDecodeEnvData) (st : DecodeSt)
        (R_rest hBag : Bag) (F_call : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧
        sfEnvDepthOk st envData) →
      (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32
          1#32 1#32
          envP envVer ⋆
        (if envP = 0#64 then emp else envData.mem st envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords (bagAdd restExt R_rest) st hBag ⋆
        F_call) m →
      (∀ (r : BitVec 64) (werr : BitVec 32) (envData' : LkDecodeEnvData) (st' : DecodeSt)
          (ex' hBag' : Bag) (m' : Mem 64),
        LkDecodePreservesOn st st' (bagAdd restExt R_rest)
          (fun q => q = tcSt ∨ q = raw ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F_call mF → q ∈ mF) →
        (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
          sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
        (r = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' r (.expr outE) ∧
          isTaggedScalar r = false ∧ lkDataIsGround outE.data = true) →
        (werr ≠ 0#32 → r = 0#64) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
              (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
                (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr
            0#32 1#32 1#32
            envP envVer ⋆
          (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st' hBag' ⋆
          F_call) m' →
        Q (r, ()) m') →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] (rt, raw, e, actx, ()) m Q (fun _ _ _ _ => False)) :
    SfV2MemSafeAccelReachExtEnvOk ro bins Ψ rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords restExt
      rawOuter F_outer := by
  refine ⟨?_, ?_⟩
  · intro H R_ext A_ext mExt hExt
    rcases hExt with ⟨hFrO, rawSt, hBag, hits, misses, rej, mvTc, mvEnv,
      t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
      hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
      hDen, hU64D, hSbaD, hZbaD, hShD, hRoots, hMvInv, hm⟩
    refine ⟨hits, misses, rej, _, by fperm hm, fun rj' mExt' hm' =>
      ⟨hFrO, rawSt, hBag, hits, misses, rj', mvTc, mvEnv,
        t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
        nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
        hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
        hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
        hDen, hU64D, hSbaD, hZbaD, hShD, hRoots, hMvInv, by fperm hm'⟩⟩
  · intro envP envVer raw e fuel0 envData st R_rest hBag F_rest m Q hHk0 hCb0 hRaw0 hE hEnvSafe hm
      hQ
    obtain ⟨mHk, mR0, hu0, hd0, ⟨hits, misses, rej, hmHk⟩, hmR0⟩ := sep_iff.mp (by fperm hm :
      ((fun mH => ∃ hits misses rej,
        lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej mH) ⋆
       (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32 0#32
          1#32 1#32
          envP envVer ⋆
        (if envP = 0#64 then emp else envData.mem st envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st hBag ⋆
        F_outer ⋆ F_rest)) m)
    have hm1 : (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        (lkDecodeModel.inv rt st
            (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
              (bagAdd hBag (bagAdd restExt R_rest))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
            0#32 1#32 1#32
            envP envVer ⋆
          (if envP = 0#64 then emp else envData.mem st envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st hBag ⋆
          F_outer ⋆ F_rest)) m := sep_iff.mpr ⟨mHk, mR0, hu0, hd0, hmHk, hmR0⟩
    have hRetRej : ∀ (hi mi rj : BitVec 64) (mX : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj ⋆
         (lkDecodeModel.inv rt st
            (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
              (bagAdd hBag (bagAdd restExt R_rest))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
            0#32 1#32 1#32
            envP envVer ⋆
          (if envP = 0#64 then emp else envData.mem st envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st hBag ⋆
          F_outer ⋆ F_rest)) mX → Q (0#64, ()) mX := fun hi mi rj mX hmX =>
      hQ 0#64 0#32 envData st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
        (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (fun h => absurd rfl h) (Or.inl rfl)
        (by
          simp only [↓reduceIte, bagAdd_empty_left]
          have hP := sep_mono (P := lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj)
            (P' := fun mH => ∃ hi' mi' rj',
              lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi' mi' rj' mH)
            (fun _ hx => ⟨hi, mi, rj, hx⟩) hmX; fperm hP)
    dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
      lkCpp0TryReduceAccelSpecGen]
    rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
      ite_eq_right hHk0]
    refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
    rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
    by_cases hbadE : e = 0#64 ∨ isTaggedScalar e = true
    · rw [ite_eq_left hbadE]; intro m2 hm2; exact hRetRej hits misses (rej + 1#64) m2 hm2
    rw [ite_eq_right hbadE]
    have ⟨he0, hsc⟩ := not_or.mp hbadE
    obtain ⟨eE, heDen⟩ := hE he0 (Bool.eq_false_iff.mpr hsc)
    obtain ⟨eHdr, heTag, heDataAt⟩ :=
      UnivModeVTotalSafeRo.lkDecodeInv_exprObjDataAt (m := m) (by framecalc using hm1) heDen
    obtain ⟨Re, hmEHdr⟩ : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m := by
      obtain ⟨R1, h1⟩ := heDataAt; exact ⟨_, by framecalc using h1⟩
    refine ⟨eHdr, Re, hmEHdr, ?_⟩
    by_cases htag5 : eHdr.tag ≠ 5#8
    · rw [ite_eq_left htag5]; intro m2 hm2; exact hRetRej hits misses (rej + 1#64) m2 hm2
    rw [ite_eq_right htag5]
    have htag5Eq : eHdr.tag = 5#8 := Classical.not_not.mp htag5
    refine ⟨eE.data, heDataAt, ?_⟩
    by_cases hgndE : lkDataIsGround eE.data = false
    · rw [ite_eq_left hgndE]; intro m2 hm2; exact hRetRej hits misses (rej + 1#64) m2 hm2
    rw [ite_eq_right hgndE]
    have hAppE : ∃ fnE argE, eE = .app fnE argE := by
      cases eE <;> first | exact ⟨_, _, rfl⟩ | (rw [htag5Eq] at heTag; cases heTag)
    obtain ⟨fnE, argE, rfl⟩ := hAppE
    rcases heDen.2 with ⟨fnP, argP, hctApp, _, hargL⟩
    obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj (by fperm hm1 :
      (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
           0#32 1#32 1#32 envP envVer ⋆
         (if envP = 0#64 then emp else envData.mem st envP) ⋆
         SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
           rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
           (bagAdd restExt R_rest) st hBag ⋆ F_outer ⋆ F_rest)) m)
    obtain ⟨_, _, _, _, _, _, harrApp, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctApp
    have hcArg : RoCell64 mObj (e + 16#64) argP := by
      rcases harrApp with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      exact ⟨_, by fperm hma⟩
    obtain ⟨Ra0, hmArg0⟩ := hcArg
    obtain ⟨Ra2, hmArg2⟩ : ∃ Ra2, (cell64 (e + 16#64) argP ⋆ Ra2) m := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hmSp : (Eq mObj ⋆ _) m)
      subst hA; exact ⟨_, by have h1 := sep_iff.mpr ⟨mObj, mB, hu, hd, hmArg0, hB⟩; fperm h1⟩
    refine ⟨argP, Ra2, hmArg2, ?_⟩
    have hArgRo := lkDecodeObjsRo_roExpr hRo hargL
    have hArgPtr : argP ≠ 0#64 ∧ isTaggedScalar argP = false := by
      cases argE <;>
        first
        | (rcases hArgRo with ⟨_, ⟨_, h1, h2, _⟩, _⟩; exact ⟨h1, by
          unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, ⟨_, h1, h2, _⟩, _⟩; exact ⟨h1, by
          unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, _, ⟨_, h1, h2, _⟩, _⟩; exact ⟨h1, by
          unfold isTaggedScalar; simp [h2]⟩)
        | (rcases hArgRo with ⟨_, _, _, _, ⟨_, h1, h2, _⟩, _⟩; exact ⟨h1, by
          unfold isTaggedScalar; simp [h2]⟩)
    rw [ite_eq_right (by rintro (h | h); exact hArgPtr.1 h; rw [hArgPtr.2] at h; cases h)]
    have hargDen : lkDecodeModel.den st argP (.expr argE) := ⟨hArgPtr.1, hargL⟩
    obtain ⟨aHdr, _, haDataAt⟩ :=
      UnivModeVTotalSafeRo.lkDecodeInv_exprObjDataAt (m := m) (by framecalc using hm1) hargDen
    refine ⟨aHdr, argE.data, haDataAt, ?_⟩
    by_cases hagnd : lkDataIsGround argE.data = false
    · rw [ite_eq_left hagnd]; intro m2 hm2; exact hRetRej hits misses (rej + 1#64) m2 hm2
    rw [ite_eq_right hagnd]; intro m2 hm2
    refine hCbSafe envP envVer raw e fuel0 envData st R_rest hBag
      (lkAccelHooksMem hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ F_outer ⋆ F_rest) m2 _
      hEnvSafe (by framecalc using hm2)
      fun rawR werr' envData' st' ex' hBag' m3 hp' hEnv' hRes' hWerr' hm3 => ?_
    have hpOut : LkDecodePreservesOn st st' (bagAdd restExt R_rest)
        (fun q => q = tcSt ∨ q = raw ∨ (envP ≠ 0#64 ∧ q = envP) ∨
          ∀ mF, (F_outer ⋆ F_rest) mF → q ∈ mF) :=
      hp'.mono (fun _ h => h) fun q hq => by
        rcases hq with rfl | rfl | h1 | hF
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr fun _ hmF =>
            sep_mem_of_left (by fperm hmF : ((F_outer ⋆ F_rest) ⋆ _) _) hF))
    have hFinish : ∀ (hi' mi' rj' : BitVec 64) (m4 : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
         (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
              (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
                (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr'
            0#32 1#32 1#32
            envP envVer ⋆
          (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st' hBag' ⋆
          F_outer ⋆ F_rest)) m4 → Q (rawR, ()) m4 := fun hi' mi' rj' m4 hm4 =>
      hQ rawR werr' envData' st' ex' hBag' m4 hpOut hEnv' hWerr' hRes'
        (by
          have hP := sep_mono (P := lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi' mi' rj')
            (P' := fun mH => ∃ hi'' mi'' rj'',
              lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi'' mi'' rj'' mH)
            (fun _ hx => ⟨hi', mi', rj', hx⟩) hm4; fperm hP)
    refine ⟨pAccelCb, actx, 1#32, 1#32, hits, misses, rej, _, by framecalc using hm3, ?_⟩
    by_cases hr0 : rawR = 0#64
    · rw [ite_eq_left hr0]; subst hr0; rw [ite_eq_right hRaw0]
      refine ⟨werr', _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm3; framecalc using hm3,
        ?_⟩
      by_cases hw0 : werr' = 0#32
      · rw [ite_eq_left hw0]; intro m4 hm4
        exact hFinish hits (misses + 1#64) rej m4 (by framecalc using hm4)
      · rw [ite_eq_right hw0]; intro m4 hm4
        exact hFinish hits misses rej m4 (by framecalc using hm4)
    · rw [ite_eq_right hr0]
      rcases hRes' with h0 | ⟨outE, houtDen, houtNs, houtGnd⟩; · exact absurd h0 hr0
      rw [ite_eq_right (by rw [houtNs]; decide)]
      obtain ⟨rHdr, _, hrDataAt⟩ :=
        UnivModeVTotalSafeRo.lkDecodeInv_exprObjDataAt (m := m3) (by framecalc using hm3) houtDen
      refine ⟨rHdr, outE.data, hrDataAt, ?_⟩
      rw [ite_eq_right (by rw [houtGnd]; decide)]
      intro m4 hm4; exact hFinish (hits + 1#64) misses rej m4 (by framecalc using hm4)

private theorem disp_tcAccelDispatch_afterInit (ro : RoState) (bins : List VerifiedNativeBin)
    (Ψ : CodeSpecEnv)
    {tc e stPtr rt envP fuel0 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
     singH rsl ev roH pm cw cs sbaH zbaH u64H pExec curE1 curE2 curNm raw cver : BitVec 64}
    {curErr curPad : BitVec 32} {cap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {H : LkHeapMap} {rawMap : RawMap} {restExt R_rest hBag : Bag}
    {rawOuter : AllocMap} {F_outer F_rest : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]}
    (hHk0 : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hraw0 : raw ≠ 0#64) (hrawNone : rawMap raw = none) (h96Cap : 96 ≤ cap)
    (hfitRaw : cap ≤ 2 ^ 64)
    (hrawLive : lkDecodeModel.rawLive (H, rawMap.insert raw cap) raw cap cap)
    (hRawPres01 : ∀ q sz tk, lkDecodeModel.rawLive (H, rawMap) q sz tk →
      lkDecodeModel.rawLive (H, rawMap.insert raw cap) q sz tk)
    (hOk : SfV2MemSafeAccelReachExtEnvOk ro bins Ψ rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
      restExt rawOuter F_outer)
    (hE : e ≠ 0#64 → isTaggedScalar e = false →
      ∃ eE : LkExpr, lkDecodeModel.den (H, rawMap.insert raw cap) e (.expr eE))
    (hEnv1 : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv (H, rawMap.insert raw cap) envP envData ∧
      sfEnvDepthOk (H, rawMap.insert raw cap) envData)
    (hm2 : (lkDecodeModel.inv rt (H, rawMap.insert raw cap)
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
          (bagAdd hBag (bagAdd restExt R_rest))) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0
        0#32 0#32 1#32 1#32 envP cver ⋆
      region (raw + 96#64) (cap - 96) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData.mem (H, rawMap.insert raw cap) envP) ⋆
      (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) (H, rawMap.insert raw cap) hBag ⋆
      F_outer ⋆ F_rest) m2)
    (hOut : ∀ (res : BitVec 64) (curErr' : BitVec 32) (envData' : LkDecodeEnvData)
        (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn (H, rawMap) st' (bagAdd restExt R_rest)
        (fun q => q = tcSt ∨ (envP ≠ 0#64 ∧ q = envP) ∨
          ∀ mF, (F_outer ⋆ F_rest) mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
              (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st' hBag' ⋆
        F_outer ⋆ F_rest) m' →
      Q (res, ()) m') :
    lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
      (fun (r, ()) m3 =>
        ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
          (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
          (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
          (cell64 (tc + 64#64) fuelOld ⋆
            TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL fuelNew werr
              uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
          ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
            c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
              if werr ≠ 0#32 then
                let ec := lkWhnfErrToTcErr werr
                if r ≠ 0#64 then
                  lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                    lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                      (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)
                else lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                  (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
              else Q (r, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
  let st1 : DecodeSt := (H, rawMap.insert raw cap)
  let F_in : Mem 64 → Prop :=
    region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
    cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
    lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
    cell64 (tc + 104#64) hooks ⋆ F_rest
  refine hOk.2 envP cver raw e fuel0 envData st1 R_rest hBag F_in m2 _ hHk0 hCb0 hraw0 hE hEnv1
    (by dsimp only [F_in, st1]; framecalc using hm2)
    fun r werr' envD' st2 ex' hBag' m3 hp12 hEnv2 hWerr2 hRes2 hm3 => ?_
  refine ⟨fuel0, fuel0, werr', envP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, envP, cver,
    0#32, 1#32, 1#32, _, by dsimp only [F_in] at hm3; framecalc using hm3, fun m4 hm4 => ?_⟩
  have hraw2 : lkDecodeModel.rawLive st2 raw cap cap :=
    hp12.2 raw cap cap (Or.inr (Or.inl rfl)) hrawLive
  have hm4Reg : (lkDecodeModel.inv rt st2
        (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
            (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
      region raw cap ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st2 hBag' ⋆
      (if envP = 0#64 then emp else envD'.mem st2 envP) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
      F_outer ⋆ F_rest) m4 := by
    have hmg : ((region raw 96 ⋆ region (raw + 96#64) (cap - 96)) ⋆
        (lkDecodeModel.inv rt st2
            (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
              (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
                (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
          SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
            rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st2 hBag' ⋆
          (if envP = 0#64 then emp else envD'.mem st2 envP) ⋆
          cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
          cell64 (tc + 64#64) fuel0 ⋆
          lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
          cell64 (tc + 104#64) hooks ⋆
          (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
          F_outer ⋆ F_rest)) m4 := by framecalc using hm4
    rw [region_merge_eq (a := raw) (n1 := 96) (n2 := cap - 96) (n := cap)
      (Nat.add_sub_of_le h96Cap) hfitRaw] at hmg
    framecalc using hmg
  obtain ⟨mReg, mRest4, huR4, hdR4, hmReg, hmRest4⟩ := sep_iff.mp (by fperm hm4Reg :
    (region raw cap ⋆
      (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st2 hBag' ⋆
       ((if envP = 0#64 then emp else envD'.mem st2 envP) ⋆
        (lkDecodeModel.inv rt st2
            (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
              (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
                (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
         cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
         F_outer ⋆ F_rest)))) m4)
  obtain ⟨mC, mRest4b, huC4, hdC4, hmC4, hmRest4b⟩ := sep_iff.mp hmRest4
  obtain ⟨mE, mRest4c, huE4, hdE4, hmE4, hmRest4c⟩ := sep_iff.mp hmRest4b
  have hRawInReg : raw ∈ mReg := mem_dom_of_region_pos (by omega) hmReg
  have hNotInRest : raw ∉ mRest4 := fun h =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdR4 raw)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hRawInReg, h⟩)
  have hNotInC : ∀ q, q ∈ mC → q ≠ raw := fun q hq heq => by
    subst heq
    exact hNotInRest (by
      rw [← huC4, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq)
  have hNotInE : ∀ q, q ∈ mE → q ≠ raw := fun q hq heq => by
    subst heq; exact hNotInRest (by
      rw [← huC4, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
      rw [← huE4, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl hq)
  have hm4Pin : (lkDecodeModel.inv rt st2
        (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
            (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
      region raw cap ⋆
      (Eq mC ⋆ Eq mE ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
       cell64 (tc + 64#64) fuel0 ⋆
       lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
       cell64 (tc + 104#64) hooks ⋆
       (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
       F_outer ⋆ F_rest)) m4 := by
    have h0 := sep_iff.mpr ⟨mReg, mRest4, huR4, hdR4, hmReg,
      sep_iff.mpr ⟨mC, mRest4b, huC4, hdC4, rfl,
        sep_iff.mpr ⟨mE, mRest4c, huE4, hdE4, rfl, hmRest4c⟩⟩⟩
    framecalc using h0
  refine lkDecodeMheapFree_raw hraw2 hm4Pin fun st3 m5 hp23 hm5 => ?_
  have hwf3 : LkHeapWf st3.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
  have hCtx3 : SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
      singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
      (bagAdd restExt R_rest) st3 hBag' mC :=
    sfV2AccelCtxInv_local hmC4
      ⟨fun q v hq hd => hp23.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))) hd,
       fun q sz tk hq hl => hp23.2 q sz tk (hNotInC q hq) hl⟩
  have hEsNe : envP ≠ 0#64 → envD'.es ≠ 0#64 → envD'.es ≠ raw := fun hp hes => by
    have hCapPos : 0 < envD'.cap.toNat := ((hEnv2 hp).1.2.2 hes).1
    rw [ite_eq_right hp] at hmE4; unfold LkDecodeEnvData.mem at hmE4; rw [ite_eq_right hes] at hmE4
    cases htk : envD'.tokEs with
    | none => rw [htk] at hmE4; exact False.elim hmE4
    | some allocSz =>
      rw [htk] at hmE4; rcases hmE4 with ⟨hsl, _, hsp⟩
      have hEsIn : envD'.es ∈ mE := by
        obtain ⟨mS, _, huS, _, hS, _⟩ := sep_iff.mp (by fperm hsp :
          (lkEnvSlots envD'.es envD'.slots ⋆
           (lkEnvFullMem envP envD'.es envD'.cap envD'.len envD'.tombs envD'.qi envD'.tl
              envD'.ver 0#64 envD'.upGen ⋆
            lkDecodeModel.rawSlack envD'.es (envD'.cap.toNat * 32) allocSz)) mE)
        cases hls : envD'.slots with
        | nil => rw [hls] at hsl; simp at hsl; omega
        | cons hd tl =>
          rw [hls] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
          have h0 := sep_mem_of_left (by fperm hS :
            (cell64 envD'.es hd.name ⋆
              (cell64 (envD'.es + 8#64) hd.hash ⋆ cell64 (envD'.es + 16#64) hd.cinfo ⋆
               cell64 (envD'.es + 24#64) hd.state ⋆ lkEnvSlots (envD'.es + 32#64) tl)) mS)
            fun _ => cell64_mem_base
          rw [← huS, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0
      exact hNotInE envD'.es hEsIn
  have hEnv3Mem : (if envP = 0#64 then emp else envD'.mem st3 envP) mE := by
    by_cases hp : envP = 0#64
    · rw [ite_eq_left hp] at hmE4 ⊢; exact hmE4
    · rw [ite_eq_right hp] at hmE4 ⊢; unfold LkDecodeEnvData.mem at hmE4 ⊢
      by_cases hes : envD'.es = 0#64
      · rw [ite_eq_left hes] at hmE4 ⊢; exact hmE4
      · rw [ite_eq_right hes] at hmE4 ⊢
        cases htk : envD'.tokEs with
        | none => rw [htk] at hmE4; exact False.elim hmE4
        | some allocSz =>
          rw [htk] at hmE4; exact ⟨hmE4.1, hp23.2 _ _ _ (hEsNe hp hes) hmE4.2.1, hmE4.2.2⟩
  have hEnv3Safe : envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st3 envP envD' ∧
      sfEnvDepthOk st3 envD' ∧ envD'.bag = envData.bag := fun hp => by
    obtain ⟨hES2, hDep2, hbg2⟩ := hEnv2 hp
    refine ⟨sfSafeEnvInv_preserve (KeepRaw := fun _ => False) hES2
        ⟨fun q v hq hd => hp23.1 q v (by
            rw [ite_eq_right hp]
            exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) hd,
          fun _ _ _ h => False.elim h⟩ hwf3,
      sfV2EnvDepthOk_preserve hES2 hDep2 hwf3 (fun q v hq hd => hp23.1 q v (by
        rw [ite_eq_right hp]
        exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) hd),
      hbg2⟩
  have hpAll : LkDecodePreservesOn (H, rawMap) st3 (bagAdd restExt R_rest)
      (fun q => q = tcSt ∨ (envP ≠ 0#64 ∧ q = envP) ∨
        ∀ mF, (F_outer ⋆ F_rest) mF → q ∈ mF) := by
    refine ⟨fun q v hq hd => hp23.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
        (bagAdd_pos_right hq)))) (hp12.1 q v hq hd),
      fun q sz tk hq hl => ?_⟩
    have hqNe : q ≠ raw := fun heq => by
      dsimp only [lkDecodeModel, lkDecodeRawLive] at hl; subst heq; rw [hrawNone] at hl; cases hl.1
    have hqIn : q = tcSt ∨ q = raw ∨ (envP ≠ 0#64 ∧ q = envP) ∨
        ∀ mF, (F_outer ⋆ F_in) mF → q ∈ mF := by
      rcases hq with rfl | h1 | hF
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by
            dsimp only [F_in] at hmF
            fperm hmF : ((F_outer ⋆ F_rest) ⋆
              (region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
               cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
               lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
               cell64 (tc + 104#64) hooks)) mF) hF))
    exact hp23.2 q sz tk hqNe (hp12.2 q sz tk hqIn (hRawPres01 q sz tk hl))
  have hRes3 : r = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st3 r (.expr outE) ∧
      isTaggedScalar r = false ∧ lkDataIsGround outE.data = true := by
    rcases hRes2 with rfl | ⟨outE, hd, hns, hgd⟩
    · exact Or.inl rfl
    · by_cases hr0 : r = 0#64; · exact Or.inl hr0
      exact Or.inr ⟨outE, hp23.1 r (.expr outE)
        (by rw [ite_eq_right hr0]; exact bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))) hd,
        hns, hgd⟩
  have hm5Rest : (lkDecodeModel.inv rt st3
        (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
            (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envD'.mem st3 envP) ⋆
      (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st3 hBag' ⋆
      F_outer ⋆ F_rest) m5 := by
    have h1 : (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
          singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st3 hBag' ⋆
        (Eq mE ⋆
         lkDecodeModel.inv rt st3
           (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
             (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
               (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
         F_outer ⋆ F_rest)) m5 :=
      sep_mono (P := Eq mC) (fun _ hx => hx ▸ hCtx3) (by framecalc using hm5)
    have h2 : ((if envP = 0#64 then emp else envD'.mem st3 envP) ⋆
        (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
          singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st3 hBag' ⋆
         lkDecodeModel.inv rt st3
           (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
             (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
               (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
         cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
         cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
         F_outer ⋆ F_rest)) m5 :=
      sep_mono (P := Eq mE) (fun _ hx => hx ▸ hEnv3Mem) (by fperm h1)
    fperm h2
  by_cases hwne : werr' ≠ 0#32
  · rw [ite_eq_left hwne]
    have hrZ : r = 0#64 := hWerr2 hwne
    rw [ite_eq_right (by rw [hrZ]; decide : ¬ r ≠ 0#64)]
    refine disp_tcSetErr_zero (R := lkDecodeModel.inv rt st3
        (bagAdd ex' (bagAdd (if r = 0#64 then bagEmpty else bagSingle r)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
            (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆ cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envD'.mem st3 envP) ⋆
      (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st3 hBag' ⋆ F_outer ⋆ F_rest)
      (by framecalc using hm5Rest) fun ce' m6 hm6 => ?_
    exact hOut 0#64 ce' envD' st3 ex' hBag' m6 hpAll hEnv3Safe (Or.inl rfl)
      (by rw [hrZ] at hm6; framecalc using hm6)
  · rw [ite_eq_right hwne]
    exact hOut r curErr envD' st3 ex' hBag' m5 hpAll hEnv3Safe hRes3 hm5Rest

/-- **Live-Hook `lk_tc_accel_dispatch` Discharge over `SfV2AccelExtInv`
(`lkTcAccelDispatch_v2_reachExtEnv_ok`):**
discharges live `lkTcAccelDispatchSpec Ψ (tc, e, ())` directly from `SfV2MemSafeAccelReachExtEnvOk`
(allocating/freeing the 96-byte `LkWhnfCtx` via `lkDecodeMheapMalloc_keepH` +
  `lkDecodeMheapFree_raw`,
preserving `SfV2AccelCtxInv` and `envData.mem st envP`)! -/
theorem lkTcAccelDispatch_v2_reachExtEnv_ok (ro : RoState) (bins : List VerifiedNativeBin)
    (Ψ : CodeSpecEnv)
    {tc e stPtr rt envP fuel0 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl
     singH rsl ev roH pm cw cs sbaH zbaH u64H pExec curE1 curE2 curNm : BitVec 64}
    {curErr curPad : BitVec 32}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {restExt R_rest hBag : Bag}
    {rawOuter : AllocMap} {F_outer F_rest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hHk0 : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hOk : SfV2MemSafeAccelReachExtEnvOk ro bins Ψ rt hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
      restExt rawOuter F_outer)
    (hE : e ≠ 0#64 → isTaggedScalar e = false → ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE))
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
               (bagAdd hBag (bagAdd restExt R_rest))) ⋆
           cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
           cell64 (tc + 104#64) hooks ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           (fun mH => ∃ hits misses rej,
             lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej mH) ⋆
           SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
             rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
             (bagAdd restExt R_rest) st hBag ⋆
           F_outer ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (curErr' : BitVec 32) (envData' : LkDecodeEnvData)
        (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' (bagAdd restExt R_rest)
        (fun q => q = tcSt ∨ (envP ≠ 0#64 ∧ q = envP) ∨
          ∀ mF, (F_outer ⋆ F_rest) mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (res = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' res (.expr outE) ∧
        isTaggedScalar res = false ∧ lkDataIsGround outE.data = true) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if res = 0#64 then bagEmpty else bagSingle res)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag)
              (bagAdd hBag' (bagAdd restExt R_rest))))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        (fun mH => ∃ hits' misses' rej',
          lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits' misses' rej' mH) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st' hBag' ⋆
        F_outer ⋆ F_rest) m' → Q (res, ()) m') :
    lkCps (lkTcAccelDispatchSpec Ψ) (tc, e, ()) Q m := by
  obtain ⟨mHk, mR0, hu0, hd0, ⟨hits, misses, rej, hmHk⟩, hmR0⟩ := sep_iff.mp (by fperm hm :
    ((fun mH => ∃ hits misses rej,
      lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej mH) ⋆
     (lkDecodeModel.inv rt st
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
          (bagAdd hBag (bagAdd restExt R_rest))) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData.mem st envP) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st hBag ⋆
      F_outer ⋆ F_rest)) m)
  have hm1 : (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem st envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st hBag ⋆
        F_outer ⋆ F_rest)) m := sep_iff.mpr ⟨mHk, mR0, hu0, hd0, hmHk, hmR0⟩
  have hRet0 : ∀ (hi mi rj : BitVec 64) (ce' : BitVec 32) (mX : Mem 64),
      (lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj ⋆
       (lkDecodeModel.inv rt st
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) ce' curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem st envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st hBag ⋆
        F_outer ⋆ F_rest)) mX → Q (0#64, ()) mX := fun hi mi rj ce' mX hmX =>
    hOut 0#64 ce' envData st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (Or.inl rfl)
      (by simp only [↓reduceIte, bagAdd_empty_left]
          have hP := sep_mono (P := lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj)
            (P' := fun mH => ∃ hi' mi' rj',
              lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi' mi' rj' mH)
            (fun _ hx => ⟨hi, mi, rj, hx⟩) hmX; fperm hP)
  dsimp only [lkTcAccelDispatchSpec, lkCps]
  refine ⟨hooks, _, by framecalc using hm1, ?_⟩; rw [ite_eq_right hHk0]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
  by_cases hbadE : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbadE]; intro m2 hm2; exact hRet0 hits misses (rej + 1#64) curErr m2 hm2
  rw [ite_eq_right hbadE]
  have ⟨he0, hsc⟩ := not_or.mp hbadE
  obtain ⟨eE, heDen⟩ := hE he0 (Bool.eq_false_iff.mpr hsc)
  obtain ⟨eHdr, _, heDataAt⟩ :=
    UnivModeVTotalSafeRo.lkDecodeInv_exprObjDataAt (m := m) (by framecalc using hm1) heDen
  obtain ⟨Re, hmEHdr⟩ : ∃ Re, (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m := by
    obtain ⟨R1, h1⟩ := heDataAt; exact ⟨_, by framecalc using h1⟩
  refine ⟨eHdr, Re, hmEHdr, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; intro m2 hm2; exact hRet0 hits misses (rej + 1#64) curErr m2 hm2
  rw [ite_eq_right htag5]; refine ⟨eE.data, heDataAt, ?_⟩
  by_cases hgndE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgndE]; intro m2 hm2; exact hRet0 hits misses (rej + 1#64) curErr m2 hm2
  rw [ite_eq_right hgndE]
  refine ⟨stPtr, rt, _, by framecalc using hm1, ?_⟩
  rcases st with ⟨H, rawMap⟩
  let F_mal : Mem 64 → Prop :=
    lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
    cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
    cell64 (tc + 64#64) fuel0 ⋆
    lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
    cell64 (tc + 104#64) hooks ⋆
    (if envP = 0#64 then emp else envData.mem (H, rawMap) envP) ⋆
    SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
      (bagAdd restExt R_rest) (H, rawMap) hBag ⋆
    F_outer ⋆ F_rest
  refine lkDecodeMheapMalloc_keepH (R := F_mal) (by dsimp only [F_mal]; framecalc using hm1)
    (fun m1 hm1O => by
      dsimp only; rw [ite_eq_left rfl]; dsimp only [F_mal] at hm1O
      exact disp_tcSetErr_zero (R := lkDecodeModel.inv rt (H, rawMap)
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
            (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆ cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem (H, rawMap) envP) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) (H, rawMap) hBag ⋆ F_outer ⋆ F_rest)
        (by framecalc using hm1O) fun ce' m2 hm2 =>
          hRet0 hits misses rej ce' m2 (by framecalc using hm2))
    fun raw cap m1 hraw0 hrawNone h96Cap _ hfitRaw hrawLive hm1M => ?_
  dsimp only; rw [ite_eq_right hraw0]; dsimp only [F_mal] at hm1M
  have hraw96 : (96#64 : BitVec 64).toNat = 96 := rfl
  rw [hraw96] at hm1M h96Cap
  let st1 : DecodeSt := (H, rawMap.insert raw cap)
  have hRawPres01 : ∀ q sz tk, lkDecodeModel.rawLive (H, rawMap) q sz tk →
      lkDecodeModel.rawLive st1 q sz tk := fun q sz tk hl => by
    dsimp only [lkDecodeModel, lkDecodeRawLive, st1] at hl ⊢
    have hne : q ≠ raw := fun heq => by subst heq; rw [hrawNone] at hl; cases hl.1
    exact ⟨by rw [AllocMap.insert_ne _ hne]; exact hl.1, hl.2⟩
  have hEnv1 : envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st1 envP envData ∧
      sfEnvDepthOk st1 envData := fun hp =>
    ⟨sfSafeEnvInv_preserve (KeepRaw := fun _ => True) (hEnvSafe hp).1
        ⟨fun _ _ _ hd => hd, fun q sz tk _ hl => hRawPres01 q sz tk hl⟩
        (lkDecodeInv_to_twoZoneExt_rc (m := m1) (st := (H, rawMap.insert raw cap))
          (by dsimp only [F_mal]; fperm hm1M :
            (lkDecodeModel.inv rt (H, rawMap.insert raw cap)
                (bagAdd (if envP = 0#64 then bagEmpty else envData.bag)
                  (bagAdd hBag (bagAdd restExt R_rest))) ⋆
              (region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆ F_mal)) m1)).2.2.1,
     (hEnvSafe hp).2⟩
  have hm1St1 : (lkDecodeModel.inv rt st1
        (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag (bagAdd restExt
          R_rest))) ⋆
      region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
      cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
      cell64 (tc + 64#64) fuel0 ⋆
      lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
      cell64 (tc + 104#64) hooks ⋆
      (if envP = 0#64 then emp else envData.mem st1 envP) ⋆
      (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
      SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
        rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd restExt R_rest) st1 hBag ⋆
      F_outer ⋆ F_rest) m1 := by
    let R_st1 : Mem 64 → Prop :=
      lkDecodeModel.inv rt st1
          (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag (bagAdd restExt
            R_rest))) ⋆
        region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
        cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
        cell64 (tc + 64#64) fuel0 ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (if envP = 0#64 then emp else envData.mem (H, rawMap) envP) ⋆ F_outer ⋆ F_rest
    have hP0 : ((fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
        (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) (H, rawMap) hBag ⋆ R_st1)) m1 :=
      sep_mono (P := lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hits misses rej)
        (fun _ hx => ⟨hits, misses, rej, hx⟩) (by dsimp only [R_st1]; framecalc using hm1M)
    have hCtx1 : (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st1 hBag ⋆
        ((fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
          R_st1)) m1 :=
      sep_mono
        (P := SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) (H, rawMap) hBag)
        (fun _ hx => sfV2AccelCtxInv_local (st' := st1) hx
          ⟨fun _ _ _ hd => hd, fun q sz tk _ hl => hRawPres01 q sz tk hl⟩) (by fperm hP0)
    dsimp only [R_st1] at hCtx1
    by_cases hp : envP = 0#64
    · simp only [ite_eq_left hp] at hCtx1 ⊢; framecalc using hCtx1
    · simp only [ite_eq_right hp] at hCtx1 ⊢
      have hE : (envData.mem st1 envP ⋆
          (SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
            (bagAdd restExt R_rest) st1 hBag ⋆
           (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
           lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag (bagAdd restExt R_rest))) ⋆
           region raw 96 ⋆ region (raw + 96#64) (cap - 96) ⋆
           cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ cell64 (stPtr + 16#64) envP ⋆
           cell64 (tc + 64#64) fuel0 ⋆
           lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
           cell64 (tc + 104#64) hooks ⋆ F_outer ⋆ F_rest)) m1 :=
        disp_env_preserve_mem hRawPres01 (by framecalc using hCtx1)
      framecalc using hE
  -- Dispatch `envP = 0` vs `envP ≠ 0`!
  refine ⟨envP, fuel0, ?_⟩
  by_cases hp : envP = 0#64
  · subst hp; simp only [↓reduceIte] at hm1St1
    refine ⟨lkDecodeModel.inv rt st1 (bagAdd bagEmpty (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        region (raw + 96#64) (cap - 96) ⋆ cell64 stPtr rt ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st1 hBag ⋆
        F_outer ⋆ F_rest, ?_⟩
    rw [ite_eq_left rfl]
    refine ⟨by framecalc using hm1St1, fun m2 hm2 =>
      disp_tcAccelDispatch_afterInit ro bins Ψ (curErr := curErr) (cver := 0#64) (hBag := hBag)
        hHk0 hCb0 hraw0 hrawNone h96Cap (by omega) hrawLive hRawPres01 hOk hE hEnv1
        (by simp only [↓reduceIte]; framecalc using hm2) hOut⟩
  · simp only [ite_eq_right hp] at hm1St1
    obtain ⟨mE1, mO1, huE1, hdE1, hE1, hO1⟩ := sep_iff.mp (by fperm hm1St1 :
      (envData.mem st1 envP ⋆ _) m1)
    obtain ⟨Rver, hVer⟩ := envData.ver_cell hE1
    obtain ⟨mV, mEnvRest, huV, hdV, hmV, _⟩ := sep_iff.mp hVer
    refine ⟨Eq mEnvRest ⋆
        lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag (bagAdd restExt R_rest))) ⋆
        region (raw + 96#64) (cap - 96) ⋆ cell64 stPtr rt ⋆
        lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
        cell64 (tc + 104#64) hooks ⋆
        (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
        SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
          rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
          (bagAdd restExt R_rest) st1 hBag ⋆
        F_outer ⋆ F_rest, ?_⟩
    rw [ite_eq_right hp]
    refine ⟨envData.ver, by
      have hV' : (cell64 (envP + 40#64) envData.ver ⋆ Eq mEnvRest) mE1 :=
        sep_iff.mpr ⟨mV, mEnvRest, huV, hdV, hmV, rfl⟩
      have hC := sep_iff.mpr ⟨mE1, mO1, huE1, hdE1, hV', hO1⟩; framecalc using hC,
      fun m2 hm2 => ?_⟩
    have hRestore : ∀ mx, (cell64 (envP + 40#64) envData.ver ⋆ Eq mEnvRest) mx →
        envData.mem st1 envP mx := fun mx hmx => by
      obtain ⟨mv', mr', huv', _, hmv', hmr'⟩ := sep_iff.mp hmx; subst hmr'
      have heq : mv' = mV := by
        change _ = mv' at hmv'; change _ = mV at hmV; exact hmv'.symm.trans hmV
      rw [← huv', heq, huV]; exact hE1
    have hm2' : (envData.mem st1 envP ⋆
        (lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag (bagAdd restExt R_rest))) ⋆
         TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0
           0#32 0#32 1#32 1#32 envP envData.ver ⋆
         region (raw + 96#64) (cap - 96) ⋆ cell64 tc stPtr ⋆ cell64 stPtr rt ⋆
         cell64 (stPtr + 16#64) envP ⋆ cell64 (tc + 64#64) fuel0 ⋆
         lkKernelDiagMem (tc + 72#64) curErr curPad curE1 curE2 curNm ⋆
         cell64 (tc + 104#64) hooks ⋆
         (fun mH => ∃ hi mi rj, lkAccelHooksMem hooks pAccelCb actx 0#32 1#32 hi mi rj mH) ⋆
         SfV2AccelCtxInv ro bins rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
           rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
           (bagAdd restExt R_rest) st1 hBag ⋆ F_outer ⋆ F_rest)) m2 :=
      sep_mono (P := cell64 (envP + 40#64) envData.ver ⋆ Eq mEnvRest) hRestore
        (by framecalc using hm2)
    exact disp_tcAccelDispatch_afterInit ro bins Ψ (curErr := curErr) (cver := envData.ver)
      (hBag := hBag) hHk0 hCb0 hraw0 hrawNone h96Cap (by omega) hrawLive hRawPres01 hOk hE hEnv1
      (by simp only [ite_eq_right hp]; framecalc using hm2') hOut

/-! ## 3. Direct MR 128 `SfMemSafeAccelReachExtOk` Bridge over `SfV2AccelExtInv` -/

/-- **Direct MR 128 `SfMemSafeAccelReachExtOk` Miss-Only Bridge over `SfV2AccelExtInv`
(`sfMemSafeAccelReachExtOk_v2Ext_of_cb`):**
takes `hCbMiss` (a zero-side-effect miss-only `Ψ pAccelCb` callback over `SfV2AccelExtInv`) to
discharge MR 128's `SfMemSafeAccelReachExtOk cfg Ψ rawBase (SfV2AccelExtInv ...)` for direct
plug-in into `UnivV2AccelTcSafeTopBridge.lkSfV2Ad{Check,EnsureSort,IsProp,IsDefEq}_budgetApi_rawExt`
with `hooks ≠ 0#64`. Live hit/miss `lk_sf_v2_accel_cb` goes through `SfV2MemSafeAccelReachExtEnvOk`
/ `lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok` (5-arg `lk_sf_v2_native_bin5_cb` total safety and
env-exposing MR 128 plug-in land in immediate follow-up `S2-D-Plug`). -/
theorem sfMemSafeAccelReachExtOk_v2Ext_of_cb (ro : RoState) (bins : List VerifiedNativeBin)
    (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {restExt : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbMiss : ∀ (raw e : BitVec 64) (m : Mem 64) (Q : Post [i64]),
      Q (0#64, ()) m →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] (cfg.rt, raw, e, actx, ()) m Q (fun _ _ _ _ => False)) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (SfV2AccelExtInv ro bins cfg.rt cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords restExt rawOuter
        F_outer) := by
  let v2Ext := SfV2AccelExtInv ro bins cfg.rt cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords restExt
    rawOuter F_outer
  have hUnpExt : ∀ {H R_ext A_ext mExt}, v2Ext H R_ext A_ext mExt →
      ∃ hits misses rej F_ext,
        (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆ F_ext) mExt ∧
        ∀ hi' mi' rj' mExt',
          (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext) mExt' →
          v2Ext H R_ext A_ext mExt' := by
    intro H R_ext A_ext mExt hExt
    rcases hExt with ⟨hFrO, rawSt, hBag, hits, misses, rej, mvTc, mvEnv,
      t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
      hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
      hDen, hU64D, hSbaD, hZbaD, hShD, hRoots, hMvInv, hm⟩
    exact ⟨hits, misses, rej, _, by fperm hm, fun hi' mi' rj' mExt' hm' =>
      ⟨hFrO, rawSt, hBag, hi', mi', rj', mvTc, mvEnv,
        t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
        nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
        hReq, hAeq, hBagEq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
        hPins, hNp1, hNpLe, hPesL, hTbl, hBins1, hBinsLe, hSingH, hShL, hSba, hZba, hU64, hExec,
        hDen, hU64D, hSbaD, hZbaD, hShD, hRoots, hMvInv, by fperm hm'⟩⟩
  refine ⟨fun H R_ext A_ext mExt hExt =>
      let ⟨hits, misses, rej, F_ext, hm, hRep⟩ := hUnpExt hExt
      ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, F_ext, hm,
        fun rj' mExt' hm' => hRep hits misses rj' mExt' hm'⟩, ?_⟩
  intro H R_loc0 R_ext R A_ext A raw e eE fuel0 mExt mEnv F_rest m Q
  dsimp only
  intro hExt hmEnv hDisjBE hDisjBA hDisjEA _ _ hwf hnd hmd hmpz hmpzLe hB hcsSz hrc hLive he _ hm
    hQ
  obtain ⟨hits, misses, rej, F_ext, hmExt, hRepExt⟩ := hUnpExt hExt
  have hmH : (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32
        cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m := by
    have h0 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExt) (by fperm hm)
    fperm h0
  have hRet0 : ∀ hi' mi' rj' m',
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
          0#32 1#32 1#32
          cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m' →
        Q (0#64, ()) m' := fun hi' mi' rj' m' hm' => by
    obtain ⟨mE', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
      ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext) ⋆ _) m')
    refine hQ 0#64 H R_ext A_ext mE' mEnv m' fuel0 0#32 cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
      cfg.envP cfg.envVer 0#32 1#32 1#32 (LkHeapLeOn.refl _ _) (Nat.le_refl _)
      (fun _ => rfl) (hRepExt hi' mi' rj' mE' hmE') hmEnv (fun _ _ _ hq => hq) hDisjBE hDisjEA hwf
      hnd hmd hmpz hmpzLe (by simpa using hB) hcsSz (by simpa using hrc) (by simpa using hLive)
      (fun h => absurd rfl h) ?_
    have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', rfl, hmR'⟩; fperm h0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
    ite_eq_right hHk0]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmH, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
  have hExprProps : ∀ {p : BitVec 64} {ex : LkExpr}, LiveExprIn H p ex →
      p ≠ 0#64 ∧ isTaggedScalar p = false := fun hex =>
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.1⟩
  have heP := hExprProps he
  rw [ite_eq_right (by rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h)]
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  obtain ⟨eHdr, Re, hmED⟩ := lkLiveHeapInv_extract_expr_data hinv he
  refine ⟨eHdr, _, by fperm hmED, ?_⟩
  by_cases htag5 : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag5]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right htag5]; refine ⟨eE.data, ⟨Re, hmED⟩, ?_⟩
  by_cases hgrE : lkDataIsGround eE.data = false
  · rw [ite_eq_left hgrE]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrE]
  have htag5Eq : eHdr.tag = 5#8 := Classical.not_not.mp htag5
  have hApp : ∃ fp ap f a, LkTwoZoneCtor H LkPersistMap.empty e 5 [fp, ap]
      (scalarToBytes i64 (LkExpr.app f a).data) ∧ LiveExprIn H ap a := by
    have hTagNE : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 5 → LkTwoZoneCtor H LkPersistMap.empty e t objs sc → False := by
      intro t objs sc ht hc
      obtain ⟨hdr', _, htg', _, _, hmH'⟩ := liveCtor_sep hinv hc
      have hEq := leanObjHdr_tag_det (by fperm hmH') (by fperm hmED)
      rw [hEq, htag5Eq] at htg'; exact ht htg'.symm
    cases eE with
    | app f a => rcases he with ⟨fp, ap, hc, _, ha⟩; exact ⟨fp, ap, f, a, hc, ha⟩
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
      rcases he with ⟨_, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | const _ _ | mdata _ _ =>
      rcases he with ⟨_, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
    | letE _ _ _ _ _ =>
      rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hTagNE (by decide) hc)
  obtain ⟨fp, ap, f, a, hcApp, ha⟩ := hApp
  obtain ⟨Ra, hmAp⟩ := liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
  refine ⟨ap, Ra, hmAp, ?_⟩
  have haP := hExprProps ha
  rw [ite_eq_right (by rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h)]
  obtain ⟨aHdr, RaD, hmAD⟩ := lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrA]; intro m1 hm1
  refine hCbMiss raw e m1 _ ?_
  refine ⟨pAccelCb, actx, 1#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
  rw [ite_eq_left rfl]
  by_cases hraw0 : raw = 0#64
  · rw [ite_eq_left hraw0]; exact hRet0 hits (misses + 1#64) rej
  · rw [ite_eq_right hraw0]
    refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm1; fperm hm1, ?_⟩
    rw [ite_eq_left rfl]; exact hRet0 hits (misses + 1#64) rej

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2AccelCb_total_safe
#assert_std3 SfV2MemSafeAccelReachExtEnvOk
#assert_std3 lkCpp0TryReduceAccelGated_v2_reachExtEnv_ok
#assert_std3 lkTcAccelDispatch_v2_reachExtEnv_ok
#assert_std3 sfMemSafeAccelReachExtOk_v2Ext_of_cb

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeDispatch
