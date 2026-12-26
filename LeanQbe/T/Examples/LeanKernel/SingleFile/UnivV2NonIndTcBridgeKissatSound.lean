/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatWalk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotInit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbLive
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Non-Inductive TC Bridge — Bridge-Closed LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `hAdSound`
(`SingleFile/UnivV2NonIndTcBridgeKissatSound`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Exports **`sfV2KissatMv_hAdSound_nonInd_bridgeClosed`**:
- Discharges ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND
  `quotDecl` for BOTH `quotInit = false` AND `quotInit = true`!) with **REAL LIVE
  `hooks = blk + 400#64 ≠ 0#64`** (NO `hooks = 0#64` shortcut!), full declaration containment
  (`LkEnvContainsDecl ∧ VEnvContainsDecl`), **ZERO `v2NonIndTcBridge`**, **ZERO `hDet`**,
  **ZERO `hCb`**, **ZERO `hJitExec`**, **ZERO `hQuotInitFalse`**, **ZERO `LkMpzAllocClosedOn`**,
  and **ZERO global pin assumptions**,
- Paired with live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
  `lk_tc_accel_dispatch` soundness!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatSound

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.Quot Env.ProofsEnv Env.ProofsEnvMut Env.ProofsUpstreamBase
open Env.AddDecl Env.AddDeclProofs Env.DeclCicBridge Env.InductiveCicBridge
open Env.QuotProofs (SpecMono lkCps lkCps_mono lkExpVoidCps lkExpValCps)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
  hiding lkCps SpecMono lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel)
open UnivArenaDriverWpBase (sfScratchOwn sfScratchPad sfTcStateInitMem)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase (lkExprCheckStructuralSafeSpec)
open UnivLeafUpdQuotSafeUpd (lkEnvUpdateCleanSingleSafeSpec)
open UnivLeafQuotSafeCore (lkEnvAddQuotSafeSpec)
open UnivAddDeclOwned (KeepMetaOnFrame)
open UnivAddDeclIndWpBase (SfScratchOwned SfLiveEnvCore lkSfCtxMem_to_region
  lkAddDeclTcOpsMem_to_region)
open UnivAddDeclIndWp (SfSupportedDecl SfDeclStepExtFrame)
open UnivArenaSnapWpBase UnivArenaSnapWpExprBase UnivArenaSnapWpCleanCore
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg lkEnvLiveMemVerCov)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv)
open UnivTcCbUnifiedBase (sfMasterTcCbClosedEnv)
open UnivTcBudgetStepSoundLift (sfTcCompiledExtEnv)
open UnivMpzBoundLeReach (lkMaskNonTwoZoneObj lkHeapMaskTwoZone)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase UnivTcFullCicCic UnivTcFullCicCic2 UnivTcFullCicCic3 UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken v2BagOfOptPtr v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2EnvExtSplit v2TcClearCachesSpec)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopInvAlignKissatAd4 (v2AdMvKissatRunMem)
open UnivV2Std3GateWpBase UnivV2Std3GateWpTop
open UnivV2IndObsBase (v2ObsCodeSpecMono v2ObsCodeSpecAll v2ObsEnvPostMono v2ObsEnvAll)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2CapstoneSoundStepCore (sfV2Capstone_keepMetaOnFrame_ctxSt)
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinDynCb UnivV2PinDynTop UnivV2PinDynKissat
open UnivV2PinFullLink (kwPinSpecs_noMData_and_not_refl lkEnvPinsMatch_to_lkSfEnvPassesPins)
open UnivV2KissatSoundCbRecog UnivV2KissatSoundCbExec UnivV2KissatSoundCb
open UnivV2KissatSoundCbLive (SfV2KissatLiveTcStateAt sfV2Kissat_tcAccelDispatch_live_sound)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2KissatMvNonIndQuotInit (sfV2Align_addDecl_quot_sound_uncond)
open UnivV2NonIndTcBridgeBase
open UnivV2NonIndTcBridgeStore
open UnivV2NonIndTcBridgeHelpers
open UnivV2NonIndTcBridgeKissat
open UnivV2NonIndTcBridgeKissatWalk
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfL1WpEnv sfDecRealSpec sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2NonIndTcBridgeKissatSound leaked arch imports: {arch.toList}"

/-! ## 1. Low-Level Helpers & Private `thmDecl` Walker -/

private theorem ks_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} (h : S xs m Q (fun _ _ _ _ => False)) : lkCps S xs Q m := h

private theorem ks_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop} {okQ : Mem 64 → Prop}
    (h : S xs m (fun (ok, e, ()) m' => if ok = false then errQ e m' else okQ m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs errQ okQ m := h

private theorem ks_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {m : Mem 64} {errQ : BitVec 32 → Mem 64 → Prop}
    {okQ : Bool → Mem 64 → Prop}
    (h : S xs m (fun (ok, v, e, ()) m' => if ok = false then errQ e m' else okQ v m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs errQ okQ m := h

private theorem ks_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem ks_run_liveHeapInv {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) : LkLiveHeapInv rt H m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hI, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hI.1.2.2.2.2.2.1

private theorem ks_run_errCell {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ R, (cell (t := i32) (opsRaw + 48#64) errSlot ⋆ R) m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  unfold lkAddDeclTcOpsMem at hm; exact ⟨_, by fperm hm⟩

private theorem ks_run_objWf {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨_, hmL⟩ := ks_run_liveHeapInv hRun
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, hWf, _⟩, _⟩ := sep_iff.mp hmL
  exact fun p o hp => (hWf p o hp).2.2.2.2.2.1

private theorem ks_run_pIPCell {ro : RoState} {rt blk envRaw envVer stRaw ctxRaw opsRaw
    pChk pES pIP pDE pAI pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {lkenv : LkEnv} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {td mvTc : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdMvKissatRunMem ro rt blk envRaw envVer stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_outer
      H ext ex mvEnv td mvTc le errSlot m) :
    ∃ R, (cell64 (opsRaw + 16#64) pIP ⋆ R) m := by
  rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm⟩
  unfold lkAddDeclTcOpsMem at hm; exact ⟨_, by fperm hm⟩

private theorem ks_thmDecl_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {tv : LkTheoremVal}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hGate : LkDeclStd3GateOk H2 ed (.thmDecl tv))
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hRawBase : ∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hFrOuterNoSlack : LkExtFramed rawOuter
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hTzRoots : ∀ p o, HeapReach H2 Roots p → H2 p = some o → lkMaskNonTwoZoneObj o = o)
    (hDecl2 : LiveDeclIn H2 declPtr (.thmDecl tv))
    (hRootDecl : Roots declPtr) (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn2 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.thmDecl tv))
    (hCohDecl : ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty tv.value)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (ed.es ≠ 0#64 → ext0 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    lkCWrapVoidSpec
      (lkLeanAddDeclSpec Ψ_ad (fun _ _ _ _ => False)
        (sfLeanAddAxiomGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.thmDecl tv) ∧ VEnvContainsDecl env' (.thmDecl tv) ∧
          LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
          SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let F_out : Mem 64 → Prop :=
    (if ed.cap = 0#64 then emp
     else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
       (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
    sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
    (blk + 400#64) ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw opsRaw RoFrame
  have hinv0 := ks_run_liveHeapInv hRun
  have hrtNe : rt ≠ 0#64 := hRun.2.2.1
  have henvNe : envPtr ≠ 0#64 := hRun.2.2.2.1
  have hWf2 := ks_run_objWf hRun
  rcases hDecl2 with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine ks_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
    show (2#32 : BitVec 32) ≠ 0#32 by decide, show (2#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte]
  refine ks_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hopsNe]
  obtain ⟨RpIP, hRpIP⟩ := ks_run_pIPCell hRun
  refine ⟨pIP, RpIP, hRpIP, ?_⟩
  by_cases hip0 : pIP = 0#64
  · rw [ite_eq_left hip0]; exact fun h0 => absurd h0 (by decide)
  rw [ite_eq_right hip0]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
  rcases tv with ⟨⟨nm, lps, ty⟩, val, all⟩
  rcases hcv with ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
  have hRvp : HeapReach H2 (rcSupp R_env) vp :=
    TwoZoneReach.step hDeclR (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H2 (rcSupp R_env) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRap : HeapReach H2 (rcSupp R_env) ap :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], [], hc1,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRtp : HeapReach H2 (rcSupp R_env) tp0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root hRootDecl) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp, valp, ap], [], hc1, List.mem_cons_self⟩)
  refine ks_expVoid_enter (v2Kissat_checkConstantVal_sound (cv := ⟨nm, lps, ty⟩) deps api hL2Sub
    Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB
    hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil
    hApp hMc hMkLit hCb0 hCbBind hB hΨAd hopsNe hOpsAl hAddrs hEnvEd hEdBag hOwn2 hEdSlack hEdAtM
    hUses hmE hNonEmpty (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩)
    hTriad hEnterInv hExitInv ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩ hRcvR hRcv hRun
    (fun e _ he => fun h0 => absurd h0 he)
    fun H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m1 ty' u hle1 _ _ _ hRun1 hFresh hNd hLcTy htrTy hTyWf
      hTyUses hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hty1 := v2Kissat_mask_liveExpr hle1 hRtp hty
  have hRtp1 : HeapReach H1 (rcSupp (rcFull R_env R_ad)) tp0 :=
    heapReach_mono_root (fun q hq => by dsimp only [rcSupp, rcFull] at *; omega) _
      (v2Kissat_mask_reach hle1 hRtp)
  have hEx0 : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      v2NonIndTcFreePreMem rt stRaw (blk + 400#64) tc (opsRaw + 48#64) r H_tc m2 := by
    intro tc r H_tc Fr lps m2 us htc0 hlen hok hI
    rcases hExitInv htc0 hlen hok hI with ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn, natMax,
      ds, er, te, pad, err1', tcCap, ext0, R_keep0, F_rest0, ha, hb, hc, _, _, _, hg, hh, hi, _,
      hk⟩
    exact ⟨lh, ln, lp1, lps1, rd, mrd, fl, d1, d2, dn, natMax, ds, er, te, pad, err1', tcCap,
      ext0, R_keep0, F_rest0, ha, hb, hc, hg, hh, hi, hk⟩
  have hBr := sfV2KissatMv_nonIndTcBridge_discharged deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase
    hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr
    hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB
    (blk := blk) (envPtr := envPtr) (envVer := ed.ver) (stRaw := stRaw) (ctxRaw := ctxRaw)
    (opsRaw := opsRaw) (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI)
    (pExec := pExec) (nbTbl := nbTbl) (pins := pins) (np := np) (rsl := rsl) (ev := ev) (csH := csH)
    (pes := pes) (mvM := mvM) (R_env := R_env) (rest := rest) (rawBase := rawBase)
    (rawOuter := rawOuter) (F_outer := F_out) hΨAd hUses hmE hNonEmpty hTriad hEnterInv hEx0
  refine ks_expBool_enter ?_
  rcases hRun1 with ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a,
    h15a, h16a, h17a, h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a,
    h31a, h32a, h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a,
    u8a, u9a, u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
    hm1⟩
  refine ⟨pIP, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hm1; fperm hm1, fun mw1 hmw1 => ?_⟩
  have hRun1w : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter F_out
      H1 ext1 ex1 mvEnv1 td1 mvTc1 0#32 0#32 mw1 :=
    ⟨h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, h12a, h13a, h14a, h15a, h16a, h17a,
     h18a, h19a, h20a, h21a, h22a, h23a, h24a, h25a, h26a, h27a, h28a, h29a, h30a, h31a, h32a,
     h33a, h34a, h35a, h36a, hits1, misses1, rej1, t0a, t1a, t2a, t3a, t4a, t5a, t6a, u8a, u9a,
     u10a, u11a, u12a, nb0a, nb1a, nb2a, nb3a, nb4a, nb5a, nb6a, nbMrda, nbFla, nbRsva,
     by unfold lkAddDeclTcOpsMem; fperm hmw1⟩
  refine hBr.2.2.1 hty1 hRtp1 hLcTy htrTy
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hHasTy us hlen hok).2⟩) hRun1w
    fun rP H3 ext3 ex3 mvEnv3 td3 mvTc3 err3 m2 hle2 hRun2 hPropFn => ?_
  obtain ⟨Re3, hRe3⟩ := ks_run_errCell hRun2
  refine ⟨err3, Re3, hRe3, ?_⟩
  by_cases he3 : err3 ≠ 0#32
  · rw [ite_eq_left he3]; simp only [↓reduceIte]; exact fun h0 => absurd h0 he3
  rw [ite_eq_right he3]
  by_cases hrP : rP = 0#32
  · subst hrP; simp only [ne_eq, not_true_eq_false, decide_false, Bool.true_eq_false, ↓reduceIte]
    exact fun h0 => absurd h0 (by decide)
  simp only [ne_eq, hrP, not_false_eq_true, decide_true, Bool.true_eq_false, ↓reduceIte]
  have hPropTy := hPropFn hrP
  have hle02 := v2Kissat_mask_trans hle1 hle2
  have hcv2 : LkConstantVal.Realizes H3 LkPersistMap.empty ⟨nm, lps, ty⟩ cvp :=
    v2Kissat_mask_liveCVal hle02 hRcv ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩
  have hval2 := v2Kissat_mask_liveExpr hle02 hRval hval
  have hRcv2 := v2Kissat_mask_reach hle02 hRcv
  have hRval2 := v2Kissat_mask_reach hle02 hRval
  refine ks_expVoid_enter (v2Kissat_checkValHasType_sound (cv := ⟨nm, lps, ty⟩) (u := .zero)
    deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb
    hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
    hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB hΨAd hopsNe hEnvEd hUses hmE hNonEmpty
    hLcTy htrTy (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, Nat.zero_le 8, hPropTy us hlen hok⟩)
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩) hTriad hEnterInv
    hExitInv hcv2 hRcv2 hval2 hRval2 hRun2
    (fun e _ he => fun h0 => absurd h0 he)
    fun H4 ext4 ex4 mvEnv4 td4 mvTc4 err4 m3' val' hle3 hOwn3' hExtEs4 hPin4 hRun3 htrVal hValWf
      hValUses hHasVal => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hle03 := v2Kissat_mask_trans hle02 hle3
  have hWf4 := ks_run_objWf hRun3
  have hLeRoots := v2Kissat_mask_le_on_twoZone hle03 hRootsSub hWf2 hWf4 hTzRoots
  have hci0 : LiveCInfoIn H2 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
    ⟨vp, hc0, cvp, valp, ap, hc1, ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩, hval, hall⟩
  have hci3 : LiveCInfoIn H4 declPtr (.thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) :=
    ⟨vp, v2Kissat_mask_liveCtor hle03 hDeclR hc0, cvp, valp, ap,
     v2Kissat_mask_liveCtor hle03 hRvp hc1,
     v2Kissat_mask_liveCVal hle03 hRcv ⟨np0, lp0, tp0, hcvC, hnm, hlps, hty⟩,
     v2Kissat_mask_liveExpr hle03 hRval hval, v2Kissat_mask_liveLps hle03 hRap hall⟩
  have hDeclR3 := v2Kissat_mask_reach hle03 hDeclR
  refine ks_spec_to_lkCps (v2NonInd_storeConst0_walk_wf
    (ci := .thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩) hKmF hci0 hRootDecl
    (v2Kissat_run_to_wf hAddrs hEnvEd hLeRoots hOwn3' hExtEs4 hPin4 hRun3) hFresh
    (fun e _ he _ => fun h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ => by
      intro _
      exact v2NonInd_addConst_cic_step (ci := .thmInfo ⟨⟨nm, lps, ty⟩, val, all⟩)
        hInv3.2.1 hInv3.2.2.1 hGate hRef hFresh hAdd hDen'
        (Or.inr (Or.inr ⟨⟨⟨nm, lps, ty⟩, val, all⟩, ty', val', rfl, rfl, hNd, htrTy, htrVal,
          hTyWf, hValWf, hTyUses, hValUses, hHasVal⟩)))
    (v2Kissat_run_to_storeConst0 hEnvEd (v2Kissat_edSlots_reach hEnvEd hEdAtM hRun) hle03 hEdBag
      hRawBase hFrOuterNoSlack (fun _ h => by cases h) hci3 hDeclR3 hExtEs4 hPin4 hRun3))

private theorem ks_defnDecl_sound
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {dv : LkDefinitionVal}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop} {m3 : Mem 64}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hGate : LkDeclStd3GateOk H2 ed (.defnDecl dv))
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hRawBase : ∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hFrOuterNoSlack : LkExtFramed rawOuter
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hTzRoots : ∀ p o, HeapReach H2 Roots p → H2 p = some o → lkMaskNonTwoZoneObj o = o)
    (hDecl2 : LiveDeclIn H2 declPtr (.defnDecl dv))
    (hRootDecl : Roots declPtr) (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn2 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3)
    (hUses : EnvUsesOnlyDeclared env) (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal (.defnDecl dv))
    (hCohDecl : ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
        (fun i => us.getD i 0) .empty dv.value)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc : BitVec 64), tc ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc (invH v tc) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc r H_tc Fr lps m2} {us : List Nat},
      tc ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (ed.es ≠ 0#64 → ext0 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc tcCap) ⋆
         lkTypeCheckerMem tc stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    lkCWrapVoidSpec
      (lkLeanAddDeclSpec Ψ_ad (fun _ _ _ _ => False)
        (sfLeanAddAxiomGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddDefnGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (sfLeanAddThmGenRealSpec Ψ_ad sfCheckNameLocalSpec sfEnvStoreConstLocalSpec)
        (fun _ _ _ _ => False) (fun _ _ _ _ => False))
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.defnDecl dv) ∧ VEnvContainsDecl env' (.defnDecl dv) ∧
          LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
          SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
          (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
            region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
    (blk + 400#64) ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw opsRaw RoFrame
  have hinv0 := ks_run_liveHeapInv hRun
  have hrtNe : rt ≠ 0#64 := hRun.2.2.1
  have henvNe : envPtr ≠ 0#64 := hRun.2.2.2.1
  have hWf2 := ks_run_objWf hRun
  rcases hDecl2 with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
  dsimp only [lkCWrapVoidSpec]; refine ks_spec_to_lkCps ?_
  dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true,
    show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
  refine ks_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
    not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
  rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc1 1 (by simp) ?_)
  refine ks_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hinv0 hc1 ?_)
  rw [hGate.1]; simp only [LkDefSafety.toU8,
    show ((1#8 : BitVec 8).toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by decide,
    ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32),
    ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hRvp : HeapReach H2 (rcSupp R_env) vp :=
    TwoZoneReach.step hDeclR (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
  have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  have hRval : HeapReach H2 (rcSupp R_env) valp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRhp : HeapReach H2 (rcSupp R_env) hp :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hRap : HeapReach H2 (rcSupp R_env) ap :=
    TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))⟩)
  have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
    (TwoZoneReach.root hRootDecl) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
    (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
  refine ks_expVoid_enter (v2Kissat_checkConstantVal_sound deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro
    Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe
    hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
    hMkLit hCb0 hCbBind hB hΨAd hopsNe hOpsAl hAddrs hEnvEd hEdBag hOwn2 hEdSlack hEdAtM hUses
    hmE hNonEmpty (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, (hLvlB us hlen hok).1⟩)
    hTriad hEnterInv hExitInv hcv hRcvR hRcv hRun
    (fun e _ he => fun h0 => absurd h0 he)
    fun H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m1 ty' u hle1 _ _ _ hRun1 hFresh hNd hLcTy htrTy
      hTyWf hTyUses hHasTy => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hcv1 := v2Kissat_mask_liveCVal hle1 hRcv hcv
  have hval1 := v2Kissat_mask_liveExpr hle1 hRval hval
  have hRcv1 := v2Kissat_mask_reach hle1 hRcv
  have hRval1 := v2Kissat_mask_reach hle1 hRval
  refine ks_expVoid_enter (v2Kissat_checkValHasType_sound deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro
    Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe
    hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
    hMkLit hCb0 hCbBind hB hΨAd hopsNe hEnvEd hUses hmE hNonEmpty hLcTy htrTy
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).1, hHasTy us hlen hok⟩)
    (fun us hlen hok => ⟨(hCohDecl us hlen hok).2, (hLvlB us hlen hok).2⟩) hTriad hEnterInv
    hExitInv hcv1 hRcv1 hval1 hRval1 hRun1
    (fun e _ he => fun h0 => absurd h0 he)
    fun H3 ext3 ex3 mvEnv3 td3 mvTc3 err3 m2 val' hle2 hOwn2' hExtEs3 hPin3 hRun2 htrVal hValWf
      hValUses hHasVal => ?_)
  simp only [Bool.true_eq_false, ↓reduceIte]
  have hle02 := v2Kissat_mask_trans hle1 hle2
  have hWf3 := ks_run_objWf hRun2
  have hLeRoots := v2Kissat_mask_le_on_twoZone hle02 hRootsSub hWf2 hWf3 hTzRoots
  have hhi2 : LkReducibilityHints.Realizes H3 LkPersistMap.empty dv.hints hp := by
    match hhv : dv.hints with
    | .regularHint _ => rw [hhv] at hhi; exact v2Kissat_mask_liveCtor hle02 hRhp hhi
    | .abbrevHint => rw [hhv] at hhi; exact hhi
    | .opaqueHint => rw [hhv] at hhi; exact hhi
  have hci0 : LiveCInfoIn H2 declPtr (.defnInfo dv) :=
    ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhi, hall⟩
  have hci2 : LiveCInfoIn H3 declPtr (.defnInfo dv) :=
    ⟨vp, v2Kissat_mask_liveCtor hle02 hDeclR hc0, cvp, valp, hp, ap,
     v2Kissat_mask_liveCtor hle02 hRvp hc1,
     v2Kissat_mask_liveCVal hle02 hRcv hcv,
     v2Kissat_mask_liveExpr hle02 hRval hval, hhi2,
     v2Kissat_mask_liveLps hle02 hRap hall⟩
  have hDeclR2 := v2Kissat_mask_reach hle02 hDeclR
  refine ks_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) hKmF hci0
    hRootDecl (v2Kissat_run_to_wf hAddrs hEnvEd hLeRoots hOwn2' hExtEs3 hPin3 hRun2) hFresh
    (fun e _ he _ => fun h0 => absurd h0 he)
    (fun lkenv' m4 hDen' hAdd _ => by
      intro _
      exact v2NonInd_addConst_cic_step (ci := .defnInfo dv) hInv3.2.1 hInv3.2.2.1 hGate hRef
        hFresh hAdd hDen'
        (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hTyWf, hValWf, hTyUses,
          hValUses, hHasVal⟩)))
    (v2Kissat_run_to_storeConst0 hEnvEd (v2Kissat_edSlots_reach hEnvEd hEdAtM hRun) hle02 hEdBag
      hRawBase hFrOuterNoSlack (fun _ h => by cases h) hci2 hDeclR2 hExtEs3 hPin3 hRun2))

/-! ## 2. Bridge-Closed LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) ALL-4 Non-Inductive -/

public section

/-- **Bridge-Closed LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) ALL-4 Non-Inductive `hAdSound`
With Full Declaration Containment & Live 12-Pin `mv_kissat_cic` Dispatch
(`sfV2KissatMv_hAdSound_nonInd_bridgeClosed`):**
discharges ALL `4` non-inductive declaration kinds (`axDecl`, `defnDecl`, `thmDecl`, AND
`quotDecl` for BOTH `quotInit = false` AND `quotInit = true`!) with:
- **REAL LIVE `hooks = blk + 400#64 ≠ 0#64`** (NO `hooks = 0#64` shortcut!),
- **ZERO `v2NonIndTcBridge`**, **ZERO `hDet`**, **ZERO `hCb`**, **ZERO `hJitExec`**,
  **ZERO `hQuotInitFalse`**, **ZERO `LkMpzAllocClosedOn`**, **ZERO global pin assumptions**,
- Full declaration containment (`LkEnvContainsDecl ∧ VEnvContainsDecl`), AND
- Live-hook (`cfg.base.hooks = blk + 400#64 ≠ 0#64`) dynamic 12-pin `mv_kissat_cic`
  `lk_tc_accel_dispatch` soundness! -/
theorem sfV2KissatMv_hAdSound_nonInd_bridgeClosed
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    {Frame : Type} {C : NativeBinSyntaxCodec} {symIdx : VExpr}
    (Ψ_in Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv) (Γbase : Env)
    {Γ0 Γ₀ : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hΨtcM : ∀ p as bs, SpecMono (Ψ_tc p as bs))
    (hΨ1bLe : ∀ p a b x m0 P E, Ψ_tc p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hxbB : EnvXFree Γbase) (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ_in) Γ₀)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGdB : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDeq : Γbase.Has "lk_tc_is_def_eq"
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hCkM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_check" [i64, i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2 Γ₀ "lk_tc_is_def_eq" [i64, i64, i64] [i32] xs m Q
        (fun _ _ _ _ => False)))
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    {pCb : BitVec 64} (hCb0 : pCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ_tc pCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hB : minFloor + 26 * 129 * stepCost ≤ maxB)
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI pExec
     nbTbl pins np rsl ev csH declPtr tc : BitVec 64}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env R_ad rest : Bag} {rawBase rawOuter : AllocMap}
    {H2 : LkHeapMap} {ext : AllocMap} {ex : Bag} {mvEnv : BitVec 64}
    {ed : LkDecodeEnvData} {td mvTc : LkDecodeTcStateData} {decl : LkDecl}
    {Roots : BitVec 64 → Prop} {RoFrame F_extra : Mem 64 → Prop}
    {m3 : Mem 64} {Q3 : Post [i32]}
    (addrs : LkTcCallbackAddrs)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hΨAd : ∀ {g as bs p xs m0 Q0 X0},
      ((g = "lk_sf_v2_ad_check" ∧ p = pChk) ∨ (g = "lk_sf_v2_ad_ensure_sort" ∧ p = pES) ∨
       (g = "lk_sf_v2_ad_is_prop" ∧ p = pIP) ∨ (g = "lk_sf_v2_ad_is_def_eq" ∧ p = pDE)) →
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        g as bs xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad p as bs xs m0 Q0 X0)
    (hHooksNe : blk + 400#64 ≠ 0#64) (hopsNe : opsRaw ≠ 0#64)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hGate : LkDeclStd3GateOk H2 ed decl)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hEdBag : ∀ q, ed.bag q ≤ rest q)
    (hRawBase : ∀ q c, rawBase q = some c → q = stRaw ∨ q = envPtr ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hFrOuterNoSlack : LkExtFramed rawOuter
      (sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra))
    (hEdSlack : ed.es ≠ 0#64 → ext ed.es = some (allocCap (ed.cap.toNat * 32)))
    (hSup : SfSupportedDecl decl)
    (hDecl2 : LiveDeclIn H2 declPtr decl)
    (hRootDecl : Roots declPtr) (hDeclR : HeapReach H2 (rcSupp R_env) declPtr)
    (hRootsSub : ∀ q, Roots q → 0 < R_env q)
    (hTzRoots : ∀ p o, HeapReach H2 Roots p → H2 p = some o → lkMaskNonTwoZoneObj o = o)
    (hEdAtM : ∃ R_ed,
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆ R_ed) m3)
    (hEdAtM_quot : decl = .quotDecl →
      ∃ F_mv_q : Mem 64 → Prop,
        v2EnvExtSplit ext envPtr ed
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
           lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ ed.mem (H2, ext) envPtr ⋆
         (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
          lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
          sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) m3)
    (hRun : v2AdMvKissatRunMem ro rt blk envPtr ed.ver stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      pCb pExec nbTbl pins np rsl ev csH lkenv pes mvM R_env R_ad rest rawBase rawOuter
      ((if ed.cap = 0#64 then emp
        else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
          (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra)
      H2 ext ex mvEnv td mvTc 0#32 0#32 m3)
    (hInv3 : SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3)
    (hOwn3 : SfScratchOwned (sfScratchOwn rt)
      [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    (hNonEmpty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us)
    (hAxOk : ∀ av, decl = .axDecl av → okVal (List.replicate av.toConstantVal.levelParams.length 0))
    (hLvlB : LkDeclLevelsBound (fun k => k ≤ 8) bud env okVal decl)
    (hCohDecl : match decl with
      | .axDecl av => ∀ us, us.length = av.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv av.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty av.toConstantVal.type
      | .defnDecl dv => ∀ us, us.length = dv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv dv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty dv.value
      | .thmDecl tv => ∀ us, us.length = tv.toConstantVal.levelParams.length → okVal us →
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.toConstantVal.type ∧
          TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv tv.toConstantVal.levelParams
            (fun i => us.getD i 0) .empty tv.value
      | _ => True)
    {invH : (Nat → Nat) → BitVec 64 → LkHeapMap → Frame → VLCtx → List LkName → Nat →
      Mem 64 → Prop}
    (hTriad : ∀ (v : Nat → Nat) (tc0 : BitVec 64), tc0 ≠ 0#64 →
      TcLowerCicInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) 0 (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDeepInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) (sfTcCompiledExtEnv Ψ_tc) ∧
      TcLowerDefEqInvH Frame (fun k => k ≤ 8) bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)
        rt 0#64 stRaw tc0 (invH v tc0) (sfTcCompiledExtEnv Ψ_tc))
    (hEnterInv : ∀ {tc0 H ext0 R_keep F_rest lps m1} {us : List Nat},
      tc0 ≠ 0#64 → us.length = lps.length → okVal us →
      v2NonIndTcAllocPostMem rt envPtr stRaw (blk + 400#64) tc0 H ext0 R_keep F_rest m1 →
      ∃ Fr, invH (fun i => us.getD i 0) tc0 H Fr .empty lps 128 m1 ∧
        LiveFootprint H (HeapReach H (rcSupp R_keep)))
    (hExitInv : ∀ {tc0 r H_tc Fr lps m2} {us : List Nat},
      tc0 ≠ 0#64 → us.length = lps.length → okVal us →
      invH (fun i => us.getD i 0) tc0 H_tc Fr .empty lps 128 m2 →
      ∃ (lh ln lp0 lps0 rd mrd fl d1 d2 dn natMax : BitVec 64)
        (ds er te pad err1 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap) (R_keep0 : Bag)
        (F_rest0 : Mem 64 → Prop),
        120 ≤ tcCap ∧ tc0.toNat + tcCap < 2 ^ 64 ∧ ext0 tc0 = none ∧
        ext0 ctxRaw = some (allocCap 40) ∧ ext0 stRaw = some (allocCap 216) ∧
        (ed.es ≠ 0#64 → ext0 ed.es = some (allocCap (ed.cap.toNat * 32))) ∧
        (lh = 0#64 ∨ isTaggedScalar lh = true) ∧
        v2HeapInv H_tc (bagAdd (v2BagOfTcTmp lh d1 d2 dn) (bagAdd (v2BagOfOptPtr r) R_keep0)) ∧
        LkExtFramed ext0 (cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) ∧
        (∀ mF, F_rest0 mF → ∃ qi' upGen' Rem, (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
          (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
           (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ Rem) mF) ∧
        (LkTwoZoneExtInv rt H_tc LkPersistMap.empty (ext0.insert tc0 tcCap) ⋆
         lkTypeCheckerMem tc0 stRaw lh ln lp0 ds er lps0 rd mrd fl te pad d1 d2 dn (blk + 400#64)
           natMax ⋆
         region (tc0 + 120#64) (tcCap - 120) ⋆
         cell64 stRaw rt ⋆ cell (t := i32) (opsRaw + 48#64) err1 ⋆ F_rest0) m2)
    (hCfgOf : ∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧ cfg.base.rt ≠ 0#64 ∧ cfg.base.hooks = blk + 400#64)
    (hPre3 : lkCps (lkEnvAddDeclExtSpec Ψ_ad lkExprCheckStructuralSafeSpec
        lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
      (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3) :
    let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
      (blk + 400#64) ctxRaw opsRaw RoFrame
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 =>
        Q3 (rc, ()) m4 ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            env.LE env' ∧
            LkEnvContainsDecl lkenv' decl ∧
            VEnvContainsDecl env' decl ∧
            LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
            SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m4 ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
              region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
      (fun _ _ _ _ => False) ∧
    (∀ (v : Nat → Nat),
      ∃ cfg : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv v
          (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0),
        cfg.base.tc = tc ∧
        cfg.base.hooks = blk + 400#64 ∧
        ∀ {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins0 np0 tbl singH rsl0 ev0 csH0 pExec0
            e : BitVec 64} {pes0 : List PinEntryTuple} {mvM0 : UnivModeVBlob}
          {rest0 : Bag} {rawOuter0 : AllocMap} {F_outer0 F_call0 : Mem 64 → Prop}
          {H : LkHeapMap} {R_c : BitVec 64 → Nat} {A : AllocMap}
          {e' Aty : VExpr} {lps : List LkName} {Δ : VLCtx}
          {m : Mem 64} {Q : Post [i64]},
          mvM0.pins =
            ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩) →
          (∀ eE H' res, lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) →
            V2KissatLiveNb5Hit lkenv mvM0 H' eE res →
            V2MvKissatCicHitB8 C bud env oc lkenv v lps Δ symIdx H' eE res) →
          SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
            H R_c A F_call0 m →
          denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H Δ e e' →
          HeapReach H (rcSupp (rcFull cfg.R_env R_c)) e →
          HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' Aty →
          (∀ ar H' m',
            LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (rcFull cfg.R_env R_c)))
              (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
            SfV2KissatLiveTcStateAt ro cfg pCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
              pins0 np0 tbl singH rsl0 ev0 csH0 pExec0 pes0 mvM0 rest0 rawOuter0 F_outer0
              H' (if ar = 0#64 then R_c else rcAdd1 R_c ar) A F_call0 m' →
            (ar ≠ 0#64 →
              (∃ eE, LiveExprIn H e eE ∧
                V2KissatLiveNb5Hit lkenv mvM0 H' eE ar ∧
                V2DynHitSoundB8 (bud := bud) (env := env) (oc := oc) (lkenv := lkenv) (v := v)
                  (lps := lps) (Δ := Δ) (lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
                  H' eE ar) ∧
              ∃ r', denVOfHC (fun k => k ≤ 8) bud env oc lkenv lps v H' Δ ar r' ∧
                IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v Δ.toVCtx e' r' Aty) →
            Q (ar, ()) m') →
          sfFullCompiledTcEnv Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False) ∧
          sfMasterTcCbClosedEnv ro Ψ_tc "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q
            (fun _ _ _ _ => False)) := by
  let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw
    (blk + 400#64) ctxRaw opsRaw RoFrame
  have hKmF : KeepMetaOnFrame rt ExtFrame
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)]) :=
    sfV2Capstone_keepMetaOnFrame_ctxSt rt 0#64 envPtr stRaw (blk + 400#64) ctxRaw opsRaw RoFrame
  have hOwn2 : SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, stRaw)] m3 :=
    fun bp hbp => hOwn3 bp (List.mem_cons_of_mem _ hbp)
  have hOpsAl : opsRaw.toNat % 8 = 0 := by
    rcases hRun with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6,
      u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hm⟩
    let F_ops_r : Mem 64 → Prop :=
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ mvTc.mem (H2, ext) blk rt 0#64 mvEnv ⋆
      lkEnvLiveMemVerCov H2 R_env envPtr ed.ver lkenv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl ⋆ array64 (blk + 624#64) [csH] ⋆
      univPinArrayMem pins pes ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      (if ed.cap = 0#64 then emp
       else region (ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32))
         (allocCap (ed.cap.toNat * 32) - ed.cap.toNat * 32)) ⋆
      sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_extra
    have ⟨_, h16⟩ := v2NonInd_twoZoneExt_scratchOwn_to_ext (ext := ext)
      (F := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_ops_r)
      (by dsimp only [F_ops_r]; fperm hm)
      (hOwn3 (56#64, opsRaw) List.mem_cons_self) fun _ hF =>
        ks_sep_mem_of_left hF fun _ ho =>
          region_mem_base (by decide) (lkAddDeclTcOpsMem_to_region ho)
    dsimp only at h16; omega
  have hUses : EnvUsesOnlyDeclared env :=
    (wfStd3CastB_model_exists_cast boundedHierarchy8 hInv3.2.1.wf_cast).2.1
  have hrtNe : rt ≠ 0#64 := hRun.2.2.1
  have henvNe : envPtr ≠ 0#64 := hRun.2.2.2.1
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 :=
    hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWf2 := ks_run_objWf hRun
  refine ⟨?_, fun v => ?_⟩
  · cases hD : decl with
    | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
    | inductDecl lps np tys isU => exact absurd hD (hNotInd lps np tys isU)
    | quotDecl =>
      subst hD
      obtain ⟨F_mv_q, hSpQ, hm3Q⟩ := hEdAtM_quot rfl
      let F_ctx : Mem 64 → Prop :=
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q
      let Rfull : Bag := fun q =>
        ex q + td.bag q + mvTc.bag q + (rest q - ed.bag q) + rcFull R_env R_ad q
      have hV2Full : v2HeapInv H2 (bagAdd ed.bag Rfull) :=
        v2HeapInv_weaken (fun q => by have := hEdBag q; dsimp only [Rfull, bagAdd]; omega)
          hRun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hCtxInF : ∀ mF, F_ctx mF → ctxRaw ∈ mF := fun _ hmF =>
        ks_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
          (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
             lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) _)
          fun _ hc => region_mem_base (by decide) (lkSfCtxMem_to_region hc)
      have hStInF : ∀ mF, F_ctx mF → stRaw ∈ mF := fun _ hmF =>
        ks_sep_mem_of_left (by dsimp only [F_ctx] at hmF; fperm hmF :
          (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
            (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
             lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
             sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ RoFrame ⋆ F_mv_q)) _)
          fun _ hT => td.mem_base hT
      have hExtCtx : ext ctxRaw = some (allocCap 40) :=
        (v2NonInd_twoZoneExt_scratchOwn_to_ext (by fperm hm3Q)
          (hOwn3 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self))
          fun _ hM => ks_sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _)
            hCtxInF).1
      have hExtSt : ext stRaw = some (allocCap 216) :=
        (v2NonInd_twoZoneExt_scratchOwn_to_ext (by fperm hm3Q)
          (hOwn3 (216#64, stRaw)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          fun _ hM => ks_sep_mem_of_left (by fperm hM : (F_ctx ⋆ ed.mem (H2, ext) envPtr) _)
            hStInF).1
      have hFctxToExt : ∀ mF, F_ctx mF → ∃ F4, (region opsRaw 56 ⋆ ExtFrame ⋆ F4) mF := by
        intro mF hmF
        obtain ⟨Ftc, hm1⟩ := sep_ex_l.mp (sep_mono (P := td.mem (H2, ext) stRaw rt 0#64 envPtr)
          (fun _ => v2NonInd_tcDataMem_to_initMem) (by dsimp only [F_ctx] at hmF; fperm hmF))
        have hm2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32)
          (fun _ => lkAddDeclTcOpsMem_to_region) (by fperm hm1)
        have hm3f := sep_mono (P := lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32)
          (P' := fun mx => ∃ mR fu lE pC, lkSfCtxMem ctxRaw stRaw (blk + 400#64) mR fu lE pC mx)
          (fun _ hc => ⟨64#64, 128#64, 0#32, 0#32, hc⟩) (by fperm hm2)
        exact ⟨Ftc ⋆ F_mv_q, by dsimp only [ExtFrame, SfDeclStepExtFrame]; fperm hm3f⟩
      exact sfV2Align_addDecl_quot_sound_uncond (F_ctx := F_ctx) ro Ψ_ad hxb hΨm hL1 hShortNm hGd
        hΨM hΨA hM0 hA0 hrtNe hGate hRef hDecl2
        (fun q hq => by have := hRootsSub q hq; dsimp only [Rfull, rcFull]; omega)
        hEnvEd hV2Full hSpQ hExtCtx hExtSt hCtxInF hStInF hFctxToExt hm3Q hInv3 hPre3
    | axDecl av =>
      subst hD; dsimp only at hCohDecl hLvlB
      refine v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
        hΨA hM0 hA0 ?_ hPre3
      have hinv0 := ks_run_liveHeapInv hRun
      rcases hDecl2 with ⟨vp, hc0, cvp, hc1, hcv⟩
      dsimp only [lkCWrapVoidSpec]; refine ks_spec_to_lkCps ?_
      dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
      rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe, hc0.1⟩⟩)]
      refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
      simp only [show (0#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte]
      refine ks_spec_to_lkCps ?_; dsimp only [sfLeanAddAxiomGenRealSpec]
      rw [ite_eq_right (not_or.mpr ⟨hrtNe, not_or.mpr ⟨henvNe,
        not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
      refine ks_spec_to_lkCps (v2NonInd_liveCtor_objTag hinv0 hc0 (by decide) ?_)
      rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      refine ks_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hc0 0 (by simp) ?_)
      rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      refine ks_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hinv0 hc1 ?_)
      refine ks_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hinv0 hc1 ?_)
      rw [hGate.1.1]; simp only [Bool.false_eq_true, ↓reduceIte,
        show ((0 : UInt8).toBitVec.setWidth 32) = 0#32 by decide]
      have hRvp : HeapReach H2 (rcSupp R_env) vp :=
        TwoZoneReach.step hDeclR (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩)
      have hRcv : HeapReach H2 (rcSupp R_env) cvp :=
        TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
      have hRcvR : HeapReach H2 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
        (TwoZoneReach.root hRootDecl) (Or.inl ⟨0, [vp], [], hc0, List.mem_cons_self⟩))
        (Or.inl ⟨0, [cvp], _, hc1, List.mem_cons_self⟩)
      refine ks_expVoid_enter (v2Kissat_checkConstantVal_sound deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro
        Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe
        hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc
        hMkLit hCb0 hCbBind hB hΨAd hopsNe hOpsAl hAddrs hEnvEd hEdBag hOwn2 hEdSlack hEdAtM hUses
        hmE hNonEmpty (fun us hlen hok => ⟨hCohDecl us hlen hok, hLvlB us hlen hok⟩) hTriad
        hEnterInv hExitInv hcv hRcvR hRcv hRun
        (fun e _ he => fun h0 => absurd h0 he)
        fun H1 ext1 ex1 mvEnv1 td1 mvTc1 err1 m1 ty' u hle1 hOwn1 hExtEs1 hPin1 hRun1 hFresh hNd _
          htrTy _ hTyUses hHasTy => ?_)
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hWf1 := ks_run_objWf hRun1
      have hLeRoots := v2Kissat_mask_le_on_twoZone hle1 hRootsSub hWf2 hWf1 hTzRoots
      have hci0 : LiveCInfoIn H2 declPtr (.axInfo av) := ⟨vp, hc0, cvp, hc1, hcv⟩
      have hci1 : LiveCInfoIn H1 declPtr (.axInfo av) :=
        ⟨vp, v2Kissat_mask_liveCtor hle1 hDeclR hc0, cvp, v2Kissat_mask_liveCtor hle1 hRvp hc1,
         v2Kissat_mask_liveCVal hle1 hRcv hcv⟩
      have hDeclR1 := v2Kissat_mask_reach hle1 hDeclR
      refine ks_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .axInfo av) hKmF hci0 hRootDecl
        (v2Kissat_run_to_wf hAddrs hEnvEd hLeRoots hOwn1 hExtEs1 hPin1 hRun1) hFresh
        (fun e _ he _ => fun h0 => absurd h0 he)
        (fun lkenv' m4 hDen' hAdd _ => by
          intro _
          exact v2NonInd_addConst_cic_step (ci := .axInfo av) hInv3.2.1 hInv3.2.2.1 hGate hRef
            hFresh hAdd hDen'
            (Or.inl ⟨av, ty', u, rfl, rfl, hNd, hAxOk av rfl, htrTy, hTyUses, hHasTy⟩))
        (v2Kissat_run_to_storeConst0 hEnvEd (v2Kissat_edSlots_reach hEnvEd hEdAtM hRun) hle1 hEdBag
          hRawBase hFrOuterNoSlack (fun _ h => by cases h) hci1 hDeclR1 hExtEs1 hPin1 hRun1))
    | defnDecl dv =>
      subst hD; dsimp only at hCohDecl hLvlB
      exact v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
        hΨA hM0 hA0
        (ks_defnDecl_sound deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe
          hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit
          hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB addrs hAddrs
          hΨAd hopsNe hOpsAl hGate hEnvEd hRef hEdBag hRawBase hFrOuterNoSlack hEdSlack hEdAtM
          hTzRoots hDecl2 hRootDecl hRootsSub hDeclR hRun hInv3 hOwn2 hUses hmE hNonEmpty hLvlB
          hCohDecl hTriad hEnterInv hExitInv)
        hPre3
    | thmDecl tv =>
      subst hD; dsimp only at hCohDecl hLvlB
      exact v2NonInd_addDecl_axDefnThm_sound_declContains ro Ψ_ad hxb hΨm hL1 hShortNm hGd hΨM
        hΨA hM0 hA0
        (ks_thmDecl_sound deps api hL2Sub Ψ_in Ψ_tc Ψ1b ro Ψ_ad Γbase hnd hΨm hΨA hΨtcM hΨ1bLe
          hxbB hΨinM hΓ₀ hΨNb hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit
          hTd hChk hDeq hCkM hDqM hInc hDec hNat hNil hApp hMc hMkLit hCb0 hCbBind hB addrs hAddrs
          hΨAd hopsNe hOpsAl hGate hEnvEd hRef hEdBag hRawBase hFrOuterNoSlack hEdSlack hEdAtM
          hTzRoots hDecl2 hRootDecl hRootsSub hDeclR hRun hInv3 hOwn2 hUses hmE hNonEmpty hLvlB
          hCohDecl hTriad hEnterInv hExitInv)
        hPre3
  · obtain ⟨cfg, hTcEq, hrt0, hHkEq⟩ := hCfgOf v
    have hB_cb : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB := by
      have hEq : tcMemSafeDagConst 0 = 26 := by decide
      rwa [hEq]
    refine ⟨cfg, hTcEq, hHkEq, fun hPinsEq hToCic hState hd hRE heT hQ => ?_⟩
    rw [← hTcEq]
    refine sfV2Kissat_tcAccelDispatch_live_sound api ro Ψ_in Ψ_tc Γbase hxbB hΨinM hΨtcM hΓ₀ hΨNb
      hIp hTg hGt hGdB hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hCkM hDqM
      hInc hDec hNat hNil hApp hMc hMkLit cfg hmE hB_cb (hHkEq ▸ hHooksNe) hCb0 hCbBind hrt0
      hRecAr (fun eE H' res hLiveHit => ?_) hState hd hRE heT hQ
    have hKw := kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20
    have hPass : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20) :=
      lkEnvPinsMatch_to_lkSfEnvPassesPins hKw.1 (fun p hp => (hKw.2.2.2 p hp).2)
        (hPinsEq ▸ hLiveHit.1)
    exact (v2MvKissatCicHitB8_to_dynHitSound hInv3.2.1 (hToCic eE H' res hPass hLiveHit)).1

end

#assert_std3 sfV2KissatMv_hAdSound_nonInd_bridgeClosed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2NonIndTcBridgeKissatSound
