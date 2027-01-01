/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4Ctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeavesNonInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlueTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoStd3Top
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeModeVWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeNb5Wp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 1: Exact-Pin Safe Mode-V 4-Adapter Track
  (`SingleFile/UnivV2LiveKissatDeclHooksSafe`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides the exact-pin Track-A safety infrastructure over `SfV2KissatSoundExtInv` (`hooks =
blk + 400#64 ≠ 0#64`, `SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl`, `LkExtFramed
rawOuter F_outer`):
1. **`kfMvBlkMem` & `kfMvBlkMem_mono`**: live Mode-V Kissat block spatial & alignment invariant
   matching `SfV2KissatSoundExtInv` 1:1 (preserving `SfNativeBinTableExactMem`, `mvTc.mem`,
   `univPinArrayMem`, and `LkExtFramed rawOuter F_outer`).
2. **`kfSafe_accelReachExtOk`**: zero-`hΓ₀`, zero-25-`.Has`, zero-`hJitExec` live Kissat
   `SfMemSafeAccelReachExtOk` over `SfV2KissatSoundExtInv` preserving BOTH `v2EnvCacheMut`
   (`dl_envPin ed envRaw`) AND unmasked `LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H'`!
3. **`kfSafe_ad4_ctx_sound`**: discharges ALL `4` real compiled LIVE Mode-V Kissat V2 TC adapters
   (`lk_sf_v2_ad_{check,ensure_sort,is_prop,is_def_eq}`) on `v2AdAlignRunMem` with `kfMvBlkMem`
   (including live `c0_mheap_malloc` `ctxRaw` + `opsRaw` in `ext`), preserving exact
   `ed' = { ed with qi := qi', upGen := upGen' }` and unmasked `LkHeapLeOn`!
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
    throwError "SingleFile.UnivV2LiveKissatDeclHooksSafe leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksSafe

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkEnvStructMem lkDataIsGround lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpState (lkCps lkCps_mono)
open Accel.Qbe3WpKernelSound
open Accel.Hook.Spec Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
  Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api FullWpL3Plain
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivTcCicEnvWpInv (SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec)
open UnivTcCicUnifiedWpBase (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase (SfTcMemSafeCfg SfMemSafeCachesWf sfMemSafeCachesWf_extFramed)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone)
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2SimpleIndSafeBase (lk_sf_v2_sync_ctx_env_wp)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbPreAccel_fns sfV2CbNbHelperEnv
  sfV2AccelCbEnv_has_accel_cb)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono)
open UnivV2AccelTcSafeModeVWp (lkSfV2AccelCbSpec lk_sf_v2_mode_v_cb_wp)
open UnivV2AccelTcSafeNb5Wp (lkSfV2NbVerifyExpTySpec lkSfV2NbVerifyExpTySpec_mono
  lkSfV2NativeBinCbSpec lkSfV2NativeBinCbSpec_mono lkSfV2Nb5TableFindSpec
  lkSfV2Nb5TableFindSpec_mono lkSfV2IsBaMkNameSpec lkSfV2IsBaMkNameSpec_mono
  lk_sf_v2_nb_verify_exp_ty_wp lk_sf_v2_native_bin_cb_wp
  lk_sf_v2_is_ba_mk_name_wp lk_sf_v2_nb5_table_find_wp)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RecognizeSpec lkSfV2Nb5RecognizeSpec_mono
  lkSfV2Nb5CheckProofSpec lkSfV2Nb5CheckProofSpec_mono lkSfV2Nb5RunBinSpec
  lkSfV2Nb5RunBinSpec_mono lkSfV2NativeBin5CbSpec lkSfV2NativeBin5CbSpec_mono
  lk_sf_v2_nb5_recognize_wp lk_sf_v2_nb5_check_proof_wp lk_sf_v2_nb5_run_bin_wp
  lk_sf_v2_native_bin5_cb_wp)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono
  lkRoNatToU64SafeSpec lkRoNatToU64SafeSpec_mono lkRoSizedBytesLenSafeSpec
  lkRoSizedBytesLenSafeSpec_mono lkRoSizedBytesCopySafeSpec lkRoSizedBytesCopySafeSpec_mono
  lkScFastAppLitEqMr128Spec lkScFastAppLitEqMr128Spec_mono)
open UnivV2AccelTcPlugOps (plug_heapLeOn_trans plug_mem_disj_of plug_mem_disj_not_both
  plug_mem_union_iff plug_whnfCtx_det plug_lkMpzAllocClosedOn_mono_mask
  plug_liveNatIn_mono_on_mask plug_lkDecodeDenNz_mono_on_mask)
open UnivV2PinRoDecode (LkConstInfoNoMData)
open UnivV2LoopInvAlignState (v2AlignTcInv)
open UnivV2LoopAlignDriverCbL1 (sfCanonΓ2Plain_has_kissatCb_all25)
open UnivV2LoopAlignDriverRoStd3Top (lkSfCheckExprStd3SafeSpec lkSfCheckExprStd3SafeSpec_mono
  plug_checkExprStd3_noEnvCl)
open UnivV2LoopAlignDriverRoPin (v2EnvCacheMut v2EnvCacheMut_refl lkSfVerifyEnvPinnedSafeSpec
  lkSfVerifyEnvPinnedSafeSpec_mono plug_verifyEnvPinned_noEnvCl)
open UnivV2LoopAlignDriverCbNb5 (v2Drv_nb5CheckProof_mr128)
open UnivV2LoopAlignDriverLoopStepBase (dl_alignTc_heap_mono)
open UnivV2KissatSoundCbRecog (SfNativeBinTableExactMem v2Kissat_nb5Recognize_sound
  v2Kissat_nb5PinScan_sound)
open UnivV2KissatSoundCbExec (v2Kissat_nb5RunBin_sound)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivModeVTotalSafeGates (lkSfNbStrEqSliceRealSpec)
open UnivModeVTotalSafeCb (lkSfNbStrEqSliceRealSpec_mono)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. Exact-Pin Mode-V Kissat Block Invariant (`kfMvBlkMem`) -/

public section

/-- Live Mode-V Kissat block spatial & alignment invariant matching `SfV2KissatSoundExtInv` 1:1
(ZERO new structures; plain `Prop` predicate!):
- `hooks = blk + 400#64 ≠ 0#64`, `actx = blk + 608#64`, `hkCfg = blk + 216#64`,
  `mvTrig = blk + 248#64`, `mctx = blk + 296#64`, `nbTrig = blk + 448#64`,
  `nbCtx = blk + 504#64`, `singH = blk + 624#64`,
- `SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl` in `mH`,
- `LkExtFramed rawOuter F_outer` (caller-owned `blk`/`pins` not in `ext`),
- `∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected`. -/
@[expose] def kfMvBlkMem (ro : RoState)
    (rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rawOuter : AllocMap) (F_outer : Mem 64 → Prop)
    (st : DecodeSt) (hBag : Bag) (mH : Mem 64) : Prop :=
  let (H, ext) := st
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 400#64 ≠ 0#64 ∧ blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧
  blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧ nbTbl ≠ 0#64 ∧
  LkExtFramed rawOuter F_outer ∧
  (∀ q c, rawOuter q = some c → ext q = some c) ∧
  (∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected) ∧
  LkMpzAllocClosedOn H (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  ∃ (mvEnv : BitVec 64) (mvTc : LkDecodeTcStateData)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    hBag = bagAdd mvTc.bag (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) ∧
    (∀ q c, ext q = some c → q ∈ mH → v2TcCacheBufs mvTc q = some c ∨ rawOuter q = some c) ∧
    v2AlignTcInv (H, ext) blk mvEnv mvTc ∧
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
     array64 (blk + 624#64) [csH] ⋆
     univPinArrayMem pins pes ⋆
     F_outer) mH

/-- Monotonicity of `kfMvBlkMem` under heap extension on `hBag` and `ext` preservation on `mH`. -/
theorem kfMvBlkMem_mono {ro : RoState}
    {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64}
    (hle : LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB)
    (hKeep : ∀ q c, q ∈ mH → extA q = some c → extB q = some c)
    (hBack : ∀ q c, q ∈ mH → extB q = some c → extA q = some c)
    (h : kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
      (HA, extA) hB mH) :
    kfMvBlkMem ro rt blk pCb pExec nbTbl pins np rsl ev csH pes mvM rawOuter F_outer
      (HB, extB) hB mH := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    hFrO, hROext, hNoMd, hCl, hDen, hCsD,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hExtH, hMvTc, hmH⟩
  have hleMv : LkHeapLeOn (HeapReach HA (rcSupp mvTc.bag)) HA HB :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRts : LkHeapLeOn (HeapReach HA (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)))
      HA HB :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hDenMono : ∀ q v, 0 < sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes q →
      lkDecodeModel.den (HA, AllocMap.empty) q v → lkDecodeModel.den (HB, AllocMap.empty) q v :=
    fun q v hq hd =>
      lkDecodeDenNz_mono_on hleRts (heapClosed_reach HA _) (TwoZoneReach.root hq) hd
  obtain ⟨mM, mRM, huM, hdM, hmM, hmRM⟩ := sep_iff.mp (by fperm hmH :
    (mvTc.mem (HA, extA) blk rt 0#64 mvEnv ⋆ _) mH)
  have hKeepM : ∀ q c, q ∈ mM → extA q = some c → extB q = some c := fun q c hq hqc =>
    hKeep q c (by rw [← huM, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hq) hqc
  have hmM' : mvTc.mem (HB, extB) blk rt 0#64 mvEnv mM :=
    lkDecodeTcStateData_preserve_on hmM fun q _ tk hq hl => ⟨hKeepM q tk hq hl.1, hl.2⟩
  have hROin : ∀ q c, rawOuter q = some c → q ∈ mH := fun q c hq => by
    have hFsep : (F_outer ⋆ (mvTc.mem (HA, extA) blk rt 0#64 mvEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] nbTbl ⋆
      array64 (blk + 624#64) [csH] ⋆ univPinArrayMem pins pes)) mH := by fperm hmH
    exact sep_mem_of_left hFsep fun _ hF => hFrO q c hq _ hF
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hFrO,
    fun q c hq => hKeep q c (hROin q c hq) (hROext q c hq), hNoMd,
    lkMpzAllocClosedOn_mono hleRts hCl,
    modeVBlobDen_preserve_of_den hDen hDenMono (fun _ hx => hx),
    fun hne => let ⟨shE, hsh⟩ := hCsD hne
      ⟨shE, hDenMono csH (.expr shE) (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega) hsh⟩,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl,
    fun q c hq hqH => hExtH q c (hBack q c hqH hq) hqH, dl_alignTc_heap_mono hleMv hMvTc,
    by have h0 := sep_iff.mpr ⟨mM, mRM, huM, hdM, hmM', hmRM⟩; fperm h0⟩

end

/-! ## 2. Private Helpers for `SfV2KissatSoundExtInv` Exact-Pin `SfMemSafeAccelReachExtOk` -/

private theorem ks_extInv_hooks_lens {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    ∃ (hits misses rej : BitVec 64) (Fh : Mem 64 → Prop),
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ Fh) mExt ∧
      ∀ (inH' : BitVec 32) (hi' mi' rj' : BitVec 64) (mExt' : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ Fh) mExt' →
        SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inH' H R_ext
          A_ext mExt' := by
  rcases hPlug with ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs,
    R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hmE⟩
  refine ⟨hits, misses, rej,
    cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
      array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer,
    by fperm hmE, fun inH' hi' mi' rj' mExt' hmE' =>
    ⟨hFrO, hEnvR, hMpzR, hNoMd, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hR, hA,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      by fperm hmE'⟩⟩

private theorem ks_table_split_one_exact {ro : RoState} {tbl : BitVec 64} {m : Mem 64}
    {P : Mem 64 → Prop} (hm : (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ P) m) :
    ∃ (fnPtr : BitVec 64) (F_tbl : Mem 64 → Prop),
      ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr ∧
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ P) m ∧
      ∀ m' (Q : Mem 64 → Prop),
        (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F_tbl ⋆ Q) m' →
        (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ Q) m' := by
  obtain ⟨mT, mP, hu, hd, ⟨hLen, entries, hEl, hOk, hmT⟩, hmP⟩ := sep_iff.mp hm
  rcases entries with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEl)
  have hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some ent.fnPtr :=
    (hOk 0 (by decide) (by simp)).1
  have hmT1 : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      (cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs)) mT := by
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      UnivModeVRootedCbSafeGate4.SfNativeBinTrigsMem, sep_emp] at hmT
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega]; fperm hmT
  let F_tbl : Mem 64 → Prop :=
    cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
    cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
    bytes ent.trigPtr trigBs
  refine ⟨ent.fnPtr, F_tbl, hAddr, ?_, fun m' Q hm' => ?_⟩
  · have h1 := sep_iff.mpr ⟨mT, mP, hu, hd, hmT1, hmP⟩; dsimp only [F_tbl]; fperm h1
  · obtain ⟨mT', mQ, hu', hd', hmT', hmQ⟩ := sep_iff.mp (by fperm hm' :
      ((cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆ F_tbl) ⋆ Q) m')
    refine sep_iff.mpr ⟨mT', mQ, hu', hd', ⟨hLen, [(ent, trigBs)], rfl, hOk, ?_⟩, hmQ⟩
    simp only [List.map_cons, List.map_nil, lkSfNativeBinTableMem, lkSfNativeBinEntryMem,
      UnivModeVRootedCbSafeGate4.SfNativeBinTrigsMem, sep_emp]
    rw [show tbl + 0#64 * 40#64 + 16#64 = tbl + 16#64 by bv_omega] at hmT'
    dsimp only [F_tbl] at hmT'; fperm hmT'

private theorem ks_pinsDen_idx {H : LkHeapMap} (pes : List PinEntryTuple)
    (specs : List UnivPinSpec) (h : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs) :
    pes.length = specs.length ∧
    ∀ (j : Nat) (hj : j < pes.length),
      LiveNameIn H (pes[j]'hj).1 (specs[j]'(by rw [← h.1]; exact hj)).name :=
  ⟨h.1, fun j hj => (h.2 j hj (by rw [← h.1]; exact hj)).2.2.2.2.1.2⟩

private theorem ks_pin_nm_in_roots {H : LkHeapMap} {rsl ev csH : BitVec 64}
    {pes : List PinEntryTuple} {specs : List UnivPinSpec} {rest : Bag}
    (hPins : PinsDen lkDecodeModel (H, AllocMap.empty) pes specs)
    (hRoots : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    {j : Nat} (hj : j < pes.length) : 0 < rest (pes[j]'hj).1 := by
  have hne : (pes[j]'hj).1 ≠ 0#64 := (hPins.2 j hj (by rw [← hPins.1]; exact hj)).1
  have hpos := (bagOfPins_pos_of_getElem hj).1 hne
  exact hRoots (pes[j]'hj).1 (by unfold sfModeVRootsBag bagAdd; omega)

private theorem ks_pinScan_to_tcSafe {S_isBa : Spec [i64] [i32]}
    (hBaM : SpecMono S_isBa) {nctx pins nPins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} {F : Mem 64 → Prop} {K : BitVec 64 → Mem 64 → Prop}
    (hPinsM : (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
      univPinArrayMem pins pes ⋆ F) m)
    (hRo : ∀ {nm : BitVec 64} {Q1 : Post [i32]},
      S_isBa (nm, ()) m Q1 (fun _ _ _ _ => False) →
      S_isBa (nm, ()) m (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False)) :
    ∀ {idx : Nat}, idx ≤ pes.length →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
  have hAt : ∀ (idx : Nat) (h : idx < pes.length),
      ∃ Rp, (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆
             cell64 (pins + BitVec.ofNat 64 (idx * 32)) (pes[idx]'h).1 ⋆ Rp) m := by
    intro idx h
    have hAt0 : ∀ (k : Nat) (ps : List PinEntryTuple) (j : Nat) (hj : j < ps.length)
        (Fp : Mem 64 → Prop),
        (univPinArrayMem (pins + BitVec.ofNat 64 (k * 32)) ps ⋆ Fp) m →
        ∃ R0, (cell64 (pins + BitVec.ofNat 64 ((k + j) * 32)) (ps[j]'hj).1 ⋆ R0 ⋆ Fp) m := by
      intro k ps; induction ps generalizing k with
      | nil => intro _ hj; simp at hj
      | cons e rest ih =>
        intro j hj Fp hmP; unfold univPinArrayMem univPinEntryMem at hmP
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
            cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆
            univPinArrayMem (pins + BitVec.ofNat 64 (k * 32) + 32#64) rest, by framecalc using hmP⟩
        | succ j' =>
          have hnext : pins + BitVec.ofNat 64 (k * 32) + 32#64 =
              pins + BitVec.ofNat 64 ((k + 1) * 32) := by
            rw [BitVec.add_assoc]; congr 1
            rw [show (k + 1) * 32 = k * 32 + 32 by omega, BitVec.ofNat_add]
          rw [hnext] at hmP
          obtain ⟨Rt, hRt⟩ := ih (k + 1) j' (by simp at hj; omega)
            (cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2 ⋆ Fp)
            (by framecalc using hmP)
          refine ⟨Rt ⋆ cell64 (pins + BitVec.ofNat 64 (k * 32)) e.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 8#64) e.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 16#64) e.2.2.1 ⋆
             cell (t := i32) (pins + BitVec.ofNat 64 (k * 32) + 20#64) e.2.2.2.1 ⋆
             cell64 (pins + BitVec.ofNat 64 (k * 32) + 24#64) e.2.2.2.2, ?_⟩
          simp only [List.getElem_cons_succ]
          rw [show (k + (j' + 1)) * 32 = (k + 1 + j') * 32 by omega]; fperm hRt
    obtain ⟨Ra, hRa⟩ := hAt0 0 pes idx h
      (cell64 (nctx + 8#64) pins ⋆ cell64 (nctx + 16#64) nPins ⋆ F)
      (by rw [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero]; fperm hPinsM)
    rw [Nat.zero_add] at hRa; exact ⟨Ra ⋆ F, by fperm hRa⟩
  have hrec : ∀ k idx, idx ≤ pes.length → pes.length - idx ≤ k →
      UnivV2AccelSoundNb5.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K →
      UnivV2AccelTcSafeNb5Wp2.lkSfV2Nb5PinScanLoopSpec S_isBa nctx pins nPins idx
        ((pes.map Prod.fst).drop idx) m K := by
    intro k; induction k with
    | zero =>
      intro idx _ hk h; rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
    | succ k ih =>
      intro idx _ hk h
      by_cases hlt : idx < pes.length
      · have hltM : idx < (pes.map Prod.fst).length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hltM] at h ⊢
        have hElem : (pes.map Prod.fst)[idx]'hltM = (pes[idx]'hlt).1 := by simp
        rw [hElem] at h ⊢
        obtain ⟨Rp, hmP⟩ := hAt idx hlt
        refine ⟨⟨Rp, hmP⟩, lkCps_mono hBaM (hRo h.2) fun ⟨ok, ⟨⟩⟩ m1 ⟨hm1Eq, h1⟩ => ?_⟩
        subst hm1Eq; dsimp only at h1 ⊢
        by_cases hok : ok ≠ 0#32
        · rw [ite_eq_left hok] at h1 ⊢
          rcases h1 with ⟨_, _, _, _, hK⟩
          exact ⟨⟨cell64 (nctx + 16#64) nPins ⋆ Rp, by fperm hmP⟩, hK⟩
        · rw [ite_eq_right hok] at h1 ⊢
          exact ih (idx + 1) (by omega) (by omega) h1
      · rw [List.drop_eq_nil_of_le (by simp; omega)] at h ⊢; exact h
  intro idx hle h; exact hrec (pes.length - idx) idx hle (Nat.le_refl _) h

private theorem ks_isBaMkName_ro_eq {ro : RoState} {nm : BitVec 64} {m : Mem 64} {Q1 : Post [i32]}
    (h : lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m Q1
      (fun _ _ _ _ => False)) :
    lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec (nm, ()) m
      (fun r m' => m' = m ∧ Q1 r m') (fun _ _ _ _ => False) := by
  have hP : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoIsPtrSpec (p, ()) K m →
      lkCps lkRoIsPtrSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := fun hp => ⟨rfl, hp⟩
  have hT : ∀ {p : BitVec 64} {K : Post [i32]},
      lkCps lkRoObjTagSpec (p, ()) K m →
      lkCps lkRoObjTagSpec (p, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p K ht; rcases ht with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, rfl, b⟩
    · exact Or.inr (Or.inl ⟨a, rfl, b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, rfl, f⟩)
  have hG : ∀ {p : BitVec 64} {i : BitVec 32} {K : Post [i64]},
      lkCps lkRoCtorGetSpec (p, i, ()) K m →
      lkCps lkRoCtorGetSpec (p, i, ()) (fun r m' => m' = m ∧ K r m') m := by
    intro p i K ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, rfl, hk⟩
  have hPM : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h1 hi => hi _ _ h1
  have hTM : SpecMono lkRoObjTagSpec := fun _ _ _ _ _ _ h2 hi => by
    rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)
  have hGM : SpecMono lkRoCtorGetSpec := fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩
  dsimp only [lkSfV2IsBaMkNameSpec] at h ⊢
  refine lkCps_mono hPM (hP h) fun ⟨p, ⟨⟩⟩ m1 ⟨hm1, h1⟩ => ?_; subst hm1; dsimp only at h1 ⊢
  by_cases hp0 : p = 0#32; · rw [ite_eq_left hp0] at h1 ⊢; exact ⟨rfl, h1⟩
  rw [ite_eq_right hp0] at h1 ⊢
  refine lkCps_mono hTM (hT h1) fun ⟨tg, ⟨⟩⟩ m2 ⟨hm2, h2⟩ => ?_; subst hm2; dsimp only at h2 ⊢
  by_cases htg1 : tg ≠ 1#32; · rw [ite_eq_left htg1] at h2 ⊢; exact ⟨rfl, h2⟩
  rw [ite_eq_right htg1] at h2 ⊢
  refine lkCps_mono hGM (hG h2) fun ⟨pre, ⟨⟩⟩ m3 ⟨hm3, h3⟩ => ?_; subst hm3; dsimp only at h3 ⊢
  refine lkCps_mono hGM (hG h3) fun ⟨s1, ⟨⟩⟩ m4 ⟨hm4, h4⟩ => ?_; subst hm4; dsimp only at h4 ⊢
  refine lkCps_mono hPM (hP h4) fun ⟨pp, ⟨⟩⟩ m5 ⟨hm5, h5⟩ => ?_; subst hm5; dsimp only at h5 ⊢
  by_cases hpp : pp = 0#32; · rw [ite_eq_left hpp] at h5 ⊢; exact ⟨rfl, h5⟩
  rw [ite_eq_right hpp] at h5 ⊢
  refine lkCps_mono hTM (hT h5) fun ⟨tgP, ⟨⟩⟩ m6 ⟨hm6, h6⟩ => ?_; subst hm6; dsimp only at h6 ⊢
  by_cases htgP : tgP ≠ 1#32; · rw [ite_eq_left htgP] at h6 ⊢; exact ⟨rfl, h6⟩
  rw [ite_eq_right htgP] at h6 ⊢
  refine lkCps_mono hGM (hG h6) fun ⟨pre0, ⟨⟩⟩ m7 ⟨hm7, h7⟩ => ?_; subst hm7; dsimp only at h7 ⊢
  by_cases hp0' : pre0 ≠ 1#64; · rw [ite_eq_left hp0'] at h7 ⊢; exact ⟨rfl, h7⟩
  rw [ite_eq_right hp0'] at h7 ⊢
  refine lkCps_mono hGM (hG h7) fun ⟨s0, ⟨⟩⟩ m8 ⟨hm8, h8⟩ => ?_; subst hm8; dsimp only at h8 ⊢
  refine lkCps_mono hPM (hP h8) fun ⟨ps1, ⟨⟩⟩ m9 ⟨hm9, h9⟩ => ?_; subst hm9; dsimp only at h9 ⊢
  by_cases hps1 : ps1 = 0#32; · rw [ite_eq_left hps1] at h9 ⊢; exact ⟨rfl, h9⟩
  rw [ite_eq_right hps1] at h9 ⊢
  refine lkCps_mono hTM (hT h9) fun ⟨ts1, ⟨⟩⟩ m10 ⟨hm10, h10⟩ => ?_; subst hm10; dsimp only at h10 ⊢
  by_cases hts1 : ts1 ≠ 249#32; · rw [ite_eq_left hts1] at h10 ⊢; exact ⟨rfl, h10⟩
  rw [ite_eq_right hts1] at h10 ⊢
  rcases h10 with ⟨sz1, Rsz1, hmSz1, h11⟩; refine ⟨sz1, Rsz1, hmSz1, ?_⟩
  by_cases hsz1 : sz1 ≠ 3#64; · rw [ite_eq_left hsz1] at h11 ⊢; exact ⟨rfl, h11⟩
  rw [ite_eq_right hsz1] at h11 ⊢
  rcases h11 with ⟨b0, b1, b2, Rb1, hmB1, h12⟩; refine ⟨b0, b1, b2, Rb1, hmB1, ?_⟩
  by_cases hb1 : b0 ≠ 109 ∨ b1 ≠ 107 ∨ b2 ≠ 0; · rw [ite_eq_left hb1] at h12 ⊢; exact ⟨rfl, h12⟩
  rw [ite_eq_right hb1] at h12 ⊢
  refine lkCps_mono hPM (hP h12) fun ⟨ps0, ⟨⟩⟩ m13 ⟨hm13, h13⟩ => ?_
  subst hm13; dsimp only at h13 ⊢
  by_cases hps0 : ps0 = 0#32; · rw [ite_eq_left hps0] at h13 ⊢; exact ⟨rfl, h13⟩
  rw [ite_eq_right hps0] at h13 ⊢
  refine lkCps_mono hTM (hT h13) fun ⟨ts0, ⟨⟩⟩ m14 ⟨hm14, h14⟩ => ?_
  subst hm14; dsimp only at h14 ⊢
  by_cases hts0 : ts0 ≠ 249#32; · rw [ite_eq_left hts0] at h14 ⊢; exact ⟨rfl, h14⟩
  rw [ite_eq_right hts0] at h14 ⊢
  rcases h14 with ⟨sz0, Rsz0, hmSz0, h15⟩; refine ⟨sz0, Rsz0, hmSz0, ?_⟩
  by_cases hsz0 : sz0 ≠ 10#64; · rw [ite_eq_left hsz0] at h15 ⊢; exact ⟨rfl, h15⟩
  rw [ite_eq_right hsz0] at h15 ⊢
  rcases h15 with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, h16⟩
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, Rb0, hmB0, ?_⟩
  by_cases hc0 : c0 ≠ 66 ∨ c1 ≠ 121 ∨ c2 ≠ 116 ∨ c3 ≠ 101 ∨ c4 ≠ 65 ∨ c5 ≠ 114 ∨
      c6 ≠ 114 ∨ c7 ≠ 97 ∨ c8 ≠ 121 ∨ c9 ≠ 0
  · rw [ite_eq_left hc0] at h16 ⊢; exact ⟨rfl, h16⟩
  · rw [ite_eq_right hc0] at h16 ⊢; exact ⟨rfl, h16⟩

private theorem ks_isBaMkName_mono (ro : RoState) :
    SpecMono (lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec) :=
  lkSfV2IsBaMkNameSpec_mono ro (fun _ _ _ _ _ _ h hi => hi _ _ h)
    (fun _ _ _ _ _ _ h hi => by
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
      · exact Or.inl ⟨a, hi _ _ b⟩
      · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
      · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩))
    (fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩)

private theorem ks_accelCb_has_safePin (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3SafeSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedSafeSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
      lkDecExtCoreSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    let S_nb4 := lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    let S_nb5 := lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3SafeSpec
      lkSfVerifyEnvPinnedSafeSpec S_chk5 S_run5
    let S_mv := lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (sfV2AccelCbEnv ro Ψ Γbase).Has "lk_sf_v2_accel_cb" (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  have hLiftB : ∀ {fs : List Fn} {g as bs} {S : Spec as bs},
      Γbase.Has g S → g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γbase fs).Has g S :=
    fun hg hnin xs m Q X hs => by
      rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ _ _ (hg xs m Q X hs)
  have hLiftP : ∀ {pre post : List Fn} {g as bs} {S : Spec as bs},
      (foldFnEnv ro Ψ Γbase pre).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (pre ++ post)).Has g S :=
    fun {pre post} _ _ _ _ hg hnin xs m Q X hs => by
      rw [foldFnEnv_append ro Ψ hxb, foldFnEnv_eq_of_not_mem hnin]
      exact foldFnEnv_xFree ro Ψ Γbase pre _ _ _ _ _ _ _ _ (hg xs m Q X hs)
  have hFM : ∀ {as bs : List Ty},
      SpecMono (fun (_ : Tup Val as) (_ : Mem 64) (_ : Post bs) (_ : XPost) => False) :=
    fun _ _ _ _ _ _ h => False.elim h
  have hFH : ∀ {Γ : Env} {g : Sym} {as bs : List Ty},
      Γ.Has g (fun (_ : Tup Val as) (_ : Mem 64) (_ : Post bs) (_ : XPost) => False) :=
    fun _ _ _ _ h => False.elim h
  have hRoP : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h
  have hRoT : SpecMono lkRoObjTagSpec := fun _ _ _ _ _ _ h hi => by
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c, d, e, f⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, hi _ _ b⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ f⟩)
  have hRoG : SpecMono lkRoCtorGetSpec := fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩
  have hRoGnd : SpecMono lkRoExprIsGroundSpec := fun _ _ _ _ _ _ h hi => by
    rcases h with ⟨a, b⟩ | ⟨a, b, c, d, e, f, g⟩ | ⟨a, b, c, d, e, f, g, h1⟩
    · exact Or.inl ⟨a, hi _ _ b⟩
    · exact Or.inr (Or.inl ⟨a, b, c, d, e, f, hi _ _ g⟩)
    · exact Or.inr (Or.inr ⟨a, b, c, d, e, f, g, hi _ _ h1⟩)
  have hNeM : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
    TypeChecker.EngineWpState.lkNameEqSpec_mono
  have hIncM : SpecMono lkIncSpec := TypeChecker.EngineWpState.lkIncSpec_mono
  have hDecM : SpecMono lkDecExtCoreSpec := fun _ _ _ _ _ _ h hi =>
    UnivTcCicEnvWpZoneEx.lkDecExtCoreSpec_mono h hi
  have hClrM : SpecMono v2TcClearCachesSpec := fun _ _ _ _ _ _ h hi => by
    rcases h with ⟨a, b, c, d, e, f, g, F, h1, h2, h3, hm, hk⟩
    exact ⟨a, b, c, d, e, f, g, F, h1, h2, h3, hm, fun H' td' m' x1 x2 x3 x4 x5 x6 x7 =>
      hi _ _ (hk H' td' m' x1 x2 x3 x4 x5 x6 x7)⟩
  have hInitM : SpecMono lkTcInitSpec := by
    rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R, hm, h⟩ hi
    exact ⟨p, R, hm, fun m' hm' => hi _ _ (h m' hm')⟩
  have hFpM : SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec
      (lkCinfoCValFieldSpec 1) (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec
      lkExprEqualHeapSpec) := by
    have hEqM : Env.Std3CleanCacheWp.ScSpecMono lkExprEqualHeapSpec :=
      fun _ _ _ _ _ _ ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        hQ⟩ hi => ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        fun res regs' m' hg hm hr => hi _ _ (hQ res regs' m' hg hm hr)⟩
    rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
    refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvCleanValidSpec_mono h
      fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
    by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨
        (et0 &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right hb] at h1 ⊢
    refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
      dsimp only [lkObjTagSpec] at h ⊢; by_cases hsc : isTaggedScalar p = true
      · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
      · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
      h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right ht4] at h2 ⊢
    refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
      ⟨v, R, hm, hi _ _ hq⟩) h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hu1] at h3 ⊢
    refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
      ⟨v, R, hm, hi _ _ hq⟩) h3 fun ⟨nm, ⟨⟩⟩ m4 h4 => ?_
    refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvFindCleanCinfoSpec_mono h4
      fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
    by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
    rw [ite_eq_right hci] at h5 ⊢
    refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩
      hi => ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_
    dsimp only at h6 ⊢
    by_cases hlp : lps ≠ 1#64; · rw [ite_eq_left hlp] at h6 ⊢; exact hi _ _ h6
    rw [ite_eq_right hlp] at h6 ⊢
    refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩
      hi => ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
    refine Env.Std3CleanCacheWp.scCps_mono lkScFastAppLitEqMr128Spec_mono h7
      fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
    by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
    rw [ite_eq_right hfe] at h8 ⊢
    by_cases hrt : rt0 = 0#64; · rw [ite_eq_left hrt] at h8 ⊢; exact hi _ _ h8
    rw [ite_eq_right hrt] at h8 ⊢
    exact Env.Std3CleanCacheWp.scCps_mono hEqM h8 fun _ _ hq => hi _ _ hq
  have hMkLitM : SpecMono (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
    rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
    refine lkCps_mono (S := lkLitMkExtSpec 0)
      (fun _ _ _ _ _ _ h1 hi1 => UnivTcCicEnvWpCtors.lkLitMkExtSpec_mono h1 hi1) h
      fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢; by_cases hl : lit = 0#64
    · rw [ite_eq_left hl] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hl] at h1 ⊢
      exact lkCps_mono (S := lkExprMkLitExtSpec)
        (fun _ _ _ _ _ _ h2 hi2 => UnivTcCicEnvWpCtors.lkExprMkLitExtSpec_mono h2 hi2) h1 hi
  have hAppM : SpecMono lkExprMkAppExtSpec := fun _ _ _ _ _ _ h hi =>
    UnivTcCicEnvWpCtors.lkExprMkAppExtSpec_mono h hi
  have hMcM : SpecMono lkExprMkConstExtSpec := fun _ _ _ _ _ _ h hi =>
    UnivTcCicEnvWpCtors.lkExprMkConstExtSpec_mono h hi
  have hNatM : SpecMono lkNatFromU64Spec := by
    rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
    by_cases hle : n.toNat ≤ Runtime.Spec.lkMaxSmallNat
    · rw [ite_eq_left hle] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hle] at h ⊢; rcases h with ⟨regs, live, rm, R, hm, hk⟩
      exact ⟨regs, live, rm, R, hm, fun r m' hr => hi _ _ (hk r m' hr)⟩
  have hScM : SpecMono lkRoSizedBytesCopySafeSpec := lkRoSizedBytesCopySafeSpec_mono
  have hBnM : SpecMono (lkSfNbMkAppBorrowedNatSpec lkIncSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec) := by
    rintro ⟨rt, hd, nat, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    exact lkCps_mono hIncM h fun () m1 h1 =>
      lkCps_mono hMkLitM h1 fun ⟨eN, ⟨⟩⟩ m2 h2 => by
        dsimp only at h2 ⊢; by_cases h0 : eN = 0#64
        · rw [ite_eq_left h0] at h2 ⊢; exact hi _ _ h2
        · rw [ite_eq_right h0] at h2 ⊢
          exact lkCps_mono hIncM h2 fun () m3 h3 => lkCps_mono hAppM h3 hi
  have hAcM : SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
    rintro ⟨rt, sn, ls, ⟨⟩⟩ m Q1 Q2 _ _ ⟨len, R0, hm0, h0⟩ hi
    refine ⟨len, R0, hm0, lkCps_mono c0MheapMallocSpec_mono_d2 h0 fun ⟨buf, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢; by_cases hb : buf = 0#64
    · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hb] at h1 ⊢
      refine lkCps_mono hScM h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢; by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at h2 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => hi _ _ h3
      · rw [ite_eq_right hok] at h2 ⊢; rcases h2 with ⟨gotLen, R2, hm2, h3⟩
        refine ⟨gotLen, R2, hm2, ?_⟩
        by_cases hg : gotLen ≠ len
        · rw [ite_eq_left hg] at h3 ⊢
          exact lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m3 h4 => hi _ _ h4
        · rw [ite_eq_right hg] at h3 ⊢; exact hi _ _ h3
  have hAwM : SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
    rintro ⟨rt, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢; by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hp] at h1 ⊢
      exact lkCps_mono lkSfNbZeroBytesSpec_mono h1 fun () m2 h2 => hi _ _ h2
  have hL : ∀ (pre suf : List Fn), lkSfV2NbHelper_fns = pre ++ suf →
      ∀ (f : Fn) {S : Spec f.as f.rs}, S.XFree →
      (∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro (foldFnEnv ro Ψ Γbase pre) Ψ f.body xs m Q (fun _ _ _ _ => False)) →
      f.name ∉ suf.tail.map Fn.name → suf.head? = some f →
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has f.name S := by
    intro pre suf hEq f S hxf hwp hnin hhd
    cases suf with
    | nil => cases hhd
    | cons f0 tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      unfold sfV2CbNbHelperEnv; rw [hEq]
      exact foldFnEnv_has_of_wpRoInd_split (pre := pre) (post := tl) hxb hnin hwp hxf
  have hStr4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_ro_str_eq_slice"
      (lkSfNbStrEqSliceRealSpec ro) :=
    hL [] lkSfV2NbHelper_fns rfl lk_sf_nb_ro_str_eq_slice (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_ro_str_eq_slice_wp ro _ Ψ hRoP hRoT
        (hLiftB hIp (by decide)) (hLiftB hTg (by decide)) xs m Q _ hs) (by decide) rfl
  have hFs4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_find_seg_start"
      (lkSfNbFindSegStartSpec ro) :=
    hL (lkSfV2NbHelper_fns.take 1) (lkSfV2NbHelper_fns.drop 1) (List.take_append_drop 1 _).symm
      lk_sf_nb_find_seg_start (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ Ψ xs m Q _ hs) (by decide) rfl
  have hZb : (foldFnEnv ro Ψ Γbase (lkSfV2NbHelper_fns.take 5)).Has "lk_sf_nb_zero_bytes"
      lkSfNbZeroBytesSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := lkSfV2NbHelper_fns.take 4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBn : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_mk_app_borrowed_nat" _ :=
    hL (lkSfV2NbHelper_fns.take 7) (lkSfV2NbHelper_fns.drop 7) (List.take_append_drop 7 _).symm
      lk_sf_nb_mk_app_borrowed_nat (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ hIncM hMkLitM hAppM
        (hLiftB hInc (by decide)) (hLiftB hMkLit (by decide)) (hLiftB hApp (by decide)) xs m Q _ hs)
      (by decide) rfl
  have hAc : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_copy_buf" _ :=
    hL (lkSfV2NbHelper_fns.take 10) (lkSfV2NbHelper_fns.drop 10) (List.take_append_drop 10 _).symm
      lk_sf_nb_alloc_copy_buf (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_copy_buf_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 hScM (hLiftB hMal (by decide)) (hLiftB hFree (by decide))
        (hLiftB hSc (by decide)) xs m Q _ hs) (by decide) rfl
  have hAw : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_zero_work" _ :=
    hL (lkSfV2NbHelper_fns.take 11) (lkSfV2NbHelper_fns.drop 11) (List.take_append_drop 11 _).symm
      lk_sf_nb_alloc_zero_work (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (hLiftB hMal (by decide))
        (by
          have heq : lkSfV2NbHelper_fns.take 11 =
              lkSfV2NbHelper_fns.take 5 ++ (lkSfV2NbHelper_fns.drop 5).take 6 := by
            dsimp only [lkSfV2NbHelper_fns]; rfl
          rw [heq]; exact hLiftP hZb (by decide)) xs m Q _ hs) (by decide) rfl
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p3 := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb]
  let p4 := p3 ++ [lk_sf_v2_is_ba_mk_name]
  let p5 := p4 ++ [lk_sf_v2_nb5_table_find]
  let p6 := p5 ++ [lk_sf_v2_nb5_recognize]
  let p7 := p6 ++ [lk_sf_v2_nb5_check_proof]
  let p8 := p7 ++ [lk_sf_v2_nb5_run_bin]
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClrM
        (hLiftB hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hMvPre : (foldFnEnv ro Ψ Γbase preMV).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    let preMV6 := preSync ++
      [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type, lk_sf_v2_mode_v_check_proof,
       lk_sf_v2_mode_v_run_jit, lk_sf_v2_mode_v_exec, lk_sf_v2_mode_v_cb_gates]
    have heq : preMV = preMV6 ++ [lk_sf_v2_mode_v_cb] := by
      dsimp only [preMV, preMV6, lkSfV2ModeVSrc_fns]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split (pre := preMV6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_wp ro _ Ψ hFM hFM hFH hFH xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMv : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = preMV ++ lkSfV2NbCbSrc_fns := by
      dsimp only [lkSfV2CbPreAccel_fns, preMV, preSync, preH]
    rw [heq]; exact hLiftP hMvPre (by decide)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono hFpM (lkSfSyncCtxEnvSpec_mono hClrM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hInitM lkTcDestroyExtCoreSpec_mono
    hCkM hDqM hDecM
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ hFpM (lkSfSyncCtxEnvSpec_mono hClrM)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hInitM lkTcDestroyExtCoreSpec_mono
        hCkM hDqM hDecM (hLiftB hFp (by decide)) (hLiftP hSync (by decide))
        (hLiftB hMal (by decide)) (hLiftB hFree (by decide)) (hLiftB hInit (by decide))
        (hLiftB hTd (by decide)) (hLiftB hNil (by decide)) (hLiftB hChk (by decide))
        (hLiftB hDeq (by decide)) (hLiftB hDec (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNb4P3 : (foldFnEnv ro Ψ Γbase p3).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : p3 = (p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) ++
        [lk_sf_v2_native_bin_cb] := by dsimp only [p3]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split
      (pre := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_native_bin_cb_wp ro _ Ψ hFM hFM hFH hFH xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hNb4 : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = p3 ++ [lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
        lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin,
        lk_sf_v2_native_bin5_cb] := by
      dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p3, p0, preMV, preSync, preH]
      simp [List.append_assoc]
    rw [heq]; exact hLiftP hNb4P3 (by decide)
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ hRoP hRoT hRoG
        (hLiftB hIp (by decide)) (hLiftB hTg (by decide)) (hLiftB hGt (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hFsM : SpecMono (lkSfNbFindSegStartSpec ro) := by
    rintro ⟨s, pos, ⟨⟩⟩ m Q1 Q2 _ _ ⟨bs, R, h1, h2, h3, hq⟩ hi
    exact ⟨bs, R, h1, h2, h3, hi _ _ hq⟩
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ hFsM
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftP hFs4 (by decide))
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftP hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := ks_isBaMkName_mono ro
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro hFsM
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ hRoP hRoT hRoGnd hRoG hNeM hTf5M hBa5M
        lkRoNatToU64SafeSpec_mono lkRoSizedBytesLenSafeSpec_mono
        (hLiftB hIp (by decide)) (hLiftB hTg (by decide)) (hLiftB hGd (by decide))
        (hLiftB hGt (by decide)) (hLiftB hNe (by decide)) hTf5 (hLiftP hBa5 (by decide))
        (hLiftB hNu (by decide)) (hLiftB hSl (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ hRoG hIncM hMcM hBnM hAppM hDecM hVerM
        (hLiftB hGt (by decide)) (hLiftB hInc (by decide)) (hLiftB hNil (by decide))
        (hLiftB hMc (by decide))
        (by have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
              simp [p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftP hBn (by decide))
        (hLiftB hApp (by decide)) (hLiftB hDec (by decide))
        (by have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p5, p4, p3, List.append_assoc]
            rw [heq]; exact hLiftP hVer (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRb5 : (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ hAcM hAwM c0MheapFreeSpec_mono_d2 hNatM
        hMkLitM
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftP hAc (by decide))
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftP hAw (by decide))
        (hLiftB hFree (by decide)) (hLiftB hNat (by decide)) (hLiftB hMkLit (by decide))
        xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec5M := lkSfV2Nb5RecognizeSpec_mono ro hRoP hRoT hRoGnd hRoG hNeM hTf5M hBa5M
    lkRoNatToU64SafeSpec_mono lkRoSizedBytesLenSafeSpec_mono
  have hCp5M := lkSfV2Nb5CheckProofSpec_mono hRoG hIncM hMcM hBnM hAppM hDecM hVerM
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM hAcM hAwM c0MheapFreeSpec_mono_d2 hNatM hMkLitM
  have hMvMono : SpecMono (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt0, wc0, e0, c0, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfModeVCbSpec] at h ⊢
    by_cases h0 : rt0 = 0#64 ∨ wc0 = 0#64 ∨ c0 = 0#64 ∨ e0 = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env0, up0, R0, hm0, h1⟩
    refine ⟨env0, up0, R0, hm0, ?_⟩
    by_cases h1c : env0 = 0#64 ∨ up0 ≠ 0#64
    · rw [ite_eq_left h1c] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right h1c] at h1 ⊢
    rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, h2⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, ?_⟩
    by_cases h2c : a1 = 0#64 ∨ a2 = 0#64 ∨ a3 = 0#64 ∨ a8 = 0#64 ∨ a5 = 0#64
    · rw [ite_eq_left h2c] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right h2c] at h2 ⊢; rcases h2 with ⟨_, _, _, _, hf⟩; exact False.elim hf
  refine sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb (lkSfV2NativeBinCbSpec_mono hFM hFM)
    (lkSfV2NativeBin5CbSpec_mono hRec5M hBa5M lkSfCheckExprStd3SafeSpec_mono
      lkSfVerifyEnvPinnedSafeSpec_mono hCp5M hRb5M) hMvMono hNb4 ?_ hMv
  have heq : lkSfV2CbPreAccel_fns = p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p8, p7, p6, p5, p4, p3, p0,
      preMV, preSync, preH]; simp [List.append_assoc]
  rw [heq]
  exact foldFnEnv_has_of_wpRoInd_split (pre := p8) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_native_bin5_cb_wp ro _ Ψ hRec5M hBa5M
      lkSfCheckExprStd3SafeSpec_mono lkSfVerifyEnvPinnedSafeSpec_mono hCp5M hRb5M
      (by change (foldFnEnv ro Ψ Γbase (p6 ++
            [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact hLiftP hRec5 (by decide))
      (by change (foldFnEnv ro Ψ Γbase (p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
            lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact hLiftP hBa5 (by decide))
      (hLiftB hS3 (by decide)) (hLiftB hPi (by decide)) (hLiftP hCp5 (by decide)) hRb5
      xs m Q _ hs) (fun _ _ _ _ _ h => h)

private theorem ks_nb5_pack_ext
    {ro : RoState} {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env_ext : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest exBag : Bag} {rawOuter : AllocMap} {F_outer F_rest : Mem 64 → Prop} {inHook : BitVec 32}
    {hits misses rej : BitVec 64} {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64}
    {H H' : LkHeapMap} {mF0 mX : Mem 64} {P_other : Mem 64 → Prop}
    {w0 w1 w2 w3 w4 w5 w6 mvE' mvV' : BitVec 64}
    {tcCs' : SfTcCaches} {R_pin' : BitVec 64 → Nat} {ngPfx' ngIdx' : BitVec 64} {pfxNm' : LkName}
    (hFrO : LkExtFramed rawOuter F_outer) (hEnvSubRest : ∀ q, 0 < R_env_ext q → 0 < rest q)
    (hNoMd : ∀ p ∈ mvM.pins, LkConstInfoNoMData p.expected)
    (hactx0 : actx ≠ 0#64) (htcSt0 : tcSt ≠ 0#64) (hhkCfg0 : hkCfg ≠ 0#64)
    (hmvTrig0 : mvTrig ≠ 0#64) (hmctx0 : mctx ≠ 0#64) (hnbTrig0 : nbTrig ≠ 0#64)
    (hnbCtx0 : nbCtx ≠ 0#64) (hpins0 : pins ≠ 0#64) (hnp1 : 1 ≤ np.toNat)
    (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat) (htbl0 : tbl ≠ 0#64)
    (hsing0 : singH ≠ 0#64)
    (hMvDen : ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM)
    (hCsDen : csH ≠ 0#64 → ∃ e0, lkDecodeModel.den (H, AllocMap.empty) csH (.expr e0))
    (hRootsIn : SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest)
    (hmF0 : F_rest mF0)
    (hleRest : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
    (hMpz' : LkMpzAllocClosedOn H' (rcSupp rest))
    (hCs' : SfMemSafeCachesWf H' R_pin' tcCs') (hNg' : LiveNameIn H' ngPfx' pfxNm')
    (hNgI' : ngIdx'.toNat ≤ 0xFFFFFFFF)
    (hmX : (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvV' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0 ⋆ P_other) mX) :
    ∃ mExt',
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook H'
        (bagAdd exBag (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs' p + R_pin' p +
          rcUnit ngPfx' p) rest))
        (allocMapUnion tcCs'.bufLive rawOuter) mExt' ∧
      (Eq mExt' ⋆ F_rest ⋆ P_other) mX := by
  have hmXF := sep_mono (P := Eq mF0) (fun _ hx => hx ▸ hmF0) (by fperm hmX : (Eq mF0 ⋆ _) mX)
  obtain ⟨mExt', mO, hu, hd, hmE', hmO⟩ := sep_iff.mp (by fperm hmXF :
    ((lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ tcCs'.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvV' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer) ⋆ (F_rest ⋆ P_other)) mX)
  have hDenMono : ∀ q v, 0 < rest q → lkDecodeModel.den (H, AllocMap.empty) q v →
      lkDecodeModel.den (H', AllocMap.empty) q v := fun q v hq hd =>
    plug_lkDecodeDenNz_mono_on_mask hleRest (TwoZoneReach.root hq) hd
  refine ⟨mExt', ⟨hFrO, hEnvSubRest, hMpz', hNoMd, exBag, hits, misses, rej, mvE', mvV', tcCs',
    R_pin', ngPfx', ngIdx', pfxNm', t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    w0, w1, w2, w3, w4, w5, w6, nbMrd, nbFl, nbRsv, rfl, rfl,
    hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0, hCs', hNg', hNgI',
    modeVBlobDen_preserve_of_den hMvDen hDenMono hRootsIn,
    fun hne => let ⟨e0, hd0⟩ := hCsDen hne
      have hCsPos : 0 < rest csH := hRootsIn csH (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega)
      ⟨e0, hDenMono csH (.expr e0) hCsPos hd0⟩,
    hRootsIn, hmE'⟩, by have h1 := sep_iff.mpr ⟨mExt', mO, hu, hd, rfl, hmO⟩; fperm h1⟩

private theorem ks_nb5_framed_after_prf
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver tcSt : BitVec 64}
    {uc pi cpi : BitVec 32} {rawBase A rawOuter : AllocMap} {F_outer F_rest : Mem 64 → Prop}
    {H4 : LkHeapMap} {R_pin4 : BitVec 64 → Nat} {cs4 : SfTcCaches}
    {mW0 mEnv mEnv4 mF0 mOrig : Mem 64}
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) mOrig)
    (hOrigEq : mOrig = mW0.union (mEnv.union mF0))
    (hDomE04 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv4)
    (hCs4 : SfMemSafeCachesWf H4 R_pin4 cs4) (hFrO : LkExtFramed rawOuter F_outer)
    {P R : Mem 64 → Prop}
    (hSubP : ∀ mx, P mx →
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆ cs4.mem tcSt ⋆ F_outer ⋆ Eq mF0 ⋆ R) mx) :
    LkExtFramed
      (allocMapUnion rawBase (allocMapUnion (allocMapUnion cs4.bufLive rawOuter) A)) P := by
  let A_ext4 := allocMapUnion cs4.bufLive rawOuter
  intro q c hq mx hmx0
  have hmx := hSubP mx hmx0
  change allocMapUnion rawBase (allocMapUnion A_ext4 A) q = some c at hq
  unfold allocMapUnion at hq
  cases hr : rawBase q with
  | some cr =>
    have hOld := hFrRest q cr (by unfold allocMapUnion; rw [hr]) mOrig hmOrigWF
    rw [hOrigEq] at hOld
    rcases plug_mem_union_iff.mp hOld with hqW | hqEF
    · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ _) mx)
      rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
    · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
      · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
        subst hmE'; rw [← huE']
        exact plug_mem_union_iff.mpr (Or.inl (hDomE04 q cr (by simp [allocMapUnion, hr]) hqE))
      · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
        subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)
  | none =>
    rw [hr] at hq
    cases hae : A_ext4 q with
    | some cae =>
      dsimp only [A_ext4] at hae; unfold allocMapUnion at hae
      cases hcs : cs4.bufLive q with
      | some ccs =>
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (cs4.mem tcSt ⋆ _) mx)
        rw [← hu]
        exact plug_mem_union_iff.mpr (Or.inl
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCs4 q ccs hcs m1 h1))
      | none =>
        rw [hcs] at hae
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
        rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q cae hae m1 h1))
    | none =>
      rw [hae] at hq
      have hOld := hFrRest q c (by unfold allocMapUnion; rw [hr]; exact hq) mOrig hmOrigWF
      rw [hOrigEq] at hOld
      rcases plug_mem_union_iff.mp hOld with hqW | hqEF
      · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
          (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ _) mx)
        rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
      · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
        · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv4 ⋆ _) mx)
          subst hmE'; rw [← huE']
          exact plug_mem_union_iff.mpr (Or.inl (hDomE04 q c (by simp [allocMapUnion, hr, hq]) hqE))
        · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
          subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)

private theorem ks_nb5_lift_env5
    {envP envVer ngPfx4 : BitVec 64} {lkenv : LkEnv} {pfxNm4 : LkName}
    {R_env R R_loc0 R_pin4 : BitVec 64 → Nat} {exBag rest : Bag} {cs4 : SfTcCaches}
    {H H4 H5 : LkHeapMap} {mEnv4 : Mem 64}
    (hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4))
    (hleEnv04 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H4)
    (hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4))
    (hMpzClRest : LkMpzAllocClosedOn H (rcSupp rest))
    (hSt4 : LkAlgHeapInvLe 0 H4
      (fun q => (R_loc0 q + bagAdd exBag (bagAdd
        (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p) rest) q) +
        rcFull R_env R q))
    (hCs4 : SfMemSafeCachesWf H4 R_pin4 cs4) (hNg4 : LiveNameIn H4 ngPfx4 pfxNm4)
    (hmEnv4 : lkEnvLiveMemVerCov H4 R_env envP envVer lkenv mEnv4)
    (hle45 : LkHeapLeOn (HeapReach H4 (rcSupp
      (fun q => (R_loc0 q + bagAdd exBag (bagAdd
        (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p) rest) q) +
        rcFull R_env R q))) H4 H5) :
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
      (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) ∧
    LkHeapLeOn (HeapReach H (rcSupp R_env)) H H5 ∧
    LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
      (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H5) ∧
    LkMpzAllocClosedOn H5 (rcSupp rest) ∧
    SfMemSafeCachesWf H5 R_pin4 cs4 ∧ LiveNameIn H5 ngPfx4 pfxNm4 ∧
    lkEnvLiveMemVerCov H5 R_env envP envVer lkenv mEnv4 := by
  let R_tc4 : BitVec 64 → Nat :=
    fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p
  let R_ext4 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc4 rest)
  let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
  have hle05M := plug_heapLeOn_trans hleMask04
    ((UnivMpzBoundLeReach.lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot4] at hq ⊢; omega))).anti
      fun _ h => UnivMpzBoundLeReach.heapReach_mask_iff.mp h)
  have hleEnv45 : LkHeapLeOn (HeapReach H4 (rcSupp R_env)) H4 H5 :=
    hle45.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)
  have hleEnv05 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H5 :=
    plug_heapLeOn_trans hleEnv04 hleEnv45
  have hleR05M := plug_heapLeOn_trans hleRestMask04
    ((UnivMpzBoundLeReach.lkHeapLeOn_mask (hle45.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot4, R_ext4, bagAdd] at hq ⊢; omega))).anti
      fun _ h => UnivMpzBoundLeReach.heapReach_mask_iff.mp h)
  have hMpz5 := plug_lkMpzAllocClosedOn_mono_mask hleR05M hMpzClRest
  have hCs5 := UnivTcTotalTermBase.sfMemSafeCachesWf_mono_on hSt4.2.1
    (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
      dsimp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega))
    (hle45.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot4, R_ext4, R_tc4, bagAdd] at hq ⊢; omega)) hCs4
  have hNg5 := liveNameIn_mono_on hle45 (heapClosed_reach _ _) (TwoZoneReach.root (by
    simp only [rcSupp, bagAdd, rcUnit]; simp; omega)) hNg4
  have hmEnv5 := lkEnvLiveMemVerCov_mono_on hSt4.2.1
    (fun q hq => hSt4.2.2.2.2.2.2.2 q (by
      dsimp only [rcSupp, R_tot4, rcFull] at hq ⊢; omega)) hleEnv45 hmEnv4
  exact ⟨hle05M, hleEnv05, hleR05M, hMpz5, hCs5, hNg5, hmEnv5⟩

private theorem ks_nb5_frRest2
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {rawBase A : AllocMap} {F_rest : Mem 64 → Prop} {mW0 mEnv mEnv2 mF0 : Mem 64}
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmOrigWF : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)))
    (hEnvDom2 : ∀ q, q ∈ mEnv → q ∈ mEnv2) :
    LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv2 ⋆ Eq mF0) := by
  intro q c hq mx hmx
  have hOld := hFrRest q c hq _ hmOrigWF
  rcases plug_mem_union_iff.mp hOld with hqW | hqEF
  · obtain ⟨mW', _, huW', _, hmW', _⟩ := sep_iff.mp (by fperm hmx :
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mx)
    rw [← huW', plug_whnfCtx_det hmW' hmW0]; exact plug_mem_union_iff.mpr (Or.inl hqW)
  · rcases plug_mem_union_iff.mp hqEF with hqE | hqF
    · obtain ⟨mE', _, huE', _, hmE', _⟩ := sep_iff.mp (by fperm hmx : (Eq mEnv2 ⋆ _) mx)
      subst hmE'; rw [← huE']; exact plug_mem_union_iff.mpr (Or.inl (hEnvDom2 q hqE))
    · obtain ⟨mF', _, huF', _, hmF', _⟩ := sep_iff.mp (by fperm hmx : (Eq mF0 ⋆ _) mx)
      subst hmF'; rw [← huF']; exact plug_mem_union_iff.mpr (Or.inl hqF)

private theorem ks_nb5_orig_wf
    {wctx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {F_rest : Mem 64 → Prop} {mF0 mRemF0 mW0 mRemW0 mEnv : Mem 64}
    (hdF0 : mF0.inter mRemF0 = ∅) (hmF0 : F_rest mF0)
    (huW0 : mW0.union mRemW0 = mRemF0) (hdW0 : mW0.inter mRemW0 = ∅)
    (hmW0 : TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver mW0)
    (hmEnvIn : ∃ R, (Eq mEnv ⋆ R) mRemW0) :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mW0.union (mEnv.union mF0)) := by
  obtain ⟨_, hEIn⟩ := hmEnvIn
  obtain ⟨mE0, _, huE0, _, hEqE0, _⟩ := sep_iff.mp hEIn; subst hEqE0
  have hdEF : mEnv.inter mF0 = ∅ := plug_mem_disj_of fun k hkE hkF =>
    plug_mem_disj_not_both hdF0 hkF (by
      rw [← huW0, ← huE0]
      exact plug_mem_union_iff.mpr (Or.inr (plug_mem_union_iff.mpr (Or.inl hkE))))
  have hdWEF : mW0.inter (mEnv.union mF0) = ∅ := plug_mem_disj_of fun k hkW hkEF => by
    rcases plug_mem_union_iff.mp hkEF with hkE | hkF
    · exact plug_mem_disj_not_both hdW0 hkW (by
        rw [← huE0]; exact plug_mem_union_iff.mpr (Or.inl hkE))
    · exact plug_mem_disj_not_both hdF0 hkF (by
        rw [← huW0]; exact plug_mem_union_iff.mpr (Or.inl hkW))
  have h1 := sep_iff.mpr ⟨mW0, mEnv.union mF0, rfl, hdWEF, hmW0,
    sep_iff.mpr ⟨mEnv, mF0, rfl, hdEF, rfl, hmF0⟩⟩
  fperm h1

private theorem ks_nb5Cb_pin_safe
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_env_ext R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook H
      R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" [i64, i64, i64] [i64])
      (semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" [i64, i64, i64] [i32])
      lkDecExtCoreSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ
      (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
      lkNatFromU64Spec S_ml
    lkCps (lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3SafeSpec
        lkSfVerifyEnvPinnedSafeSpec S_chk5 S_run5)
      (rt, wctx, e, nbCtx, ev, ()) Q m := by
  have hPlugSave := hPlug
  rcases hPlug with ⟨hFrO, hEnvSubRest, hMpzClRest, hNoMd, exBag, hits, misses, rej, mvEnv,
    mvEnvVer,
    tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRextEq, hAextEq, hactx0, htcSt0, hhkCfg0, hmvTrig0, hmctx0, hnbTrig0, hnbCtx0,
    hpins0, hnp1, hnpLe, hpesLen, htbl0, hsing0,
    hCsWf, hNgL, hNgIdx, hMvDen, hCsDen, hRootsIn, hmExtBody⟩
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  dsimp only [lkCps]; unfold lkSfV2NativeBin5CbSpec; dsimp only
  by_cases hev0 : ev = 0#64
  · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hev0))))]
    exact hOut 0#64 0#32 H R_ext A_ext mEnv mExt m (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _)
      (by rw [ite_eq_left rfl]; exact hAlg) (by rw [ite_eq_left rfl]; exact hMpzR) hPlugSave hmEnv
      (v2EnvCacheMut_refl _ _) (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl)
      (fun h => absurd rfl h) hm
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hrt0 h; exact hwctx0 h
                       exact hnbCtx0 h; exact he0 h; exact hev0 h)]
  obtain ⟨evNm, _, hEvL⟩ : ∃ nm, mvM.evalWpName = some nm ∧ LiveNameIn H ev nm := by
    have hE' := hMvDen.2.1; unfold OptDen at hE'
    cases hEq : mvM.evalWpName with
    | none => rw [hEq] at hE'; exact absurd hE' hev0
    | some nm => rw [hEq] at hE'; exact ⟨nm, rfl, hE'.2.2⟩
  have hmExtLift0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ F_rest) m := by
    have h1 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExtBody) (by fperm hm : (Eq mExt ⋆ _) m)
    fperm h1
  obtain ⟨mF0, mRemF0, huF0, hdF0, hmF0, hmRemF0⟩ := sep_iff.mp (by fperm hmExtLift0 :
    (F_rest ⋆ _) m)
  obtain ⟨mW0, mRemW0, huW0, hdW0, hmW0, hmRemW0⟩ := sep_iff.mp (by fperm hmRemF0 :
    (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ _) mRemF0)
  have hmOrigWF := ks_nb5_orig_wf hdF0 hmF0 huW0 hdW0 hmW0 ⟨_, by fperm hmRemW0⟩
  have hmExtLift : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆
      lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      lkSfHookCfgMem hkCfg rsl ev pins np ⋆
      lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem actx mctx nbCtx ⋆
      SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
      univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) m := by
    have h1 := sep_iff.mpr ⟨mF0, mRemF0, huF0, hdF0, rfl, hmRemF0⟩; fperm h1
  have hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none := fun p => by
    obtain ⟨mC, mRestC, _, hdC, hC, hRestC⟩ := sep_iff.mp (by fperm hmExtBody :
      (tcCs.mem tcSt ⋆ (F_outer ⋆ _)) mExt)
    obtain ⟨mO, _, huO, _, hO, _⟩ := sep_iff.mp hRestC
    cases hcs : tcCs.bufLive p with
    | none => exact Or.inl rfl
    | some c1 =>
      cases ho : rawOuter p with
      | none => exact Or.inr rfl
      | some c2 =>
        have h1' := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf p c1 hcs mC hC
        have h2' := hFrO p c2 ho mO hO
        exact False.elim (plug_mem_disj_not_both hdC h1'
          (by rw [← huO]; exact plug_mem_union_iff.mpr (Or.inl h2')))
  have hRetZero := fun w0 w1 w2 w3 w4 w5 w6 mvE' mvV' (werr' : BitVec 32) (H' : LkHeapMap)
      (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64)
      (pfxNm' : LkName) (mEnv' mX : Mem 64)
      (hle : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
        (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
      (hleEnv : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H')
      (hleR : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'))
      (hMpz' : LkMpzAllocClosedOn H' (rcSupp rest))
      (hA' : LkAlgHeapInvLe 0 H' (fun q => (R_loc0 q + bagAdd exBag (bagAdd
        (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) rest) q) +
        rcFull R_env R q))
      (hB' : LkHeapMpzBoundWfOnReach H' (rcSupp (fun q => (R_loc0 q + bagAdd exBag (bagAdd
        (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) rest) q) +
        rcFull R_env R q)))
      (hCs' : SfMemSafeCachesWf H' R_pin' cs') (hNg' : LiveNameIn H' ngPfx' pfxNm')
      (hNgI' : ngIdx'.toNat ≤ 0xFFFFFFFF)
      (hmEnv' : lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv')
      (hMut' : v2EnvCacheMut envP mEnv mEnv')
      (hDom' : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv')
      (hDBE' : ∀ p, rawBase p = none ∨ allocMapUnion cs'.bufLive rawOuter p = none)
      (hDEA' : ∀ p, allocMapUnion cs'.bufLive rawOuter p = none ∨ A p = none)
      (hmX : (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion (allocMapUnion cs'.bufLive rawOuter) A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvV' ⋆ lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig w0 w1 w2 w3 w4 w5 w6 ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆
        SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH [csH] ⋆
        univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0) mX) =>
    (by
      obtain ⟨mExt', hP', hmE'⟩ := ks_nb5_pack_ext hFrO hEnvSubRest hNoMd hactx0 htcSt0 hhkCfg0
        hmvTrig0 hmctx0 hnbTrig0 hnbCtx0 hpins0 hnp1 hnpLe hpesLen htbl0 hsing0 hMvDen hCsDen
        hRootsIn hmF0 hleR hMpz' hCs' hNg' hNgI' (by fperm hmX)
      exact hOut 0#64 werr' H' _ _ mEnv' mExt' mX hle hleEnv (by rw [ite_eq_left rfl]; exact hA')
        (by rw [ite_eq_left rfl]; exact hB') hP' hmEnv' hMut' hDom' hDBE' hDEA' (fun _ => rfl)
        (fun h => absurd rfl h) (by fperm hmE') : Q (0#64, ()) mX)
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨R0, hm0E⟩ := hmUp0
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hm0E, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, _,
    by unfold lkSfNativeBinCtxMem at hmExtLift; fperm hmExtLift, ?_⟩
  have hnp0 : np ≠ 0#64 := fun h => by rw [h] at hnp1; exact absurd hnp1 (by decide)
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact htcSt0 h
    · exact hpins0 h
    · exact hnp0 h
    · exact htbl0 h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hnbTrig0 h
    · exact hsing0 h)]
  refine v2Kissat_nb5Recognize_sound ro hev0 hAlg hE hRE hEvL (by fperm hmExtLift)
    (fun w0 w1 w2 w3 w4 w5 w6 m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hRetZero w0 w1 w2 w3 w4 w5 w6 mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
        m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
        (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
        (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
        (by rw [hAextEq] at hm1; fperm hm1))
    (fun e1P e2P e3P e4P aSymP aWP proofE b0N b1N _ b0 b1 workCap n0 n1 proofExpr m1
        _ _ _ _ hfit hwLe hb0L hb1L hRb0 hRb1 hEnc0 hEnc1 hSymL hRSym hWL hRW
        hPrfL hRPrf hct0 hct1 hct2 hct3 hct4 hm1 => by
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨0#64, 1#64, singH, _, by
        unfold lkSfNativeBinTrigMem lkSfNativeBinCtxMem at hm1; fperm hm1, ?_⟩
      rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
      refine ⟨csH, _, by
        rw [show singH + 0#64 * 8#64 = singH by bv_omega]; simp only [array64, sep_emp] at hm1
        fperm hm1, ?_⟩
      by_cases hcs0 : csH = 0#64
      · rw [ite_eq_left hcs0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hcs0]
      obtain ⟨hPesML, hPesIdx⟩ := ks_pinsDen_idx pes mvM.pins hMvDen.2.2.2.2.2.2
      refine ⟨pins, np, pes.map Prod.fst, by simp [hpesLen], by omega, ?_⟩
      refine ks_pinScan_to_tcSafe (ks_isBaMkName_mono ro)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1)
        (fun h => ks_isBaMkName_ro_eq h) (Nat.zero_le _) ?_
      refine v2Kissat_nb5PinScan_sound ro hAlg hPesML
        (fun j hj => ⟨hPesIdx j hj, ks_pin_nm_in_roots hMvDen.2.2.2.2.2.2 hRootsIn hj⟩)
        (by unfold lkSfNativeBinCtxMem at hm1; fperm hm1) fun baMkNm hba => ?_
      by_cases hba0 : baMkNm = 0#64
      · rw [ite_eq_left hba0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m1 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm1; fperm hm1)
      rw [ite_eq_right hba0]
      obtain ⟨hBaL, hBaRest⟩ := hba.resolve_left hba0
      refine ⟨proofE, _, by unfold lkSfNativeBinTrigMem at hm1; fperm hm1, ?_⟩
      refine plug_checkExprStd3_noEnvCl hrt0 hAlg hmEnv hPrfL (by fperm hm1)
        fun stdOk m2 hm2 => ?_
      dsimp only
      by_cases hso : stdOk = 0#32
      · rw [ite_eq_left hso]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv
          m2 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv (v2EnvCacheMut_refl _ _)
          (fun _ _ _ hq => hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm2; fperm hm2)
      rw [ite_eq_right hso]
      refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; fperm hm2, ?_⟩
      refine plug_verifyEnvPinned_noEnvCl hrt0 hnpLe hpesLen hMvDen.2.2.2.2.2.2 hAlg hmEnv
        (by fperm hm2) fun pinOk mEnv2 m3 hmEnv2 hEnvDom2 hMut2 hm3 => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvEnv mvEnvVer 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv2
          m3 (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hMpzClRest
          (hRextEq ▸ hAlg) (hRextEq ▸ hMpzR) hCsWf hNgL hNgIdx hmEnv2 hMut2
          (fun q _ _ hq => hEnvDom2 q hq) (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA)
          (by rw [hAextEq] at hm3; fperm hm3)
      rw [ite_eq_right hpo]
      -- Proof check + `bv_solve_bytes_buf` run!
      let R_tc0 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      let R_keep : BitVec 64 → Nat := fun q => (R_loc0 q + exBag q + rest q) + R q
      have hBagEq : (fun p => R_tc0 p + rcFull R_env R_keep p) =
          (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q) := by
        funext q; rw [hRextEq]; dsimp only [R_tc0, R_keep]; simp only [bagAdd, rcFull]; omega
      have hFrRest2 := ks_nb5_frRest2 hFrRest hmW0 hmOrigWF hEnvDom2
      let F_ext5 : Mem 64 → Prop :=
        lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆
        lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
          (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) proofE ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
          0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
        array64 singH [csH] ⋆ univPinArrayMem pins pes ⋆ F_outer
      have hFrO5 : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_ext5 mx → q ∈ mx :=
        fun q c hq => Or.inr fun mx hmx => by
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by dsimp only [F_ext5] at hmx; fperm hmx :
            (F_outer ⋆ _) mx)
          rw [← hu]; exact plug_mem_union_iff.mpr (Or.inl (hFrO q c hq m1 h1))
      obtain ⟨shE, ⟨_, hShL⟩⟩ := hCsDen hcs0
      have hSubK : ∀ q, 0 < R_loc0 q + rcFull R_env R q → 0 < R_env q + R_keep q := fun q hq => by
        dsimp only [R_keep]; unfold rcFull at hq; omega
      have hSubRestK : ∀ q, 0 < rest q → 0 < R_env q + R_keep q := fun q hq => by
        dsimp only [R_keep]; omega
      have hCsRestPos : 0 < rest csH := hRootsIn csH (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hcs0]; simp; omega)
      refine v2Drv_nb5CheckProof_mr128 apiP ro (eE := eE) hBP hrt0 htcSt0 hcs0 hba0 hRecAr
        (hAextEq ▸ hDisjBE) (hAextEq ▸ hDisjEA) hDisjCO hFrO5 hFrRest2
        (by dsimp only; rw [hBagEq]; exact hAlg) (by dsimp only; rw [hBagEq]; exact hMpzR)
        hmEnv2 hCsWf hNgL hNgIdx hShL (TwoZoneReach.root (hSubRestK _ hCsRestPos))
        hBaL (TwoZoneReach.root (hSubRestK _ hBaRest))
        hSymL (heapReach_mono_root hSubK _ hRSym) hWL (heapReach_mono_root hSubK _ hRW)
        hPrfL (heapReach_mono_root hSubK _ hRPrf)
        hb0L (heapReach_mono_root hSubK _ hRb0) hb1L (heapReach_mono_root hSubK _ hRb1)
        hct0 hct1 hct2 hct3 hct4
        (fun mx hmx => ⟨lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
            lkSfHookCfgMem hkCfg rsl ev pins np ⋆
            lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
            lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
            cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
            cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
            cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
            cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
            cell64 (nbCtx + 24#64) tbl ⋆ cell64 (nbCtx + 32#64) 1#64 ⋆
            cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
            cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
            cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
            lkSfV2AccelCtxMem actx mctx nbCtx ⋆
            SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆
            univPinArrayMem pins pes ⋆ F_outer,
          by dsimp only [F_ext5] at hmx
             unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmx
             simp only [array64, sep_emp] at hmx; fperm hmx⟩)
        (by dsimp only [F_ext5]; rw [← hAextEq]; fperm hm3)
        fun prfOk werr4 mvE4 mvV4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m4
          hle04 hleEnv04 hSt4 hB4 hCs4 hNg4 hNgI4 hmEnv4 hEqE4 hDomE4 hDBE4 hDEA4 hPrfWerr hm4 => ?_
      dsimp only
      let R_tc4 : BitVec 64 → Nat :=
        fun p => rcUnit 1#64 p + sfTcCachesMapRc cs4 p + R_pin4 p + rcUnit ngPfx4 p
      let R_ext4 : BitVec 64 → Nat := bagAdd exBag (bagAdd R_tc4 rest)
      let A_ext4 : AllocMap := allocMapUnion cs4.bufLive rawOuter
      let R_tot4 : BitVec 64 → Nat := fun q => (R_loc0 q + R_ext4 q) + rcFull R_env R q
      have hBagEq4 : (fun p => R_tc4 p + rcFull R_env R_keep p) = R_tot4 := by
        funext q; dsimp only [R_tot4, R_ext4, R_keep, R_tc4]; simp only [bagAdd, rcFull]; omega
      dsimp only at hSt4 hB4; rw [hBagEq4] at hSt4 hB4
      have hleMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubK)
      have hleRestMask04 : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp rest))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H4) := hle04.anti (heapReach_mono_root hSubRestK)
      have hMut4 : v2EnvCacheMut envP mEnv mEnv4 := hEqE4 ▸ hMut2
      have hDomE04 : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv4 :=
        fun q c hqc hq => hDomE4 q c hqc (hEnvDom2 q hq)
      by_cases hprf0 : prfOk = 0#32
      · rw [ite_eq_left hprf0]
        exact hRetZero 0#64 b0N b1N (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size)
          (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 werr4 H4 cs4 R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4
          m4 hleMask04 hleEnv04 hleRestMask04
          (plug_lkMpzAllocClosedOn_mono_mask hleRestMask04 hMpzClRest) hSt4 hB4 hCs4 hNg4 hNgI4
          hmEnv4 hMut4 hDomE04 hDBE4 hDEA4 (by dsimp only [F_ext5] at hm4; fperm hm4)
      rw [ite_eq_right hprf0]
      have hw40 : werr4 = 0#32 := hPrfWerr hprf0; subst hw40
      have hb0_4 : LiveNatIn H4 b0N n0 := plug_liveNatIn_mono_on_mask hleMask04 hRb0 hb0L
      have hb1_4 : LiveNatIn H4 b1N n1 := plug_liveNatIn_mono_on_mask hleMask04 hRb1 hb1L
      obtain ⟨fnPtr4, F_tbl4, hAddr4, hm4Tbl, hRepTbl4⟩ := ks_table_split_one_exact
        (by dsimp only [F_ext5] at hm4; fperm hm4 :
          (SfNativeBinTableExactMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
      have hFr4 := ks_nb5_framed_after_prf hFrRest hmW0 hmOrigWF rfl hDomE04 hCs4 hFrO
        (P := cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr4 ⋆ cell64 (nbCtx + 40#64) nbTrig ⋆
           cell64 (nbCtx + 24#64) tbl ⋆ cell64 nbTrig 0#64 ⋆
           cell64 (nbTrig + 8#64) b0N ⋆ cell64 (nbTrig + 16#64) b1N ⋆
           cell64 (nbTrig + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (nbTrig + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (nbTrig + 40#64) (BitVec.ofNat 64 workCap) ⋆
           (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ Eq mEnv4 ⋆
            cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvE4 ⋆
            lkNameGenMem (tcSt + 24#64) ngPfx4 ngIdx4 ⋆ cs4.mem tcSt ⋆
            cell64 (tcSt + 208#64) mvV4 ⋆
            lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
            lkSfHookCfgMem hkCfg rsl ev pins np ⋆
            lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
            lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
            cell64 (nbTrig + 48#64) proofE ⋆
            cell64 nbCtx tcSt ⋆ cell64 (nbCtx + 8#64) pins ⋆ cell64 (nbCtx + 16#64) np ⋆
            cell64 (nbCtx + 32#64) 1#64 ⋆ cell64 (nbCtx + 48#64) singH ⋆
            cell64 (nbCtx + 56#64) 0#64 ⋆ cell64 (nbCtx + 64#64) 0#64 ⋆
            cell64 (nbCtx + 72#64) 0#64 ⋆ cell64 (nbCtx + 80#64) nbMrd ⋆
            cell64 (nbCtx + 88#64) nbFl ⋆ cell64 (nbCtx + 96#64) nbRsv ⋆
            lkSfV2AccelCtxMem actx mctx nbCtx ⋆ F_tbl4 ⋆ array64 singH [csH] ⋆
            univPinArrayMem pins pes ⋆ F_outer ⋆ Eq mF0))
        (fun mx hmx => by fperm hmx)
      have hLiftEnv5 := fun {H5 : LkHeapMap}
          (hle45 : LkHeapLeOn (HeapReach H4 (rcSupp R_tot4)) H4 H5) =>
        ks_nb5_lift_env5 hleMask04 hleEnv04 hleRestMask04 hMpzClRest hSt4 hCs4 hNg4 hmEnv4 hle45
      refine v2Kissat_nb5RunBin_sound hΨNb hAddr4 hfit hwLe hSt4 hB4 hFr4 hb0_4 hb1_4 hEnc0 hEnc1
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm4Tbl; fperm hm4Tbl)
        (fun H5 v0' v1' m5 hle45 hSt5 hB5 hm5 => ?_)
        (fun outE H5 m5 hwp hout0 hle45 hSt5 hB5 houtL _ houtG _ _ _ _ hm5 => ?_)
      · obtain ⟨hle05M, hleEnv05, hleR05M, hMpz5, hCs5, hNg5, hmEnv5⟩ := hLiftEnv5 hle45
        refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm5; fperm hm5,
          fun m6 hm6 => ?_⟩
        have hm6' := hRepTbl4 m6 _ (by fperm hm6)
        exact hRetZero 0#64 b0N b1N v0' v1' (BitVec.ofNat 64 workCap) proofE mvE4 mvV4 1#32 H5 cs4
          R_pin4 ngPfx4 ngIdx4 pfxNm4 mEnv4 m6 hle05M hleEnv05 hleR05M hMpz5 hSt5 hB5 hCs5 hNg5
          hNgI4 hmEnv5 hMut4 hDomE04 hDBE4 hDEA4 (by
            unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem lkSfNativeBinCtxMem lkSfNativeBinTrigMem
            fperm hm6')
      · obtain ⟨hle05M, hleEnv05, hleR05M, hMpz5, hCs5, hNg5, hmEnv5⟩ := hLiftEnv5 hle45
        have hm5' := hRepTbl4 m5 _ (by fperm hm5)
        obtain ⟨mExt5, hPlug5, hm5P⟩ := ks_nb5_pack_ext hFrO hEnvSubRest hNoMd hactx0 htcSt0
          hhkCfg0 hmvTrig0 hmctx0 hnbTrig0 hnbCtx0 hpins0 hnp1 hnpLe hpesLen htbl0 hsing0 hMvDen
          hCsDen hRootsIn hmF0 hleR05M hMpz5 hCs5 hNg5 hNgI4 (P_other :=
            LkTwoZoneExtInv rt H5 LkPersistMap.empty
               (allocMapUnion rawBase (allocMapUnion A_ext4 A)) ⋆
             TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
               uc pi cpi cenv cver ⋆ Eq mEnv4) (by
            unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; fperm hm5')
        have hRcEq : rcAdd1 R_tot4 outE = fun q =>
            (R_loc0 q + R_ext4 q) + rcFull R_env (if outE = 0#64 then R else rcAdd1 R outE) q := by
          funext q; rw [ite_eq_right hout0]; dsimp only [R_tot4, rcAdd1, rcFull]
          split <;> omega
        exact hOut outE 0#32 H5 R_ext4 A_ext4 mEnv4 mExt5 m5 hle05M hleEnv05 (hRcEq ▸ hSt5)
          (hRcEq ▸ hB5) hPlug5 hmEnv5 hMut4 hDomE04 hDBE4 hDEA4 (fun h => absurd rfl h)
          (fun _ => ⟨_, houtL, houtG⟩) (by fperm hm5P))

private theorem ks_accelCb_pin_safe
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    {rt pool envP envVer hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec wctx e : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {inHook uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_env_ext R_loc0 R_ext R : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawBase A_ext A rawOuter : AllocMap}
    {H : LkHeapMap} {eE : LkExpr} {mEnv mExt m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i64]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hrt0 : rt ≠ 0#64) (hwctx0 : wctx ≠ 0#64) (he0 : e ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook H
      R_ext A_ext mExt)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hDisjBE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hDisjEA : ∀ p, A_ext p = none ∨ A p = none)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q))
    (hMpzR : LkHeapMpzBoundWfOnReach H (rcSupp (fun q => (R_loc0 q + R_ext q) + rcFull R_env R q)))
    (hE : LiveExprIn H e eE) (hRE : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull R_env R q)) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ Eq mExt ⋆ F_rest) m)
    (hOut : ∀ (res : BitVec 64) (werr' : BitVec 32) (H' : LkHeapMap) (R_ext' : BitVec 64 → Nat)
        (A_ext' : AllocMap) (mEnv' mExt' m' : Mem 64),
      let R_tot' := fun q =>
        (R_loc0 q + R_ext' q) + rcFull R_env (if res = 0#64 then R else rcAdd1 R res) q
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H)
          (rcSupp (fun q => R_loc0 q + rcFull R_env R q)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' → LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook H' R_ext'
        A_ext' mExt' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      v2EnvCacheMut envP mEnv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (werr' ≠ 0#32 → res = 0#64) →
      (res ≠ 0#64 → ∃ outE, LiveExprIn H' res outE ∧ lkDataIsGround outE.data = true) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ Eq mEnv' ⋆ Eq mExt' ⋆ F_rest) m' → Q (res, ()) m') :
    sfV2AccelCbEnv ro Ψ (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
      "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  have h2step : minFloorP + 2 * stepCostP ≤ maxBP := by
    have hd : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepCostP hd) minFloorP) hBP
  obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
    hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
    sfCanonΓ2Plain_has_kissatCb_all25 apiP ro h2step
  apply ks_accelCb_has_safePin ro Ψ _ hxb hΨM hCkM hDqM
    hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hInc hDec hNat hNil hApp hMc hMkLit
  dsimp only [lkSfV2AccelCbSpec]
  have hPlugCells : ∀ {Hx Rx Ax mEx},
      SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer inHook Hx Rx
        Ax mEx →
      actx ≠ 0#64 ∧ mctx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
      ∃ (u8 u9 u10 u11 u12 nbMrd nbFl nbRsv : BitVec 64) (R0 : Mem 64 → Prop),
        (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
         lkSfHookCfgMem hkCfg rsl ev pins np ⋆
         lkSfModeVCtxMem mctx tcSt hkCfg mvTrig 0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH
           0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆ R0) mEx := fun hP => by
    rcases hP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      u8, u9, u10, u11, u12, _, _, _, _, _, _, _, nbMrd, nbFl, nbRsv, _, _,
      hActx, _, hHk, _, hMctx, _, hNb, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    refine ⟨hActx, hMctx, hHk, hNb, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
      _, by unfold lkSfV2AccelCtxMem at hmE; framecalc using hmE⟩
  obtain ⟨hActx0, hMctx0, hHkCfg0, hNbCtx0, u8, u9, u10, u11, u12, nbMrd, nbFl, nbRsv,
    _, hmAct0⟩ := hPlugCells hPlug
  have hm0Cells := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmAct0) (by fperm hm : (Eq mExt ⋆ _) m)
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hActx0 h; exact he0 h)]
  refine ⟨nbCtx, _, by fperm hm0Cells, ?_⟩; rw [ite_eq_right hNbCtx0]
  have henv0 : envP ≠ 0#64 := hmEnv.1.1
  have hmUp0 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE0⟩, _, _⟩ := hmEnv
    unfold lkEnvStructMem at hmE0
    have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE0) (by fperm hm : (Eq mEnv ⋆ _) m)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup0, hmRup0⟩ := hmUp0
  dsimp only [lkCps, lkSfV2NativeBinCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hNbCtx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup0, by rw [ite_eq_right henv0]; exact hmRup0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, 0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv, _,
    by fperm hm0Cells, ?_⟩
  rw [ite_eq_left
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))]
  refine ⟨0#32, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64) ≠ 0#64 ∨ (0#32 : BitVec 32) ≠ 0#32))]
  refine ⟨mctx, _, by fperm hm0Cells, ?_⟩; rw [ite_eq_right hMctx0]
  refine ⟨hkCfg, _, by unfold lkSfModeVCtxMem at hm0Cells; fperm hm0Cells, ?_⟩
  rw [ite_eq_right hHkCfg0]
  refine ⟨nbCtx, ev, _, by unfold lkSfHookCfgMem at hm0Cells; fperm hm0Cells, ?_⟩
  refine ks_nb5Cb_pin_safe apiP ro Ψ hΨNb hBP hrt0 hwctx0 he0 hRecAr hPlug hmEnv
    hDisjBE hDisjEA hFrRest hAlg hMpzR hE hRE hm
    fun res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2 hMut02
      hDom02 hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  dsimp only
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2; fperm hm2, ?_⟩
  by_cases h2done : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left h2done]
    exact hOut res5 werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2
      hMut02 hDom02 hDBE2 hDEA2 hWerr2 hRes2 hm2
  rw [ite_eq_right h2done]
  have ⟨hr50, hw20⟩ := not_or.mp h2done
  have hr5eq : res5 = 0#64 := Classical.not_not.mp hr50
  have hw2eq : werr2 = 0#32 := Classical.not_not.mp hw20
  subst hr5eq; subst hw2eq; rw [ite_eq_left rfl] at hAlg2 hMpz2
  obtain ⟨_, _, _, _, u8', u9', u10', u11', u12', _, _, _, _, hmAct2⟩ := hPlugCells hPlug2
  have hm2Cells := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmAct2)
    (by fperm hm2 : (Eq mExt2 ⋆ _) m2)
  refine ⟨mctx, _, by fperm hm2Cells, ?_⟩; rw [ite_eq_right hMctx0]
  have hmUp2 : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m2 := by
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE2⟩, _, _⟩ := hmEnv2
    unfold lkEnvStructMem at hmE2
    have h1 := sep_mono (P := Eq mEnv2) (fun _ hx => hx ▸ hmE2) (by fperm hm2 : (Eq mEnv2 ⋆ _) m2)
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h1; exact ⟨_, by framecalc using h1⟩
  obtain ⟨Rup2, hmRup2⟩ := hmUp2
  dsimp only [lkCps, lkSfModeVCbSpec]
  rw [ite_eq_right (by
    rintro (h | h | h | h); exact hrt0 h; exact hwctx0 h; exact hMctx0 h; exact he0 h)]
  refine ⟨envP, 0#64, Rup2, by rw [ite_eq_right henv0]; exact hmRup2, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  refine ⟨tcSt, hkCfg, mvTrig, 0#64, 0#64, 0#64, csH, pExec, u8', u9', u10', u11', u12', _,
    by fperm hm2Cells, ?_⟩
  rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  exact hOut 0#64 0#32 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02
    (by rw [ite_eq_left rfl]; exact hAlg2) (by rw [ite_eq_left rfl]; exact hMpz2) hPlug2 hmEnv2
    hMut02 hDom02 hDBE2 hDEA2 (fun _ => rfl) (fun h => absurd rfl h) hm2

private theorem ks_whnfCtx_to_region96 {raw envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec
    64}
    {werr uc pi cpi : BitVec 32} {m : Mem 64} {R : Mem 64 → Prop}
    (hm : (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP wcE wcC wcL dcE dcC dcL fuel0 werr
      uc pi cpi cenv cver ⋆ R) m) : (region raw 96 ⋆ R) m := by
  unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
  have hc4 : ∀ (a : BitVec 64) (v : BitVec 32) {P : Mem 64 → Prop},
      (cell (t := i32) a v ⋆ P) m → (region a 4 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell (t := i32) a v) (P' := region a 4)
      (fun _ h0 => ⟨scalarToBytes i32 v, rfl, h0.symm⟩) h
  have hc8 : ∀ (a : BitVec 64) (v : BitVec 64) {P : Mem 64 → Prop},
      (cell64 a v ⋆ P) m → (region a 8 ⋆ P) m := fun a v {_} h =>
    sep_mono (P := cell64 a v) (P' := region a 8)
      (fun _ h0 => ⟨scalarToBytes i64 v, rfl, h0.symm⟩) h
  have h1 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 68#64) uc (by fperm hm)
        have hb := hc4 (raw + 64#64) werr (by fperm ha)
        rw [show raw + 64#64 + 4#64 = raw + 68#64 by bv_omega]; fperm hb)
  have h2 := FullWpBadHdr.sf_region_merge (a := raw + 72#64) (n₁ := 4) (n₂ := 4) (by decide)
    (by have ha := hc4 (raw + 76#64) cpi (by fperm h1)
        have hb := hc4 (raw + 72#64) pi (by fperm ha)
        rw [show raw + 72#64 + 4#64 = raw + 76#64 by bv_omega]; fperm hb)
  have h3 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by rw [show raw + 64#64 + 8#64 = raw + 72#64 by bv_omega]; fperm h2)
  have h4 := FullWpBadHdr.sf_region_merge (a := raw + 80#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 88#64) cver (by fperm h3)
        have hb := hc8 (raw + 80#64) cenv (by fperm ha)
        rw [show raw + 80#64 + 8#64 = raw + 88#64 by bv_omega]; fperm hb)
  have h5 := FullWpBadHdr.sf_region_merge (a := raw + 64#64) (n₁ := 16) (n₂ := 16) (by decide)
    (by rw [show raw + 64#64 + 16#64 = raw + 80#64 by bv_omega]; fperm h4)
  have h6 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 56#64) fuel0 (by fperm h5)
        have hb := hc8 (raw + 48#64) dcL (by fperm ha)
        rw [show raw + 48#64 + 8#64 = raw + 56#64 by bv_omega]; fperm hb)
  have h7 := FullWpBadHdr.sf_region_merge (a := raw + 48#64) (n₁ := 16) (n₂ := 32) (by decide)
    (by rw [show raw + 48#64 + 16#64 = raw + 64#64 by bv_omega]; fperm h6)
  have h8 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 40#64) dcC (by fperm h7)
        have hb := hc8 (raw + 32#64) dcE (by fperm ha)
        rw [show raw + 32#64 + 8#64 = raw + 40#64 by bv_omega]; fperm hb)
  have h9 := FullWpBadHdr.sf_region_merge (a := raw + 32#64) (n₁ := 16) (n₂ := 48) (by decide)
    (by rw [show raw + 32#64 + 16#64 = raw + 48#64 by bv_omega]; fperm h8)
  have h10 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 24#64) wcL (by fperm h9)
        have hb := hc8 (raw + 16#64) wcC (by fperm ha)
        rw [show raw + 16#64 + 8#64 = raw + 24#64 by bv_omega]; fperm hb)
  have h11 := FullWpBadHdr.sf_region_merge (a := raw + 16#64) (n₁ := 16) (n₂ := 64) (by decide)
    (by rw [show raw + 16#64 + 16#64 = raw + 32#64 by bv_omega]; fperm h10)
  have h12 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 8) (n₂ := 8) (by decide)
    (by have ha := hc8 (raw + 8#64) wcE (by fperm h11)
        have hb := hc8 raw envP (by fperm ha)
        fperm hb)
  have h13 := FullWpBadHdr.sf_region_merge (a := raw) (n₁ := 16) (n₂ := 80) (by decide)
    (by fperm h12)
  simpa using h13

/-! ## 3. Zero-`hΓ₀` Exact-Pin `SfMemSafeAccelReachExtOk` over `SfV2KissatSoundExtInv` -/

public section

/-- **Exact-Pin `SfMemSafeAccelReachExtOk` over `SfV2KissatSoundExtInv`
(`kfSafe_accelReachExtOk`):**
zero-`hΓ₀`, zero-25-`.Has`, zero-`hJitExec`, preserving BOTH `v2EnvCacheMut` (`dl_envPin`) AND
unmasked `cfg.heapEnvPin` (`LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H'`)! -/
theorem kfSafe_accelReachExtOk
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
      rsl ev csH pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {R_env_ext : BitVec 64 → Nat}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop}
    (hM0 : cfg.M = 0)
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHk0 : cfg.hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m Q X,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m Q X →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m Q X)
    (hEP : ∀ mA mB, cfg.envMemPin mA → v2EnvCacheMut cfg.envP mA mB → cfg.envMemPin mB) :
    SfMemSafeAccelReachExtOk cfg Ψ rawBase
      (SfV2KissatSoundExtInv ro cfg.rt cfg.pool cfg.hooks pAccelCb actx tcSt hkCfg mvTrig mctx
        nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env_ext pes mvM rest rawOuter F_outer
        0#32) := by
  refine ⟨fun H R_ext A_ext mExt hExt =>
    let ⟨hits, misses, rej, F_ext, hm, hRep⟩ := ks_extInv_hooks_lens hExt
    ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, F_ext, hm,
      fun rj' mExt' hm' => hRep 0#32 hits misses rj' mExt' hm'⟩, ?_⟩
  intro H R_loc0 R_ext R A_ext A raw e eE fuel0 mExt mEnv F_rest m Q
  dsimp only
  intro hExt hmEnv hDisjBE _ hDisjEA hFrNoExt _ hwf hnd hmd hmpz hmpzLe hB0 hcsSz hrc hLive
    he hRe hm hQ
  obtain ⟨hits, misses, rej, F_ext, hmExt, hRepExt⟩ := ks_extInv_hooks_lens hExt
  have hmH : (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hits misses rej ⋆
      (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m := by
    have h0 := sep_mono (P := Eq mExt) (fun _ hx => hx ▸ hmExt) (by fperm hm); fperm h0
  have hRet0 : ∀ hi' mi' rj' m',
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext ⋆ LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest)) m' → Q (0#64, ()) m' :=
    fun hi' mi' rj' m' hm' => by
      obtain ⟨mE', mR', hu', hd', hmE', hmR'⟩ := sep_iff.mp (by fperm hm' :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext) ⋆ _) m')
      refine hQ 0#64 H R_ext A_ext mE' mEnv m' fuel0 0#32 cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64
        cfg.envP cfg.envVer 0#32 1#32 1#32 (LkHeapLeOn.refl _ _) (Nat.le_refl _)
        (fun _ => rfl) (hRepExt 0#32 hi' mi' rj' mE' hmE') hmEnv (fun _ _ _ hq => hq) hDisjBE
        hDisjEA hwf hnd hmd hmpz hmpzLe (by simpa using hB0) hcsSz (by simpa using hrc)
        (by simpa using hLive) (fun h => absurd rfl h) ?_
      have h0 := sep_iff.mpr ⟨mE', mR', hu', hd', rfl, hmR'⟩; fperm h0
  dsimp only [lkCpp0TryReduceAccelGatedSpec, lkCpp0TryReduceAccelGatedSpecGen,
    lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right (by decide : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32)),
    ite_eq_right hHk0]
  refine ⟨pAccelCb, actx, 0#32, 1#32, hits, misses, rej, _, hmH, ?_⟩
  rw [ite_eq_right (by rintro (h | h | h); exact hCb0 h; cases h; exact h rfl)]
  have heP : e ≠ 0#64 ∧ isTaggedScalar e = false :=
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).2.1⟩
  rw [ite_eq_right (by rintro (h | h); exact heP.1 h; rw [heP.2] at h; cases h)]
  have hinv : LkLiveHeapInv cfg.rt H m := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcsSz
  obtain ⟨eHdr, Re, hmED⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data hinv he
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
      obtain ⟨hdr', _, htg', _, _, hmH'⟩ := UnivTcCicEnvWpBase.liveCtor_sep hinv hc
      have hEq := UnivTcBudgetStepMemSafeBase.leanObjHdr_tag_det (by fperm hmH') (by fperm hmED)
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
  obtain ⟨Ra, hmAp⟩ := UnivTcCicEnvWpBase.liveCtor_field_cell64 hinv hcApp (i := 1) (by simp)
  refine ⟨ap, Ra, hmAp, ?_⟩
  have haP : ap ≠ 0#64 ∧ isTaggedScalar ap = false :=
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some ha).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some ha).2.1⟩
  rw [ite_eq_right (by rintro (h | h); exact haP.1 h; rw [haP.2] at h; cases h)]
  obtain ⟨aHdr, RaD, hmAD⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data hinv ha
  refine ⟨aHdr, a.data, ⟨RaD, hmAD⟩, ?_⟩
  by_cases hgrA : lkDataIsGround a.data = false
  · rw [ite_eq_left hgrA]; exact hRet0 hits misses (rej + 1#64)
  rw [ite_eq_right hgrA]; intro m1 hm1
  obtain ⟨mExt1, mRest1, hu1, hd1, hmExt1, hmRest1⟩ := sep_iff.mp (by fperm hm1 :
    ((lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits misses rej ⋆ F_ext) ⋆ _) m1)
  have hPlug1 := hRepExt 1#32 hits misses rej mExt1 hmExt1
  have hm1Pack : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion rawBase (allocMapUnion A_ext A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ Eq mExt1 ⋆ F_rest) m1 := by
    have h0 := sep_iff.mpr ⟨mExt1, mRest1, hu1, hd1, rfl, hmRest1⟩; fperm h0
  by_cases hraw0 : raw = 0#64
  · have h2step : minFloorP + 2 * stepCostP ≤ maxBP := by
      have hd : 2 ≤ tcMemSafeDagConst 0 * 129 := by unfold tcMemSafeDagConst; decide
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right stepCostP hd) minFloorP) hBP
    obtain ⟨hxb, hIp, hTg, hGt, hGd, hNu, hSl, hSc, hNe, hS3, hPi, hFp, hClr, hMal, hFree, hInit,
      hTd, hChk, hDeq, hInc, hDec, hNat, hNil, hApp, hMc, hMkLit⟩ :=
      sfCanonΓ2Plain_has_kissatCb_all25 apiP ro h2step
    apply hCbBind
    apply ks_accelCb_has_safePin ro Ψ_in _ hxb hΨinM hCkM hDqM
      hIp hTg hGt hGd hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
      hInc hDec hNat hNil hApp hMc hMkLit
    dsimp only [lkSfV2AccelCbSpec]; rw [ite_eq_left (Or.inr (Or.inl hraw0))]
    refine ⟨pAccelCb, actx, 1#32, 1#32, hits, misses, rej, _, hm1, ?_⟩
    rw [ite_eq_left rfl, ite_eq_left hraw0]; exact hRet0 hits (misses + 1#64) rej
  have hFrWctx : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 0#32
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv ⋆ F_rest) := fun q c hq mx hmx =>
    hFrNoExt q c hq mx (by
      have h1 := ks_whnfCtx_to_region96 (R := Eq mEnv ⋆ F_rest) (by fperm hmx); fperm h1)
  have hAlg0 : LkAlgHeapInvLe 0 H (fun q => (R_loc0 q + R_ext q) + rcFull cfg.R_env R q) := by
    rw [← hM0]; exact ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hRE0 : HeapReach H (rcSupp (fun q => R_loc0 q + rcFull cfg.R_env R q)) e :=
    heapReach_mono_root (fun q hq => by simp only [rcSupp] at hq ⊢; omega) _ hRe
  apply hCbBind
  refine ks_accelCb_pin_safe apiP ro Ψ_in hΨinM hΨNb hCkM hDqM hBP cfg.rtNe hraw0 heP.1
    cfg.recArityLt hPlug1 hmEnv.1 hDisjBE hDisjEA hFrWctx hAlg0 hB0 he hRE0 hm1Pack
    fun rawR werr2 H2 R_ext2 A_ext2 mEnv2 mExt2 m2 hle02 hleEnv02 hAlg2 hMpz2 hPlug2 hmEnv2 hMut02
      hDom02 hDBE2 hDEA2 hWerr2 hRes2 hm2 => ?_
  obtain ⟨hits2, misses2, rej2, F_ext2, hmExt2, hRepExt2⟩ := ks_extInv_hooks_lens hPlug2
  have hm2H : (lkAccelHooksMem cfg.hooks pAccelCb actx 1#32 1#32 hits2 misses2 rej2 ⋆
      (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
        0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m2 := by
    have h0 := sep_mono (P := Eq mExt2) (fun _ hx => hx ▸ hmExt2) (by fperm hm2); fperm h0
  refine ⟨pAccelCb, actx, 1#32, 1#32, hits2, misses2, rej2, _, hm2H, ?_⟩
  have hFinish : ∀ hi' mi' rj' m3,
      (lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆
        (F_ext2 ⋆ LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext2 A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw cfg.envP 0#64 0#64 0#64 0#64 0#64 0#64 fuel0 werr2
          0#32 1#32 1#32 cfg.envP cfg.envVer ⋆ Eq mEnv2 ⋆ F_rest)) m3 → Q (rawR, ()) m3 :=
    fun hi' mi' rj' m3 hm3 => by
      obtain ⟨mE3, mR3, hu3, hd3, hmE3, hmR3⟩ := sep_iff.mp (by fperm hm3 :
        ((lkAccelHooksMem cfg.hooks pAccelCb actx 0#32 1#32 hi' mi' rj' ⋆ F_ext2) ⋆ _) m3)
      have hAlg2M : LkAlgHeapInvLe cfg.M H2 (fun q => (R_loc0 q + R_ext2 q) +
          rcFull cfg.R_env (if rawR = 0#64 then R else rcAdd1 R rawR) q) := by
        rw [hM0]; exact hAlg2
      refine hQ rawR H2 R_ext2 A_ext2 mE3 mEnv2 m3 fuel0 werr2 cfg.envP 0#64 0#64 0#64 0#64 0#64
        0#64 cfg.envP cfg.envVer 0#32 1#32 1#32 hle02 (Nat.le_refl _) hWerr2
        (hRepExt2 0#32 hi' mi' rj' mE3 hmE3)
        ⟨hmEnv2, hEP mEnv mEnv2 hmEnv.2.1 hMut02, cfg.heapEnvPin_mono hleEnv02 hmEnv.2.2⟩
        (fun q c hr hq => hDom02 q c (by simp [allocMapUnion, hr]) hq) hDBE2 hDEA2
        hAlg2M.1 hAlg2M.2.1 hAlg2M.2.2.1 hAlg2M.2.2.2.1 hAlg2M.2.2.2.2.1 hMpz2
        hAlg2M.2.2.2.2.2.1 hAlg2M.2.2.2.2.2.2.1 hAlg2M.2.2.2.2.2.2.2
        (fun h => let ⟨outE, hl, _⟩ := hRes2 h; ⟨outE, hl⟩) ?_
      have h0 := sep_iff.mpr ⟨mE3, mR3, hu3, hd3, rfl, hmR3⟩; fperm h0
  by_cases hr0 : rawR = 0#64
  · rw [ite_eq_left hr0, ite_eq_right hraw0]
    refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2H; fperm hm2H, ?_⟩
    by_cases hw0 : werr2 = 0#32
    · rw [ite_eq_left hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 (misses2 + 1#64) rej2 m3 hm3
    · rw [ite_eq_right hw0]; exact fun m3 hm3 => hr0 ▸ hFinish hits2 misses2 rej2 m3 hm3
  rw [ite_eq_right hr0]
  obtain ⟨outE, houtL, houtG⟩ := hRes2 hr0
  have houtP : rawR ≠ 0#64 ∧ isTaggedScalar rawR = false :=
    ⟨(UnivTcCicRuntimeWpBase.liveExprIn_heap_some houtL).1,
     (UnivTcCicRuntimeWpBase.liveExprIn_heap_some houtL).2.1⟩
  rw [ite_eq_right (by rw [houtP.2]; decide)]
  have hinv2 : LkLiveHeapInv cfg.rt H2 m2 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm2) hAlg2.2.2.2.2.2.1
  obtain ⟨rHdr, Rr, hmRD⟩ := UnivTcCicRuntimeWpBase.lkLiveHeapInv_extract_expr_data hinv2 houtL
  refine ⟨rHdr, outE.data, ⟨Rr, hmRD⟩, ?_⟩
  rw [ite_eq_right (by rw [houtG]; decide)]
  exact hFinish (hits2 + 1#64) misses2 rej2

end

#assert_std3 kfMvBlkMem
#assert_std3 kfMvBlkMem_mono
#assert_std3 kfSafe_accelReachExtOk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksSafe
