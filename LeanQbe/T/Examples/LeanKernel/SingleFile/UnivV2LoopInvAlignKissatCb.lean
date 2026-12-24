/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Gap C Kissat Live `lk_sf_v2_accel_cb` Closure
(`SingleFile/UnivV2LoopInvAlignKissatCb`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Constructively closes **Gap C (`mv_kissat` Mode-V Block Layout at `blk + 504#64` & `mvTc.env`
Init)**:
1. **`SfV2KissatPlugExtInv`** (`_mono`, `_framed`, `_hooks`): exact 1:1 match to
   `lkSfV2ModeVBlkInv` on real `mv_kissat` (`roH = pm = cw = 0#64` in BOTH `blk + 296#64` and
   `blk + 504#64`, `shWords = [csH]`, arbitrary `pExec`, and existential arbitrary `(mvEnv,
   mvEnvVer)` — including `(0#64, 0#64)` from `lk_tc_state_init(blk, rt, 0, 0)`!).
2. **`sfV2AccelCbEnv_has_accel_cb_kissat_mr128`**: lifts REAL compiled `sfV2AccelCbEnv ro Ψ Γbase
   "lk_sf_v2_accel_cb"` with `hClr : Γbase.Has "lk_tc_state_clear_caches" v2TcClearCachesSpec`,
   Tier-1/Tier-3 zero-mutation miss (`sbaH = pm = 0#64`, **ZERO `hJitExec`!**), and LIVE Tier-2
   5-arg NativeBin (`bv_solve_bytes_buf`)!
3. **`v2Kissat_sync_mvTc_mr128` & `v2Kissat_verifyExpTy_mr128`**: syncs arbitrary `(mvEnv,
   mvEnvVer)` via MR 168's `v2TcClearCachesSpec` (`sfMemSafeCachesWf_to_lkDecodeTc` →
   `v2TcClearCachesSpec` → `sfSafeTcInv_to_sfTcCaches`) and discharges Pass-1 `lk_tc_check` +
   `lk_tc_is_def_eq` via `sfMpzBoundLe_budgetApi_plain_7entries_rawExt`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatCb

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkDataIsGround lkEnvStructMem lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineProofs (lkTcInitSpec)
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (DecodeSt lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec lkSfVerifyEnvPinnedRealSpec_mono)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivDeclStepTotalSafeBase (sfSafeTcInv multiHeapInv_live_bounds)
open UnivModeVTotalSafeCb (lkSfNbFindSegStartSpec_mono lkSfNbStrEqSliceRealSpec_mono)
open UnivModeVTotalSafeGates
open UnivModeVTotalSafeAll
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem)
open UnivTcCicRuntimeWpBase (lkLiveHeapInv_extract_expr_data)
open UnivTcCicEnvWpBase (liveCtor_sep liveCtor_field_cell64)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapSemOk SfPsetSemOk sfTcCaches_extFramed)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf
   lkTwoZoneExt_to_liveHeapInv)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec
   lkLitMkExtSpec_mono lkExprMkLitExtSpec_mono lkExprMkAppExtSpec_mono lkExprMkConstExtSpec_mono)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivMpzBoundLePart3a (SfMemSafeAccelReachExtOk)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches lkDecodeTcCacheBufs)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2AccelSoundBase (lk_sf_v2_sync_ctx_env_wp)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase
  (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono sfV2AdMkCfg)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv lkSfV2CbPreAccel_fns sfV2CbNbHelperEnv
  sfV2AccelCbEnv_has_accel_cb)
open UnivV2AccelTcSafeModeVWp
  (lk_sf_v2_mode_v_cb_wp lk_sf_v2_accel_cb_wp lkSfV2AccelCbSpec lkSfV2AccelCbSpec_mono)
open UnivV2AccelTcSafeNb5Wp
  (lkSfV2NbVerifyExpTySpec lkSfV2NbVerifyExpTySpec_mono lkSfV2NativeBinCbSpec
   lkSfV2NativeBinCbSpec_mono lk_sf_v2_nb_verify_exp_ty_wp lk_sf_v2_native_bin_cb_wp
   lkSfV2IsBaMkNameSpec lkSfV2IsBaMkNameSpec_mono lkSfV2Nb5TableFindSpec
   lkSfV2Nb5TableFindSpec_mono lk_sf_v2_is_ba_mk_name_wp lk_sf_v2_nb5_table_find_wp)
open UnivV2AccelTcSafeNb5Wp2
  (lkSfV2Nb5RecognizeSpec lkSfV2Nb5RecognizeSpec_mono lkSfV2Nb5CheckProofSpec
   lkSfV2Nb5CheckProofSpec_mono lkSfV2Nb5RunBinSpec lkSfV2Nb5RunBinSpec_mono
   lkSfV2NativeBin5CbSpec lkSfV2NativeBin5CbSpec_mono lk_sf_v2_nb5_recognize_wp
   lk_sf_v2_nb5_check_proof_wp lk_sf_v2_nb5_run_bin_wp lk_sf_v2_native_bin5_cb_wp)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps
open UnivV2AccelTcPlugNb5RecMr128 UnivV2AccelTcPlugLifts
open UnivV2LoopInvAlignState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopInvAlignKissatCb leaked arch imports: {arch.toList}"

/-! ## 1. `SfV2KissatPlugExtInv` (Exact 1:1 Match to `lkSfV2ModeVBlkInv` on `mv_kissat`!) -/

public section

/-- **Gap-C Aligned Kissat Live-Callback External Resource Invariant (`SfV2KissatPlugExtInv`):**
plain `@[expose] def` (`0` new `structure`s!) matching `lkSfV2ModeVBlkInv` 1:1 on real `mv_kissat`:
- `roH = pm = cw = 0#64` in BOTH `lkSfModeVCtxMem (blk + 296)` and
  `lkSfNativeBinCtxMem (blk + 504)` (Tier-1 & Tier-3 cleanly zero-mutation miss,
  **ZERO `hJitExec`**!),
- `shWords = [csH]` (`sing_heads[0] = csH`, `tblCnt = 1#64`, live Tier-2 `bv_solve_bytes_buf`!),
- existential arbitrary `(mvEnv, mvEnvVer)` at `tcSt` (allowing initial `(0#64, 0#64)` from
  `lk_tc_state_init(blk, rt, 0, 0)`, auto-synced via `lk_sf_v2_sync_ctx_env` +
  `v2TcClearCachesSpec`!). -/
@[expose] def SfV2KissatPlugExtInv (ro : RoState)
    (rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64)
    (R_env : BitVec 64 → Nat)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rest : Bag) (rawOuter : AllocMap) (F_outer : Mem 64 → Prop) (inHook : BitVec 32)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (m : Mem 64) : Prop :=
  LkExtFramed rawOuter F_outer ∧
  (∀ q, 0 < R_env q → 0 < rest q) ∧
  LkMpzAllocClosedOn H (rcSupp rest) ∧
  ∃ (exBag : Bag) (hits misses rej : BitVec 64)
    (mvEnv mvEnvVer : BitVec 64)
    (tcCs : SfTcCaches) (R_pin : BitVec 64 → Nat)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    R_ext = bagAdd exBag
      (bagAdd (fun p => rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) rest) ∧
    A_ext = allocMapUnion tcCs.bufLive rawOuter ∧
    actx ≠ 0#64 ∧ tcSt ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧ mvTrig ≠ 0#64 ∧
    mctx ≠ 0#64 ∧ nbTrig ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧
    pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
    tbl ≠ 0#64 ∧ singH ≠ 0#64 ∧
    SfMemSafeCachesWf H R_pin tcCs ∧
    LiveNameIn H ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
    (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
    SfModeVRootsIn rsl ev 0#64 0#64 0#64 csH pes rest ∧
    (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆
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
     SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
     array64 singH [csH] ⋆
     univPinArrayMem pins pes ⋆
     F_outer) m

end

private theorem kc_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem kc_cachesWf_mono_on {H0 H1 : LkHeapMap} {R_pin R_ext : BitVec 64 → Nat}
    {cs : SfTcCaches}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R_ext)) H0 H1)
    (hsubM : ∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_ext q)
    (hsubP : ∀ q, 0 < R_pin q → 0 < R_ext q)
    (hcs : SfMemSafeCachesWf H0 R_pin cs) :
    SfMemSafeCachesWf H1 R_pin cs := by
  have hcl : HeapClosed H0 (HeapReach H0 (rcSupp R_ext)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hMapOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal},
      (∀ e ∈ es, e.state ≠ 0#32 → 0 < R_ext e.key ∧ 0 < R_ext e.val) →
      SfMapSemOk (SfMemSafePairOk H0) es → SfMapSemOk (SfMemSafePairOk H1) es := by
    intro es hIn hSem e he hst
    obtain ⟨kE, vE, hk, hv⟩ := hSem e he hst
    have ⟨hkR, hvR⟩ := hIn e he hst
    exact ⟨kE, vE, liveExprIn_mono_on hle hcl (TwoZoneReach.root hkR) hk,
      liveExprIn_mono_on hle hcl (TwoZoneReach.root hvR) hv⟩
  have hPsetOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H0 (rcSupp R_pin) e.a ∧
        HeapReach H0 (rcSupp R_pin) e.b) →
      SfPsetSemOk (SfMemSafePairOk H0) es → SfPsetSemOk (SfMemSafePairOk H1) es := by
    intro es hReach hSem e he hst
    obtain ⟨aE, bE, ha, hb⟩ := hSem e he hst
    have ⟨haR, hbR⟩ := hReach e he hst
    exact ⟨aE, bE,
      liveExprIn_mono_on hle hcl (heapReach_mono_root hsubP _ haR) ha,
      liveExprIn_mono_on hle hcl (heapReach_mono_root hsubP _ hbR) hb⟩
  have hSlotPos : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal}
      (e : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal), e ∈ es → e.state ≠ 0#32 →
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val := by
    intro es; induction es with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro e hm hst
      rcases List.mem_cons.mp hm with rfl | htl
      · simp only [UnivTcCicUnifiedWpBase.sfMapSlotRc, rcUnit, ite_eq_left hst]
        constructor <;> (simp; omega)
      · have ⟨h1, h2⟩ := ih e htl hst
        unfold UnivTcCicUnifiedWpBase.sfMapSlotRc; split <;> omega
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, r6, w7, z7, s7, r7, hSlab⟩
  exact ⟨w1, z1,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s1,
    w2, z2,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s2,
    w3, z3,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s3,
    w4, z4,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s4,
    w5, z5,
    hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
      ⟨hsubM _ (by unfold sfTcCachesMapRc; omega), hsubM _ (by unfold sfTcCachesMapRc; omega)⟩) s5,
    w6, z6, hPsetOk r6 s6, fun e he hst =>
      ⟨plug_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (r6 e he hst).1,
       plug_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (r6 e he hst).2⟩,
    w7, z7, hPsetOk r7 s7, fun e he hst =>
      ⟨plug_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (r7 e he hst).1,
       plug_heapReach_mono_on (hle.anti (heapReach_mono_root hsubP)) (r7 e he hst).2⟩,
    hSlab⟩

public section

theorem sfV2KissatPlugExtInv_mono {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hExt : SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H0 R0 A0 m0) :
    SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H1 R0 A0 m0 := by
  rcases hExt with ⟨hFrO, hEnvSub, hAllocCl, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hSingH,
    hCsWf, hNg, hNgIdx, hDen, hCsD, hRoots, hm⟩
  have hSubM : ∀ q, 0 < sfTcCachesMapRc tcCs q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hSubP : ∀ q, 0 < R_pin q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hSubRest : ∀ q, 0 < rest q → 0 < R0 q := fun q hq => by
    rw [hReq]; simp only [bagAdd]; omega
  have hNgPos : 0 < R0 ngPfx := by rw [hReq]; simp only [bagAdd, rcUnit]; simp; omega
  have hclR0 : HeapClosed H0 (HeapReach H0 (rcSupp R0)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hDenPres : ∀ q v, 0 < rest q → lkDecodeModel.den (H0, AllocMap.empty) q v →
      lkDecodeModel.den (H1, AllocMap.empty) q v := fun q v hq hd =>
    lkDecodeDenNz_mono_on hle hclR0 (TwoZoneReach.root (hSubRest q hq)) hd
  refine ⟨hFrO, hEnvSub, lkMpzAllocClosedOn_mono (hle.anti (heapReach_mono_root hSubRest)) hAllocCl,
    exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx, pfxNm,
    t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hSingH,
    kc_cachesWf_mono_on hle hSubM hSubP hCsWf,
    liveNameIn_mono_on hle hclR0 (TwoZoneReach.root hNgPos) hNg, hNgIdx,
    modeVBlobDen_preserve_of_den hDen hDenPres hRoots,
    fun hne =>
      let ⟨shE, hD⟩ := hCsD hne
      have hCsPos : 0 < rest csH := hRoots csH (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle
        rw [ite_eq_right hne]; simp; omega)
      ⟨shE, hDenPres csH (.expr shE) hCsPos hD⟩,
    hRoots, hm⟩

theorem sfV2KissatPlugExtInv_framed {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64}
    (hExt : SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H0 R0 A0 m0) :
    LkExtFramed A0 (Eq m0) := by
  rcases hExt with ⟨hFrO, _, _, _, _, _, _, _, _, tcCs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hAeq, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCsWf, _, _, _, _, _, hm⟩
  intro q c hqc mx hmx; subst hmx
  rw [hAeq] at hqc; unfold allocMapUnion at hqc
  cases hcs : tcCs.bufLive q with
  | some c1 =>
    have hFrCs := sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf
    obtain ⟨mC, _, hu, _, hC, _⟩ := sep_iff.mp (by fperm hm : (tcCs.mem tcSt ⋆ _) m0)
    exact kc_mem_union_l hu (hFrCs q c1 hcs mC hC)
  | none =>
    rw [hcs] at hqc
    obtain ⟨mO, _, hu, _, hO, _⟩ := sep_iff.mp (by fperm hm : (F_outer ⋆ _) m0)
    exact kc_mem_union_l hu (hFrO q c hqc mO hO)

theorem sfV2KissatPlugExtInv_hooks {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env : BitVec 64 → Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {mExt : Mem 64}
    (hExt : SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H R_ext A_ext mExt) :
    ∃ hits misses rej F_ext,
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ F_ext) mExt ∧
      ∀ inH' hi' mi' rj' mExt',
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ F_ext) mExt' →
        SfV2KissatPlugExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig
          mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
          inH' H R_ext A_ext mExt' := by
  rcases hExt with ⟨hFrO, hEnvSub, hAllocCl, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hSingH,
    hCsWf, hNg, hNgIdx, hDen, hCsD, hRoots, hm⟩
  exact ⟨hits, misses, rej, _, by fperm hm, fun inH' hi' mi' rj' mExt' hm' =>
    ⟨hFrO, hEnvSub, hAllocCl, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx,
      pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
      hPins, hNp1, hNpLe, hPesL, hTbl, hSingH,
      hCsWf, hNg, hNgIdx, hDen, hCsD, hRoots, by fperm hm'⟩⟩

end

/-! ## 2. Kissat `sfV2AccelCbEnv` Lift (Real `v2TcClearCachesSpec`, 0-`hJitExec` Misses!) -/

private theorem kc_false_mono {as bs : List Ty} :
    SpecMono (as := as) (bs := bs) (fun _ _ _ _ => False) :=
  fun _ _ _ _ _ _ hf => False.elim hf

private theorem kc_false_has {Γ : Env} {nm : Sym} {as bs : List Ty} :
    Γ.Has nm (as := as) (bs := bs) (fun _ _ _ _ => False) :=
  fun _ _ _ _ hf => False.elim hf

private theorem kc_v2Clear_mono : SpecMono v2TcClearCachesSpec := by
  rintro ⟨stRaw, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, pool, envRaw, H, ext, rest, td, F, h1, h2, h3, hm, hk⟩ hi
  exact ⟨rt, pool, envRaw, H, ext, rest, td, F, h1, h2, h3, hm,
    fun H' td' m' a b c d e f hm' => hi _ _ (hk H' td' m' a b c d e f hm')⟩

private theorem kc_lift_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    (hxb : EnvXFree Γ) {g : Sym} {as bs : List Ty} {S : Spec as bs} (h : Γ.Has g S)
    (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S := by
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact hxb g as bs xs m Q X (fun _ _ _ _ => False) (h xs m Q X hs)

private theorem kc_lift_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {pre post : List Fn}
    (hxb : EnvXFree Γ) {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : (foldFnEnv ro Ψ Γ pre).Has g S) (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ Γ (pre ++ post)).Has g S := by
  rw [foldFnEnv_append ro Ψ hxb]
  exact kc_lift_base (foldFnEnv_xFree _ _ _ _) h hnin

private theorem kc_func_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (h : Func.wp Γ f xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ f xs m Q (fun _ _ _ _ => False) :=
  wpRoInd_conseq ⟨⟨fun _ _ h => by simp [RoState.empty] at h,
      fun _ _ h => by simp [RoState.empty] at h⟩, fun _ _ h => by simp [RoState.empty] at h⟩
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ h => h) (fun _ _ _ _ h => h) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem kc_roIsPtr_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h

private theorem kc_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h0, hQ⟩ | ⟨h1, hQ⟩ | ⟨hdr, R, h0, h1, hm, hQ⟩
  · exact Or.inl ⟨h0, hi _ _ hQ⟩
  · exact Or.inr (Or.inl ⟨h1, hi _ _ hQ⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, h0, h1, hm, hi _ _ hQ⟩)

private theorem kc_roCtorGet_mono : SpecMono lkRoCtorGetSpec := by
  rintro ⟨p, idx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, h⟩ hi; exact ⟨v, R, hm, hi _ _ h⟩

private theorem kc_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)

private theorem kc_upNameEq_mono : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  TypeChecker.EngineWpState.lkNameEqSpec_mono

private theorem kc_fp_mono :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) := by
  have hEqM : Env.Std3CleanCacheWp.ScSpecMono lkExprEqualHeapSpec :=
    fun _ _ _ _ _ _ ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hQ⟩ hi => ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      fun res regs' m' hg hm hr => hi _ _ (hQ res regs' m' hg hm hr)⟩
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvCleanValidSpec_mono h
    fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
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

private theorem kc_tcInit_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R, hm, h⟩ hi
  exact ⟨p, R, hm, fun m' hm' => hi _ _ (h m' hm')⟩

private theorem kc_inc_mono : SpecMono lkIncSpec :=
  TypeChecker.EngineWpState.lkIncSpec_mono

private theorem kc_dec_mono : SpecMono lkDecExtCoreSpec :=
  fun _ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi

private theorem kc_exprMkApp_mono : SpecMono lkExprMkAppExtSpec :=
  fun _ _ _ _ _ _ h hi => lkExprMkAppExtSpec_mono h hi

private theorem kc_exprMkConst_mono : SpecMono lkExprMkConstExtSpec :=
  fun _ _ _ _ _ _ h hi => lkExprMkConstExtSpec_mono h hi

private theorem kc_mkNatLit_mono :
    SpecMono (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
  refine lkCps_mono (S := lkLitMkExtSpec 0) (fun _ _ _ _ _ _ h1 hi1 => lkLitMkExtSpec_mono h1 hi1) h
    fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hl : lit = 0#64
  · rw [ite_eq_left hl] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hl] at h1 ⊢
    exact lkCps_mono (S := lkExprMkLitExtSpec)
      (fun _ _ _ _ _ _ h2 hi2 => lkExprMkLitExtSpec_mono h2 hi2) h1 hi

private theorem kc_natU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hle : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hle] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hle] at h ⊢
    rcases h with ⟨regs, live, rm, R, hm, hk⟩
    exact ⟨regs, live, rm, R, hm, fun r m' hr => hi _ _ (hk r m' hr)⟩

private theorem kc_allocCopySafe_mono :
    SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
  rintro ⟨rt, sn, ls, ⟨⟩⟩ m Q1 Q2 _ _ ⟨len, R0, hm0, h0⟩ hi
  refine ⟨len, R0, hm0, lkCps_mono c0MheapMallocSpec_mono_d2 h0 fun ⟨buf, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hb : buf = 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hb] at h1 ⊢
    refine lkCps_mono lkRoSizedBytesCopySafeSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hok : ok = 0#32
    · rw [ite_eq_left hok] at h2 ⊢
      exact lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => hi _ _ h3
    · rw [ite_eq_right hok] at h2 ⊢
      rcases h2 with ⟨gotLen, R2, hm2, h3⟩
      refine ⟨gotLen, R2, hm2, ?_⟩
      by_cases hg : gotLen ≠ len
      · rw [ite_eq_left hg] at h3 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m3 h4 => hi _ _ h4
      · rw [ite_eq_right hg] at h3 ⊢; exact hi _ _ h3

private theorem kc_allocWork_mono :
    SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
  rintro ⟨rt, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact lkCps_mono lkSfNbZeroBytesSpec_mono h1 fun () m2 h2 => hi _ _ h2

private theorem kc_mkAppBn_mono :
    SpecMono (lkSfNbMkAppBorrowedNatSpec lkIncSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec) := by
  rintro ⟨rt, hd, nat, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  exact lkCps_mono kc_inc_mono h fun () m1 h1 =>
    lkCps_mono kc_mkNatLit_mono h1 fun ⟨eN, ⟨⟩⟩ m2 h2 => by
      dsimp only at h2 ⊢; by_cases h0 : eN = 0#64
      · rw [ite_eq_left h0] at h2 ⊢; exact hi _ _ h2
      · rw [ite_eq_right h0] at h2 ⊢
        exact lkCps_mono kc_inc_mono h2 fun () m3 h3 => lkCps_mono kc_exprMkApp_mono h3 hi

private theorem kc_nbHelper_has_kissat (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_ro_str_eq_slice" (lkSfNbStrEqSliceRealSpec ro) ∧
    (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_find_seg_start" (lkSfNbFindSegStartSpec ro) ∧
    (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_mk_app_borrowed_nat" S_bn ∧
    (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_copy_buf" S_ac ∧
    (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_zero_work" S_aw := by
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
  have hStr : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_ro_str_eq_slice"
      (lkSfNbStrEqSliceRealSpec ro) :=
    hL [] lkSfV2NbHelper_fns rfl lk_sf_nb_ro_str_eq_slice (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_ro_str_eq_slice_wp ro _ Ψ kc_roIsPtr_mono kc_roObjTag_mono
        (kc_lift_base hxb hIp (by decide)) (kc_lift_base hxb hTg (by decide)) xs m Q _ hs)
      (by decide) rfl
  have hFs : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_find_seg_start"
      (lkSfNbFindSegStartSpec ro) :=
    hL (lkSfV2NbHelper_fns.take 1) (lkSfV2NbHelper_fns.drop 1) (List.take_append_drop 1 _).symm
      lk_sf_nb_find_seg_start (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ Ψ xs m Q _ hs)
      (by decide) rfl
  have hZb : (foldFnEnv ro Ψ Γbase (lkSfV2NbHelper_fns.take 5)).Has "lk_sf_nb_zero_bytes"
      lkSfNbZeroBytesSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := lkSfV2NbHelper_fns.take 4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBn : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_mk_app_borrowed_nat" _ :=
    hL (lkSfV2NbHelper_fns.take 7) (lkSfV2NbHelper_fns.drop 7) (List.take_append_drop 7 _).symm
      lk_sf_nb_mk_app_borrowed_nat (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ kc_inc_mono kc_mkNatLit_mono
        kc_exprMkApp_mono (kc_lift_base hxb hInc (by decide))
        (kc_lift_base hxb hMkLit (by decide)) (kc_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (by decide) rfl
  have hAc : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_copy_buf" _ :=
    hL (lkSfV2NbHelper_fns.take 10) (lkSfV2NbHelper_fns.drop 10) (List.take_append_drop 10 _).symm
      lk_sf_nb_alloc_copy_buf (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_copy_buf_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 lkRoSizedBytesCopySafeSpec_mono
        (kc_lift_base hxb hMal (by decide)) (kc_lift_base hxb hFree (by decide))
        (kc_lift_base hxb hSc (by decide)) xs m Q _ hs) (by decide) rfl
  have hAw : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_alloc_zero_work" _ :=
    hL (lkSfV2NbHelper_fns.take 11) (lkSfV2NbHelper_fns.drop 11) (List.take_append_drop 11 _).symm
      lk_sf_nb_alloc_zero_work (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (kc_lift_base hxb hMal (by decide))
        (by
          have heq : lkSfV2NbHelper_fns.take 11 =
              lkSfV2NbHelper_fns.take 5 ++ (lkSfV2NbHelper_fns.drop 5).take 6 := by
            dsimp only [lkSfV2NbHelper_fns]; rfl
          rw [heq]; exact kc_lift_prefix hxb hZb (by decide)) xs m Q _ hs) (by decide) rfl
  exact ⟨hStr, hFs, hBn, hAc, hAw⟩

public section

/-- **Gap-C Kissat `sfV2AccelCbEnv` Lift (`sfV2AccelCbEnv_has_accel_cb_kissat_mr128`):**
lifts REAL compiled `sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb"` with:
- REAL `v2TcClearCachesSpec` inside `lk_sf_v2_sync_ctx_env` (handling initial `mvTc.env = 0`!),
- Tier-1 (`lk_sf_v2_native_bin_cb`) & Tier-3 (`lk_sf_v2_mode_v_cb`) lightweight miss specs
  (**ZERO `hJitExec`, ZERO `hMkRes`, ZERO `hMkProd`, ZERO `hRec`!**),
- LIVE Tier-2 (`lk_sf_v2_native_bin5_cb`) with full MR 128 safe-miss RO/std3/pin/fastpath/TC! -/
theorem sfV2AccelCbEnv_has_accel_cb_kissat_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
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
    let S_nb5 := lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3Mr128Spec
      lkSfVerifyEnvPinnedRealSpec S_chk5 S_run5
    let S_mv := lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)
    (sfV2AccelCbEnv ro Ψ Γbase).Has "lk_sf_v2_accel_cb" (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  obtain ⟨hStr4, hFs4, hBn, hAc, hAw⟩ :=
    kc_nbHelper_has_kissat ro Ψ Γbase hxb hIp hTg hSc hMal hFree hInc hApp hMkLit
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
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => kc_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => kc_func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ kc_v2Clear_mono
        (kc_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hMvPre : (foldFnEnv ro Ψ Γbase preMV).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    let preMV6 := preSync ++
      [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type, lk_sf_v2_mode_v_check_proof,
       lk_sf_v2_mode_v_run_jit, lk_sf_v2_mode_v_exec, lk_sf_v2_mode_v_cb_gates]
    have heq : preMV = preMV6 ++ [lk_sf_v2_mode_v_cb] := by
      dsimp only [preMV, preMV6, lkSfV2ModeVSrc_fns]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split (pre := preMV6) (post := [])
      hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_wp ro _ Ψ kc_false_mono kc_false_mono
        kc_false_has kc_false_has xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hMv : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = preMV ++ lkSfV2NbCbSrc_fns := by
      dsimp only [lkSfV2CbPreAccel_fns, preMV, preSync, preH]
    rw [heq]; exact kc_lift_prefix hxb hMvPre (by decide)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono kc_fp_mono (lkSfSyncCtxEnvSpec_mono kc_v2Clear_mono)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 kc_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM kc_dec_mono
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs =>
        lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ kc_fp_mono (lkSfSyncCtxEnvSpec_mono kc_v2Clear_mono)
          c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 kc_tcInit_mono
          lkTcDestroyExtCoreSpec_mono hCkM hDqM kc_dec_mono
          (kc_lift_base hxb hFp (by decide)) (kc_lift_prefix hxb hSync (by decide))
          (kc_lift_base hxb hMal (by decide)) (kc_lift_base hxb hFree (by decide))
          (kc_lift_base hxb hInit (by decide)) (kc_lift_base hxb hTd (by decide))
          (kc_lift_base hxb hNil (by decide)) (kc_lift_base hxb hChk (by decide))
          (kc_lift_base hxb hDeq (by decide)) (kc_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hNb4P3 : (foldFnEnv ro Ψ Γbase p3).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : p3 = (p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) ++
        [lk_sf_v2_native_bin_cb] := by dsimp only [p3]; simp [List.append_assoc]
    rw [heq]
    exact foldFnEnv_has_of_wpRoInd_split
      (pre := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_native_bin_cb_wp ro _ Ψ kc_false_mono kc_false_mono
        kc_false_has kc_false_has xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNb4 : (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb"
      (lkSfV2NativeBinCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    have heq : lkSfV2CbPreAccel_fns = p3 ++ [lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
        lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin,
        lk_sf_v2_native_bin5_cb] := by
      dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p3, p0, preMV, preSync, preH]
      simp [List.append_assoc]
    rw [heq]; exact kc_lift_prefix hxb hNb4P3 (by decide)
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ kc_roIsPtr_mono kc_roObjTag_mono
        kc_roCtorGet_mono (kc_lift_base hxb hIp (by decide)) (kc_lift_base hxb hTg (by decide))
        (kc_lift_base hxb hGt (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ (lkSfNbFindSegStartSpec_mono ro)
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hFs4 (by decide))
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro kc_roIsPtr_mono kc_roObjTag_mono kc_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ kc_roIsPtr_mono kc_roObjTag_mono
        kc_roExprGnd_mono kc_roCtorGet_mono kc_upNameEq_mono hTf5M hBa5M
        lkRoNatToU64SafeSpec_mono lkRoSizedBytesLenSafeSpec_mono
        (kc_lift_base hxb hIp (by decide)) (kc_lift_base hxb hTg (by decide))
        (kc_lift_base hxb hGd (by decide)) (kc_lift_base hxb hGt (by decide))
        (kc_lift_base hxb hNe (by decide)) hTf5
        (kc_lift_prefix hxb hBa5 (by decide)) (kc_lift_base hxb hNu (by decide))
        (kc_lift_base hxb hSl (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ kc_roCtorGet_mono kc_inc_mono
        kc_exprMkConst_mono kc_mkAppBn_mono kc_exprMkApp_mono kc_dec_mono
        hVerM (kc_lift_base hxb hGt (by decide)) (kc_lift_base hxb hInc (by decide))
        (kc_lift_base hxb hNil (by decide)) (kc_lift_base hxb hMc (by decide))
        (by have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
              simp [p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hBn (by decide))
        (kc_lift_base hxb hApp (by decide)) (kc_lift_base hxb hDec (by decide))
        (by have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p5, p4, p3, List.append_assoc]
            rw [heq]; exact kc_lift_prefix hxb hVer (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hRb5 : (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ kc_allocCopySafe_mono kc_allocWork_mono
        c0MheapFreeSpec_mono_d2 kc_natU64_mono kc_mkNatLit_mono
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hAc (by decide))
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hAw (by decide))
        (kc_lift_base hxb hFree (by decide)) (kc_lift_base hxb hNat (by decide))
        (kc_lift_base hxb hMkLit (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec5M := lkSfV2Nb5RecognizeSpec_mono ro kc_roIsPtr_mono kc_roObjTag_mono kc_roExprGnd_mono
    kc_roCtorGet_mono kc_upNameEq_mono hTf5M hBa5M lkRoNatToU64SafeSpec_mono
    lkRoSizedBytesLenSafeSpec_mono
  have hCp5M := lkSfV2Nb5CheckProofSpec_mono kc_roCtorGet_mono kc_inc_mono
    kc_exprMkConst_mono kc_mkAppBn_mono kc_exprMkApp_mono kc_dec_mono hVerM
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM kc_allocCopySafe_mono kc_allocWork_mono
    c0MheapFreeSpec_mono_d2 kc_natU64_mono kc_mkNatLit_mono
  have hMvMono : SpecMono (lkSfModeVCbSpec (fun _ _ _ _ => False) (fun _ _ _ _ => False)) := by
    rintro ⟨rt0, wc0, e0, c0, ⟨⟩⟩ m Q1 Q2 _ _ h hi
    dsimp only [lkSfModeVCbSpec] at h ⊢
    by_cases h0 : rt0 = 0#64 ∨ wc0 = 0#64 ∨ c0 = 0#64 ∨ e0 = 0#64
    · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
    rw [ite_eq_right h0] at h ⊢
    rcases h with ⟨env0, up0, R0, hm0, h1⟩
    refine ⟨env0, up0, R0, hm0, ?_⟩
    by_cases h1c : env0 = 0#64 ∨ up0 ≠ 0#64
    · rw [ite_eq_left h1c] at h1 ⊢; exact hi _ _ h1
    rw [ite_eq_right h1c] at h1 ⊢
    rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, h2⟩
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, Rm, hm1, ?_⟩
    by_cases h2c : a1 = 0#64 ∨ a2 = 0#64 ∨ a3 = 0#64 ∨ a8 = 0#64 ∨ a5 = 0#64
    · rw [ite_eq_left h2c] at h2 ⊢; exact hi _ _ h2
    rw [ite_eq_right h2c] at h2 ⊢
    rcases h2 with ⟨_, _, _, _, hf⟩; exact False.elim hf
  refine sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb
    (lkSfV2NativeBinCbSpec_mono kc_false_mono kc_false_mono)
    (lkSfV2NativeBin5CbSpec_mono hRec5M hBa5M lkSfCheckExprStd3Mr128Spec_mono
      lkSfVerifyEnvPinnedRealSpec_mono hCp5M hRb5M)
    hMvMono hNb4 ?_ hMv
  have heq : lkSfV2CbPreAccel_fns = p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p8, p7, p6, p5, p4, p3, p0,
      preMV, preSync, preH]; simp [List.append_assoc]
  rw [heq]
  exact foldFnEnv_has_of_wpRoInd_split (pre := p8) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_native_bin5_cb_wp ro _ Ψ hRec5M hBa5M
      lkSfCheckExprStd3Mr128Spec_mono lkSfVerifyEnvPinnedRealSpec_mono hCp5M hRb5M
      (by change (foldFnEnv ro Ψ Γbase (p6 ++
            [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact kc_lift_prefix hxb hRec5 (by decide))
      (by change (foldFnEnv ro Ψ Γbase (p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
            lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact kc_lift_prefix hxb hBa5 (by decide))
      (kc_lift_base hxb hS3 (by decide)) (kc_lift_base hxb hPi (by decide))
      (kc_lift_prefix hxb hCp5 (by decide)) hRb5 xs m Q _ hs) (fun _ _ _ _ _ h => h)

end

/-! ## 3. Arbitrary `(mvEnv, mvEnvVer)` Sync Step (`v2Kissat_sync_mvTc_mr128`) -/

private theorem kc_cell64_det {p v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 p v1 ⋆ R1) m) (h2 : Env.ProofsUpstreamBase.UpCell64 m p v2) : v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem kc_persistMem_empty_emp : LkPersistMem LkPersistMap.empty = emp := by
  funext m; apply propext; constructor
  · rintro ⟨addrs, _, hdom, _, hmem⟩
    cases addrs with
    | nil => exact hmem
    | cons a _ => exact False.elim (by have ⟨o, ho⟩ := (hdom a).mpr (by simp); cases ho)
  · intro hm
    refine ⟨[], List.nodup_nil, ?_, fun _ _ h => absurd h (by simp [LkPersistMap.empty]), hm⟩
    intro _; constructor
    · rintro ⟨_, h⟩; exact absurd h (by simp [LkPersistMap.empty])
    · intro h; exact absurd h (List.not_mem_nil)

private theorem kc_twoZoneExt_extBnd {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ q c, ext q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64 := by
  obtain ⟨mZ, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  rw [kc_persistMem_empty_emp, sep_emp] at hZP
  rcases hZP with ⟨regs, live, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hExtIn, _, _, hmZ⟩
  obtain ⟨mM, _, _, _, hMH, _⟩ := sep_iff.mp (by fperm hmZ : (MultiHeapInv rt regs live ⋆ _) mZ)
  intro q c hqc
  have ⟨_, _, h1, _, h2⟩ := multiHeapInv_live_bounds hMH (hExtIn q c hqc)
  exact ⟨h1, h2⟩

public section

/-- **Gap-C Arbitrary `(mvEnv, mvEnvVer)` Cache-Sync Step (`v2Kissat_sync_mvTc_mr128`):**
discharges `lkSfSyncCtxEnvSpec v2TcClearCachesSpec (tcSt, envP, ())` for ANY initial
`(mvEnv, mvEnvVer)` (including `(0#64, 0#64)` from `lk_tc_state_init(blk, rt, 0, 0)`!),
using MR 168's `sfMemSafeCachesWf_to_lkDecodeTc` → `v2TcClearCachesSpec` →
`sfSafeTcInv_to_sfTcCaches`, leaving `tcSt` 100% synced at `(envP, lkTcEnvVerTag envP envVer)`
with `cs'.bufLive = tcCs.bufLive` and `0` leaks! -/
theorem v2Kissat_sync_mvTc_mr128
    {rt pool envP envVer tcSt mvEnv mvEnvVer : BitVec 64}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {extRest : AllocMap} {tcCs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H : LkHeapMap} {mEnv m : Mem 64} {F_rest : Mem 64 → Prop} {Q : Post []}
    (htc0 : tcSt ≠ 0#64)
    (hFrRest : LkExtFramed extRest (Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe 0 H (fun p => R_tc p + rcFull R_env R_keep p))
    (hMpzR : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H (rcSupp (fun p => R_tc p + rcFull R_env R_keep p)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion tcCs.bufLive extRest) ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_rest) m)
    (hOut : ∀ (H' : LkHeapMap) (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat)
        (ngPfx' : BitVec 64) (pfxNm' : LkName) (m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_keep))) H H' →
      cs'.bufLive = tcCs.bufLive →
      LkAlgHeapInvLe 0 H' (fun p => R_tc' p + rcFull R_env R_keep p) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (fun p => R_tc' p + rcFull R_env R_keep p)) →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs'.bufLive extRest) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ F_rest) m' →
      Q () m') :
    lkCps (lkSfSyncCtxEnvSpec v2TcClearCachesSpec) (tcSt, envP, ()) Q m := by
  obtain ⟨⟨henv0, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE0⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := kc_cell64_det ⟨_, by fperm hmE0⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE0 : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp)
    (by fperm hm : (Eq mEnv ⋆ _) m)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨mvEnv, mvEnvVer, envVer, _, by rw [ite_eq_right henv0]; fperm hComb, ?_⟩
  have hMix : lkSfMixEnvVer envP envVer = lkTcEnvVerTag envP envVer := rfl
  rw [hMix]
  have hDoClear : ∀ (Kclr : Mem 64 → Prop),
      (∀ (H1 : LkHeapMap) (cs1 : SfTcCaches) (R_pin1 : BitVec 64 → Nat)
          (ngPfx1 : BitVec 64) (pfxNm1 : LkName) (m1 : Mem 64),
        let R_tc1 : BitVec 64 → Nat := fun p =>
          rcUnit 1#64 p + sfTcCachesMapRc cs1 p + R_pin1 p + rcUnit ngPfx1 p
        LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_keep))) H H1 →
        cs1.bufLive = tcCs.bufLive →
        LkAlgHeapInvLe 0 H1 (fun p => R_tc1 p + rcFull R_env R_keep p) →
        LkHeapMpzBoundWfOnReach H1 (rcSupp (fun p => R_tc1 p + rcFull R_env R_keep p)) →
        SfMemSafeCachesWf H1 R_pin1 cs1 →
        LiveNameIn H1 ngPfx1 pfxNm1 →
        lkEnvLiveMemVerCov H1 R_env envP envVer lkenv mEnv →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion cs1.bufLive extRest) ⋆
          cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
          lkNameGenMem (tcSt + 24#64) ngPfx1 ngIdx ⋆ cs1.mem tcSt ⋆
          cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_rest) m1 → Kclr m1) →
      lkCps v2TcClearCachesSpec (tcSt, ()) (fun () m1 => Kclr m1) m := by
    intro Kclr hKclr
    let ext0 := allocMapUnion tcCs.bufLive extRest
    have hExtBnd := kc_twoZoneExt_extBnd (by fperm hm)
    obtain ⟨mTc, mRestTc, huTc, hdTc, hmTc, hmRestTc⟩ := sep_iff.mp (by fperm hm :
      ((cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer) ⋆ _) m)
    obtain ⟨hTcSafe, hBufEq, hBagLe, hmTd⟩ := sfMemSafeCachesWf_to_lkDecodeTc
      (ext := ext0) htc0 hNg hCsWf
      (fun q c hq => by simp only [ext0, allocMapUnion, hq]) hExtBnd hmTc
    let td0 := sfCachesToLkDecodeTc tcCs ngPfx ngIdx mvEnvVer
    let R_diff : Bag := fun p => (sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) - td0.bag p
    let R_rest : Bag := fun p => rcUnit 1#64 p + R_diff p + rcFull R_env R_keep p
    have hBagEq0 : bagAdd td0.bag R_rest =
        (fun p => (rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p) +
          rcFull R_env R_keep p) := by
      funext p; have hb := hBagLe p; dsimp only [td0, R_rest, R_diff, bagAdd] at hb ⊢; omega
    have hInv0 : v2HeapInv H (bagAdd td0.bag R_rest) := by
      rw [hBagEq0]; exact ⟨hAlg, hMpzR⟩
    have hFr0 : LkExtFramed ext0 (td0.mem (H, ext0) tcSt rt pool mvEnv ⋆ (Eq mEnv ⋆ F_rest)) := by
      intro q c hqc mx hmx
      dsimp only [ext0] at hqc; unfold allocMapUnion at hqc
      cases hcb : tcCs.bufLive q with
      | some c1 =>
        rw [hcb] at hqc; cases hqc
        obtain ⟨mT, _, huT, _, hT, _⟩ := sep_iff.mp hmx
        obtain ⟨hCsT, hBe, _, hTcs⟩ := sfSafeTcInv_to_sfTcCaches hTcSafe hT
        have hcb' : (lkDecodeTcToSfCaches td0).bufLive q = some c := by
          rw [hBe]; change v2TcCacheBufs td0 q = some c; rw [hBufEq]; exact hcb
        obtain ⟨mC, _, huC, _, hC, _⟩ := sep_iff.mp (by fperm hTcs :
          ((lkDecodeTcToSfCaches td0).mem tcSt ⋆ _) mT)
        exact kc_mem_union_l huT (kc_mem_union_l huC
          (sfMemSafeCachesWf_extFramed (st := tcSt) hCsT q c hcb' mC hC))
      | none =>
        rw [hcb] at hqc
        obtain ⟨mT, mR, huT, _, _, hR⟩ := sep_iff.mp hmx
        rw [← huT, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inr (hFrRest q c hqc mR hR)
    have hmTdFull : (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆
        td0.mem (H, ext0) tcSt rt pool mvEnv ⋆ (Eq mEnv ⋆ F_rest)) m := by
      have h1 := sep_iff.mpr ⟨mTc, mRestTc, huTc, hdTc, hmTd, hmRestTc⟩; fperm h1
    refine ⟨rt, pool, mvEnv, H, ext0, R_rest, td0, Eq mEnv ⋆ F_rest,
      hTcSafe, hInv0, hFr0, hmTdFull,
      fun H1 td1 m1 hle1 _ hBuf1 hNg1 hVer1 ⟨hTc1, hInv1, _⟩ hm1 => ?_⟩
    obtain ⟨mTd1, mR1, hu1, hd1, hmTd1, hmR1⟩ := sep_iff.mp (by fperm hm1 :
      (td1.mem (H1, ext0) tcSt rt pool mvEnv ⋆ _) m1)
    obtain ⟨hCs1Base, hBufCs1, hRcCs1, hmCs1⟩ := sfSafeTcInv_to_sfTcCaches hTc1 hmTd1
    let cs1 := lkDecodeTcToSfCaches td1
    let R_pin1 : BitVec 64 → Nat := fun p => bagAdd td1.s0.bag td1.s1.bag p + R_diff p
    have hCs1 : SfMemSafeCachesWf H1 R_pin1 cs1 := by
      rcases hCs1Base with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
        w6, z6, s6, r6, w7, z7, s7, r7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, hRcP⟩
      refine ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
        w6, z6, s6, fun e he hst =>
          ⟨heapReach_mono_root (fun q hq => by
              simp only [rcSupp, R_pin1] at hq ⊢; omega) _ (r6 e he hst).1,
           heapReach_mono_root (fun q hq => by
              simp only [rcSupp, R_pin1] at hq ⊢; omega) _ (r6 e he hst).2⟩,
        w7, z7, s7, fun e he hst =>
          ⟨heapReach_mono_root (fun q hq => by
              simp only [rcSupp, R_pin1] at hq ⊢; omega) _ (r7 e he hst).1,
           heapReach_mono_root (fun q hq => by
              simp only [rcSupp, R_pin1] at hq ⊢; omega) _ (r7 e he hst).2⟩,
        sl1, sl2, sl3, sl4, sl5, sl6, sl7, fun p => by
          have hp := hRcP p; dsimp only [cs1, R_pin1] at hp ⊢; omega⟩
    have hBufEq1 : cs1.bufLive = tcCs.bufLive := hBufCs1.trans (hBuf1.trans hBufEq)
    obtain ⟨pfxNm1, hNgLive1⟩ : ∃ nm, LiveNameIn H1 td1.ngPfx nm := by
      obtain ⟨nm, hdn⟩ := hTc1.2.2.1; exact ⟨nm, hdn.2⟩
    have hBagEq1 : bagAdd td1.bag R_rest =
        (fun p => (rcUnit 1#64 p + sfTcCachesMapRc cs1 p + R_pin1 p + rcUnit td1.ngPfx p) +
          rcFull R_env R_keep p) := by
      funext p; have hrc := hRcCs1 p; dsimp only [cs1, R_pin1, R_rest, bagAdd] at hrc ⊢; omega
    rw [hBagEq1] at hInv1
    have hleKeep : LkHeapLeOn (HeapReach H (rcSupp (rcFull R_env R_keep))) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_rest] at hq ⊢; omega)
    have hmEnv1 : lkEnvLiveMemVerCov H1 R_env envP envVer lkenv mEnv :=
      lkEnvLiveMemVerCov_mono_on hAlg.2.1
        (fun q hq => hAlg.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcFull] at hq ⊢; omega))
        (hleKeep.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, rcFull] at hq ⊢; omega)) hmEnv
    have hm1Cs : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion cs1.bufLive extRest) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
        lkNameGenMem (tcSt + 24#64) td1.ngPfx ngIdx ⋆ cs1.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_rest) m1 := by
      rw [hBufEq1]
      have h1 := sep_iff.mpr ⟨mTd1, mR1, hu1, hd1, hmCs1, hmR1⟩
      rw [hNg1, hVer1] at h1; dsimp only [td0, sfCachesToLkDecodeTc] at h1; fperm h1
    exact hKclr H1 cs1 R_pin1 td1.ngPfx pfxNm1 m1 hleKeep hBufEq1 hInv1.1 hInv1.2 hCs1 hNgLive1
      hmEnv1 hm1Cs
  by_cases hNeEnv : mvEnv ≠ envP
  · rw [ite_eq_left hNeEnv]
    refine hDoClear _ fun H1 cs1 R_pin1 ngPfx1 pfxNm1 m1 hle1 hBuf1 hA1 hB1 hCs1 hNg1 hmE1 hm1 =>
      ⟨mvEnv, mvEnvVer,
        LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion cs1.bufLive extRest) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx1 ngIdx ⋆ cs1.mem tcSt ⋆ Eq mEnv ⋆ F_rest,
        by fperm hm1, fun m2 hm2 =>
        hOut H1 cs1 R_pin1 ngPfx1 pfxNm1 m2 hle1 hBuf1 hA1 hB1 hCs1 hNg1 hmE1 (by fperm hm2)⟩
  · rw [ite_eq_right hNeEnv]
    have hEqE : mvEnv = envP := Classical.not_not.mp hNeEnv; subst hEqE
    by_cases hNeVer : mvEnvVer ≠ lkTcEnvVerTag mvEnv envVer
    · rw [ite_eq_left hNeVer]
      refine hDoClear _ fun H1 cs1 R_pin1 ngPfx1 pfxNm1 m1 hle1 hBuf1 hA1 hB1 hCs1 hNg1 hmE1 hm1 =>
        ⟨mvEnvVer,
          LkTwoZoneExtInv rt H1 LkPersistMap.empty (allocMapUnion cs1.bufLive extRest) ⋆
          cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
          lkNameGenMem (tcSt + 24#64) ngPfx1 ngIdx ⋆ cs1.mem tcSt ⋆ Eq mEnv ⋆ F_rest,
          by fperm hm1, fun m2 hm2 =>
          hOut H1 cs1 R_pin1 ngPfx1 pfxNm1 m2 hle1 hBuf1 hA1 hB1 hCs1 hNg1 hmE1 (by fperm hm2)⟩
    · rw [ite_eq_right hNeVer]
      have hEqV : mvEnvVer = lkTcEnvVerTag mvEnv envVer := Classical.not_not.mp hNeVer; subst hEqV
      exact hOut H tcCs R_pin ngPfx pfxNm m (LkHeapLeOn.refl _ _) rfl hAlg hMpzR hCsWf hNg hmEnv hm

end

/-! ## 4. Kissat `lk_sf_v2_nb_verify_exp_ty` (`v2Kissat_verifyExpTy_mr128`) -/

private theorem kc_fp_extract_miss {rt envP proofE expTy : BitVec 64} {m : Mem 64} {K : Post [i32]}
    (h : lkCps (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
          (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec)
        (rt, 0#64, envP, proofE, expTy, ()) K m) :
    K (0#32, ()) m := by
  dsimp only [lkCps, lkEnvConstProofFastpathSpec, Env.Std3CleanCacheWp.scCps,
    Env.Std3CleanCacheWp.lkEnvCleanValidSpec] at h
  by_cases he0 : envP = 0#64
  · rw [ite_eq_left he0] at h; simp at h; exact h
  rw [ite_eq_right he0] at h
  rcases h with ⟨upEnv, _, _, h1⟩
  by_cases hup : upEnv ≠ 0#64
  · rw [ite_eq_left hup] at h1; simp at h1; exact h1
  rw [ite_eq_right hup] at h1
  rcases h1 with ⟨qi, _, _, h2⟩
  by_cases hbad : (if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) = 0#32 ∨
      proofE = 0#64 ∨ (proofE &&& 1#64) ≠ 0#64 ∨ expTy = 0#64 ∨ (expTy &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hbad] at h2; exact h2
  rw [ite_eq_right hbad] at h2
  dsimp only [lkObjTagSpec] at h2
  by_cases hsc : isTaggedScalar proofE = true
  · rw [ite_eq_left hsc] at h2
    have hne : (proofE &&& 1#64) ≠ 0#64 := by
      unfold isTaggedScalar at hsc; simpa using hsc
    exact absurd (Or.inr (Or.inr (Or.inl hne))) hbad
  rw [ite_eq_right hsc] at h2
  rcases h2 with ⟨hdr, _, _, h3⟩
  split at h3
  · exact h3
  dsimp only [lkCtorGetSpec] at h3
  rcases h3 with ⟨us, _, _, h4⟩
  split at h4
  · exact h4
  rcases h4 with ⟨c, _, _, h5⟩
  dsimp only [Env.Std3CleanCacheWp.lkEnvFindCleanCinfoSpec, Env.Std3CleanCacheWp.scCps,
    Env.Std3CleanCacheWp.lkEnvCleanValidSpec] at h5
  rw [ite_eq_right he0] at h5
  rcases h5 with ⟨up2, _, _, h6⟩
  by_cases hup2 : up2 ≠ 0#64
  · rw [ite_eq_left hup2] at h6; simp at h6; exact h6
  rw [ite_eq_right hup2] at h6
  rcases h6 with ⟨qi2, _, _, h7⟩
  by_cases hcv2 : (if (qi2 &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) = 0#32 ∨ c = 0#64
  · rw [ite_eq_left hcv2] at h7; simp at h7; exact h7
  rw [ite_eq_right hcv2] at h7
  rcases h7 with ⟨es, cap, _, _, h8⟩
  split at h8
  · simp at h8; exact h8
  rcases h8 with ⟨slots, kns, nmVal, _, _, _, _, _, _, _, h9⟩
  cases hfs : Env.ProofsEnv.lkEnvFindSlot slots kns nmVal.hash nmVal (cap - 1#64)
      (nmVal.hash &&& (cap - 1#64)) cap.toNat <;> rw [hfs] at h9
  · simp at h9; exact h9
  split at h9
  · simp at h9
    split at h9
    · exact h9
    dsimp only [lkCinfoCValFieldSpec] at h9
    rcases h9 with ⟨_, _, lps, _, _, _, _, _, _, h10⟩
    by_cases hlps : lps = 1#64
    · rw [ite_eq_left hlps] at h10
      rcases h10 with ⟨_, _, cty, _, _, _, _, _, _, h11⟩
      dsimp only [lkScFastAppLitEqMr128Spec] at h11
      rcases h11 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h12⟩
      have h13 := h12 0#32 (Or.inl rfl)
      simp only [ite_true] at h13
      by_cases hrt0 : rt = 0#64
      · rw [ite_eq_left hrt0] at h13; exact h13
      rw [ite_eq_right hrt0] at h13
      dsimp only [lkExprEqualHeapSpec] at h13
      rcases h13 with ⟨_, _, _, _, _, _, regs, _, _, _, _, _, _, _, hmMH, _, _, _, h14⟩
      have h15 := h14 2#32 regs m ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hmMH (Or.inr rfl)
      simpa using h15
    · rw [ite_eq_right hlps] at h10; exact h10
  · simp at h9; exact h9

private theorem kc_syncFalse_extract {tcSt envP envVer : BitVec 64} {m : Mem 64} {K : Post []}
    (henv0 : envP ≠ 0#64)
    (hcells : ∃ R0, (cell64 (tcSt + 16#64) envP ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ cell64 (envP + 40#64) envVer ⋆ R0) m)
    (h : lkCps (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) (tcSt, envP, ()) K m) :
    K () m := by
  obtain ⟨R0, hm0⟩ := hcells
  rcases h with ⟨ce, cv, ev, R1, hm1, hbr⟩
  rw [ite_eq_right henv0] at hm1
  have hce : ce = envP := kc_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm0⟩
  have hcv : cv = lkTcEnvVerTag envP envVer := kc_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm0⟩
  have hev : ev = envVer := kc_cell64_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm0⟩
  subst hce; subst hcv; subst hev
  have hMix : lkSfMixEnvVer ce ev = lkTcEnvVerTag ce ev := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte] at hbr
  exact hbr

public section

/-- **Gap-C Kissat Pass-1 MR 128 Proof Gate (`v2Kissat_verifyExpTy_mr128`):**
discharges `lkSfV2NbVerifyExpTySpec` with REAL `v2TcClearCachesSpec` sync for ANY initial
`(mvEnv, mvEnvVer)` (including `(0#64, 0#64)` from `lk_tc_state_init(blk, rt, 0, 0)`!),
returning updated `(mvEnv', mvEnvVer')` (either unchanged on fastpath hit, or synced to
`(envP, lkTcEnvVerTag envP envVer)` on slow path)! -/
theorem v2Kissat_verifyExpTy_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {rt pool envP envVer tcSt mvEnv mvEnvVer wctx nctx trBuf proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap}
    {tcCs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H : LkHeapMap} {proofExpr expE : LkExpr} {mEnv m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (htc0 : tcSt ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : LkExtFramed rawOuter F_outer)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe 0 H (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy))
    (hMpzR : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hExp : LiveExprIn H expTy expE)
    (hCtxCells : ∀ mx, F_outer mx →
      ∃ R0, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
        cell64 (trBuf + 48#64) proofE ⋆ R0) mx)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) mvEnvVer ⋆
      Eq mEnv ⋆ F_outer ⋆ F_rest) m)
    (hOut : ∀ (prfOk werr' : BitVec 32) (mvEnv' mvEnvVer' : BitVec 64)
        (H' : LkHeapMap) (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat)
        (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe 0 H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv' ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) mvEnvVer' ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' →
      Q (prfOk, ()) m') :
    lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec)
      (lkSfSyncCtxEnvSpec v2TcClearCachesSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" t3 t1) (semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32]) lkDecExtCoreSpec
      (rt, wctx, nctx, expTy, ()) m Q (fun _ _ _ _ => False) := by
  have hC0 : ∃ R0, (cell64 wctx envP ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
      cell64 (trBuf + 48#64) proofE ⋆ R0) m := by
    obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp (by fperm hm : (F_outer ⋆ _) m)
    obtain ⟨R1, h1⟩ := hCtxCells mO hO
    have h2 := sep_iff.mpr ⟨mO, mR, hu, hd, h1, hR⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h2; exact ⟨_, by fperm h2⟩
  obtain ⟨R0, hmC0⟩ := hC0
  let R_tc0 : BitVec 64 → Nat := fun p =>
    rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_base0 : BitVec 64 → Nat := fun p => R_tc0 p + rcFull R_env R_keep p
  let A_ext0 : AllocMap := allocMapUnion tcCs.bufLive rawOuter
  let A_tot0 : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext0 A)
  dsimp only [lkSfV2NbVerifyExpTySpec]
  refine ⟨envP, tcSt, trBuf, proofE, R0, hmC0, ?_⟩
  -- Step 1: Fastpath (`plug_constProofFastpath_envCov`)
  refine plug_constProofFastpath_envCov hrt0 hAlg hMpzR
    (fun q hq => by unfold rcAdd1 rcFull; dsimp only [R_base0]; omega)
    (by unfold rcAdd1; simp) hmEnv hPrf hExp (by fperm hm) fun fp m1 hm1 => ?_
  dsimp only
  let extRest : AllocMap := allocMapUnion rawBase (allocMapUnion rawOuter A)
  have hAtotRe : A_tot0 = allocMapUnion tcCs.bufLive extRest := by
    funext q; dsimp only [A_tot0, A_ext0, extRest]; unfold allocMapUnion
    cases hr : rawBase q with
    | some c =>
      rcases hDisjBE q with h1 | h2
      · rw [hr] at h1; cases h1
      · simp only [allocMapUnion_none_iff] at h2; simp [h2.1]
    | none =>
      cases hc : tcCs.bufLive q <;> simp
  have hFrExtRest : LkExtFramed extRest
      (Eq mEnv ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest)) := by
    intro q c hq mx hmx; dsimp only [extRest] at hq; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) ⋆ F_outer) mx)
      exact kc_mem_union_l hu (hFrRest q cr (by unfold allocMapUnion; rw [hr]) m1 h1)
    | none =>
      rw [hr] at hq
      cases ho : rawOuter q with
      | some co =>
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
        exact kc_mem_union_l hu (hFrOuter q co ho m1 h1)
      | none =>
        rw [ho] at hq
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
          ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) ⋆ F_outer) mx)
        exact kc_mem_union_l hu (hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) m1 h1)
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp]
    have hFrAll : LkExtFramed A_tot0
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
         cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) mvEnv ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
         cell64 (tcSt + 208#64) mvEnvVer ⋆ Eq mEnv ⋆ F_outer ⋆ F_rest) := by
      intro q c hq mx hmx; rw [hAtotRe] at hq; unfold allocMapUnion at hq
      cases hc : tcCs.bufLive q with
      | some cc =>
        obtain ⟨mC, _, huC, _, hC, _⟩ := sep_iff.mp (by fperm hmx : (tcCs.mem tcSt ⋆ _) mx)
        exact kc_mem_union_l huC (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf q cc hc mC hC)
      | none =>
        rw [hc] at hq
        obtain ⟨mR, _, huR, _, hR, _⟩ := sep_iff.mp (by fperm hmx :
          ((Eq mEnv ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
            fuel0 0#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest)) ⋆ _) mx)
        exact kc_mem_union_l huR (hFrExtRest q c hq mR hR)
    refine lkAlgLe_dec hFrAll hAlg (by fperm hm1) fun _ H2 m2 hle2 hsub2 hSt2 hm2 => ?_
    have hB2 := plug_sub_mpzOnReach hMpzR hle2 hsub2 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R_base0 expTy p hp)
    have hleK : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_env p + R_keep p))) H H2 :=
      hle2.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hCs2 := sfMemSafeCachesWf_mono_on hAlg.2.1
      (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcAdd1] at hq ⊢; omega))
      (hle2.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp] at hq ⊢; omega)) hCsWf
    have hNg2 := liveNameIn_mono_on hle2 (heapClosed_reach H _)
      (TwoZoneReach.root (by simp only [rcSupp, rcUnit]; simp; omega)) hNg
    have hmEnv2 := lkEnvLiveMemVerCov_mono_on hAlg.2.1
      (fun q hq => hAlg.2.2.2.2.2.2.2 q (by
        simp only [rcSupp, rcAdd1, rcFull] at hq ⊢; omega))
      (hle2.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, rcFull] at hq ⊢; omega)) hmEnv
    exact hOut 1#32 0#32 mvEnv mvEnvVer H2 tcCs R_pin ngPfx ngIdx pfxNm mEnv m2
      ((lkHeapLeOn_mask hleK).anti fun _ h => heapReach_mask_iff.mp h) hSt2 hB2 hCs2 hNg2 hNgIdx
      hmEnv2 (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl) (by fperm hm2)
  rw [ite_eq_right hfp]
  -- Step 2: Sync `mvTc` via `v2Kissat_sync_mvTc_mr128`!
  have hBagSync : rcAdd1 (fun p => R_tc0 p + rcFull R_env R_keep p) expTy =
      (fun p => R_tc0 p + rcFull R_env (rcAdd1 R_keep expTy) p) := by
    funext p; simp only [rcAdd1, rcFull]; omega
  refine v2Kissat_sync_mvTc_mr128 (R_keep := rcAdd1 R_keep expTy) (extRest := extRest)
    htc0 hFrExtRest (by dsimp only; rw [← hBagSync]; exact hAlg)
    (by dsimp only; rw [← hBagSync]; exact hMpzR) hmEnv hCsWf hNg
    (by rw [← hAtotRe]; fperm hm1)
    fun H2 cs2 R_pin2 ngPfx2 pfxNm2 m2 hle12 hBuf2 hA2 hB2 hCs2 hNg2 hmEnv2 hm2 => ?_
  -- Step 3: Now `tcSt` IS 100% synced at `(envP, lkTcEnvVerTag envP envVer)` ->
  -- reuse `plug_verifyExpTy_core_mr128` + `kc_fp_extract_miss` + `kc_syncFalse_extract`!
  have hAtot2 : allocMapUnion cs2.bufLive extRest =
      allocMapUnion rawBase (allocMapUnion (allocMapUnion cs2.bufLive rawOuter) A) := by
    rw [hBuf2, ← hAtotRe]
  rw [hAtot2] at hm2
  have hBag2 : (fun p => (rcUnit 1#64 p + sfTcCachesMapRc cs2 p + R_pin2 p + rcUnit ngPfx2 p) +
        rcFull R_env (rcAdd1 R_keep expTy) p) =
      rcAdd1 (fun p => (rcUnit 1#64 p + sfTcCachesMapRc cs2 p + R_pin2 p + rcUnit ngPfx2 p) +
        rcFull R_env R_keep p) expTy := by
    funext p; simp only [rcAdd1, rcFull]; omega
  rw [hBag2] at hA2 hB2
  have hSubK : ∀ q, 0 < R_env q + R_keep q → 0 < rcFull R_env (rcAdd1 R_keep expTy) q :=
    fun q hq => by simp only [rcFull, rcAdd1]; omega
  have hPrf2 := liveExprIn_mono_on hle12 (heapClosed_reach H _)
    (heapReach_mono_root hSubK _ hRPrf) hPrf
  have hRPrf2 : HeapReach H2 (rcSupp (fun p => R_env p + R_keep p)) proofE :=
    plug_heapReach_mono_on (hle12.anti (heapReach_mono_root hSubK)) hRPrf
  have hExp2 := liveExprIn_mono_on hle12 (heapClosed_reach H _)
    (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1]; simp; omega)) hExp
  have hCore := plug_verifyExpTy_core_mr128 api Ψ hΓ₀ (proofCellAddr := trBuf + 48#64)
    hB hrt0 (Or.inl rfl) hRecAr (hBuf2 ▸ hDisjBE) hDisjBA (hBuf2 ▸ hDisjEA) (hBuf2 ▸ hDisjCO)
    hFrOuter hFrRest hA2 hB2 hmEnv2 hCs2 hNg2 hNgIdx hPrf2 hRPrf2 hExp2
    (fun mx hmx => let ⟨R1, h1⟩ := hCtxCells mx hmx
      ⟨cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ R1, by fperm h1⟩)
    (by fperm hm2)
    (fun prfOk werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle23 hA' hB' hCs' hNg' hNgI'
      hmEnv' hDom' hDBE' hDEA' hPw hm' =>
      have hleMask12 : LkHeapLeOn
          (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
        (lkHeapLeOn_mask (hle12.anti (heapReach_mono_root hSubK))).anti
          fun _ h => heapReach_mask_iff.mp h
      hOut prfOk werr' envP (lkTcEnvVerTag envP envVer) H' cs' R_pin' ngPfx' ngIdx' pfxNm'
        mEnv' m' (plug_heapLeOn_trans hleMask12 hle23) hA' hB' hCs' hNg' hNgI' hmEnv' hDom'
        hDBE' hDEA' hPw hm')
  have hMiss := kc_fp_extract_miss hCore
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hMiss
  have hCells2 : ∃ Rc2, (cell64 (tcSt + 16#64) envP ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      cell64 (envP + 40#64) envVer ⋆ Rc2) m2 := by
    obtain ⟨⟨_, _, _, _, _, ver2, _, _, _, _, _, _, _, _, _, _, hmE2⟩, hUp2, _⟩ :=
      lkEnvLiveMemVerCov_to_ver hmEnv2
    have hv2 : ver2 = envVer := kc_cell64_det ⟨_, by fperm hmE2⟩ hUp2; subst hv2
    have hL := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmE2) (by fperm hm2 : (Eq mEnv ⋆ _) m2)
    exact ⟨_, by fperm hL⟩
  exact kc_syncFalse_extract hmEnv.1.1 hCells2 hMiss

end

#assert_std3 SfV2KissatPlugExtInv
#assert_std3 sfV2KissatPlugExtInv_mono
#assert_std3 sfV2KissatPlugExtInv_framed
#assert_std3 sfV2KissatPlugExtInv_hooks
#assert_std3 sfV2AccelCbEnv_has_accel_cb_kissat_mr128
#assert_std3 v2Kissat_sync_mvTc_mr128
#assert_std3 v2Kissat_verifyExpTy_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatCb
