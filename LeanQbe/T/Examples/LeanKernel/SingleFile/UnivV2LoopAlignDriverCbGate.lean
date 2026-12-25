/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignKissatCb
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugGate
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Real `blk`/`pins` Kissat ExtInv & Pass-1 Proof Gate
(`SingleFile/UnivV2LoopAlignDriverCbGate`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Generalizes `SfV2KissatPlugExtInv` and `v2Kissat_verifyExpTy_mr128` to match real `c0_mheap_malloc`
allocations of `blk` (`= tcSt`) and `pins` inside `rawOuter` (`ext`):
1. `v2KissatExtInv` (`_mono`, `_framed`, `_hooks`): exact 1:1 match to `lkSfV2ModeVBlkInv` on real
   `mv_kissat`, allowing `rawOuter` to contain `tcSt` (`= blk`, framed in `cell64 tcSt rt`) and
   `pins` (framed in `univPinArrayMem pins pes` since `1 ≤ np.toNat`) in addition to `F_outer`
   (`declsPtr`, `ab`, etc.)!
2. `v2Drv_sync_mvTc_mr128` & `v2Drv_verifyExpTy_mr128`: syncs arbitrary `(mvEnv, mvEnvVer)` via
   `v2TcClearCachesSpec` and discharges Pass-1 `lk_tc_check` + `lk_tc_is_def_eq` while allowing
   `q = tcSt` in `rawOuter` (routing `q = tcSt` directly into `RawBaseFramedIn cfg1` via
   `cell64 tcSt rt`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbGate

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (LkEnv lkCinfoCValFieldSpec)
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtxProofs (lkNameGenMem lkLctxDestroySpec)
open TypeChecker.EngineProofs (lkTcInitSpec lkTypeCheckerMem lkKernelDiagMem)
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon FullWpL2Api NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel lkDecodeDenNz_mono_on)
open UnivArenaTotalSafetyWpLoop (SfModeVRootsIn sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapSemOk SfPsetSemOk sfTcCaches_extFramed)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkDecExtCoreSpec_mono lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 LkRcInv heapReach_mono_root heapReach_of_heapLeOn
   liveFootprint_reach)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivV2SimpleIndSafeState (v2HeapInv)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2TcClearCachesSpec)
open UnivV2AccelTcSafeBase (lkSfV2AccelCtxMem)
open UnivV2AccelTcSafeTopBridgeBase
  (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono lkTcClearErrExtCoreSpec
   sfV2AdMkCfg sfV2AdBridge_tcMem_to_region120)
open UnivV2AccelTcSafeNb5Wp (lkSfV2NbVerifyExpTySpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugBridge UnivV2AccelTcPlugOps
open UnivV2Layer1bGlue (sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt)
open UnivV2LoopInvAlignState
open UnivV2LoopInvAlignKissatCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverCbGate leaked arch imports: {arch.toList}"

/-! ## 1. `v2KissatExtInv` (Exact Real `blk`/`pins` External Resource Invariant) -/

public section

/-- **Real-Driver Kissat External Resource Invariant (`v2KissatExtInv`):**
identical to `SfV2KissatPlugExtInv` EXCEPT `rawOuter` may hold `tcSt` (`= blk`, framed in
`cell64 tcSt rt`) and `pins` (framed in `univPinArrayMem pins pes` since `1 ≤ np.toNat`) in
addition to `F_outer` (`declsPtr`, `ab`, etc.)! -/
@[expose] def v2KissatExtInv (ro : RoState)
    (rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (rest : Bag) (rawOuter : AllocMap) (mTbl : Mem 64) (F_outer : Mem 64 → Prop)
    (inHook : BitVec 32)
    (H : LkHeapMap) (R_ext : BitVec 64 → Nat) (A_ext : AllocMap) (m : Mem 64) : Prop :=
  (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl mTbl ∧ ∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
  (∀ q c, rawOuter q = some c → q = tcSt ∨ q = pins ∨ ∀ mx, F_outer mx → q ∈ mx) ∧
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
     array64 singH [csH] ⋆
     univPinArrayMem pins pes ⋆
     F_outer) m

end

private theorem dg_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem dg_cell64_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) : a ∈ m :=
  mem_dom_of_region_pos (by decide) (cell_to_region (b := 8) h)

private theorem dg_pins_base {pins : BitVec 64} {pes : List PinEntryTuple} {m : Mem 64}
    (hne : 0 < pes.length) (h : univPinArrayMem pins pes m) : pins ∈ m := by
  cases pes with
  | nil => simp at hne
  | cons pe rest =>
    rcases pe with ⟨nm, ci, pk, pad, resv⟩
    unfold univPinArrayMem univPinEntryMem at h
    exact sep_mem_of_left (by fperm h : (cell64 pins nm ⋆ _) m) (fun _ hc => dg_cell64_base hc)

private theorem dg_cachesWf_mono_on {H0 H1 : LkHeapMap} {R_pin R_ext : BitVec 64 → Nat}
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

/-- Monotonicity of `v2KissatExtInv` under `LkHeapLeOn` on `R_ext`. -/
theorem v2KissatExtInv_mono {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {mTbl : Mem 64} {F_outer : Mem 64 → Prop}
    {inHook : BitVec 32}
    {H0 H1 : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R_ext)) H0 H1)
    (h : v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook
      H0 R_ext A_ext m) :
    v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook
      H1 R_ext A_ext m := by
  rcases h with ⟨hTbl, hFrO, hMpzCl, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRext, hAext, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hCsWf, hNg, hNgIdx, hDen, hCsDen, hRoots, hm⟩
  have hSubRest : ∀ q, 0 < rest q → 0 < R_ext q := fun q hq => by
    rw [hRext]; unfold bagAdd; omega
  have hleRest : LkHeapLeOn (HeapReach H0 (rcSupp rest)) H0 H1 :=
    hle.anti (heapReach_mono_root hSubRest)
  refine ⟨hTbl, hFrO, lkMpzAllocClosedOn_mono hleRest hMpzCl, exBag, hits, misses, rej,
    mvEnv, mvEnvVer, tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6,
    u8, u9, u10, u11, u12, nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRext, hAext, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    dg_cachesWf_mono_on hle (fun q hq => by rw [hRext]; dsimp only [bagAdd]; omega)
      (fun q hq => by rw [hRext]; dsimp only [bagAdd]; omega) hCsWf,
    liveNameIn_mono_on hle (heapClosed_reach H0 _) (TwoZoneReach.root (by
      rw [hRext]; unfold rcSupp bagAdd rcUnit; simp; omega)) hNg,
    hNgIdx,
    modeVBlobDen_preserve_of_den hDen (fun p _ hp hd =>
      lkDecodeDenNz_mono_on hleRest (heapClosed_reach H0 _) (TwoZoneReach.root hp) hd) hRoots,
    fun hcs0 => let ⟨shE, hsh⟩ := hCsDen hcs0
      ⟨shE, lkDecodeDenNz_mono_on hleRest (heapClosed_reach H0 _)
        (TwoZoneReach.root (hRoots csH (by
          unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hcs0]; simp; omega)))
        hsh⟩,
    hRoots, hm⟩

/-- Framing of `A_ext` in `Eq m` for `v2KissatExtInv` (handles `tcCs.bufLive`, `tcSt`, `pins`, and
`F_outer`!). -/
theorem v2KissatExtInv_framed {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {mTbl : Mem 64} {F_outer : Mem 64 → Prop}
    {inHook : BitVec 32}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (h : v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook
      H R_ext A_ext m) :
    LkExtFramed A_ext (Eq m) := by
  rcases h with ⟨_, hFrO, _, _, _, _, _, _, _, tcCs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hAext, _, _, _, _, _, _, _, _, hNp1, _, hPesL, _, _,
    hCsWf, _, _, _, _, _, hm⟩
  intro q c hqc mx hmx; subst hmx; rw [hAext] at hqc; unfold allocMapUnion at hqc
  cases hc : tcCs.bufLive q with
  | some cc =>
    rw [hc] at hqc; cases hqc
    exact sep_mem_of_left (by fperm hm : (tcCs.mem tcSt ⋆ _) m)
      (sfMemSafeCachesWf_extFramed hCsWf q c hc)
  | none =>
    rw [hc] at hqc
    rcases hFrO q c hqc with rfl | rfl | hF
    · exact sep_mem_of_left (by fperm hm : (cell64 q rt ⋆ _) m) (fun _ h0 => dg_cell64_base h0)
    · exact sep_mem_of_left (by fperm hm : (univPinArrayMem q pes ⋆ _) m)
        (fun _ h0 => dg_pins_base (by omega) h0)
    · exact sep_mem_of_left (by fperm hm : (F_outer ⋆ _) m) hF

/-- Hook cell extraction & update for `v2KissatExtInv`. -/
theorem v2KissatExtInv_hooks {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {mTbl : Mem 64} {F_outer : Mem 64 → Prop}
    {inHook : BitVec 32}
    {H : LkHeapMap} {R_ext : BitVec 64 → Nat} {A_ext : AllocMap} {m : Mem 64}
    (h : v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inHook
      H R_ext A_ext m) :
    ∃ (hits misses rej : BitVec 64) (F_ext : Mem 64 → Prop),
      (lkAccelHooksMem hooks pAccelCb actx inHook 1#32 hits misses rej ⋆ F_ext) m ∧
      ∀ (inH' : BitVec 32) (hi' mi' rj' : BitVec 64) (m' : Mem 64),
        (lkAccelHooksMem hooks pAccelCb actx inH' 1#32 hi' mi' rj' ⋆ F_ext) m' →
        v2KissatExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev csH pExec pes mvM rest rawOuter mTbl F_outer inH'
          H R_ext A_ext m' := by
  rcases h with ⟨hTbl, hFrO, hMpzCl, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
    ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hRext, hAext, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hCsWf, hNg, hNgIdx, hDen, hCsDen, hRoots, hm⟩
  exact ⟨hits, misses, rej, _, by fperm hm, fun inH' hi' mi' rj' m' hm' =>
    ⟨hTbl, hFrO, hMpzCl, exBag, hi', mi', rj', mvEnv, mvEnvVer, tcCs, R_pin,
      ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
      nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
      hRext, hAext, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      hCsWf, hNg, hNgIdx, hDen, hCsDen, hRoots, by fperm hm'⟩⟩

end

/-! ## 2. Private Helpers for `v2Drv_verifyExpTy_mr128` (Supporting `q = tcSt` in `rawOuter`) -/

private theorem dg_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  rcases h1 with ⟨R1, hm1⟩; rcases h2 with ⟨R2, hm2⟩
  have hl1 := loadVal_cell (t := i64) (by decide) hm1
  have hl2 := loadVal_cell (t := i64) (by decide) hm2
  rw [hl1] at hl2; exact Option.some.inj hl2

private theorem dg_cell32_det {a : BitVec 64} {v1 v2 : BitVec 32} {m : Mem 64}
    (h1 : ∃ R1, (cell (t := i32) a v1 ⋆ R1) m)
    (h2 : ∃ R2, (cell (t := i32) a v2 ⋆ R2) m) : v1 = v2 := by
  rcases h1 with ⟨R1, hm1⟩; rcases h2 with ⟨R2, hm2⟩
  have hl1 := loadVal_cell (t := i32) (by decide) hm1
  have hl2 := loadVal_cell (t := i32) (by decide) hm2
  rw [hl1] at hl2; exact Option.some.inj hl2

private theorem dg_bytes_same_dom {a : BitVec 64} {bs1 bs2 : List UInt8} {m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length) (h1 : bytes a bs1 m1) (h2 : bytes a bs2 m2) :
    ∀ q, q ∈ m1 → q ∈ m2 := by
  intro q hq; rw [← h1, mem_At_iff] at hq; rw [← h2, mem_At_iff, ← hlen]; exact hq

private theorem dg_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (heq : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  subst heq; rw [region_split hfit] at hm; fperm hm

private theorem dg_region_merge {p : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n1 + n2 ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region p (n1 + n2) ⋆ R) m := by
  have h1 : ((region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2) ⋆ R) m := by fperm hm
  exact sep_mono (fun _ hr => Eq.mpr (congrFun (region_split hfit) _) hr) h1

private theorem dg_tc8Ne {tcRaw : BitVec 64} {tcCap : Nat}
    (h120 : 120 ≤ tcCap) (hfit : tcRaw.toNat + tcCap < 2 ^ 64) : tcRaw + 8#64 ≠ 0#64 := by
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h1; change tcRaw.toNat + 8 = 0 at h1; omega

private theorem dg_heapReach_mono_on {H0 H1 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 R) H0 H1) {p : BitVec 64}
    (hp : HeapReach H0 R p) : HeapReach H1 R p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H0 R) hle
    (fun _ h => TwoZoneReach.root h) p hp

private theorem dg_heapReach_to_strictSub {H_sub H : LkHeapMap} {S R : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H_sub H S) (hRS : ∀ q, HeapReach H R q → HeapReach H S q)
    {p : BitVec 64} (hp : HeapReach H R p) : HeapReach H_sub R p :=
  UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H R)
    (fun q o hq hHq => ⟨o, hSub.2.2.2 q o (hRS q hq) hHq, rfl, rfl, rfl, rfl⟩)
    (fun _ h => TwoZoneReach.root h) p hp

private theorem dg_liveExprIn_of_strictSub {H_sub H : LkHeapMap} {S : BitVec 64 → Prop}
    {e : BitVec 64} {eE : LkExpr}
    (hSub : LkHeapStrictSub H_sub H S) (hR : HeapReach H S e) (hE : LiveExprIn H e eE) :
    LiveExprIn H_sub e eE :=
  liveExprIn_mono_on (fun q o hq hHq => ⟨o, hSub.2.2.2 q o hq hHq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H S) hR hE

private theorem dg_allocMapUnion_reassoc (P : BitVec 64 → Prop) [DecidablePred P]
    (rawBase A rawOuter csBuf : AllocMap) (q : BitVec 64)
    (hBO : rawBase q = none ∨ rawOuter q = none)
    (hOA : rawOuter q = none ∨ A q = none)
    (hAC : csBuf q = none ∨ A q = none)
    (hOC : rawOuter q = none ∨ csBuf q = none)
    (tcSt : BitVec 64) (hNotP : ¬ P tcSt) :
    let rawOuterNoTc : AllocMap := fun x => if x = tcSt then none else rawOuter x
    let rawEnv : AllocMap := fun x =>
      if x = tcSt then rawOuter tcSt else if P x then (allocMapUnion rawBase A) x else none
    let rawNonEnv : AllocMap := fun x => if P x then none else (allocMapUnion rawBase A) x
    let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
    allocMapUnion rawEnv (allocMapUnion A_ext1 csBuf) q =
      allocMapUnion rawBase (allocMapUnion (allocMapUnion csBuf rawOuter) A) q := by
  dsimp only; unfold allocMapUnion
  by_cases hqtc : q = tcSt
  · subst hqtc; simp only [hNotP, ↓reduceIte]
    cases hO : rawOuter q with
    | some c =>
      rcases hBO with hBn | hOn
      · rcases hOC with hOn2 | hCn
        · rw [hO] at hOn2; cases hOn2
        · simp [hBn, hCn]
      · rw [hO] at hOn; cases hOn
    | none =>
      cases hB : rawBase q with
      | some c => rfl
      | none =>
        cases hA : A q with
        | some c =>
          rcases hAC with hCn | hAn
          · simp [hCn]
          · rw [hA] at hAn; cases hAn
        | none => cases hC : csBuf q <;> simp
  · simp only [hqtc, ↓reduceIte]
    by_cases hPq : P q
    · simp only [hPq, ↓reduceIte]
      cases hB : rawBase q with
      | some c => rfl
      | none =>
        cases hA : A q with
        | some c =>
          rcases hAC with hCn | hAn
          · rcases hOA with hOn | hAn2
            · simp [hCn, hOn]
            · rw [hA] at hAn2; cases hAn2
          · rw [hA] at hAn; cases hAn
        | none =>
          cases hO : rawOuter q with
          | some c =>
            rcases hOC with hOn | hCn
            · rw [hO] at hOn; cases hOn
            · simp [hCn]
          | none => cases hC : csBuf q <;> simp
    · simp only [hPq, ↓reduceIte]
      cases hB : rawBase q with
      | some c => rfl
      | none =>
        cases hA : A q with
        | some c =>
          rcases hAC with hCn | hAn
          · rcases hOA with hOn | hAn2
            · simp [hCn, hOn]
            · rw [hA] at hAn2; cases hAn2
          · rw [hA] at hAn; cases hAn
        | none =>
          cases hO : rawOuter q with
          | some c =>
            rcases hOC with hOn | hCn
            · rw [hO] at hOn; cases hOn
            · simp [hCn]
          | none => cases hC : csBuf q <;> simp

private theorem dg_dec_in_cleanEx {cfg : SfTcMemSafeCfg} {rawBase : AllocMap}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {x : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hInv : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H (rcAdd1 R x) A F 0 128 m)
    (hK : ∀ r H' m', MsStep cfg.R_env R H H' →
      (∀ e : BitVec 32, (∃ Rc, (cell (t := i32) (cfg.tc + 72#64) e ⋆ Rc) m) →
        ∃ Rc', (cell (t := i32) (cfg.tc + 72#64) e ⋆ Rc') m') →
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' R A F 0 128 m' → Q r m') :
    lkCps lkDecExtCoreSpec (cfg.rt, x, ()) Q m := by
  rcases hInv with ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFrA, hmExt, hmEnv, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive,
    hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm⟩, hHeq⟩
  let A_tot := allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A
  have hFrAll : LkExtFramed A_tot
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
    msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dyn)
      (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrA
  let R_tot0 := fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p
  have hEqR : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg.R_env (rcAdd1 R x) p) = rcAdd1 R_tot0 x := by
    funext p; dsimp only [R_tot0]; unfold rcFull rcAdd1; by_cases hp : p = x <;> simp [hp] <;> omega
  have hAlg0 : LkAlgHeapInvLe cfg.M H_real (rcAdd1 R_tot0 x) :=
    hEqR ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  refine lkAlgLe_dec hFrAll hAlg0 (by fperm hm) fun r H1 m1 hle1 hsub1 hAlg1 hm1 => ?_
  have hB1 := plug_sub_mpzOnReach (hEqR ▸ hB0) hle1 hsub1 fun p hp =>
    TwoZoneReach.root (rcSupp_sub_add1 R_tot0 x p hp)
  have hleExt : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega)
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0, rcFull]; omega)
  have hleCS : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      dsimp only [rcSupp, R_tot0, msLocRc] at hq ⊢; omega)
  have hLiveEnv : ∀ p, rcSupp cfg.R_env p → LkLiveObjAtH H_real p := fun p hp =>
    hLive p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; omega)
  have hSub1 : LkHeapStrictSub (lkHeapReachPart H1 (rcSupp R_tot0)) H1 (rcSupp R_tot0) :=
    lkHeapReachPart_strictSub hB1
  have hMs : MsStep cfg.R_env R H (lkHeapMaskTwoZone (lkHeapReachPart H1 (rcSupp R_tot0))) := by
    intro p o hp ho; rw [hHeq] at hp ho
    have hRealM : lkHeapMaskTwoZone H_real p = some o := by
      unfold lkHeapMaskTwoZone at ho ⊢
      cases hsp : H_sub p with
      | none => rw [hsp] at ho; cases ho
      | some o0 => rw [hsp] at ho; rw [hSub.1 p o0 hsp]; exact ho
    have hReachR : HeapReach H_real (rcSupp R_tot0) p :=
      heapReach_mono_root (R1 := rcSupp (rcFull cfg.R_env R))
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega) p
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hp))
    obtain ⟨o1, ho1, hp1, ht1, hot1, hcs1⟩ := lkHeapLeOn_mask hle1 p o hReachR hRealM
    have hReach1 : HeapReach H1 (rcSupp R_tot0) p := dg_heapReach_mono_on hle1 hReachR
    unfold lkHeapMaskTwoZone at ho1 ⊢
    cases hH1p : H1 p with
    | none => rw [hH1p] at ho1; cases ho1
    | some o1r =>
      rw [hH1p] at ho1; rw [hSub1.2.2.2 p o1r hReach1 hH1p]
      exact ⟨o1, ho1, hp1, ht1, hot1, hcs1⟩
  have hErrPres : ∀ e : BitVec 32, (∃ Rc, (cell (t := i32) (cfg.tc + 72#64) e ⋆ Rc) m) →
      ∃ Rc', (cell (t := i32) (cfg.tc + 72#64) e ⋆ Rc') m1 := by
    intro e he
    have heq : e = dyn.err := dg_cell32_det he
      ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm⟩
    subst heq
    exact ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; fperm hm1⟩
  have hleLoc : LkHeapLeOn (HeapReach H_real (rcSupp (msLocRc dyn cs R_pin ngPfx))) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega)
  refine hK (r, ()) (lkHeapMaskTwoZone (lkHeapReachPart H1 (rcSupp R_tot0))) m1 hMs hErrPres
    ⟨lkHeapReachPart H1 (rcSupp R_tot0), ⟨mF, mExt, mEnv, H1, dyn, cs, R_pin, R_ext, A_ext,
      ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFrA, extMono hleExt hmExt,
      ⟨lkEnvLiveMemVerCov_mono_on hnd hLiveEnv hleEnv hmEnv.1, hmEnv.2.1,
        cfg.heapEnvPin_mono hleEnv hmEnv.2.2⟩,
      hRaw, hSub1, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1, hAlg1.2.2.2.2.1,
      hAlg1.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2,
      sfMemSafeCachesWf_mono_on hnd (fun p hp => hLive p (by
        unfold rcSupp at hp ⊢; dsimp only [msLocRc] at hp ⊢; omega)) hleCS hcsWf,
      hfl, herr0,
      hd1.elim Or.inl (fun h1 => Or.inr (h1.elim Or.inl fun ⟨o, ho⟩ =>
        let ⟨o', ho', _⟩ := hleLoc _ o (TwoZoneReach.root (by
          unfold rcSupp msLocRc diagRc rcUnitOpt rcUnit
          have hne : dyn.d1 ≠ 0#64 := (hwf _ o ho).1
          rw [ite_eq_right hne, ite_eq_left rfl]; omega)) ho
        Or.inr ⟨o', ho'⟩)),
      hd2.elim Or.inl (fun h2 => Or.inr (h2.elim Or.inl fun ⟨o, ho⟩ =>
        let ⟨o', ho', _⟩ := hleLoc _ o (TwoZoneReach.root (by
          unfold rcSupp msLocRc diagRc rcUnitOpt rcUnit
          have hne : dyn.d2 ≠ 0#64 := (hwf _ o ho).1
          rw [ite_eq_right hne, ite_eq_left rfl]; omega)) ho
        Or.inr ⟨o', ho'⟩)),
      hd3.elim Or.inl (fun h3 => Or.inr (h3.elim Or.inl fun ⟨o, ho⟩ =>
        let ⟨o', ho', _⟩ := hleLoc _ o (TwoZoneReach.root (by
          unfold rcSupp msLocRc diagRc rcUnitOpt rcUnit
          have hne : dyn.dn ≠ 0#64 := (hwf _ o ho).1
          rw [ite_eq_right hne, ite_eq_left rfl]; omega)) ho
        Or.inr ⟨o', ho'⟩)),
      hlen,
      liveLctxChainMemSafe_mono_on hle1 (heapClosed_reach H_real _)
        (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_tot0, msLocRc]; unfold rcUnit; rw [ite_eq_left rfl]; omega))
        hch,
      (by rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
          · exact Or.inl h0
          · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
            rw [h1] at hlps ⊢; cases lps with
            | nil => exact rfl
            | cons _ _ => rcases hlps with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
          · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR hlps,
              Or.inr (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleEnv
                (fun _ h => TwoZoneReach.root h) _ hR)⟩),
      liveNameIn_mono_on hleLoc (heapClosed_reach _ _) (TwoZoneReach.root (by
        unfold rcSupp msLocRc rcUnit; rw [ite_eq_left rfl]; omega)) hng,
      hngIdx, by fperm hm1⟩, rfl⟩

/-! ## 3. Real-Driver `v2Drv_sync_mvTc_mr128` & `v2Drv_verifyExpTy_mr128`
  (Supporting `q = tcSt`!) -/

public section

/-- Syncs arbitrary `(mvEnv, mvEnvVer)` at `tcSt` via `v2TcClearCachesSpec`, allowing `q = tcSt`
(`= blk`) in `extRest`! -/
theorem v2Drv_sync_mvTc_mr128
    {rt pool envP envVer tcSt mvEnv mvEnvVer : BitVec 64}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {tcCs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {extRest : AllocMap} {H : LkHeapMap} {mEnv m : Mem 64}
    {F_rest : Mem 64 → Prop} {Q : Post []}
    (htc0 : tcSt ≠ 0#64)
    (hFrExtRest : ∀ q c, extRest q = some c → q = tcSt ∨ ∀ mx, (Eq mEnv ⋆ F_rest) mx → q ∈ mx)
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
  have hveq : ver = envVer := dg_cell64_det ⟨_, by fperm hmE0⟩ hUpVer; subst ver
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
    have hExtBnd : ∀ q c, ext0 q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64 := by
      rcases sep_pure_l.mp (by fperm hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext0 ⋆ _) m) with
        ⟨_, hmZ⟩
      obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hmZ :
        (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext0 0 ⋆ _) m)
      dsimp only [LkZoneCoreData.mem] at hmW
      obtain ⟨mMh, _, _, _, hmMh, _⟩ := sep_iff.mp (by fperm hmW :
        (MultiHeapInv rt w.regs w.live ⋆ _) m)
      intro q c hqc
      have ⟨_, _, h1, _, h2⟩ := UnivDeclStepTotalSafeBase.multiHeapInv_live_bounds hmMh
        (w.extra q c hqc)
      exact ⟨h1, h2⟩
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
        obtain ⟨hWf0, hBE, _, hmCs0⟩ := sfSafeTcInv_to_sfTcCaches hTcSafe hT
        have hqBuf : (lkDecodeTcToSfCaches td0).bufLive q = some c := by
          rw [hBE]; change v2TcCacheBufs td0 q = some c; rw [hBufEq]; exact hcb
        exact dg_mem_union_l huT
          (sep_mem_of_left (by fperm hmCs0 : ((lkDecodeTcToSfCaches td0).mem tcSt ⋆ _) mT)
            (sfMemSafeCachesWf_extFramed hWf0 q c hqBuf))
      | none =>
        rw [hcb] at hqc
        rcases hFrExtRest q c hqc with rfl | hF
        · exact sep_mem_of_left (by
            unfold UnivArenaTotalSafetyWpBase.LkDecodeTcStateData.mem at hmx
            fperm hmx : (cell64 q rt ⋆ _) mx)
            (fun _ h0 => dg_cell64_base h0)
        · exact sep_mem_of_left (by fperm hmx : ((Eq mEnv ⋆ F_rest) ⋆ _) mx) hF
    refine ⟨rt, pool, mvEnv, H, ext0, R_rest, td0, Eq mEnv ⋆ F_rest,
      hTcSafe, hInv0, hFr0, ?_, fun H1 td1 m1 hle1 _ hBuf1 hNg1 hVer1 ⟨hTc1, hInv1, _⟩ hm1 => ?_⟩
    · have h0 := sep_iff.mpr ⟨mTc, mRestTc, huTc, hdTc, hmTd, hmRestTc⟩; fperm h0
    · obtain ⟨mTd1, mR1, hu1, hd1, hmTd1, hmR1⟩ := sep_iff.mp (by fperm hm1 :
        (td1.mem (H1, ext0) tcSt rt pool mvEnv ⋆ _) m1)
      obtain ⟨hCs1Raw, hBufCs1, hRcCs1, hmCs1⟩ := sfSafeTcInv_to_sfTcCaches hTc1 hmTd1
      let cs1 := lkDecodeTcToSfCaches td1
      let R_pin1 : BitVec 64 → Nat := fun p => bagAdd td1.s0.bag td1.s1.bag p + R_diff p
      have hCs1 : SfMemSafeCachesWf H1 R_pin1 cs1 := by
        rcases hCs1Raw with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
          w6, z6, s6, r6, w7, z7, s7, r7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, hRcP⟩
        exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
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

private def dg_mkCfg1 (rt pool envP envVer tcSt tcRaw : BitVec 64) (lkenv : LkEnv)
    (R_env : BitVec 64 → Nat) (H_pin : LkHeapMap) (mEnv0 : Mem 64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) : SfTcMemSafeCfg :=
  { sfV2AdMkCfg 0 rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv
      (fun p => R_env p + rcUnit 1#64 p) htc8 hrt0 henv0 (Or.inl rfl) hRecAr with
    envMemPin := Eq mEnv0,
    heapEnvPin := fun Hx => LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin Hx,
    heapEnvPin_mono := fun hle h0 => h0.trans ((hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; show 0 < R_env q + rcUnit 1#64 q; omega)).anti fun _ hp =>
      dg_heapReach_mono_on h0 hp) }

private theorem dg_envLive_drop_unit1
    {H0 H3 : LkHeapMap} {R_env R_keep : BitVec 64 → Nat}
    {envP envVer : BitVec 64} {lkenv : LkEnv} {mEnv1 : Mem 64}
    (hleH0 : LkHeapLeOn
      (HeapReach H0 (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_keep p)))
      H0 (lkHeapMaskTwoZone H3))
    (hAnonReach : (∃ ci, lkenv.find? .anonymous = some ci) →
      HeapReach H0 (rcSupp R_env) 1#64)
    (hmEnv3_1 : lkEnvLiveMemVerCov H3 (fun p => R_env p + rcUnit 1#64 p)
      envP envVer lkenv mEnv1) :
    lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv1 := by
  rcases hmEnv3_1 with ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    h2, h3, h4, h5, hOcc, hCompl, hmE⟩, hUp, hPow⟩
  refine ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    h2, h3, h4, h5, fun ent hent hst => ?_, hCompl, hmE⟩, hUp, hPow⟩
  obtain ⟨rN, rC, rest⟩ := hOcc ent hent hst
  have hDrop1 : ∀ {p : BitVec 64}, p ≠ 1#64 →
      HeapReach H3 (rcSupp (fun q => R_env q + rcUnit 1#64 q)) p →
      HeapReach H3 (rcSupp R_env) p := by
    intro p hp1 hr; induction hr with
    | root hr0 =>
      apply TwoZoneReach.root; unfold rcSupp at hr0 ⊢; dsimp only at hr0
      unfold rcUnit at hr0; rw [ite_eq_right hp1] at hr0; omega
    | @step a _ _ hedge ih =>
      have hne1 : a ≠ 1#64 := fun h => by
        subst h; rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
      exact TwoZoneReach.step (ih hne1) hedge
  have hRN' : HeapReach H3 (rcSupp R_env) ent.name := by
    obtain ⟨nm, ci, hnm, _, _, _, hfind⟩ := rest
    cases nm with
    | anonymous =>
      have hEq1 : ent.name = 1#64 := hnm
      rw [hEq1]
      have hR0 := hAnonReach ⟨ci, hfind⟩
      exact heapReach_mask_iff.mp (dg_heapReach_mono_on
        (hleH0.anti (heapReach_mono_root fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hR0)
    | str _ _ =>
      rcases hnm with ⟨_, _, hc, _, _⟩
      exact hDrop1 (fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)) rN
    | num _ _ =>
      rcases hnm with ⟨_, _, hc, _, _⟩
      exact hDrop1 (fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)) rN
  have hCiNe1 : ent.cinfo ≠ 1#64 := by
    obtain ⟨_, ci, _, _, hci, _, _⟩ := rest
    cases ci <;> rcases hci with ⟨_, hc, _⟩ <;>
      exact fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)
  exact ⟨hRN', hDrop1 hCiNe1 rC, rest⟩

private theorem dg_destroyFree_p1 {tcCap : Nat}
    {rt pool envP envVer tcSt tcRaw : BitVec 64}
    {lkenv : LkEnv} {R_env R_keep : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap}
    {H_pin H0 : LkHeapMap} {mEnv0 mPack m : Mem 64}
    {K : BitVec 32 → Mem 64 → Prop}
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ rawOuter p = none)
    (hDisjEA : ∀ p, rawOuter p = none ∨ A p = none)
    (hTcNone : rawBase tcRaw = none ∧ rawOuter tcRaw = none ∧ A tcRaw = none)
    (hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem (sfV2AdMkCfg 0 rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv
          (fun p => R_env p + rcUnit 1#64 p) htc8 hrt0 henv0 (Or.inl rfl) hRecAr)
          dyn ngP ngI m0 → q ∈ m0) → q ∉ mEnv0)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q)
        (fun q => if q = tcSt then none else rawOuter q)) (Eq mPack))
    (hAnonReach : (∃ ci, lkenv.find? .anonymous = some ci) →
      HeapReach H0 (rcSupp R_env) 1#64)
    (hInv :
      let cfg1 := dg_mkCfg1 rt pool envP envVer tcSt tcRaw lkenv R_env H_pin mEnv0
        htc8 hrt0 henv0 hRecAr
      let rawOuterNoTc : AllocMap := fun q => if q = tcSt then none else rawOuter q
      let rawEnv : AllocMap := fun q =>
        if q = tcSt then rawOuter tcSt else if q ∈ mEnv0 then (allocMapUnion rawBase A) q else none
      let rawNonEnv : AllocMap := fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q
      let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
      let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
      SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
        H0 R_keep AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120)) 0 128 m)
    (hOut : ∀ (errOut : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach H0 (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_keep p)))
        H0 (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H' →
      LkAlgHeapInvLe 0 H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      mEnv' = mEnv0 →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv0 → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ Eq mPack) m' →
      K errOut m') :
    lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m2 =>
        ∀ err : BitVec 32, (∃ Rc, (cell (t := i32) (tcRaw + 72#64) err ⋆ Rc) m) →
          K err m2) m1) m := by
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let cfg1 := dg_mkCfg1 rt pool envP envVer tcSt tcRaw lkenv R_env H_pin mEnv0 htc8 hrt0 henv0
    hRecAr
  let rawOuterNoTc : AllocMap := fun q => if q = tcSt then none else rawOuter q
  let rawEnv : AllocMap := fun q =>
    if q = tcSt then rawOuter tcSt else if q ∈ mEnv0 then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
  rcases hInv with ⟨H_sub, ⟨mF, mExt1, mEnv1, H_real, dyn, cs, R_pin, R_ext1, A_ext',
    ngPfx, ngIdx, pfxNm, nodes, hmF, _, _, ⟨hRext0, hAext1, hmPackEq⟩, hmEnv1, hRaw1, hSub,
    hdisjRE, hdisjRC, hdisjEC, _, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive,
    hcsWf, _, _, _, _, _, hlen, hch, _, hng, hngIdx, hm⟩, hHeq⟩
  subst hRext0; subst hAext1; subst mExt1
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    let A_tot1 := allocMapUnion (allocMapUnion (rawEnv.insert tcRaw tcCap)
      (allocMapUnion A_ext1 cs.bufLive)) AllocMap.empty
    let R_base : BitVec 64 → Nat := fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + 0) +
      rcFull R_env1 R_keep p
    have hru : ∀ x p, rcUnitOpt x p = if x ≠ 0#64 ∧ p = x then 1 else 0 := fun x p => by
      unfold rcUnitOpt rcUnit; by_cases hx : x = 0#64 <;> by_cases hp : p = x <;> simp [hx, hp]
    have hRtotEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + 0) + rcFull R_env1 R_keep p) =
        fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) := by
      funext p; dsimp only [R_base, msLocRc, diagRc]
      rw [hHead1, hru dyn.d1, hru dyn.d2, hru dyn.dn]; omega
    have hAlg0 : LkAlgHeapInvLe 0 H_real
        (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) :=
      hRtotEq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    let dynClr : SfTcDyn := { dyn with err := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hFrClr : LkExtFramed A_tot1
        (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF) :=
      msReachEx_extFramed (cfg := cfg1) (H_real := H_real) (dyn := dynClr)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw1 hFrPack hcsWf (lkExtFramed_empty _)
    have hDecOpt : ∀ (x : BitVec 64) (H1 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
        (K0 : Mem 64 → Prop),
        LkAlgHeapInvLe 0 H1 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty A_tot1 ⋆
          (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m0 →
        (∀ H2 m2, LkHeapLeOn (HeapReach H1 (rcSupp Rx)) H1 H2 →
          (∀ p o', H2 p = some o' → ∃ o0, H1 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe 0 H2 Rx →
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty A_tot1 ⋆
            (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆
             Eq mF)) m2 → K0 m2) →
        (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
      intro x H1 Rx m0 K0 hA0 hm0 hK0
      by_cases hx0 : x ≠ 0#64
      · rw [ite_eq_left hx0]
        have hEq1 : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
          funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx0, hp]
        exact lkAlgLe_dec hFrClr (hEq1 ▸ hA0) hm0 fun _ H2 m2 hle hsub hA2 hm2 =>
          hK0 H2 m2 hle hsub hA2 hm2
      · rw [ite_eq_right hx0]
        have hEq0 : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
          funext p; simp [hx0]
        exact hK0 H1 m0 (LkHeapLeOn.refl _ _) (fun _ o' ho' => ⟨o', ho', rfl⟩) (hEq0 ▸ hA0) hm0
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨tcSt, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm
         unfold lkKernelDiagMem
         dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg] at hm; framecalc using hm,
      fun mC hmC => ?_⟩
    have hmClr : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot1 ⋆
        (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) mC := by
      unfold lkKernelDiagMem at hmC
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem
      dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg, dynClr] at hmC ⊢; fperm hmC
    have hAlg0' : LkAlgHeapInvLe 0 H_real
        (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) +
          (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by
      have hEq : (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) =
          (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) +
            (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) +
            (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by funext p; omega
      exact hEq ▸ hAlg0
    refine hDecOpt dyn.d1 H_real _ mC _ hAlg0' hmClr fun H1 m1 hle1 hsub1 hAlg1 hm1 => ?_
    refine hDecOpt dyn.d2 H1 _ m1 _ hAlg1 hm1 fun H2 m2 hle2 hsub2 hAlg2 hm2 => ?_
    refine hDecOpt dyn.dn H2 _ m2 _ hAlg2 hm2 fun H3 m3 hle3 hsub3 hAlg3 hm3 => ?_
    refine ⟨tcSt, rt, _, by
      unfold msTcFixedMem lkTypeCheckerMem at hm3
      dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg] at hm3; framecalc using hm3, ?_⟩
    dsimp only [lkLctxDestroySpec]
    refine ⟨1#64, dyn.numIdx, pool, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm3; rw [hHead1] at hm3
         dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg, dynClr] at hm3
         framecalc using hm3,
      fun m4 hm4 => ?_⟩
    dsimp only [lkDecCoreSpec, lkDecNonFreeSpec]
    right; rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
    refine ⟨dyn.lpP, 0#64, _, by framecalc using hm4, fun m5 hm5 => ?_⟩
    have hTc120 : (region tcRaw 120 ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
         cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m5 := by
      have h0 : (lkTypeCheckerMem tcRaw tcSt 1#64 0#64 pool 1#32 dyn.er 0#64 dyn.recD dyn.maxRecD
          dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
           cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
           lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
           cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m5 := by
        unfold lkTypeCheckerMem lkKernelDiagMem at hm5 ⊢; fperm hm5
      exact sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) h0
    have hm5Unp : (region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
         cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack)) m5 := by
      have h1 := sep_mono (P := Eq mF) (fun _ hx => hx ▸ hmF) (by fperm hTc120)
      fperm h1
    have hm5Mrg := dg_region_merge (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (by omega) hm5Unp
    rw [Nat.add_sub_of_le h120] at hm5Mrg
    have hDisjBAC : ∀ p, (allocMapUnion rawBase A) p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hptc : p = tcSt
      · subst hptc
        by_cases hO : rawOuter p = none
        · by_cases hpm : p ∈ mEnv0
          · exfalso
            exact hFixDisjEnv p (fun dyn ngP ngI m0 hm0 => by
              have h0 : ∃ R, (cell64 p rt ⋆ R) m0 :=
                ⟨_, by unfold msTcFixedMem at hm0; dsimp only [sfV2AdMkCfg] at hm0; fperm hm0⟩
              obtain ⟨_, h0⟩ := h0
              exact sep_mem_of_left h0 (fun _ hc => dg_cell64_base hc)) hpm
          · rcases hdisjEC p with h1 | h2
            · simp only [allocMapUnion_none_iff] at h1
              rw [ite_eq_right hpm] at h1; exact Or.inl h1.1
            · exact Or.inr h2
        · rcases hDisjBE p with hB | hOn
          · rcases hDisjEA p with hOn' | hA
            · exact absurd hOn' hO
            · exact Or.inl (by simp [allocMapUnion, hB, hA])
          · exact absurd hOn hO
      · by_cases hpm : p ∈ mEnv0
        · rcases hdisjRC p with h1 | h2
          · by_cases hpt : p = tcRaw
            · subst hpt; exact Or.inl (by simp [allocMapUnion, hTcNone.1, hTcNone.2.2])
            · rw [AllocMap.insert_ne _ hpt] at h1
              rw [ite_eq_right hptc, ite_eq_left hpm] at h1
              exact Or.inl h1
          · exact Or.inr h2
        · rcases hdisjEC p with h1 | h2
          · simp only [allocMapUnion_none_iff] at h1
            rw [ite_eq_right hpm] at h1; exact Or.inl h1.1
          · exact Or.inr h2
    have hDisjRC_all : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
      rcases hDisjBAC p with h1 | h2
      · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.1
      · exact Or.inr h2
    have hDisjAC : ∀ p, cs.bufLive p = none ∨ A p = none := fun p => by
      rcases hDisjBAC p with h1 | h2
      · simp only [allocMapUnion_none_iff] at h1; exact Or.inr h1.2
      · exact Or.inl h2
    have hDisjOC : ∀ p, rawOuter p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hptc : p = tcSt
      · subst hptc
        rcases hdisjRC p with h1 | h2
        · by_cases hpt : p = tcRaw
          · subst hpt; exact Or.inl hTcNone.2.1
          · rw [AllocMap.insert_ne _ hpt] at h1
            rw [ite_eq_left rfl] at h1; exact Or.inl h1
        · exact Or.inr h2
      · rcases hdisjEC p with h1 | h2
        · simp only [allocMapUnion_none_iff] at h1
          rw [ite_eq_right hptc] at h1; exact Or.inl h1.2
        · exact Or.inr h2
    have hCsTcNone : cs.bufLive tcRaw = none := by
      rcases hdisjRC tcRaw with h1 | h2
      · rw [AllocMap.insert_self] at h1; cases h1
      · exact h2
    let A_out : AllocMap :=
      allocMapUnion rawBase (allocMapUnion (allocMapUnion cs.bufLive rawOuter) A)
    have hAtot1Eq : A_tot1 = A_out.insert tcRaw tcCap := by
      funext q; dsimp only [A_tot1, A_out]; rw [allocMapUnion_empty_right]
      by_cases hqt : q = tcRaw
      · subst hqt; simp [allocMapUnion, AllocMap.insert]
      · rw [AllocMap.insert_ne _ hqt]
        have hIns : allocMapUnion (rawEnv.insert tcRaw tcCap)
            (allocMapUnion A_ext1 cs.bufLive) q =
            allocMapUnion rawEnv (allocMapUnion A_ext1 cs.bufLive) q := by
          unfold allocMapUnion; rw [AllocMap.insert_ne _ hqt]
        rw [hIns]
        exact dg_allocMapUnion_reassoc (fun x => x ∈ mEnv0) rawBase A rawOuter cs.bufLive q
          (hDisjBE q) (hDisjEA q)
          (hDisjAC q) (hDisjOC q) tcSt
          (hFixDisjEnv tcSt (fun dyn ngP ngI m0 hm0 => by
            have h0 : ∃ R, (cell64 tcSt rt ⋆ R) m0 :=
              ⟨_, by unfold msTcFixedMem at hm0; dsimp only [sfV2AdMkCfg] at hm0; fperm hm0⟩
            obtain ⟨_, h0⟩ := h0
            exact sep_mem_of_left h0 (fun _ hc => dg_cell64_base hc)))
    have hOutTcNone : A_out tcRaw = none := by
      dsimp only [A_out]; simp [allocMapUnion, hTcNone.1, hTcNone.2.1, hTcNone.2.2, hCsTcNone]
    have hEraseEq : (A_out.insert tcRaw tcCap).erase tcRaw = A_out := by
      funext q; by_cases hq : q = tcRaw
      · subst hq; simp [AllocMap.erase, hOutTcNone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    have hBAEnvDom : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv0 → q ∈ mEnv1 := by
      intro q c hr hqm
      have hqt : q ≠ tcRaw := fun h => by
        subst h; simp [allocMapUnion, hTcNone.1, hTcNone.2.2] at hr
      have hqtc : q ≠ tcSt := fun h => by
        subst h
        exact hFixDisjEnv q (fun dyn ngP ngI m0 hm0 => by
          have h0 : ∃ R, (cell64 q rt ⋆ R) m0 :=
            ⟨_, by unfold msTcFixedMem at hm0; dsimp only [sfV2AdMkCfg] at hm0; fperm hm0⟩
          obtain ⟨_, h0⟩ := h0
          exact sep_mem_of_left h0 (fun _ hc => dg_cell64_base hc)) hqm
      have hIns : (rawEnv.insert tcRaw tcCap) q = some c := by
        rw [AllocMap.insert_ne _ hqt]; dsimp only [rawEnv]
        rw [ite_eq_right hqtc, ite_eq_left hqm]; exact hr
      rcases hRaw1 q c hIns with hfix | hmem
      · exact absurd hqm (hFixDisjEnv q hfix)
      · exact hmem
    have hRawEnvDom : ∀ q c, rawBase q = some c → q ∈ mEnv0 → q ∈ mEnv1 :=
      fun q c hr hqm => hBAEnvDom q c (by simp [allocMapUnion, hr]) hqm
    have hDisjBE' : ∀ p, rawBase p = none ∨ allocMapUnion cs.bufLive rawOuter p = none :=
      fun p => by
      rcases hDisjBE p with h1 | h2; · exact Or.inl h1
      rcases hDisjRC_all p with h1 | h3; · exact Or.inl h1
      exact Or.inr (by simp [allocMapUnion, h3, h2])
    have hDisjEA' : ∀ p, allocMapUnion cs.bufLive rawOuter p = none ∨ A p = none := fun p => by
      rcases hDisjEA p with h1 | h2
      · rcases hDisjAC p with h3 | h2
        · exact Or.inl (by simp [allocMapUnion, h3, h1])
        · exact Or.inr h2
      · exact Or.inr h2
    have hFrFree : LkExtFramed A_out
        (cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack) := by
      intro q c hqc mx hmx
      dsimp only [A_out] at hqc; unfold allocMapUnion at hqc
      cases hr : rawBase q with
      | some c1 =>
        rw [hr] at hqc; cases hqc
        by_cases hqm : q ∈ mEnv0
        · exact sep_mem_of_left (by fperm hmx : (Eq mEnv1 ⋆ _) mx)
            (fun _ heq => heq ▸ hRawEnvDom q c hr hqm)
        · have hA1 : A_ext1 q = some c := by
            dsimp only [A_ext1, rawNonEnv]; simp [allocMapUnion, hqm, hr]
          exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
      | none =>
        simp only [hr] at hqc
        cases hcb : cs.bufLive q with
        | some c1 =>
          simp only [hcb] at hqc; cases hqc
          exact sep_mem_of_left (by fperm hmx : (cs.mem tcSt ⋆ _) mx)
            (sfMemSafeCachesWf_extFramed hcsWf q c hcb)
        | none =>
          simp only [hcb] at hqc
          cases hO : rawOuter q with
          | some c1 =>
            simp only [hO] at hqc; cases hqc
            by_cases hqtc : q = tcSt
            · subst hqtc
              exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx)
                (fun _ hc => dg_cell64_base hc)
            · rcases hDisjEA q with hOn | hAn; · rw [hO] at hOn; cases hOn
              have hA1 : A_ext1 q = some c := by
                dsimp only [A_ext1, rawNonEnv, rawOuterNoTc]
                simp [allocMapUnion, hr, hAn, hqtc, hO]
              exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
          | none =>
            simp only [hO] at hqc
            by_cases hqm : q ∈ mEnv0
            · exact sep_mem_of_left (by fperm hmx : (Eq mEnv1 ⋆ _) mx)
                (fun _ heq => heq ▸ hBAEnvDom q c (by simp [allocMapUnion, hr, hqc]) hqm)
            · have hA1 : A_ext1 q = some c := by
                dsimp only [A_ext1, rawNonEnv]; simp [allocMapUnion, hqm, hr, hqc]
              exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
    rw [hAtot1Eq] at hm5Mrg
    refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self _ _ _)
      (hEraseEq.symm ▸ hFrFree) (by fperm hm5Mrg) fun m6 hm6 => ?_
    rw [hEraseEq] at hm6
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 := by
      have h1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 :=
        hle1.anti (heapReach_mono_root (R1 := rcSupp R_base) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      have h2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 :=
        hle2.anti (heapReach_mono_root (R1 := rcSupp R_base) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      exact (h1'.trans (h2'.anti (fun p hp => dg_heapReach_mono_on h1' hp))).trans
        (hle3.anti fun p hp => dg_heapReach_mono_on h2' (dg_heapReach_mono_on h1' hp))
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o' h3 => let ⟨o2, h2, e2⟩ := hsub3 p o' h3
        let ⟨o1, h1, e1⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e0⟩ := hsub1 p o1 h1
        ⟨o0, h0, e2.trans (e1.trans e0)⟩
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) :=
      plug_sub_mpzOnReach hB0 hle13 hsub13 fun p hp =>
        TwoZoneReach.root (by
          dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg]; rw [hRtotEq]
          unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
    have hleCS : LkHeapLeOn
        (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real H3 :=
      hle13.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_base] at hq ⊢; omega)
    have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp R_env1)) H_real H3 :=
      hle13.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_base, rcFull]; omega)
    have hLiveEnv : ∀ p, rcSupp R_env1 p → LkLiveObjAtH H_real p := fun p hp =>
      hLive p (by
        dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg]; rw [hRtotEq]
        unfold rcSupp at hp ⊢; dsimp only [R_base, rcFull] at hp ⊢; omega)
    have hcs3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd (fun p hp => hLive p (by
        unfold rcSupp at hp ⊢; dsimp only [msLocRc] at hp ⊢; omega)) hleCS hcsWf
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on hle13 (heapClosed_reach H_real _)
        (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_base]; unfold rcUnit; rw [ite_eq_left rfl]; omega))
        hng
    have hleH0 : LkHeapLeOn
        (HeapReach H0 (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_keep p)))
        H0 (lkHeapMaskTwoZone H3) := by
      intro p o hp ho
      rw [hHeq] at hp ho
      have hRealM : lkHeapMaskTwoZone H_real p = some o := by
        unfold lkHeapMaskTwoZone at ho ⊢
        cases hsp : H_sub p with
        | none => rw [hsp] at ho; cases ho
        | some o0 => rw [hsp] at ho; rw [hSub.1 p o0 hsp]; exact ho
      have hReachR : HeapReach H_real (rcSupp R_base) p :=
        heapReach_mono_root (R1 := rcSupp (fun q => R_env q + rcUnit 1#64 q + R_keep q))
          (fun q hq => by
            unfold rcSupp at hq ⊢; simp only [R_base, rcFull, R_env1] at hq ⊢; omega) p
          (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hp))
      exact lkHeapLeOn_mask hle13 p o hReachR hRealM
    have hmEnv3_1 : lkEnvLiveMemVerCov H3 R_env1 envP envVer lkenv mEnv1 :=
      lkEnvLiveMemVerCov_mono_on hnd hLiveEnv hleEnv hmEnv1.1
    have hmEnv3 : lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv1 :=
      dg_envLive_drop_unit1 hleH0 hAnonReach hmEnv3_1
    let R_out : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull R_env R_keep p
    have hRsuppEq : ∀ p, rcSupp R_out p ↔ rcSupp R_base p := fun p => by
      unfold rcSupp; dsimp only [R_out, R_base, rcFull, R_env1]; omega
    have hAlgOut : LkAlgHeapInvLe 0 H3 R_out := by
      rcases hAlg3 with ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, hrcA⟩, a8⟩
      refine ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, fun p o ho => ?_⟩,
        fun p hp => a8 p ((hRsuppEq p).mp hp)⟩
      have hp1 : p ≠ 1#64 := fun h => by subst h; exact absurd (a1 _ o ho).2 (by decide)
      have hReq : R_out p = R_base p := by
        dsimp only [R_out, R_base, rcFull, R_env1, rcUnit]; rw [ite_eq_right hp1]; omega
      rw [hReq]; exact hrcA p o ho
    have hBOut : LkHeapMpzBoundWfOnReach H3 (rcSupp R_out) :=
      ⟨hB3.1, fun p o a s d ls lc hp =>
        hB3.2 p o a s d ls lc (heapReach_mono_root (fun q hq => (hRsuppEq q).mp hq) p hp)⟩
    intro err herr
    have hErrEq : err = dyn.err := dg_cell32_det herr
      ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm⟩
    subst hErrEq
    have hlePin3 : LkHeapLeOn (HeapReach H_pin (rcSupp R_env)) H_pin H3 :=
      hmEnv1.2.2.trans ((hleEnv.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_env1]; omega)).anti fun _ hp =>
          dg_heapReach_mono_on hmEnv1.2.2 hp)
    exact hOut dyn.err H3 cs R_pin ngPfx ngIdx pfxNm mEnv1 m6 hleH0 hlePin3 hAlgOut hBOut hcs3 hng3
      hngIdx
      hmEnv3 hmEnv1.2.1.symm hBAEnvDom hDisjBE' hDisjEA' (by fperm hm6)

private theorem dg_propAndDec
    {rt pool envP envVer tcSt wctx expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {H : LkHeapMap}
    {mEnv mPack : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hmPack : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPack)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q)
        (fun q => if q = tcSt then none else rawOuter q)) (Eq mPack))
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      mEnv' = mEnv →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' →
      Q (prfOk, ()) m') :
    ∀ (okRet errIn : BitVec 32) (HX : LkHeapMap) (csX : SfTcCaches)
      (R_pinX : BitVec 64 → Nat) (ngPfxX ngIdxX : BitVec 64) (pfxNmX : LkName)
      (mEnvX mX : Mem 64),
      let R_tcX : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
      let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
      let A_extX : AllocMap := allocMapUnion csX.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone HX) →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H HX →
      LkAlgHeapInvLe 0 HX (rcAdd1 R_baseX expTy) →
      LkHeapMpzBoundWfOnReach HX (rcSupp (rcAdd1 R_baseX expTy)) →
      SfMemSafeCachesWf HX R_pinX csX →
      LiveNameIn HX ngPfxX pfxNmX → ngIdxX.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov HX R_env envP envVer lkenv mEnvX →
      mEnvX = mEnv →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ p, rawBase p = none ∨ A_extX p = none) →
      (∀ p, A_extX p = none ∨ A p = none) →
      (okRet ≠ 0#32 → errIn ≠ 15#32) →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_extX A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPack) mX →
      sfPropOomToWctx wctx errIn mX fun mY =>
        lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY := by
  have hFrAtotX : ∀ {HX : LkHeapMap} {csX : SfTcCaches} {R_pinX : BitVec 64 → Nat}
      {ngPfxX ngIdxX : BitVec 64} {mEnvX mPackX : Mem 64},
      SfMemSafeCachesWf HX R_pinX csX →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ q, q ∈ mPack → q ∈ mPackX) →
      (∀ p, rawBase p = none ∨ allocMapUnion csX.bufLive rawOuter p = none) →
      (∀ p, allocMapUnion csX.bufLive rawOuter p = none ∨ A p = none) →
      LkExtFramed (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A))
        (cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnvX ⋆ Eq mPackX) := by
    intro HX csX R_pinX ngPfxX ngIdxX mEnvX mPackX hCsX hDomE hDomP _ hDEAX q c hqc mx hmx
    unfold allocMapUnion at hqc
    cases hr : rawBase q with
    | some c1 =>
      rw [hr] at hqc; cases hqc
      by_cases hqm : q ∈ mEnv
      · exact sep_mem_of_left (by fperm hmx : (Eq mEnvX ⋆ _) mx)
          (fun _ hx => hx ▸ hDomE q c (by simp [allocMapUnion, hr]) hqm)
      · exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
          (fun _ hx => hx ▸ hDomP q (hFrPack q c (by simp [allocMapUnion, hqm, hr]) mPack rfl))
    | none =>
      rw [hr] at hqc; dsimp only at hqc
      cases hcb : csX.bufLive q with
      | some c1 =>
        rw [hcb] at hqc; cases hqc
        exact sep_mem_of_left (by fperm hmx : (csX.mem tcSt ⋆ _) mx)
          (sfMemSafeCachesWf_extFramed hCsX q c hcb)
      | none =>
        rw [hcb] at hqc
        cases hO : rawOuter q with
        | some c1 =>
          rw [hO] at hqc; cases hqc
          by_cases hqtc : q = tcSt
          · subst hqtc
            exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx)
              (fun _ hc => dg_cell64_base hc)
          · have hAn : A q = none := by
              rcases hDEAX q with h1 | h2
              · simp [allocMapUnion, hcb, hO] at h1
              · exact h2
            exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
              (fun _ hx => hx ▸ hDomP q (hFrPack q c (by
                simp [allocMapUnion, hr, hAn, hqtc, hO]) mPack rfl))
        | none =>
          rw [hO] at hqc
          by_cases hqm : q ∈ mEnv
          · exact sep_mem_of_left (by fperm hmx : (Eq mEnvX ⋆ _) mx)
              (fun _ hx => hx ▸ hDomE q c (by simp [allocMapUnion, hr, hqc]) hqm)
          · exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
              (fun _ hx => hx ▸ hDomP q (hFrPack q c (by
                simp [allocMapUnion, hqm, hr, hqc]) mPack rfl))
  intro okRet errIn HX csX R_pinX ngPfxX ngIdxX pfxNmX mEnvX mX
  dsimp only
  intro hleX hleEnvX hAlgX hBX hCsX hNgX hNgIdxX hmEnvX hEqEX hDomEX hDBEX hDEAX hokErr hmX
  have hRunDec : ∀ (werr0 : BitVec 32) (mPackW mY : Mem 64),
      (okRet ≠ 0#32 → werr0 = 0#32) →
      (∀ q, q ∈ mPack → q ∈ mPackW) →
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr0
        uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPackW →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPackW) mY →
      lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY := by
    intro werr0 mPackW mY hokw hDomPW hmPackW hmY
    let R_tcX : BitVec 64 → Nat := fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
    let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
    refine lkAlgLe_dec (hFrAtotX hCsX hDomEX hDomPW hDBEX hDEAX) hAlgX (by fperm hmY)
      fun _ H1 mZ hle1 hsub1 hAlg1 hmZ => ?_
    have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_baseX) :=
      plug_sub_mpzOnReach hBX hle1 hsub1 fun p hp =>
        TwoZoneReach.root (rcSupp_sub_add1 R_baseX expTy p hp)
    have hleEnv : LkHeapLeOn (HeapReach HX (rcSupp R_env)) HX H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_baseX, rcFull]; omega)
    have hLiveEnv : ∀ p, rcSupp R_env p → LkLiveObjAtH HX p := fun p hp =>
      hAlgX.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; unfold rcAdd1; dsimp only [R_baseX, rcFull]; omega)
    have hleCS : LkHeapLeOn
        (HeapReach HX (rcSupp (fun p => sfTcCachesMapRc csX p + R_pinX p))) HX H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_baseX, R_tcX] at hq ⊢; omega)
    have hcs1 : SfMemSafeCachesWf H1 R_pinX csX :=
      sfMemSafeCachesWf_mono_on hAlgX.2.1 (fun p hp => hAlgX.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; unfold rcAdd1; dsimp only [R_baseX, R_tcX] at hp ⊢; omega))
        hleCS hCsX
    have hng1 : LiveNameIn H1 ngPfxX pfxNmX :=
      liveNameIn_mono_on hle1 (heapClosed_reach HX _)
        (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_baseX, R_tcX]; unfold rcUnit
          rw [ite_eq_left rfl]; omega)) hNgX
    have hleTot : LkHeapLeOn
        (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) :=
      hleX.trans ((lkHeapLeOn_mask hle1).anti fun q hq =>
        heapReach_mask_iff.mp (heapReach_mono_root (R1 := rcSupp (fun p => R_env p + R_keep p))
          (fun r hr => by
            unfold rcSupp at hr ⊢; dsimp only at hr; dsimp only [R_baseX]; unfold rcFull; omega) q
          (dg_heapReach_mono_on hleX hq)))
    have hleEnvTot : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H1 :=
      hleEnvX.trans (hleEnv.anti fun _ hp => dg_heapReach_mono_on hleEnvX hp)
    have hmZOut := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW) (by fperm hmZ)
    exact hOut okRet werr0 H1 csX R_pinX ngPfxX ngIdxX pfxNmX mEnvX mZ
      hleTot hleEnvTot hAlg1 hB1 hcs1 hng1 hNgIdxX
      (lkEnvLiveMemVerCov_mono_on hAlgX.2.1 hLiveEnv hleEnv hmEnvX) hEqEX
      hDomEX hDBEX hDEAX hokw (by fperm hmZOut)
  dsimp only [sfPropOomToWctx]
  by_cases he15 : errIn = 15#32
  · rw [ite_eq_left he15]
    obtain ⟨mC, mPO, huPO, hdPO, hmC, hmPO⟩ := sep_iff.mp (by
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmPack; fperm hmPack :
      (cell (t := i32) (wctx + 64#64) 0#32 ⋆ _) mPack)
    have hmXUnp : (cell (t := i32) (wctx + 64#64) 0#32 ⋆
        (Eq mPO ⋆ LkTwoZoneExtInv rt HX LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnvX)) mX := by
      have h0 := sep_mono (P := Eq mPack)
        (fun _ hx => hx ▸ sep_iff.mpr ⟨mC, mPO, huPO, hdPO, hmC, rfl⟩) (by fperm hmX)
      fperm h0
    refine ⟨0#32, _, hmXUnp, fun mY hmY => ?_⟩
    obtain ⟨mPackW, mRY, huPW, hdPW, hmPackW0, hmRY⟩ := sep_iff.mp (by fperm hmY :
      ((cell (t := i32) (wctx + 64#64) 1#32 ⋆ Eq mPO) ⋆ _) mY)
    obtain ⟨mC1, mPO1, huC1, hdC1, hmC1, hEqPO⟩ := sep_iff.mp hmPackW0; subst hEqPO
    have hDomPW : ∀ q, q ∈ mPack → q ∈ mPackW := fun q hq => by
      rw [← huPO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hq
      rw [← huC1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      rcases hq with h1 | h2
      · exact Or.inl (dg_bytes_same_dom (by simp) hmC hmC1 q h1)
      · exact Or.inr h2
    have hmPackW : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 1#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPackW := by
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem
      have ht := sep_iff.mpr ⟨mC1, mPO, huC1, hdC1, hmC1, hmPO⟩; fperm ht
    have hmY' : (LkTwoZoneExtInv rt HX LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnvX ⋆ Eq mPackW) mY := by
      have ht := sep_iff.mpr ⟨mPackW, mRY, huPW, hdPW, rfl, hmRY⟩; fperm ht
    exact hRunDec 1#32 mPackW mY (fun h => absurd he15 (hokErr h)) hDomPW hmPackW hmY'
  · rw [ite_eq_right he15]
    exact hRunDec 0#32 mPack mX (fun _ => rfl) (fun _ h => h) hmPack hmX

private theorem dg_pass1_check_deq
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState)
    {tcCap : Nat} {rt pool envP envVer tcSt tcRaw wctx proofE expTy : BitVec 64}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches} {ngPfx : BitVec 64}
    {H H_sub0 : LkHeapMap} {proofExpr expE : LkExpr}
    {mEnv mPack m3 : Mem 64} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (htc0 : tcRaw ≠ 0#64) (h120le : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBO : ∀ p, rawBase p = none ∨ rawOuter p = none)
    (hDisjOA : ∀ p, rawOuter p = none ∨ A p = none)
    (hTcParts : rawBase tcRaw = none ∧ rawOuter tcRaw = none ∧ A tcRaw = none)
    (hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem (sfV2AdMkCfg 0 rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv
          (fun p => R_env p + rcUnit 1#64 p) htc8 hrt0 henv0 (Or.inl rfl) hRecAr)
          dyn ngP ngI m0 → q ∈ m0) → q ∉ mEnv)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q)
        (fun q => if q = tcSt then none else rawOuter q)) (Eq mPack))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hExp : LiveExprIn H expTy expE)
    (hSub0 : let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
      let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
      let dyn0 : SfTcDyn :=
        { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
          maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
          d1 := 0#64, d2 := 0#64, dn := 0#64 }
      LkHeapStrictSub H_sub0 H (rcSupp (fun p =>
        (msLocRc dyn0 tcCs R_pin ngPfx p + 0) + rcFull R_env1 R_p1 p)))
    (hInv0 : let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
      let cfg1 := dg_mkCfg1 rt pool envP envVer tcSt tcRaw lkenv R_env H mEnv htc8 hrt0 henv0 hRecAr
      let rawOuterNoTc : AllocMap := fun q => if q = tcSt then none else rawOuter q
      let rawEnv : AllocMap := fun q =>
        if q = tcSt then rawOuter tcSt else if q ∈ mEnv then (allocMapUnion rawBase A) q else none
      let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
      let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
      let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
      SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
        (lkHeapMaskTwoZone H_sub0) R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120))
        0 128 m3)
    (hPropAndDec : ∀ (okRet errIn : BitVec 32) (HX : LkHeapMap) (csX : SfTcCaches)
        (R_pinX : BitVec 64 → Nat) (ngPfxX ngIdxX : BitVec 64) (pfxNmX : LkName)
        (mEnvX mX : Mem 64),
      let R_tcX : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
      let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
      let A_extX : AllocMap := allocMapUnion csX.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone HX) →
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H HX →
      LkAlgHeapInvLe 0 HX (rcAdd1 R_baseX expTy) →
      LkHeapMpzBoundWfOnReach HX (rcSupp (rcAdd1 R_baseX expTy)) →
      SfMemSafeCachesWf HX R_pinX csX →
      LiveNameIn HX ngPfxX pfxNmX → ngIdxX.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov HX R_env envP envVer lkenv mEnvX →
      mEnvX = mEnv →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ p, rawBase p = none ∨ A_extX p = none) →
      (∀ p, A_extX p = none ∨ A p = none) →
      (okRet ≠ 0#32 → errIn ≠ 15#32) →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_extX A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPack) mX →
      sfPropOomToWctx wctx errIn mX fun mY =>
        lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY) :
    lkCps (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" t3 t1)
      (tcRaw, proofE, 1#64, ()) (fun (infTy, ()) m4 =>
      ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m4 ∧
        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
          let kFail (m5b : Mem 64) : Prop :=
            lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m7 =>
              sfPropOomToWctx wctx chkErr m7 fun m8 =>
                lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m5b
          if infTy ≠ 0#64 then
            lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m5b => kFail m5b) m4
          else kFail m4
        else lkCps (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" t3 [i32])
          (tcRaw, infTy, expTy, ())
          (fun (deq, ()) m5 =>
            ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
              (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m5 ∧
              lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m6 =>
              lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m7 =>
              lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m8 =>
                if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                  sfPropOomToWctx wctx deqErr m8 fun m9 =>
                    lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m10 => Q (0#32, ()) m10) m9
                else lkCps lkDecExtCoreSpec (rt, expTy, ())
                  (fun _ m10 => Q (1#32, ()) m10) m8) m7) m6) m5) m4) m3 := by
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
  let cfg1 := dg_mkCfg1 rt pool envP envVer tcSt tcRaw lkenv R_env H mEnv htc8 hrt0 henv0 hRecAr
  let rawOuterNoTc : AllocMap := fun q => if q = tcSt then none else rawOuter q
  let rawEnv : AllocMap := fun q =>
    if q = tcSt then rawOuter tcSt else if q ∈ mEnv then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
  let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
  let dyn0 : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
      maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
      d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let R_tot1 : BitVec 64 → Nat :=
    fun p => (msLocRc dyn0 tcCs R_pin ngPfx p + 0) + rcFull R_env1 R_p1 p
  have hPlain7 := sfMpzBoundLe_budgetApi_7entries_Γ1b_rawExt api ro cfg1
    (rawEnv.insert tcRaw tcCap) extInv1 (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack)
    (Ψ := sfBotCodeSpec) (Ψ1b := sfBotCodeSpec) (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ _ _ h => h) (fun h => absurd rfl h) hB
  have hSubTot : ∀ {S : BitVec 64 → Prop}, (∀ q, S q → rcSupp R_tot1 q) →
      ∀ q, HeapReach H S q → HeapReach H (rcSupp R_tot1) q :=
    fun hS q hq => heapReach_mono_root hS q hq
  have hR_envKeep_to_tot1 : ∀ q, rcSupp (fun p => R_env p + R_keep p) q → rcSupp R_tot1 q := by
    intro q hq; unfold rcSupp at hq ⊢; dsimp only at hq
    simp only [R_tot1, R_p1, R_env1, rcFull, rcAdd1]; omega
  have hR_envKeep_to_p1 : ∀ q, rcSupp (fun p => R_env p + R_keep p) q →
      rcSupp (rcFull R_env1 R_p1) q := by
    intro q hq; unfold rcSupp at hq ⊢; dsimp only at hq
    simp only [R_p1, R_env1, rcFull, rcAdd1]; omega
  have hPrfSub : LiveExprIn (lkHeapMaskTwoZone H_sub0) proofE proofExpr :=
    liveExprIn_mask_iff.mpr (dg_liveExprIn_of_strictSub hSub0
      (hSubTot hR_envKeep_to_tot1 _ hRPrf) hPrf)
  have hRPrfSub : RcReachMs R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) proofE :=
    heapReach_mask_iff.mpr (dg_heapReach_to_strictSub hSub0
      (hSubTot (S := rcSupp (rcFull R_env1 R_p1)) fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot1]; omega)
      (heapReach_mono_root hR_envKeep_to_p1 _ hRPrf))
  have hExpSub : LiveExprIn (lkHeapMaskTwoZone H_sub0) expTy expE :=
    liveExprIn_mask_iff.mpr (dg_liveExprIn_of_strictSub hSub0
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_tot1, R_p1]; unfold rcFull rcAdd1
        rw [ite_eq_left rfl]; omega)) hExp)
  have hRExpSub : RcReachMs R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) expTy :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_p1]; unfold rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
  have hLpNil : LiveLpsIn (lkHeapMaskTwoZone H_sub0) 1#64 [] := rfl
  have hRLpNil : HeapReach (lkHeapMaskTwoZone H_sub0) (rcSupp R_env1) 1#64 :=
    TwoZoneReach.root (by unfold rcSupp; dsimp only [R_env1, rcUnit]; rw [ite_eq_left rfl]; omega)
  have hMsToH : ∀ {H_mid H_fin : LkHeapMap} {R_mid : BitVec 64 → Nat},
      MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_mid →
      (∀ q, R_keep q ≤ R_mid q) →
      LkHeapLeOn (HeapReach H_mid (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_mid p)))
        H_mid (lkHeapMaskTwoZone H_fin) →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_fin) := by
    intro H_mid H_fin R_mid hms hRle hleFin p o hp ho
    have hpH : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) p := heapReach_mask_iff.mp hp
    have hR0 : HeapReach H (rcSupp R_tot1) p := hSubTot hR_envKeep_to_tot1 p hpH
    have hMaskP : lkHeapMaskTwoZone H_sub0 p = some o := by
      unfold lkHeapMaskTwoZone at ho ⊢
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 => rw [hHp] at ho; rw [hSub0.2.2.2 p o0 hR0 hHp]; exact ho
    have hReachMask : HeapReach (lkHeapMaskTwoZone H_sub0) (rcSupp (rcFull R_env1 R_p1)) p :=
      heapReach_mask_iff.mpr (dg_heapReach_to_strictSub hSub0
        (hSubTot (S := rcSupp (rcFull R_env1 R_p1)) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot1]; omega)
        (heapReach_mono_root hR_envKeep_to_p1 p hpH))
    obtain ⟨o1, ho1, hp1, ht1, hot1, hcs1⟩ := hms p o hReachMask hMaskP
    have hReachMid : HeapReach H_mid (rcSupp (fun q => R_env q + rcUnit 1#64 q + R_mid q)) p :=
      dg_heapReach_mono_on (fun q oq hq hoq => hms q oq
        (heapReach_mono_root (R1 := rcSupp (fun x => R_env x + rcUnit 1#64 x + R_keep x))
          (fun x hx => by
            unfold rcSupp at hx ⊢; dsimp only at hx
            simp only [R_env1, R_p1, rcFull, rcAdd1]; omega) q hq) hoq)
        (heapReach_mask_iff.mpr (dg_heapReach_to_strictSub hSub0
          (hSubTot (S := rcSupp (fun x => R_env x + rcUnit 1#64 x + R_keep x)) fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only at hq
            simp only [R_tot1, R_env1, R_p1, rcFull, rcAdd1]; omega)
          (heapReach_mono_root (R1 := rcSupp (fun x => R_env x + R_keep x))
            (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) p hpH)))
      |> heapReach_mono_root (R1 := rcSupp (fun q => R_env q + rcUnit 1#64 q + R_keep q))
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; have := hRle q; omega) p
    obtain ⟨o2, ho2, hp2, ht2, hot2, hcs2⟩ := hleFin p o1 hReachMid ho1
    exact ⟨o2, ho2, hp2.trans hp1, ht2.trans ht1, hot2.trans hot1, hcs2.trans hcs1⟩
  have hMsTrans : ∀ {H_a H_b H_c : LkHeapMap} {R_b : BitVec 64 → Nat},
      MsStep R_env1 R_p1 H_a H_b → MsStep R_env1 R_b H_b H_c →
      (∀ q, R_p1 q ≤ R_b q) → MsStep R_env1 R_p1 H_a H_c := fun h1 h2 hle =>
    h1.trans (h2.anti fun q hq =>
      heapReach_mono_root (R1 := rcSupp (rcFull R_env1 R_p1))
        (fun x hx => by unfold rcSupp at hx ⊢; unfold rcFull at hx ⊢; have := hle x; omega) q
        (dg_heapReach_mono_on h1 hq))
  have hAnonR0 : (∃ ci, lkenv.find? .anonymous = some ci) →
      HeapReach (lkHeapMaskTwoZone H_sub0) (rcSupp R_env) 1#64 := by
    rintro ⟨ci, hfind⟩
    rcases hmEnv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hOcc, hCompl, _⟩
    obtain ⟨ent, hent, hst, hnm, _, _⟩ := hCompl .anonymous ci hfind
    have hEq1 : ent.name = 1#64 := hnm
    have hR := (hOcc ent hent hst).1; rw [hEq1] at hR
    exact heapReach_mask_iff.mpr (dg_heapReach_to_strictSub hSub0
      (hSubTot (S := rcSupp R_env) fun q hq => by
        unfold rcSupp at hq ⊢; simp only [R_tot1, R_env1, R_p1, rcFull, rcAdd1]; omega) hR)
  have hAnonStep : ∀ {H_f : LkHeapMap},
      MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_f →
      (∃ ci, lkenv.find? .anonymous = some ci) → HeapReach H_f (rcSupp R_env) 1#64 :=
    fun hms hci => dg_heapReach_mono_on
      (hms.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; simp only [R_env1, R_p1, rcFull, rcAdd1]; omega))
      (hAnonR0 hci)
  have hFreeM : Env.QuotProofs.SpecMono c0MheapFreeSpec :=
    UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2
  refine hPlain7.1 (Nat.le_refl _) hInv0 hPrfSub hRPrfSub hLpNil hRLpNil
    fun infTy H1 m4 hms01 hInv1 hInfLive => ?_
  have hChkErrCell : ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m4 := by
    rcases hInv1 with ⟨_, ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm4⟩, _⟩
    exact ⟨dyn1.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm4; fperm hm4⟩
  obtain ⟨chkErr, Rc5, hmChkErr⟩ := hChkErrCell
  refine ⟨chkErr, Rc5, hmChkErr, ?_⟩
  by_cases hcf : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hcf]
    let kFail (H_f : LkHeapMap) (m_f : Mem 64)
        (hms_f : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_f)
        (hInv_f : SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
          H_f R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120)) 0 128 m_f)
        (hErrF : ∃ Rc, (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc) m_f) :
        lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m6 =>
          lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m7 =>
            sfPropOomToWctx wctx chkErr m7 fun m8 =>
              lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m_f :=
      lkCps_mono lkTcDestroyExtCoreSpec_mono
        (dg_destroyFree_p1 htc0 h120le hfitTc htc8 hrt0 henv0 hRecAr
          hDisjBO hDisjOA hTcParts hFixDisjEnv hFrPack (hAnonStep hms_f) hInv_f
          fun errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle' hlePin' hAlg' hB' hCs' hNg'
              hNgIdx' hmEnv' hEqE' hDomE' hDBE' hDEA' hm' => by
            have hReq' : (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                  rcUnit ngPfx' p) p + rcFull R_env R_p1 p) =
                rcAdd1 (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                  rcUnit ngPfx' p) p + rcFull R_env R_keep p) expTy := by
              funext p; simp only [R_p1, rcFull, rcAdd1]; omega
            rw [hReq'] at hAlg' hB'
            exact hPropAndDec 0#32 errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hms_f (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle') hlePin'
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hEqE' hDomE' hDBE' hDEA'
              (fun h => absurd rfl h) hm')
        fun () m6 h6 => lkCps_mono hFreeM h6 fun () m7 h7 => h7 chkErr hErrF
    by_cases hinf0 : infTy ≠ 0#64
    · rw [ite_eq_left hinf0]; rw [ite_eq_right hinf0] at hInv1
      refine dg_dec_in_cleanEx (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack) hInv1
        fun _ H1b m4b hms1b hErrP hInv1b =>
          kFail H1b m4b (hMsTrans hms01 hms1b (fun _ => Nat.le_refl _)) hInv1b
            (hErrP chkErr ⟨Rc5, hmChkErr⟩)
    · rw [ite_eq_right hinf0]
      have hinfEq0 : infTy = 0#64 := Classical.not_not.mp hinf0
      rw [ite_eq_left hinfEq0] at hInv1
      exact kFail H1 m4 hms01 hInv1 ⟨Rc5, hmChkErr⟩
  · rw [ite_eq_right hcf]
    have hinfNe0 : infTy ≠ 0#64 := fun h => hcf (Or.inl h)
    rw [ite_eq_right hinfNe0] at hInv1
    obtain ⟨infE, hInfE⟩ := hInfLive hinfNe0
    have hRInf1 : RcReachMs R_env1 (rcAdd1 R_p1 infTy) H1 infTy :=
      TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
    have hExp1 : LiveExprIn H1 expTy expE :=
      liveExprIn_mono_on hms01 (heapClosed_reach _ _) hRExpSub hExpSub
    have hRExp1 : RcReachMs R_env1 (rcAdd1 R_p1 infTy) H1 expTy :=
      TwoZoneReach.root (by
        unfold rcSupp rcFull rcAdd1; dsimp only [R_p1]; unfold rcAdd1; simp; omega)
    refine hPlain7.2.2.2.1 (Nat.le_refl _) hInv1 hInfE hRInf1 hExp1 hRExp1
      fun deq H2 m5 hms12 hInv2 => ?_
    have hDeqErrCell : ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m5 := by
      rcases hInv2 with ⟨_, ⟨_, _, _, _, dyn2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩, _⟩
      exact ⟨dyn2.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm5; fperm hm5⟩
    obtain ⟨deqErr, Rd6, hmDeqErr⟩ := hDeqErrCell
    refine ⟨deqErr, Rd6, hmDeqErr, ?_⟩
    refine dg_dec_in_cleanEx (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack) hInv2
      fun _ H2b m6 hms2b hErrP hInv2b => ?_
    have hMs02 : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H2 :=
      hMsTrans hms01 hms12 (fun q => Nat.le_add_right _ _)
    have hMs02b : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H2b :=
      hMsTrans hMs02 hms2b (fun _ => Nat.le_refl _)
    refine lkCps_mono lkTcDestroyExtCoreSpec_mono
      (dg_destroyFree_p1
        (K := fun errOut m8 =>
          if deq ≠ 1#32 ∨ errOut ≠ 0#32 then
            sfPropOomToWctx wctx errOut m8 fun m4 =>
              lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m5 => Q (0#32, ()) m5) m4
          else lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m10 => Q (1#32, ()) m10) m8)
        htc0 h120le hfitTc htc8 hrt0 henv0 hRecAr hDisjBO hDisjOA hTcParts
        hFixDisjEnv hFrPack (hAnonStep hMs02b) hInv2b
        fun errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle' hlePin' hAlg' hB' hCs' hNg'
            hNgIdx' hmEnv' hEqE' hDomE' hDBE' hDEA' hm' => by
          have hReq' : (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                rcUnit ngPfx' p) p + rcFull R_env R_p1 p) =
              rcAdd1 (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                rcUnit ngPfx' p) p + rcFull R_env R_keep p) expTy := by
            funext p; simp only [R_p1, rcFull, rcAdd1]; omega
          rw [hReq'] at hAlg' hB'
          by_cases hdf : deq ≠ 1#32 ∨ errOut ≠ 0#32
          · rw [ite_eq_left hdf]
            exact hPropAndDec 0#32 errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hMs02b (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle') hlePin'
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hEqE' hDomE' hDBE' hDEA'
              (fun h => absurd rfl h) hm'
          · rw [ite_eq_right hdf]
            have h := hPropAndDec 1#32 0#32 H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hMs02b (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle') hlePin'
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hEqE' hDomE' hDBE' hDEA'
              (fun _ => by decide) hm'
            dsimp only [sfPropOomToWctx] at h; rw [ite_eq_right (by decide)] at h; exact h)
      fun () m7 h7 => lkCps_mono hFreeM h7 fun () m8 h8 => h8 deqErr (hErrP deqErr ⟨Rd6, hmDeqErr⟩)

private theorem dg_verify_raw_disj
    {tcSt tcRaw : BitVec 64} {tcCap : Nat} {mEnv : Mem 64}
    {rawBase A rawOuter bufLive : AllocMap}
    (hTcParts : rawBase tcRaw = none ∧ bufLive tcRaw = none ∧
      rawOuter tcRaw = none ∧ A tcRaw = none)
    (hDisjBO : ∀ p, rawBase p = none ∨ rawOuter p = none)
    (hDisjOA : ∀ p, rawOuter p = none ∨ A p = none)
    (hDisjBC2 : ∀ p, rawBase p = none ∨ bufLive p = none)
    (hDisjAC2 : ∀ p, bufLive p = none ∨ A p = none)
    (hDisjOC2 : ∀ p, rawOuter p = none ∨ bufLive p = none) :
    let rawEnv : AllocMap := fun p =>
      if p = tcSt then rawOuter tcSt
      else if p ∈ mEnv then allocMapUnion rawBase A p else none
    let rawNonEnv : AllocMap := fun p =>
      if p ∈ mEnv then none else allocMapUnion rawBase A p
    let rawOuterNoTc : AllocMap := fun p => if p = tcSt then none else rawOuter p
    let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
    (∀ p, rawEnv.insert tcRaw tcCap p = none ∨ A_ext1 p = none) ∧
    (∀ p, rawEnv.insert tcRaw tcCap p = none ∨ bufLive p = none) ∧
    (∀ p, A_ext1 p = none ∨ bufLive p = none) := by
  intro rawEnv rawNonEnv rawOuterNoTc A_ext1
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · by_cases hpt : p = tcRaw
    · subst hpt; exact Or.inr (by
        dsimp only [A_ext1, rawNonEnv, rawOuterNoTc]
        simp [allocMapUnion, hTcParts.1, hTcParts.2.2.1, hTcParts.2.2.2])
    · rw [AllocMap.insert_ne _ hpt]; dsimp only [rawEnv, A_ext1, rawNonEnv, rawOuterNoTc]
      by_cases hptc : p = tcSt
      · subst hptc; simp only [↓reduceIte]
        cases hO : rawOuter p with
        | none => exact Or.inl rfl
        | some _ =>
          rcases hDisjBO p with hBn | hOn
          · rcases hDisjOA p with hOn2 | hAn
            · rw [hO] at hOn2; cases hOn2
            · exact Or.inr (by simp [allocMapUnion, hBn, hAn])
          · rw [hO] at hOn; cases hOn
      · simp only [hptc, ↓reduceIte]
        by_cases hpm : p ∈ mEnv
        · simp only [allocMapUnion, ite_eq_left hpm]
          cases hr : rawBase p with
          | some _ =>
            rcases hDisjBO p with h1 | h2
            · rw [hr] at h1; cases h1
            · exact Or.inr (by simp [h2])
          | none =>
            cases hA : A p with
            | some _ =>
              rcases hDisjOA p with h1 | h2
              · exact Or.inr (by simp [h1])
              · rw [hA] at h2; cases h2
            | none => exact Or.inl (by simp)
        · exact Or.inl (by simp only [ite_eq_right hpm])
  · by_cases hpt : p = tcRaw
    · subst hpt; exact Or.inr hTcParts.2.1
    · rw [AllocMap.insert_ne _ hpt]; dsimp only [rawEnv]
      by_cases hptc : p = tcSt
      · subst hptc; rw [ite_eq_left rfl]; exact hDisjOC2 p
      · rw [ite_eq_right hptc]
        by_cases hpm : p ∈ mEnv
        · rw [ite_eq_left hpm]
          rcases hDisjBC2 p with h1 | h2
          · rcases hDisjAC2 p with h3 | h4
            · exact Or.inr h3
            · exact Or.inl (by simp [allocMapUnion, h1, h4])
          · exact Or.inr h2
        · rw [ite_eq_right hpm]; exact Or.inl rfl
  · dsimp only [A_ext1, rawNonEnv, rawOuterNoTc]
    rcases hDisjOC2 p with hO | hC
    · by_cases hpm : p ∈ mEnv
      · exact Or.inl (by simp [allocMapUnion, ite_eq_left hpm, hO])
      · rcases hDisjBC2 p with h1 | h2
        · rcases hDisjAC2 p with h3 | h4
          · exact Or.inr h3
          · exact Or.inl (by simp [allocMapUnion, h1, h4, hO])
        · exact Or.inr h2
    · exact Or.inr hC

public section

/-- **Real-Driver Pass-1 MR 128 Proof Gate (`v2Drv_verifyExpTy_mr128`):**
identical to `v2Kissat_verifyExpTy_mr128` EXCEPT allowing `q = tcSt` (`= blk`) inside `rawOuter`
(routing `q = tcSt` directly into `RawBaseFramedIn cfg1` via `cell64 tcSt rt`!). -/
theorem v2Drv_verifyExpTy_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState)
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
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : ∀ q c, rawOuter q = some c → q = tcSt ∨ ∀ mx, F_outer mx → q ∈ mx)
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
      LkHeapLeOn (HeapReach H (rcSupp R_env)) H H' →
      LkAlgHeapInvLe 0 H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      mEnv' = mEnv →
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
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check" t3 t1)
      (semL2 (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq" t3 [i32]) lkDecExtCoreSpec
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
  refine plug_constProofFastpath_envCov hrt0 hAlg hMpzR
    (fun q hq => by dsimp only [rcSupp, R_base0, rcAdd1, rcFull] at hq ⊢; omega)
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
    | none => cases hc : tcCs.bufLive q <;> simp
  have hFrExtRest : ∀ q c, extRest q = some c → q = tcSt ∨
      ∀ mx, (Eq mEnv ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 0#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest)) mx → q ∈ mx := by
    intro q c hq; dsimp only [extRest] at hq; unfold allocMapUnion at hq
    cases hr : rawBase q with
    | some cr =>
      right; intro mx hmx
      obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
        ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) ⋆ F_outer) mx)
      exact dg_mem_union_l hu (hFrRest q cr (by unfold allocMapUnion; rw [hr]) m1 h1)
    | none =>
      rw [hr] at hq
      cases ho : rawOuter q with
      | some co =>
        rcases hFrOuter q co ho with rfl | hF
        · exact Or.inl rfl
        · right; intro mx hmx
          obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx : (F_outer ⋆ _) mx)
          exact dg_mem_union_l hu (hF m1 h1)
      | none =>
        rw [ho] at hq; right; intro mx hmx
        obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp (by fperm hmx :
          ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) ⋆ F_outer) mx)
        exact dg_mem_union_l hu (hFrRest q c (by unfold allocMapUnion; rw [hr, hq]) m1 h1)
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
        exact dg_mem_union_l huC (sfMemSafeCachesWf_extFramed (st := tcSt) hCsWf q cc hc mC hC)
      | none =>
        rw [hc] at hq
        rcases hFrExtRest q c hq with rfl | hR
        · exact sep_mem_of_left (by fperm hmx : (cell64 q rt ⋆ _) mx) (fun _ h0 =>
            dg_cell64_base h0)
        · obtain ⟨mR, _, huR, _, hR0, _⟩ := sep_iff.mp (by fperm hmx :
            ((Eq mEnv ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
              fuel0 0#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest)) ⋆ _) mx)
          exact dg_mem_union_l huR (hR mR hR0)
    refine lkAlgLe_dec hFrAll hAlg (by fperm hm1) fun _ H2 m2 hle2 hsub2 hSt2 hm2 => ?_
    have hB2 := plug_sub_mpzOnReach hMpzR hle2 hsub2 fun p hp =>
      TwoZoneReach.root (rcSupp_sub_add1 R_base0 expTy p hp)
    have hleK : LkHeapLeOn (HeapReach H (rcSupp (fun p => R_env p + R_keep p))) H H2 :=
      hle2.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hCs2 := sfMemSafeCachesWf_mono_on hAlg.2.1
      (fun q hq => hAlg.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcAdd1] at hq ⊢; omega))
      (hle2.anti (heapReach_mono_root fun q hq => by simp only [rcSupp] at hq ⊢; omega)) hCsWf
    have hNg2 := liveNameIn_mono_on hle2 (heapClosed_reach H _)
      (TwoZoneReach.root (by simp only [rcSupp, rcUnit]; simp; omega)) hNg
    have hmEnv2 := lkEnvLiveMemVerCov_mono_on hAlg.2.1
      (fun q hq => hAlg.2.2.2.2.2.2.2 q (by simp only [rcSupp, rcAdd1, rcFull] at hq ⊢; omega))
      (hle2.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega))
      hmEnv
    exact hOut 1#32 0#32 mvEnv mvEnvVer H2 tcCs R_pin ngPfx ngIdx pfxNm mEnv m2
      ((lkHeapLeOn_mask hleK).anti fun _ h => heapReach_mask_iff.mp h)
      (hle2.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega))
      hSt2 hB2 hCs2 hNg2 hNgIdx hmEnv2 rfl (fun _ _ _ hq => hq) hDisjBE hDisjEA (fun _ => rfl)
      (by fperm hm2)
  rw [ite_eq_right hfp]
  have hBagSync : rcAdd1 (fun p => R_tc0 p + rcFull R_env R_keep p) expTy =
      (fun p => R_tc0 p + rcFull R_env (rcAdd1 R_keep expTy) p) := by
    funext p; simp only [rcAdd1, rcFull]; omega
  refine v2Drv_sync_mvTc_mr128 (R_keep := rcAdd1 R_keep expTy) (extRest := extRest)
    htc0 hFrExtRest (by dsimp only; rw [← hBagSync]; exact hAlg)
    (by dsimp only; rw [← hBagSync]; exact hMpzR) hmEnv hCsWf hNg
    (by rw [← hAtotRe]; fperm hm1)
    fun H2 cs2 R_pin2 ngPfx2 pfxNm2 m2 hle12 hBuf2 hA2 hB2 hCs2 hNg2 hmEnv2 hm2 => ?_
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
  -- Pack `mPack`, allocate `tcRaw` (120 bytes), init `lk_tc_init`, and run `dg_pass1_check_deq`!
  let A_tot2 := allocMapUnion rawBase (allocMapUnion (allocMapUnion cs2.bufLive rawOuter) A)
  obtain ⟨mPack, mRest0, huP0, hdP0, hmPack, hmRest0⟩ := sep_iff.mp (by fperm hm2 :
    ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) ⋆
     (LkTwoZoneExtInv rt H2 LkPersistMap.empty A_tot2 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx2 ngIdx ⋆ cs2.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv)) m2)
  have hmPacked0 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty A_tot2 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx2 ngIdx ⋆ cs2.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mPack) m2 := by
    have ht := sep_iff.mpr ⟨mPack, mRest0, huP0, hdP0, rfl, hmRest0⟩; fperm ht
  let rawOuterNoTc : AllocMap := fun q => if q = tcSt then none else rawOuter q
  let rawEnv : AllocMap := fun q =>
    if q = tcSt then rawOuter tcSt else if q ∈ mEnv then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuterNoTc
  have hFrPack : LkExtFramed A_ext1 (Eq mPack) := by
    intro q c hqc mx hmx; subst hmx
    dsimp only [A_ext1] at hqc; unfold allocMapUnion at hqc
    cases hne : rawNonEnv q with
    | some c1 =>
      rw [hne] at hqc; cases hqc; dsimp only [rawNonEnv] at hne
      by_cases hqm : q ∈ mEnv
      · rw [ite_eq_left hqm] at hne; cases hne
      · rw [ite_eq_right hqm] at hne
        obtain ⟨mW, mO, huW, _, hmW, _⟩ := sep_iff.mp (by fperm hmPack :
          ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ F_rest) ⋆ F_outer) mPack)
        have hdEW : mEnv.inter mW = ∅ := by
          obtain ⟨mE, _, huE, _, hE, _⟩ := sep_iff.mp (by fperm hmRest0 : (Eq mEnv ⋆ _) mRest0)
          subst hE; apply Std.ExtHashMap.ext_getElem?; intro x
          simp only [Std.ExtHashMap.getElem?_empty]
          cases hix : (mEnv.inter mW)[x]? with
          | none => rfl
          | some _ =>
            have hxM : x ∈ mEnv.inter mW :=
              Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hix]; rfl)
            simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hxM
            have hxP : x ∈ mPack.inter mRest0 := by
              simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
              exact ⟨dg_mem_union_l huW hxM.2, dg_mem_union_l huE hxM.1⟩
            rw [hdP0] at hxP; exact absurd hxP (by simp)
        have hU : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
            fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mEnv.union mW) := by
          have ht := sep_iff.mpr ⟨mEnv, mW, rfl, hdEW, rfl, hmW⟩; fperm ht
        have hqU := hFrRest q c hne _ hU
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hqU
        rcases hqU with h1 | h2
        · exact absurd h1 hqm
        · exact dg_mem_union_l huW h2
    | none =>
      rw [hne] at hqc; dsimp only [rawOuterNoTc] at hqc
      by_cases hqtc : q = tcSt
      · rw [ite_eq_left hqtc] at hqc; cases hqc
      · rw [ite_eq_right hqtc] at hqc
        rcases hFrOuter q c hqc with hEq | hF
        · exact absurd hEq hqtc
        · exact sep_mem_of_left (by fperm hmPack : (F_outer ⋆ _) mPack) hF
  have hPropAndDec := dg_propAndDec (expTy := expTy) (H := H2) hmPack hFrPack
    (fun prfOk werr' H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle23 hleEnv23 hA' hB' hCs' hNg'
      hNgI' hmEnv' hEqE' hDom' hDBE' hDEA' hPw hm' =>
      have hleMask12 : LkHeapLeOn
          (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
          (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H2) :=
        (lkHeapLeOn_mask (hle12.anti (heapReach_mono_root hSubK))).anti
          fun _ h => heapReach_mask_iff.mp h
      have hleEnv12 : LkHeapLeOn (HeapReach H (rcSupp R_env)) H H2 :=
        hle12.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
      hOut prfOk werr' envP (lkTcEnvVerTag envP envVer) H' cs' R_pin' ngPfx' ngIdx' pfxNm'
        mEnv' m' (plug_heapLeOn_trans hleMask12 hle23)
        (hleEnv12.trans (hleEnv23.anti fun _ hp => dg_heapReach_mono_on hleEnv12 hp))
        hA' hB' hCs' hNg' hNgI' hmEnv' hEqE' hDom' hDBE' hDEA' hPw hm')
  have henv0 : envP ≠ 0#64 := hmEnv2.1.1
  dsimp only [lkCps]
  refine lkTwoZoneExt_malloc_buf (by fperm hmPacked0) fun tcRaw m3 hres => ?_
  rcases hres with ⟨rfl, hm3⟩ |
    ⟨tcCap, htcRaw0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hPropAndDec 0#32 15#32 H2 cs2 R_pin2 ngPfx2 ngIdx pfxNm2 mEnv m3
      (LkHeapLeOn.refl _ _) (LkHeapLeOn.refl _ _) hA2 hB2 hCs2 hNg2 hNgIdx hmEnv2 rfl
        (fun _ _ _ h => h)
      (hBuf2 ▸ hDisjBE) (hBuf2 ▸ hDisjEA) (fun h => absurd rfl h) (by fperm hm3)
  dsimp only; rw [ite_eq_right htcRaw0]
  have h120 : (120#64 : BitVec 64).toNat = 120 := rfl; rw [h120] at h120le
  have htc8 := dg_tc8Ne h120le hfitTc
  have hsp := dg_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
    (by omega) (by omega) (by fperm hm3 : (region tcRaw tcCap ⋆ _) m3)
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨pool, _, by fperm hsp, fun m4 hm4 => ?_⟩
  rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm4
  have hTcParts : rawBase tcRaw = none ∧ cs2.bufLive tcRaw = none ∧
      rawOuter tcRaw = none ∧ A tcRaw = none := by
    simp only [A_tot2, allocMapUnion_none_iff] at htcExtNone
    exact ⟨htcExtNone.1, htcExtNone.2.1.1, htcExtNone.2.1.2, htcExtNone.2.2⟩
  have hDisjBO : ∀ p, rawBase p = none ∨ rawOuter p = none := fun p => by
    rcases hDisjBE p with h1 | h2; · exact Or.inl h1
    simp only [allocMapUnion_none_iff] at h2; exact Or.inr h2.2
  have hDisjOA : ∀ p, rawOuter p = none ∨ A p = none := fun p => by
    rcases hDisjEA p with h1 | h2
    · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.2
    · exact Or.inr h2
  have hDisjBC2 : ∀ p, rawBase p = none ∨ cs2.bufLive p = none := fun p => by
    rcases hBuf2 ▸ hDisjBE p with h1 | h2; · exact Or.inl h1
    simp only [allocMapUnion_none_iff] at h2; exact Or.inr h2.1
  have hDisjAC2 : ∀ p, cs2.bufLive p = none ∨ A p = none := fun p => by
    rcases hBuf2 ▸ hDisjEA p with h1 | h2
    · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.1
    · exact Or.inr h2
  have hDisjOC2 : ∀ p, rawOuter p = none ∨ cs2.bufLive p = none := fun p => by
    rcases hBuf2 ▸ hDisjCO p with h1 | h2; · exact Or.inr h1
    · exact Or.inl h2
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
  let cfg1 := dg_mkCfg1 rt pool envP envVer tcSt tcRaw lkenv R_env H2 mEnv htc8 hrt0 henv0 hRecAr
  let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
  let dyn0 : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
      maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
      d1 := 0#64, d2 := 0#64, dn := 0#64 }
  have hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem cfg1 dyn ngP ngI m0 → q ∈ m0) → q ∉ mEnv := by
    intro q hfix hqm
    obtain ⟨mFix, mRestF, _, hdF, hmFix, hmRestF⟩ := sep_iff.mp (by
      unfold lkTypeCheckerMem lkKernelDiagMem at hm4
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem
      dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg, dyn0] at hm4 ⊢
      framecalc using hm4 : (msTcFixedMem cfg1 dyn0 ngPfx2 ngIdx ⋆ _) m4)
    have hqFix : q ∈ mFix := hfix dyn0 ngPfx2 ngIdx mFix hmFix
    have hqRest : q ∈ mRestF :=
      sep_mem_of_left (by fperm hmRestF : (Eq mEnv ⋆ _) mRestF) (fun _ hx => hx ▸ hqm)
    have hqIn : q ∈ mFix.inter mRestF := by
      simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hqFix, hqRest⟩
    rw [hdF] at hqIn; exact absurd hqIn (by simp)
  let R_tot1 : BitVec 64 → Nat :=
    fun p => (msLocRc dyn0 cs2 R_pin2 ngPfx2 p + 0) + rcFull R_env1 R_p1 p
  have hR1supp : ∀ p, rcSupp R_tot1 p ↔
      rcSupp (rcAdd1 (fun q => (rcUnit 1#64 q + sfTcCachesMapRc cs2 q + R_pin2 q +
        rcUnit ngPfx2 q) + rcFull R_env R_keep q) expTy) p := fun p => by
    unfold rcSupp; dsimp only [R_tot1, R_p1, R_env1, msLocRc, diagRc, dyn0]
    unfold rcFull rcAdd1 rcUnitOpt rcUnit; simp; omega
  have hAlg1 : LkAlgHeapInvLe 0 H2 R_tot1 := by
    rcases hA2 with ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, hrcA⟩, a8⟩
    refine ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, fun p o ho => ?_⟩,
      fun p hp => a8 p ((hR1supp p).mp hp)⟩
    have hp1 : p ≠ 1#64 := fun h => by subst h; exact absurd (a1 _ o ho).2 (by decide)
    have hReq : R_tot1 p = rcAdd1 (fun q => (rcUnit 1#64 q + sfTcCachesMapRc cs2 q + R_pin2 q +
        rcUnit ngPfx2 q) + rcFull R_env R_keep q) expTy p := by
      dsimp only [R_tot1, R_p1, R_env1, msLocRc, diagRc, dyn0]
      unfold rcFull rcAdd1 rcUnitOpt rcUnit; rw [ite_eq_right hp1]; simp; omega
    rw [hReq]; exact hrcA p o ho
  have hMpzR1 : LkHeapMpzBoundWfOnReach H2 (rcSupp R_tot1) :=
    ⟨hB2.1, fun p o a s d ls lc hp =>
      hB2.2 p o a s d ls lc (heapReach_mono_root (fun q hq => (hR1supp q).mp hq) p hp)⟩
  let H_sub0 := lkHeapReachPart H2 (rcSupp R_tot1)
  have hSub0 : LkHeapStrictSub H_sub0 H2 (rcSupp R_tot1) := lkHeapReachPart_strictSub hMpzR1
  have hAtotEq : allocMapUnion (allocMapUnion (rawEnv.insert tcRaw tcCap)
        (allocMapUnion A_ext1 cs2.bufLive)) AllocMap.empty = A_tot2.insert tcRaw tcCap := by
    funext q; rw [allocMapUnion_empty_right]
    by_cases hqt : q = tcRaw
    · subst hqt; simp [allocMapUnion, AllocMap.insert]
    · rw [AllocMap.insert_ne _ hqt]
      have hIns : allocMapUnion (rawEnv.insert tcRaw tcCap) (allocMapUnion A_ext1 cs2.bufLive) q =
          allocMapUnion rawEnv (allocMapUnion A_ext1 cs2.bufLive) q := by
        unfold allocMapUnion; rw [AllocMap.insert_ne _ hqt]
      rw [hIns]
      exact dg_allocMapUnion_reassoc (fun x => x ∈ mEnv) rawBase A rawOuter cs2.bufLive q
        (hDisjBO q) (hDisjOA q) (hDisjAC2 q) (hDisjOC2 q) tcSt
        (hFixDisjEnv tcSt (fun dyn ngP ngI m0 hm0 => by
          have h0 : ∃ R, (cell64 tcSt rt ⋆ R) m0 :=
            ⟨_, by unfold msTcFixedMem at hm0; dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg] at hm0
                   fperm hm0⟩
          obtain ⟨_, h0⟩ := h0
          exact sep_mem_of_left h0 (fun _ hc => dg_cell64_base hc)))
  obtain ⟨hDisj1RE, hDisj1RC, hDisj1EC⟩ :=
    dg_verify_raw_disj (tcSt := tcSt) (tcCap := tcCap) (mEnv := mEnv)
      hTcParts hDisjBO hDisjOA hDisjBC2 hDisjAC2 hDisjOC2
  have hRaw1 : RawBaseFramedIn cfg1 (rawEnv.insert tcRaw tcCap) mEnv := by
    intro q c hqc
    by_cases hqt : q = tcRaw
    · subst hqt; left; intro dyn ngP ngI m0 hm0
      exact sep_mem_of_left (by unfold msTcFixedMem lkTypeCheckerMem at hm0; fperm hm0 :
        (cell64 q tcSt ⋆ _) m0) (fun _ hc => dg_cell64_base hc)
    · rw [AllocMap.insert_ne _ hqt] at hqc; dsimp only [rawEnv] at hqc
      by_cases hqtc : q = tcSt
      · subst hqtc; left; intro dyn ngP ngI m0 hm0
        exact sep_mem_of_left (by unfold msTcFixedMem at hm0; fperm hm0 :
          (cell64 q rt ⋆ _) m0) (fun _ hc => dg_cell64_base hc)
      · rw [ite_eq_right hqtc] at hqc
        by_cases hqm : q ∈ mEnv
        · exact Or.inr hqm
        · rw [ite_eq_right hqm] at hqc; cases hqc
  have hmEnv1 : lkEnvLiveMemVerCov H2 R_env1 envP envVer lkenv mEnv := by
    rcases hmEnv2 with ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      h2, h3, h4, h5, hOcc, hCompl, hmE⟩, hUp, hPow⟩
    refine ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      h2, h3, h4, h5, fun ent hent hst => ?_, hCompl, hmE⟩, hUp, hPow⟩
    obtain ⟨rN, rC, rest⟩ := hOcc ent hent hst
    exact ⟨heapReach_mono_root (R1 := rcSupp R_env)
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_env1]; omega) _ rN,
      heapReach_mono_root (R1 := rcSupp R_env)
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_env1]; omega) _ rC,
      rest⟩
  obtain ⟨mTail, m4R, huT, hdT, hmTail, hm4R⟩ := sep_iff.mp (by fperm hm4 :
    (region (tcRaw + 120#64) (tcCap - 120) ⋆ _) m4)
  have hInv0 : SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
      (lkHeapMaskTwoZone H_sub0) R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120))
      0 128 m4 := by
    refine ⟨H_sub0, ⟨mTail, mPack, mEnv, H2, dyn0, cs2, R_pin2, fun _ => 0, A_ext1,
      ngPfx2, ngIdx, pfxNm2, [], hmTail, fun _ _ h => by simp [AllocMap.empty] at h,
      lkExtFramed_empty _, ⟨rfl, rfl, rfl⟩, ⟨hmEnv1, rfl, LkHeapLeOn.refl _ H2⟩, hRaw1, hSub0,
      hDisj1RE, hDisj1RC, hDisj1EC, fun _ => Or.inr rfl,
      hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1, hAlg1.2.2.2.2.1, hAlg1.2.2.2.2.2.1,
      hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2, hCs2, Nat.le_refl _,
      fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
      LiveLctxChainMemSafe.nil, Or.inl rfl, hNg2, hNgIdx, ?_⟩, rfl⟩
    rw [hAtotEq]
    have ht := sep_iff.mpr ⟨mTail, m4R, huT, hdT, rfl, hm4R⟩
    unfold lkTypeCheckerMem lkKernelDiagMem at ht
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem
    dsimp only [cfg1, dg_mkCfg1, sfV2AdMkCfg, dyn0]
    fperm ht
  have hPrfCell : ∃ Rp4, (cell64 (trBuf + 48#64) proofE ⋆ Rp4) m4 := by
    obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp (by fperm hmPack : (F_outer ⋆ _) mPack)
    obtain ⟨R1, h1⟩ := hCtxCells mO hO
    have h2 : (cell64 (trBuf + 48#64) proofE ⋆
        (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ R1 ⋆
         (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ F_rest))) mPack := by
      have ht := sep_iff.mpr ⟨mO, mR, hu, hd, h1, hR⟩; fperm ht
    have h3 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ h2) (by fperm hm4 : (Eq mPack ⋆ _) m4)
    exact ⟨_, by fperm h3⟩
  obtain ⟨Rp4, hmRp4⟩ := hPrfCell
  refine ⟨proofE, Rp4, hmRp4,
    dg_pass1_check_deq api ro hB htcRaw0 h120le hfitTc htc8 hrt0 henv0 hRecAr
      hDisjBO hDisjOA ⟨hTcParts.1, hTcParts.2.2.1, hTcParts.2.2.2⟩
      hFixDisjEnv hFrPack hmEnv2 hPrf2 hRPrf2 hExp2 hSub0 hInv0 hPropAndDec⟩

end

#assert_std3 v2KissatExtInv
#assert_std3 v2KissatExtInv_mono
#assert_std3 v2KissatExtInv_framed
#assert_std3 v2KissatExtInv_hooks
#assert_std3 v2Drv_sync_mvTc_mr128
#assert_std3 v2Drv_verifyExpTy_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverCbGate
