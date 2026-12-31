/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat HIT DefEq Cache-Preserving Base (`SingleFile/UnivV2LiveKissatHitDefEqBase`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Core cache-preserving invariant `khdInvInf` (extending `v2KissatMsInvCs ... khdCsEmptyWhnfDefEq`
with a heap-aware `.inferOnly` predicate `P_inf`), exact-RC runtime ops (`lk_inc`, `lk_dec`,
`lk_tc_set_err`), cache lookup/insert (`khd_emptyPsetContains_spec`, `khd_mapFind_miss_spec`,
`khd_inferOnly_insert_noOvr_spec`), and `lk_expr_eqv` / `lk_lit_eq` / `lk_tc_is_bool_true` /
`lk_level_normalizes_to_zero`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv RegionEntry)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgReplace (lkLitEqSpec)
open Core.ProofsCoreAlgExprMap
  (lkExprMapHdrMem lkExprMapBufFoot lkExprPsetHdrMem lkExprPsetBufFoot)
open TypeChecker.Spec
open TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem lkTcSetErrSpec)
open TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open TypeChecker.EngineWpCore (mTcFailOom mRd32 scopedRecDepthExit)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns)
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open TypeChecker.EngineWpState (lkTcEnvVerTag)
open TypeChecker.EngineWpState2 (lkU64LeWant)
open FullWpCanon
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivTcCicRuntimeWpBase (LkExprEmptyMData
  lkHeapObjsMem_to_literalMemAt lkHeapObjsMem_to_natPairCompat lkHeapObjsMem_to_levelMemAt)
open UnivTcCicEnvWpBase (lkBytesMatchU64Le)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches SfMapState SfPsetState SfMapSemOk SfPsetSemOk)
open UnivTcCicEnvWpCacheBase
  (sfGetMap sfSetMap sfRestMapMem sfTcCaches_map_focus sfTcCaches_map_unfocus
   sfGetPset sfSetPset sfRestPsetMem sfTcCaches_pset_focus sfTcCaches_pset_unfocus
   sfTcCaches_bufLive_same_map mapCountUsed_set_empty lkZoneCore_swap_ext)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase
  (SfMapState01 sfTcCachesMapRc sfTcCaches_mapRc_set sfTcCaches_mapRc_update_empty
   sfMapSlotRc_pos_of_mem)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion LkHeapMpzBoundWf)
open UnivTcDefEqDeltaWpBase
  (LkHeapNoDanglingH LkLiveObjAtH liveExprIn_liveObjAtH liveExprIn_lkObjTagSpec
   liveCtor_ctorGetSpec lkExprTag)
open UnivTcDefEqDeltaWpRc (lkHeapExt_of_incAtN)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl msStep_of_heapExt msStep_trans
   liveExprIn_ne_zero SfMemSafeCachesWf SfMemSafePairOk LiveLctxChainMemSafe
   sfMemSafeCachesWf_mono_on liveLctxChainMemSafe_mono_on diagRc)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase
  (LkAlgHeapInvLe LkHeapMpzBoundLe lkAlg_liveName_isStr1 lkAlg_liveStr_eqU64Le)
open UnivTcFullAssemblyWpBase (sfAssemblyCore_compiledCalleeEnv)
open UnivMpzBoundLeBase
open UnivMpzBoundLeCoreOps (lkAlgLe_split_multiHeap_sub lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprMapFindRcLeSpec lkExprMapInsertRcLeSpec
  lkExprMapInsertAfterRcLeSpec lkExprPsetContainsRcLeSpec)
open UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_asm)
open UnivMpzBoundLePart1Cache
  (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr lkExprSubHeap_tcWf
   liveExprIn_of_strictSub)
open UnivV2KissatSoundCb
open UnivV2LiveKissatHitWhnf
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatHitDefEqBase leaked arch imports: {arch.toList}"

local macro "mfn" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

local macro "mext" : tactic =>
  `(tactic| (dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mfn))

/-! ## 0. Core Predicates, Monotonicity, & Cache-Preserving Runtime Primitives -/

public section

/-- `e` has `n` leading `.forallE` binders whose inner body is `.const tyNm []`. -/
@[expose] def khdHasPiSpineToConst : Nat → LkName → LkExpr → Prop
  | 0, tyNm, e => e = .const tyNm []
  | n + 1, tyNm, .forallE _ _ body _ => khdHasPiSpineToConst n tyNm body
  | _ + 1, _, _ => False

/-- Pure cache predicate stating `mWhnf` (`st + 88#64`) and `defEq` pset (`st + 160#64`) are
both empty (`cap = 0#64, es = []`). -/
@[expose] def khdCsEmptyWhnfDefEq (cs : SfTcCaches) : Prop :=
  (sfGetMap cs .whnf).cap = 0#64 ∧ (sfGetMap cs .whnf).es = [] ∧
  (sfGetPset cs .defEq).cap = 0#64 ∧ (sfGetPset cs .defEq).es = []

/-- Refinement of `v2KissatMsInvCs` carrying `khdCsEmptyWhnfDefEq cs` AND a heap-aware predicate
`P_inf H_real (sfGetMap cs .inferOnly)` for the `lk_tc_infer` / `lk_tc_is_prop` phase. -/
@[expose] def khdInvInf (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (P_inf : LkHeapMap → SfMapState → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    khdCsEmptyWhnfDefEq cs ∧ P_inf H_real (sfGetMap cs .inferOnly) ∧
    F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
    extInv H_real R_ext A_ext mExt ∧ SfEnvCovPinned cfg H_real mEnv ∧
    RawBaseFramedIn cfg rawBase mEnv ∧ LkHeapStrictSub H H_real (rcSupp R_tot) ∧
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_base p = none ∨ A p = none) ∧
    LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
    (∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfg.M ∧ LkExprEmptyMData ex) ∧
    LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
    (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
    LkRcInv H_real R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
    SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ k ∧
    (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
    LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
    lctxNodes.length = d ∧ LiveLctxChainMemSafe H_real lctxNodes dyn.head ∧
    (dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP))) ∧
    LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
     (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m

theorem khdInvInf_to_cs {cfg rawBase extInv P_inf H R A F d k m}
    (h : khdInvInf cfg rawBase extInv P_inf H R A F d k m) :
    v2KissatMsInvCs cfg rawBase extInv khdCsEmptyWhnfDefEq H R A F d k m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, _, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, rest⟩

theorem khdInvInf_to_inv {cfg rawBase extInv P_inf H R A F d k m}
    (h : khdInvInf cfg rawBase extInv P_inf H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m :=
  v2KissatMsInvCs_to_inv (khdInvInf_to_cs h)

theorem khdInvInf_of_cs {cfg rawBase extInv H R A F d k m}
    (h : v2KissatMsInvCs cfg rawBase extInv khdCsEmptyWhnfDefEq H R A F d k m) :
    khdInvInf cfg rawBase extInv (fun _ _ => True) H R A F d k m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, trivial, rest⟩

theorem khdInvInf_mono_Pinf {cfg rawBase extInv P1 P2 H R A F d k m}
    (himp : ∀ H_r ms, P1 H_r ms → P2 H_r ms)
    (h : khdInvInf cfg rawBase extInv P1 H R A F d k m) :
    khdInvInf cfg rawBase extInv P2 H R A F d k m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, hP, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, himp Hr _ hP, rest⟩

theorem khdInvInf_fuel_le {cfg rawBase extInv P_inf H R A F d k1 k2 m}
    (hle : k1 ≤ k2) (h : khdInvInf cfg rawBase extInv P_inf H R A F d k1 m) :
    khdInvInf cfg rawBase extInv P_inf H R A F d k2 m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, hP, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hfl, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC, hP, h1, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, Nat.le_trans hfl hle,
    rest⟩

theorem khd_msReach_live_mask {cfg rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) :
    LkHeapNoDanglingH (lkHeapMaskTwoZone H) ∧
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH (lkHeapMaskTwoZone H) q := by
  refine ⟨msReachClean_to_noDangling ⟨H, hm, rfl⟩, fun q hq => ?_⟩
  rcases hm with ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, _, _, _, _, _, _, _,
    hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  have hqTot : rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env R p) q := by unfold rcSupp at hq ⊢; dsimp only; omega
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact lkLiveObjAtH_mask_iff.mpr
      (Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))

theorem khd_msStep_mask_trans {cfg rawBase extInv H0 H1 H2 R A F d k m0}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 R A F d k m0)
    (h01 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := khd_msReach_live_mask hm0
  msStep_trans hnd hL h01 h12

theorem khd_msStep_mask_trans_add1 {cfg rawBase extInv H0 H1 H2 R x A F d k m0}
    (hm0 : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H0 (rcAdd1 R x) A F d k m0)
    (h01 : MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H1))
    (h12 : MsStep cfg.R_env R (lkHeapMaskTwoZone H1) (lkHeapMaskTwoZone H2)) :
    MsStep cfg.R_env R (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H2) :=
  let ⟨hnd, hL⟩ := khd_msReach_live_mask hm0
  msStep_trans hnd (fun q hq => hL q (by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)) h01 h12

theorem khd_extInv_mono {ro : RoState}
    {rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
     pins np tbl singH rsl ev csH pExec : BitVec 64}
    {R_env : BitVec 64 → Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {rest : Bag} {rawOuter : AllocMap} {F_outer : Mem 64 → Prop} {inHook : BitVec 32}
    {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {A0 : AllocMap} {m0 : Mem 64}
    (hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1)
    (hExt : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig
      mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H0 R0 A0 m0) :
    SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
      nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer
      inHook H1 R0 A0 m0 := by
  have hPlug1 := UnivV2LoopInvAlignKissatCb.sfV2KissatPlugExtInv_mono hle
    (sfV2KissatSoundExtInv_to_plug hExt)
  rcases hExt with ⟨_, _, _, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer, tcCs, R_pin,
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
  have hNgPos : 0 < R0 ngPfx := by
    rw [hReq]; simp only [bagAdd, UnivTcCicUnifiedWpBase.rcUnit]; simp; omega
  have hclR0 : HeapClosed H0 (HeapReach H0 (rcSupp R0)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hDenPres : ∀ q v, 0 < rest q →
      UnivDecodeBridgeWpBase.lkDecodeModel.den (H0, AllocMap.empty) q v →
      UnivDecodeBridgeWpBase.lkDecodeModel.den (H1, AllocMap.empty) q v := fun q v hq hd =>
    UnivDecodeBridgeWpBase.lkDecodeDenNz_mono_on hle hclR0 (TwoZoneReach.root (hSubRest q hq)) hd
  have hSlotPos : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal}
      (e : Core.ProofsCoreAlgExprMap.LkExprMapEntryVal), e ∈ es → e.state ≠ 0#32 →
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.key ∧
      0 < UnivTcCicUnifiedWpBase.sfMapSlotRc es e.val := by
    intro es; induction es with
    | nil => intro _ hmem; cases hmem
    | cons x xs ih =>
      intro e hmem hst
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp only [UnivTcCicUnifiedWpBase.sfMapSlotRc, UnivTcCicUnifiedWpBase.rcUnit,
          ite_eq_left hst]
        constructor <;> (simp; omega)
      · have ⟨h1, h2⟩ := ih e htl hst
        unfold UnivTcCicUnifiedWpBase.sfMapSlotRc; split <;> omega
  have hMapOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprMapEntryVal},
      (∀ e ∈ es, e.state ≠ 0#32 → 0 < R0 e.key ∧ 0 < R0 e.val) →
      SfMapSemOk (SfMemSafePairOk H0) es → SfMapSemOk (SfMemSafePairOk H1) es := by
    intro es hIn hSem e he hst
    obtain ⟨kE, vE, hk, hv⟩ := hSem e he hst
    have ⟨hkR, hvR⟩ := hIn e he hst
    exact ⟨kE, vE, liveExprIn_mono_on hle hclR0 (TwoZoneReach.root hkR) hk,
      liveExprIn_mono_on hle hclR0 (TwoZoneReach.root hvR) hv⟩
  have hPsetOk : ∀ {es : List Core.ProofsCoreAlgExprMap.LkExprPairEntryVal},
      (∀ e ∈ es, e.state ≠ 0#64 → HeapReach H0 (rcSupp R_pin) e.a ∧
        HeapReach H0 (rcSupp R_pin) e.b) →
      SfPsetSemOk (SfMemSafePairOk H0) es → SfPsetSemOk (SfMemSafePairOk H1) es := by
    intro es hReach hSem e he hst
    obtain ⟨aE, bE, ha, hb⟩ := hSem e he hst
    have ⟨haR, hbR⟩ := hReach e he hst
    exact ⟨aE, bE, liveExprIn_mono_on hle hclR0 (heapReach_mono_root hSubP _ haR) ha,
      liveExprIn_mono_on hle hclR0 (heapReach_mono_root hSubP _ hbR) hb⟩
  have hPinReach : ∀ {p : BitVec 64}, HeapReach H0 (rcSupp R_pin) p →
      HeapReach H1 (rcSupp R_pin) p := fun {p} hp =>
    heapReach_mono_leOn_sub (heapClosed_reach H0 _) (hle.anti (heapReach_mono_root hSubP))
      (fun _ hq => TwoZoneReach.root hq) p hp
  have hCsWf1 : SfMemSafeCachesWf H1 R_pin tcCs := by
    rcases hCsWf with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
      w6, z6, s6, r6, w7, z7, s7, r7, hSlab⟩
    exact ⟨w1, z1,
      hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
        ⟨hSubM _ (by unfold sfTcCachesMapRc; omega),
         hSubM _ (by unfold sfTcCachesMapRc; omega)⟩) s1,
      w2, z2,
      hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
        ⟨hSubM _ (by unfold sfTcCachesMapRc; omega),
         hSubM _ (by unfold sfTcCachesMapRc; omega)⟩) s2,
      w3, z3,
      hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
        ⟨hSubM _ (by unfold sfTcCachesMapRc; omega),
         hSubM _ (by unfold sfTcCachesMapRc; omega)⟩) s3,
      w4, z4,
      hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
        ⟨hSubM _ (by unfold sfTcCachesMapRc; omega),
         hSubM _ (by unfold sfTcCachesMapRc; omega)⟩) s4,
      w5, z5,
      hMapOk (fun e he hst => let ⟨hk, hv⟩ := hSlotPos e he hst
        ⟨hSubM _ (by unfold sfTcCachesMapRc; omega),
         hSubM _ (by unfold sfTcCachesMapRc; omega)⟩) s5,
      w6, z6, hPsetOk r6 s6, fun e he hst => ⟨hPinReach (r6 e he hst).1, hPinReach (r6 e he hst).2⟩,
      w7, z7, hPsetOk r7 s7, fun e he hst => ⟨hPinReach (r7 e he hst).1, hPinReach (r7 e he hst).2⟩,
      hSlab⟩
  rcases hPlug1 with ⟨hFrO, hEnvSub, hAllocCl, _⟩
  refine ⟨hFrO, hEnvSub, hAllocCl, hNoMd, exBag, hits, misses, rej, mvEnv, mvEnvVer,
    tcCs, R_pin, ngPfx, ngIdx, pfxNm, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv,
    hReq, hAeq, hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx,
    hPins, hNp1, hNpLe, hPesL, hTbl, hSingH, hCsWf1,
    liveNameIn_mono_on hle hclR0 (TwoZoneReach.root hNgPos) hNg, hNgIdx,
    UnivArenaTotalSafetyWpLoop.modeVBlobDen_preserve_of_den hDen hDenPres hRoots,
    fun hne =>
      let ⟨shE, hD⟩ := hCsD hne
      have hCsPos : 0 < rest csH := hRoots csH (by
        unfold UnivArenaTotalSafetyWpLoop.sfModeVRootsBag bagOfOpt bagAdd bagSingle
        rw [ite_eq_right hne]; simp; omega)
      ⟨shE, hDenPres csH (.expr shE) hCsPos hD⟩,
    hRoots, hm⟩

theorem khd_extInv_framed {ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx
    nbTrig nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook
    H R_ext A_ext mExt}
    (hPlug : SfV2KissatSoundExtInv ro rt pool hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
      nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer inHook H R_ext
      A_ext mExt) :
    LkExtFramed A_ext (Eq mExt) :=
  UnivV2LoopInvAlignKissatCb.sfV2KissatPlugExtInv_framed (sfV2KissatSoundExtInv_to_plug hPlug)

/-- Monotonicity predicate helper for `P_inf` under `LkHeapLeOn` on `msLocRc`. -/
@[expose] def khdPinfMono (P_inf : LkHeapMap → SfMapState → Prop) : Prop :=
  ∀ (H0 H1 : LkHeapMap) (R_tot : BitVec 64 → Nat) (ms : SfMapState),
    (∀ e ∈ ms.es, e.state ≠ 0#32 → 0 < R_tot e.key) →
    LkHeapLeOn (HeapReach H0 (rcSupp R_tot)) H0 H1 →
    P_inf H0 ms → P_inf H1 ms

theorem khdPinfMono_true : khdPinfMono (fun _ _ => True) := fun _ _ _ _ _ _ _ => trivial

theorem khdPinfMono_empty : khdPinfMono (fun _ ms => ms.cap = 0#64 ∧ ms.es = []) :=
  fun _ _ _ _ _ _ h => h

theorem khdPinfMono_avoidConst (tyNm : LkName) (lim : Nat) :
    khdPinfMono (fun H_r ms =>
      ms.cap = 16#64 ∧ ms.len.toNat ≤ lim ∧
      ∀ e ∈ ms.es, e.state ≠ 0#32 → ∃ kE, LiveExprIn H_r e.key kE ∧
        kE.eqv (.const tyNm []) = false) := by
  intro H0 H1 R_tot ms hPos hle ⟨hc, hl, hall⟩
  refine ⟨hc, hl, fun e he hs => ?_⟩
  obtain ⟨kE, hk, hneq⟩ := hall e he hs
  exact ⟨kE, liveExprIn_mono_on hle (heapClosed_reach H0 _) (TwoZoneReach.root (hPos e he hs)) hk,
    hneq⟩

theorem khd_twoZoneExt_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨w0, _⟩ := lkZoneCore_unpack (by fperm hm1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  exact fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1

theorem khd_rcAdd1_eq (R_loc R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    rcAdd1 (fun q => R_loc q + rcFull R_env R q) x =
      fun q => R_loc q + rcFull R_env (rcAdd1 R x) q := by
  funext q; unfold rcAdd1 rcFull; dsimp only; split <;> omega

end

private theorem khd_mapRc_ge_slot (cs : SfTcCaches) (slot : UnivTcCicEnvWpInv.SfCacheSlot)
    (p : BitVec 64) :
    UnivTcCicUnifiedWpBase.sfMapSlotRc (sfGetMap cs slot).es p ≤ sfTcCachesMapRc cs p := by
  cases slot <;> (dsimp only [sfGetMap]; unfold sfTcCachesMapRc; omega)

private theorem khd_inf_slot_pos {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {R_pin R_ext : BitVec 64 → Nat} {R_env R : BitVec 64 → Nat} {ngPfx : BitVec 64}
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs) :
    ∀ e ∈ (sfGetMap cs .inferOnly).es, e.state ≠ 0#32 →
      0 < (msLocRc dyn cs R_pin ngPfx e.key + R_ext e.key) + rcFull R_env R e.key := by
  intro e he hs
  obtain ⟨kE, _, hk, _⟩ := hcsWf.2.2.2.2.2.1 e he hs
  have h1 := (sfMapSlotRc_pos_of_mem he hs).1
  have h2 := khd_mapRc_ge_slot cs .inferOnly e.key
  unfold msLocRc; omega

public section

theorem khd_repack_sameCs_direct {cfg rawBase extInv P_inf H_sub H_real H_real' R R' A F d k
    mF mExt mEnv dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes m'}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hC : khdCsEmptyWhnfDefEq cs) (hP' : P_inf H_real' (sfGetMap cs .inferOnly))
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hdisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H_real)
    (hLive0 : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p)
    (hcsWf0 : SfMemSafeCachesWf H_real R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d)
    (hch0 : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn (HeapReach H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hRc' : LkAlgHeapInvLe cfg.M H_real'
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q))
    (hSub' : LkHeapStrictSub H_sub H_real'
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m') :
    khdInvInf cfg rawBase extInv P_inf H_sub R' A F d k m' := by
  let R_loc := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
  let S := HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))
  have hcl : HeapClosed H_real S := heapClosed_reach H_real _
  have hleCS : LkHeapLeOn (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p)))
      H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc, msLocRc] at hq ⊢; omega)
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; unfold rcFull; dsimp only at hq ⊢; omega)
  have hleExt : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H_real' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)
  have hLiveEnv : ∀ p, rcSupp cfg.R_env p → LkLiveObjAtH H_real p := fun p hp =>
    hLive0 p (by unfold rcSupp at hp ⊢; unfold rcFull; dsimp only at hp ⊢; omega)
  have hcsWf' : SfMemSafeCachesWf H_real' R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd0 (fun p hp => hLive0 p (by
      unfold rcSupp at hp ⊢; dsimp only [R_loc, msLocRc] at hp ⊢; omega)) hleCS hcsWf0
  have hch' : LiveLctxChainMemSafe H_real' lctxNodes dyn.head :=
    liveLctxChainMemSafe_mono_on hle hcl
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_loc, msLocRc]; unfold UnivTcCicUnifiedWpBase.rcUnit
        rw [ite_eq_left rfl]; omega)) hch0
  have hlp' : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real' (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp0 with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      rw [h1] at hlps ⊢
      cases lps with
      | nil => exact rfl
      | cons _ _ =>
        rcases hlps with ⟨_, _, hc, _⟩
        exact absurd (by decide : isTaggedScalar 1#64 = true) (by rw [hc.2.1]; decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR hlps,
        Or.inr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hng' : LiveNameIn H_real' ngPfx pfxNm :=
    liveNameIn_mono_on hle hcl
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_loc, msLocRc]; unfold UnivTcCicUnifiedWpBase.rcUnit
        rw [ite_eq_left rfl]; omega)) hng0
  have hd1' : LkLiveObjAtH H_real' dyn.d1 := by
    by_cases h0 : dyn.d1 = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 dyn.d1 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, UnivTcTotalTermBase.rcUnitOpt]
        rw [ite_eq_right h0]; unfold UnivTcCicUnifiedWpBase.rcUnit; rw [ite_eq_left rfl]; omega)
  have hd2' : LkLiveObjAtH H_real' dyn.d2 := by
    by_cases h0 : dyn.d2 = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 dyn.d2 (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, UnivTcTotalTermBase.rcUnitOpt]
        rw [ite_eq_right h0]; unfold UnivTcCicUnifiedWpBase.rcUnit; rw [ite_eq_left rfl]; omega)
  have hdn' : LkLiveObjAtH H_real' dyn.dn := by
    by_cases h0 : dyn.dn = 0#64
    · exact Or.inl h0
    · exact hRc'.2.2.2.2.2.2.2 dyn.dn (by
        unfold rcSupp; dsimp only [R_loc, msLocRc, diagRc, UnivTcTotalTermBase.rcUnitOpt]
        rw [ite_eq_right h0]; unfold UnivTcCicUnifiedWpBase.rcUnit; rw [ite_eq_left rfl]; omega)
  have hmEnv' : SfEnvCovPinned cfg H_real' mEnv :=
    sfEnvCovPinned_mono_on hnd0 hLiveEnv hleEnv hmEnv
  exact ⟨mF, mExt, mEnv, H_real', dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
    hC, hP', hmF, hAF, hFr, extMono hleExt hmExt, hmEnv', hRaw, hSub',
    hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hRc'.1, hRc'.2.1, hRc'.2.2.1, hRc'.2.2.2.1, hRc'.2.2.2.2.1, hRc'.2.2.2.2.2.1,
    hRc'.2.2.2.2.2.2.1, hRc'.2.2.2.2.2.2.2, hcsWf', hfl, herr0, hd1', hd2', hdn', hlen, hch',
    hlp', hng', hngIdx, hm'⟩

theorem khd_repack_sameCs {cfg rawBase extInv P_inf H_sub H_real H_real' R R' A F d k
    mF mExt mEnv dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes m'}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hPm : khdPinfMono P_inf)
    (hC : khdCsEmptyWhnfDefEq cs) (hP : P_inf H_real (sfGetMap cs .inferOnly))
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hdisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H_real)
    (hLive0 : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p)
    (hcsWf0 : SfMemSafeCachesWf H_real R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d)
    (hch0 : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp0 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng0 : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn (HeapReach H_real
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)))
      H_real H_real')
    (hRc' : LkAlgHeapInvLe cfg.M H_real'
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q))
    (hSub' : LkHeapStrictSub H_sub H_real'
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m') :
    khdInvInf cfg rawBase extInv P_inf H_sub R' A F d k m' :=
  khd_repack_sameCs_direct extMono hC
    (hPm H_real H_real' _ (sfGetMap cs .inferOnly) (khd_inf_slot_pos hcsWf0) hle hP)
    hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC hdisjBA hnd0 hLive0 hcsWf0 hfl herr0
    hlen hch0 hlp0 hng0 hngIdx hle hRc' hSub' hm'

theorem khd_rdErr {cfg rawBase extInv H R A F d k m} {Q : BitVec 32 → Mem 64 → Prop}
    (hI : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (hQ : ∀ err, Q err m) : mRd32 (cfg.tc + 72#64) Q m := by
  rcases hI with ⟨_, _, _, _, dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩
  exact ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm,
    hQ dyn.err⟩

theorem khd_recExit {cfg rawBase extInv P_inf H R A F d k m Q0}
    (hI0 : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (hK : ∀ m1, khdInvInf cfg rawBase extInv P_inf H R A F d k m1 → Q0 m1) :
    scopedRecDepthExit cfg.tc Q0 m := by
  rcases hI0 with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
    hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hm⟩
  refine ⟨dyn.recD, _, by unfold msTcFixedMem lkTypeCheckerMem at hm; fperm hm, fun m1 hm1 => ?_⟩
  exact hK m1 ⟨mF, mExt, mEnv, H_real, { dyn with recD := dyn.recD - 1#64 }, cs, R_pin, R_ext,
    A_ext, ngPfx, ngIdx, pfxNm, lctxNodes, hC, hP, hmF, hAF, hFrF, hPlug, hmEnv, hRawFr, hSub,
    hDisjRE, hDisjRC, hDisjEC, hDisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
    by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩

theorem khd_inc_ok {cfg rawBase extInv P_inf Ψ H R A F d k x m} {Q : Post []}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (hx : LkLiveObjAtH H x)
    (hQ : ∀ H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' (rcAdd1 R x) A F d k m' → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_inc" [i64] [] (x, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot := fun q => R_loc q + rcFull cfg.R_env R q
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hpayWf0 := khd_twoZoneExt_payWf hmem
  have hxR : LkLiveObjAtH H_real x :=
    hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, hSub.1 x o ho⟩)
  refine lkAlgLe_inc hRc0 hxR hmem fun m' hle hRc' hm' => ?_
  have hext := lkHeapExt_of_incAtN H_real x
  have hB' : LkHeapMpzBoundWfOnReach (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x)) := by
    have hB0 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf0 hmpzLe hx
    refine ⟨hB0.1, fun p o a s d ls c hr hp hpay => hB0.2 p o a s d ls c ?_ hp hpay⟩
    refine heapReach_mono_root (fun q hq => ?_) p hr
    by_cases hqx : q = x
    · exact Or.inr hqx
    · left; unfold rcSupp rcAdd1 at hq; simp only [hqx, ↓reduceIte] at hq; unfold rcSupp; omega
  have hEq := khd_rcAdd1_eq R_loc cfg.R_env R x
  let H_sub' := lkHeapUnionReach H (H_real.incAtN x 1) (rcSupp (rcAdd1 R_tot x))
  have hSub' := lkHeapUnionReach_strictSub hSub hnd hRc'.1 hext.1 hB'
  exact hQ H_sub' m' (msStep_mask (msStep_of_heapExt (lkHeapUnionReach_ext hSub hext)))
    (khd_repack_sameCs extMono hPm hC hP hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle.to_on (hEq.symm ▸ hRc')
      (hEq.symm ▸ hSub') hm')

theorem khd_dec1_ok {cfg rawBase extInv P_inf Ψ H R A F d k m} {Q : Post [i32]}
    (_hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (hQ : ∀ r, Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfg.rt, 1#64, ()) m Q
      (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
    (Or.inl (Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]; exact hQ 0#32)))

theorem khd_dec_ok {cfg rawBase extInv P_inf Ψ H R A F d k x m} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPm : khdPinfMono P_inf)
    (hm : khdInvInf cfg rawBase extInv P_inf H (rcAdd1 R x) A F d k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      khdInvInf cfg rawBase extInv P_inf H' R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_dec" [i64, i64] [i32] (cfg.rt, x, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let R_tot0 := fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R x) q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hRc0 : LkAlgHeapInvLe cfg.M H_real R_tot0 :=
    ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFrRest : LkExtFramed (allocMapUnion A_base A)
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF) :=
    msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFr
  have hEq := khd_rcAdd1_eq R_loc cfg.R_env R x
  have hpayWf0 := khd_twoZoneExt_payWf hmem
  have hB0 : LkHeapMpzBoundWfOnReach H_real (rcSupp R_tot0) :=
    lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hRc0' : LkAlgHeapInvLe cfg.M H_real
      (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) x) := by
    rw [hEq]; exact hRc0
  refine lkAlgLe_dec hFrRest hRc0' hmem fun r H_real' m' hle hsub hRc' hm' => ?_
  have hleR : LkHeapLeOn (HeapReach H_real
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))) H_real H_real' := hle
  have hB' : LkHeapMpzBoundWfOnReach H_real'
      (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf0 hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
      dsimp only [rcSupp, R_tot0, R_loc, rcFull, rcAdd1] at hq ⊢; split <;> omega
  let H_sub' := lkHeapReachPart H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hst' : MsStep cfg.R_env R H H_sub' := by
    intro p o hp hHo
    have hpR : HeapReach H_real (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) p :=
      heapReach_mono_root (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) p
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p hp)
    obtain ⟨o', ho', h1, h2, h3, h4⟩ := hle p o hpR (hSub.1 p o hHo)
    exact ⟨o', by unfold H_sub' lkHeapReachPart; rw [ite_eq_left (heapReach_mono_leOn_sub
      (heapClosed_reach H_real _) hle (fun _ h => TwoZoneReach.root h) p hpR)]; exact ho',
      h1, h2, h3, h4⟩
  have hLiveR : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := fun p hp =>
    hLive p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; split <;> omega)
  exact hQ r H_sub' m' (msStep_mask hst')
    (khd_repack_sameCs (R := R) extMono hPm hC hP hmF hAF hFr hmExt hmEnv hRaw hdisjRE hdisjRC
      hdisjEC hdisjBA hnd hLiveR hcsWf hfl herr0 hlen hch hlp hng hngIdx hle
      (by simpa only [R_loc] using hRc') (by simpa only [R_loc] using hSub') hm')

/-- Same-heap `lk_tc_set_err(tc, code, 0, 0, 0)` preserving `khdInvInf`. -/
theorem khd_setErr0_sameH {cfg rawBase extInv P_inf H R A F d k code m} {Q : Post []} {X : XPost}
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m) (hcode : code ≠ 0#32)
    (hQ : ∀ m', khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q () m') :
    lkTcSetErrSpec (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q X := by
  have hmF0 := hm
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hTcUnf : (lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       cell64 cfg.tc cfg.st ⋆ lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆
       cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆ cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆
       cell64 (cfg.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.tc + 48#64) dyn.recD ⋆
       cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.tc + 64#64) dyn.fl ⋆
       cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
       cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
       cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
       Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m := by
    unfold msTcFixedMem lkTypeCheckerMem at hmem; fperm hmem
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, hTcUnf, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ m hmF0
  · rw [ite_eq_right herr]; intro m1 hm1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    obtain ⟨hd10, hd20, hd30⟩ := herr0 (Decidable.of_not_not herr)
    let dyn' : SfTcDyn := { dyn with err := code, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hEq1 : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [dyn', msLocRc, UnivTcTotalTermBase.diagRc, hd10, hd20, hd30]
    exact hQ m1 ⟨mF, mExt, mEnv, H_real, dyn', cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hEq1 ▸ hSub, hdisjRE, hdisjRC,
      hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hEq1 ▸ hrc, hEq1 ▸ hLive, hcsWf,
      hfl, fun h => absurd h hcode, Or.inl rfl, Or.inl rfl, Or.inl rfl, hlen, hch, hlp, hng,
      hngIdx, by unfold msTcFixedMem lkTypeCheckerMem; rw [hd10, hd20, hd30] at hm1; fperm hm1⟩

theorem khd_setErr_ok {cfg rawBase extInv P_inf Ψ H R A F d k code m} {Q : Post []}
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m) (hcode : code ≠ 0#32)
    (hQ : ∀ m', khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q () m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_set_err" [i64, i32, i64, i64, i64] []
      (cfg.tc, code, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) :=
  sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hSetErr _ _ _ _
    (khd_setErr0_sameH hm hcode hQ)

theorem khd_ensureErr_ok {Γext Ψ cfgMs rawBase extInv P_inf H0 R0 A F d kf err m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf m0)
    (hK : ∀ m1, khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf m1 → Q0 m1) :
    TypeChecker.EngineWpCore.mTcEnsureErr Γext cfgMs.tc err Q0 m0 := by
  refine khd_rdErr (khdInvInf_to_inv hI0) fun cur => ?_
  by_cases hc : cur = 0#32 ∧ err ≠ 0#32
  · rw [ite_eq_left hc]
    exact ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
      (by mext) (by decide) (by decide) (khd_setErr_ok hI0 hc.2 hK), fun _ _ hp => hp⟩
  · rw [ite_eq_right hc]; exact hK m0 hI0

theorem khd_failOom_ok {Γext Ψ cfgMs rawBase extInv P_inf H0 R0 A F d kf m0 Q0}
    (hLiftExt : ∀ {ex : Extern}, ex ∈ lkTcFullRecMod.externs →
      ex.name ≠ "lk_tc_unfold_definition" → ex.name ≠ "lk_env_is_quot_init" →
      ∀ {xs m1 Q1}, sfMpzBoundLeCompiledEnv Ψ ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False) →
        Γext ex.name ex.as ex.rs xs m1 Q1 (fun _ _ _ _ => False))
    (hI0 : khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf m0)
    (hK : ∀ ec m1, khdInvInf cfgMs rawBase extInv P_inf H0 R0 A F d kf m1 → Q0 ec m1) :
    mTcFailOom Γext cfgMs.tc Q0 m0 :=
  ⟨_, hLiftExt (ex := Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [])
    (by mext) (by decide) (by decide)
    (khd_setErr_ok hI0 (by decide) fun m1 hI1 =>
      khd_rdErr (khdInvInf_to_inv hI1) fun _ => hK _ m1 hI1),
    fun _ _ hp => hp⟩

/-! ## 1. Cache, Equality, Literal, Bool, & Level Primitives -/

theorem khd_exprEqv_ok {cfg rawBase extInv P_inf Ψ H R A F d k a aE b bE m} {Q : Post [i32]}
    (hEmpAt : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', (r ≠ 0#32 → r ≠ 2#32 → aE.eqv bE = true) →
      khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_expr_eqv" [i64, i64, i64, i64] [i32]
      (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hExprEqvHeap
  rcases hEmpAt with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
    hlp, hng, hngIdx, hmem⟩
  let H_e := lkExprSubHeap H
  have hSubER : ∀ p o, H_e p = some o → H_real p = some o := fun p o hp =>
    hSub.1 p o (lkExprSubHeap_sub p o hp)
  have hmpzE : LkHeapMpzBoundWf H_e := fun p o a0 s d ls c hp hpay =>
    hSub.2.1 p o a0 s d ls c (lkExprSubHeap_sub p o hp) hpay
  obtain ⟨regs, live, addrsH, mR, Fsub, hndH, hdomH, hwfH, hwfOH, hmMH, hmSub, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSubER hmpzE hmem
  have hPayR := khd_twoZoneExt_payWf hmem
  have htcSub : UnivTcCicRuntimeWpCore.LkHeapTcWf cfg.M H_e :=
    lkExprSubHeap_tcWf hSub hwf hnd hPayR hmd
  refine ⟨cfg.M, H_e, addrsH, Fsub, aE, bE, regs, live, mR, hndH, hdomH, hwfH, hwfOH, htcSub,
    hmMH, hmSub, lkExprSubHeap_liveExpr ha, lkExprSubHeap_liveExpr hb,
    fun res regs' m' _ hm' hres => ?_⟩
  exact hQ res m' (fun h0 h2 => by
      rcases hres with rfl | rfl
      · by_cases heq : aE.eqv bE = true
        · exact heq
        · simp [heq] at h0
      · exact absurd rfl h2)
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
      hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
      hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩

end

private theorem khd_liveLitIn_det {H : LkHeapMap} (hwf : LkHeapWf H) {p : BitVec 64}
    {l1 l2 : LkLiteral} (h1 : LiveLitIn H p l1) (h2 : LiveLitIn H p l2) : l1 = l2 := by
  cases l1 with
  | natVal n1 =>
    cases l2 with
    | natVal n2 =>
      rcases h1 with ⟨p1, hc1, hn1⟩; rcases h2 with ⟨p2, hc2, hn2⟩
      rcases hc1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hc2 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · have hO : o1 = o2 := Option.some.inj (ho1.symm.trans ho2); subst hO
          have hP : p1 = p2 := by have h := hp1.symm.trans hp2; cases h; rfl
          subst hP
          exact congrArg LkLiteral.natVal (lkNatTwoZone_det (lkHeapWf_twoZoneWf hwf) hn1 hn2)
        · cases hpe
      · cases hpe
    | strVal _ =>
      rcases h1 with ⟨_, ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
      · rcases h2 with ⟨_, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · have hO : o1 = o2 := Option.some.inj (ho1.symm.trans ho2); subst hO; omega
        · cases hpe
      · cases hpe
  | strVal s1 =>
    cases l2 with
    | natVal _ =>
      rcases h1 with ⟨_, ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
      · rcases h2 with ⟨_, ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩⟩, _⟩
        · have hO : o1 = o2 := Option.some.inj (ho1.symm.trans ho2); subst hO; omega
        · cases hpe
      · cases hpe
    | strVal s2 =>
      rcases h1 with ⟨p1, hc1, hs1⟩; rcases h2 with ⟨p2, hc2, hs2⟩
      rcases hc1 with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hc2 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · have hO : o1 = o2 := Option.some.inj (ho1.symm.trans ho2); subst hO
          have hP : p1 = p2 := by have h := hp1.symm.trans hp2; cases h; rfl
          subst hP
          rcases hs1 with ⟨_, _, _, ⟨os1, _, _, _, hos1, _, hps1, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
          · rcases hs2 with ⟨_, _, _, ⟨os2, _, _, _, hos2, _, hps2, _⟩ | ⟨_, _, _, _, hpe, _⟩⟩
            · have hOs : os1 = os2 := Option.some.inj (hos1.symm.trans hos2); subst hOs
              have hBs : s1 = s2 := by
                have h : s1 ++ [0] = s2 ++ [0] := by
                  have hp := hps1.symm.trans hps2; injection hp
                exact List.append_inj_left' h rfl
              exact congrArg LkLiteral.strVal hBs
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

private theorem khd_lkStringMemAt_det {o : BitVec 64} {s1 s2 : List UInt8} {m : Mem 64}
    (h1 : Core.ProofsNameLevelCtors.lkStringMemAt o s1 m)
    (h2 : Core.ProofsNameLevelCtors.lkStringMemAt o s2 m) : s1 = s2 := by
  rcases h1 with ⟨hl1, F1, hm1⟩; rcases h2 with ⟨hl2, F2, hm2⟩
  have hv1 := loadVal_cell64 (R := bytes (o + 32#64) s1 ⋆ F1) (by fperm hm1)
  have hv2 := loadVal_cell64 (R := bytes (o + 32#64) s2 ⋆ F2) (by fperm hm2)
  have hbv : BitVec.ofNat 64 (s1.length + 1) = BitVec.ofNat 64 (s2.length + 1) :=
    Option.some.inj (hv1.symm.trans hv2)
  have hlen : s1.length = s2.length := by
    have ht := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at ht; omega
  have hb1 : m.loadBytes (o + 32#64) s1.length = some s1 :=
    loadBytes_sep_At (by omega) (by unfold bytes at hm1; fperm hm1)
  have hb2 : m.loadBytes (o + 32#64) s1.length = some s2 := by
    rw [hlen]; exact loadBytes_sep_At (by omega) (by unfold bytes at hm2; fperm hm2)
  exact Option.some.inj (hb1.symm.trans hb2)

public section

theorem khd_litEq_sem_ok {cfg rawBase extInv Ψ H R A F d k a lA b lB m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m)
    (ha : LiveLitIn H a lA) (hb : LiveLitIn H b lB)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → lA = lB) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_lit_eq" [i64, i64, i64] [i32] (cfg.pool, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.litEq_has
  dsimp only [lkLitEqSpec]
  have hwf := msReach_to_heapWf hm
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    exact hQ 1#32 fun _ => khd_liveLitIn_det hwf ha hb
  · rw [ite_eq_right hab]
    have hmpzB := msReach_to_mpzBound hm
    obtain ⟨regs, live, addrs, mR, F0, hnd, hdom, _, hpayWf, hmMH, hmR, _⟩ :=
      msReach_split_multiHeap_sub hm
    have hObjsM : (lkHeapObjsMem H addrs ⋆ (F0 ⋆ MultiHeapInv cfg.rt regs live)) m := by
      have h1 := sep_mono_r (fun _ h => h ▸ hmR) hmMH; fperm h1
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM ha
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hpayWf hObjsM hb
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwf hpayWf hmpzB hObjsM
    cases lA <;> cases lB
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [Runtime.ProofsMpzBridge.lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      refine ⟨n1, n2, Rnp, hRnp, ?_⟩
      by_cases hne : n1 = n2
      · subst hne; rw [ite_eq_left rfl, ite_eq_left (by decide)]; exact hQ 1#32 fun _ => rfl
      · rw [ite_eq_right hne, ite_eq_right (by decide)]; exact hQ 0#32 fun h => absurd rfl h
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 fun h => absurd rfl h
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]; exact hQ 0#32 fun h => absurd rfl h
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [Core.ProofsNameLevelCtors.lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; subst hsp
        exact hQ 1#32 fun _ => congrArg LkLiteral.strVal (khd_lkStringMemAt_det hs1 hs2)
      · rw [ite_eq_right hsp]
        refine ⟨s1, s2, hs1, hs2, ?_⟩
        by_cases hs : s1 = s2
        · subst hs; simp only [beq_self_eq_true, ↓reduceIte]; exact hQ 1#32 fun _ => rfl
        · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte]
          exact hQ 0#32 fun h => absurd rfl h

theorem khd_emptyPsetContains_spec {cfg : SfTcMemSafeCfg} {rawBase extInv P_inf H R A F d k}
    {a aE b bE m} {Q : Post [i32]}
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hEmpAt : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (hQ : ∀ r m', (r = 0#32 ∨ r = 2#32) →
      khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q (r, ()) m') :
    lkExprPsetContainsRcLeSpec (cfg.rt, cfg.pool, UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st,
      a, b, ()) m Q (fun _ _ _ _ => False) := by
  rcases hEmpAt with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ps := sfGetPset cs .defEq
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestPsetMem cs .defEq cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆
      ps.mem (UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprPsetHdrMem (UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  refine ⟨cfg.M, lkExprSubHeap H, H_real, fun _ => aE, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr ha, lkExprSubHeap_liveExpr hb,
    fun hc0 _ => absurd hC.2.2.1 hc0, fun r regs' m' _ hm' hret => ?_⟩
  have hr02 : r = 0#32 ∨ r = 2#32 := by
    rcases hret with rfl | rfl | ⟨_, ent, hent, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hC.2.2.2] at hent; cases hent
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  have hcore' := lkZoneCore_pack { w0 with regs := regs' }
    (F := LkPersistMem LkPersistMap.empty ⋆
      ps.mem (UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (UnivTcCicEnvWpInv.SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_pset_unfocus .defEq (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetPset cs .defEq ps = cs := rfl
  rw [hsetEq] at h3
  exact hQ r m' hr02 ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, by fperm h3⟩

theorem khd_mapFind_miss_spec {cfg : SfTcMemSafeCfg} {rawBase extInv P_inf H R A F d k}
    {slot : UnivTcCicEnvWpInv.SfCacheSlot} {e eE m} {Q : Post [i64]}
    (he : LiveExprIn H e eE)
    (hEmpAt : khdInvInf cfg rawBase extInv P_inf H R A F d k m)
    (hMiss : ∀ H_real cs, LkHeapWf H_real → khdCsEmptyWhnfDefEq cs →
      P_inf H_real (sfGetMap cs .inferOnly) →
      ∀ ent ∈ (sfGetMap cs slot).es, ent.state ≠ 0#32 →
        ∀ kE, LiveExprIn H_real ent.key kE → kE.eqv eE = false)
    (hQ : ∀ hit m', (hit = 0#64 ∨ hit = 2#64) →
      khdInvInf cfg rawBase extInv P_inf H R A F d k m' → Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hEmpAt with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ms := sfGetMap cs slot
  have hmsWf : ms.Wf ∧ SfMapSemOk (SfMemSafePairOk H_real) ms.es := by
    cases slot
    · exact ⟨hcsWf.1, hcsWf.2.2.1⟩
    · exact ⟨hcsWf.2.2.2.1, hcsWf.2.2.2.2.2.1⟩
    · exact ⟨hcsWf.2.2.2.2.2.2.1, hcsWf.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨hcsWf.2.2.2.2.2.2.2.2.2.1, hcsWf.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨hcsWf.2.2.2.2.2.2.2.2.2.2.2.2.1, hcsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestMapMem cs slot cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  have hEntInH : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ kE, LiveExprIn H ent.key kE ∧ LiveExprIn H_real ent.key kE := fun ent hmE hsE => by
    obtain ⟨kE, _, hk, _⟩ := hmsWf.2 ent hmE hsE
    obtain ⟨hkPos, _⟩ := sfMapSlotRc_pos_of_mem hmE hsE
    have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.key :=
      TwoZoneReach.root (by
        have h1 := hkPos
        have h2 := khd_mapRc_ge_slot cs slot ent.key
        unfold rcSupp msLocRc; dsimp only [ms] at h1 ⊢; omega)
    exact ⟨kE, liveExprIn_of_strictSub hSub hkR hk, hk⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap H) p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.M, lkExprSubHeap H, H_real, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr he,
    fun _ hne => ⟨(hmsWf.1.2.2.2 hne).1, (hmsWf.1.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      obtain ⟨kE, hk, _⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) ent.key ke := ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hr02 : ret = 0#64 ∨ ret = 2#64 := by
    rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, hEqv, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨kE, hkH, hkR⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) ent.key ke := ⟨kE, lkExprSubHeap_liveExpr hkH⟩
      have hKeyEq : keyOf ent.key = kE := by
        dsimp only [keyOf]; rw [dite_eq_left hex]
        exact lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf)
          (liveExprIn_mono (fun p o _ hp => ⟨o, hSub.1 p o (lkExprSubHeap_sub p o hp),
            rfl, rfl, rfl, rfl⟩) (Classical.choose_spec hex)) hkR
      rw [hKeyEq, hMiss H_real cs hwf hC hP ent hmE hsE kE hkR] at hEqv; cases hEqv
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  have hcore' := lkZoneCore_pack { w0 with regs := regs' }
    (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
  rw [hsetEq] at h3
  exact hQ ret m' hr02 ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, by fperm h3⟩

end

private theorem khd_allocMapUnion_insert_mid {rawBase A_ext b A : AllocMap}
    {p : BitVec 64} {c : Nat}
    (hR : rawBase p = none) (hE : A_ext p = none) (_hA : A p = none) :
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext (AllocMap.insert b p c))) A =
      AllocMap.insert (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A) p c := by
  funext q; unfold allocMapUnion
  by_cases hqp : q = p
  · subst hqp; simp [hR, hE, AllocMap.insert]
  · simp [AllocMap.insert, hqp]

private def khd_lkZoneCore_cast_ext {rt : BitVec 64} {H : LkHeapMap}
    {ext1 ext2 : AllocMap} (heq : ext1 = ext2)
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 ext2 0 := heq ▸ w

private theorem khd_lkZoneCore_cast_ext_fields {rt : BitVec 64} {H : LkHeapMap}
    {ext1 ext2 : AllocMap} (heq : ext1 = ext2)
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0) :
    (khd_lkZoneCore_cast_ext heq w).regs = w.regs ∧
    (khd_lkZoneCore_cast_ext heq w).live = w.live ∧
    (khd_lkZoneCore_cast_ext heq w).rm = w.rm ∧
    (khd_lkZoneCore_cast_ext heq w).addrs = w.addrs ∧
    (khd_lkZoneCore_cast_ext heq w).dsRest = w.dsRest ∧
    (khd_lkZoneCore_cast_ext heq w).dsCapBytes = w.dsCapBytes := by
  subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem khd_mpzOnReach_incAtN_pair {H_sub H : LkHeapMap} {roots : BitVec 64 → Prop}
    {x y : BitVec 64}
    (hSub : LkHeapStrictSub H_sub H roots) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap) (hmpz : LkHeapMpzBoundLe H)
    (hx : LkLiveObjAtH H_sub x) (hy : LkLiveObjAtH H_sub y) :
    LkHeapMpzBoundWfOnReach ((H.incAtN x 1).incAtN y 1) (fun q => roots q ∨ q = x ∨ q = y) := by
  have hB1 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hmpz hx
  have hle1 : H ⊆_heap H.incAtN x 1 := (lkHeapExt_of_incAtN H x).1
  have hsub1 : ∀ p o', H.incAtN x 1 p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
      o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
    unfold LkHeapMap.incAtN at hp'
    cases hx0 : H x with
    | none => rw [hx0] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
    | some ox =>
      rw [hx0] at hp'; by_cases hpx : p = x
      · subst hpx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
        exact ⟨ox, hx0, rfl, by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl,
          by simp only [lkIncRcN]; (repeat any_goals split) <;> rfl, rfl⟩
      · simp only [LkHeapMap.insert, hpx, ↓reduceIte] at hp'
        exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hwf1 : LkHeapWf (H.incAtN x 1) := fun p o' hp' =>
    let ⟨o0, h0, _⟩ := hsub1 p o' hp'; hwf p o0 h0
  have hpayWf1 : ∀ p o', H.incAtN x 1 p = some o' → o'.pay.Wf o'.hdr o'.cap := by
    intro p o' hp'
    obtain ⟨o0, h0, hpay, ht, hot, _, hcap⟩ := hsub1 p o' hp'
    have h0w := hpayWf p o0 h0; rw [hpay, hcap]
    cases hpo : o0.pay <;> simp only [hpo, LkObjPayload.Wf] at h0w ⊢
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2.1, h0w.2.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, hot.symm ▸ h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
    · exact ⟨ht.symm ▸ h0w.1, h0w.2⟩
  let H1_sub := lkHeapUnionReach H_sub (H.incAtN x 1) (fun q => roots q ∨ q = x)
  have hSub1 : LkHeapStrictSub H1_sub (H.incAtN x 1) (fun q => roots q ∨ q = x) :=
    lkHeapUnionReach_strictSub hSub hnd hwf1 hle1 hB1
  have hy1 : LkLiveObjAtH H1_sub y := by
    rcases hy with rfl | hsc | ⟨oy, hoy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨oy1, hoy1, _⟩ := hle1 y oy trivial (hSub.1 y oy hoy)
      exact Or.inr (Or.inr ⟨oy1, by
        unfold H1_sub lkHeapUnionReach; rw [ite_eq_left (Or.inl (by simp [hoy]))]; exact hoy1⟩)
  have hB2 := lkHeapMpzBoundWfOnReach_of_incAtN hSub1 hwf1 hpayWf1 hB1.1 hy1
  exact ⟨hB2.1, fun p o a s d ls c hr hp hpay => hB2.2 p o a s d ls c
    (heapReach_mono_root (fun q hq => by
      rcases hq with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) p hr) hp hpay⟩

public section

/-- Cache-preserving `lk_expr_map_insert` on `.inferOnly` when either `.inferOnly` is empty
(`cap = 0, es = []`) or `cap = 16, len ≤ 2` and no existing active entry is `.eqv` to `kEE`. -/
theorem khd_inferOnly_insert_noOvr_spec {cfg : SfTcMemSafeCfg} {rawBase extInv P1 P2 H R A F d k}
    {kE kEE vVal vEE m} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hm : khdInvInf cfg rawBase extInv P1 H R A F d k m)
    (hkLive : LiveExprIn H kE kEE) (hvLive : LiveExprIn H vVal vEE)
    (hCapLen : ∀ H_r ms, P1 H_r ms →
      (ms.cap = 0#64 ∧ ms.es = []) ∨
      (ms.cap = 16#64 ∧ ms.len.toNat ≤ 2 ∧
        ∀ e ∈ ms.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H_r e.key ke ∧ ke.eqv kEE = false))
    (hStepP : ∀ H_r H_r' ms ms', LkHeapWf H_r →
      (∀ e ∈ ms.es, e.state ≠ 0#32 → ∃ ke, LiveExprIn H_r e.key ke ∧ LiveExprIn H_r' e.key ke) →
      LiveExprIn H_r' kE kEE → P1 H_r ms → ms'.cap = 16#64 →
      ms'.len.toNat = (if ms.cap = 0#64 then 1 else ms.len.toNat + 1) →
      (∀ e ∈ ms'.es, e.state ≠ 0#32 →
        (e.key = kE ∧ e.val = vVal) ∨ (ms.cap ≠ 0#64 ∧ e ∈ ms.es ∧ e.state ≠ 0#32)) →
      P2 H_r' ms')
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      (r = 2#32 → khdInvInf cfg rawBase extInv (fun _ _ => True) H' R A F d k m') →
      (r ≠ 2#32 → khdInvInf cfg rawBase extInv P2 H' R A F d k m') →
      Q (r, ()) m') :
    lkExprMapInsertRcLeSpec lkDecExtCoreSpec
      (cfg.rt, cfg.pool, UnivTcCicEnvWpInv.SfCacheSlot.inferOnly.addr cfg.st, kE, vVal, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hP1, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
    hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩
  let slot : UnivTcCicEnvWpInv.SfCacheSlot := .inferOnly
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have hkLiveR : LiveExprIn H_real kE kEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hkLive
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hvLive
  let ms := sfGetMap cs slot
  have hmsW : ms.Wf := hcsWf.2.2.2.1
  have hmsS : SfMapSemOk (SfMemSafePairOk H_real) ms.es := hcsWf.2.2.2.2.2.1
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  have hcsMem : (cs.mem cfg.st ⋆
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆ Ftc)) m := by
    dsimp only [Ftc, extOf]; fperm hmem
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
      (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot hcsMem; dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (extOf cs.bufLive) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hAfter : ∀ (msA : SfMapState) (mA : Mem 64)
      (wA : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
        (extOf (sfSetMap cs slot msA).bufLive) 0),
      (∀ p, rawBase p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, A_ext p = none ∨ (sfSetMap cs slot msA).bufLive p = none) →
      (∀ p, allocMapUnion rawBase (allocMapUnion A_ext (sfSetMap cs slot msA).bufLive) p = none ∨
        A p = none) →
      sfTcCachesMapRc (sfSetMap cs slot msA) = sfTcCachesMapRc cs →
      SfMemSafeCachesWf H_real R_pin (sfSetMap cs slot msA) →
      msA.entries ≠ 0#64 → msA.cap = 16#64 →
      msA.len.toNat = (if ms.cap = 0#64 then 0 else ms.len.toNat) → msA.len.toNat < 16 →
      (∀ e ∈ msA.es, e.state ≠ 0#32 → ms.cap ≠ 0#64 ∧ e ∈ ms.es ∧
        ∃ ke, LiveExprIn H_real e.key ke ∧ ke.eqv kEE = false) →
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆ lkHeapObjsMem H_real wA.addrs ⋆
       lkRtMetaMem cfg.rt wA.rm ⋆ lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
       msA.mem (slot.addr cfg.st) ⋆ TcTail) mA →
      lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool (slot.addr cfg.st)
        kE vVal mA Q := by
    intro msA mA wA hdisjRCA hdisjECA hdisjBAA hrcEqA hcsA hneA hcapA hlenA hlenLt hNoEqvA hmA
    let csA := sfSetMap cs slot msA
    have hCA : khdCsEmptyWhnfDefEq csA := hC
    have hmsAW : msA.Wf := hcsA.2.2.2.1
    have hmsAZ : SfMapState01 msA.es := hcsA.2.2.2.2.1
    have hmsAS : SfMapSemOk (SfMemSafePairOk H_real) msA.es := hcsA.2.2.2.2.2.1
    have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => rfl
    let FtailA : Mem 64 → Prop :=
      lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
      unfold SfMapState.mem at hmA; dsimp only [FtailA]; fperm hmA :
      (MultiHeapInv cfg.rt wA.regs wA.live ⋆
       (lkRtMetaMem cfg.rt wA.rm ⋆ lkHeapObjsMem H_real wA.addrs ⋆
        lkExprMapHdrMem (slot.addr cfg.st) msA.entries msA.cap msA.len ⋆
        lkExprMapBufFoot msA.entries msA.cap msA.es msA.allocCap ⋆ FtailA)) mA)
    have hwfA : LkMapHeapRcWfLe cfg.M wA.live (lkExprSubHeap H) H_real wA.addrs :=
      ⟨wA.nd, wA.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
       lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
        let hw := wA.objWf p o (Or.inl hp)
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
         hw.2.2.2.2.2.2⟩⟩
    have hLocEq : (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) =
        fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [msLocRc, csA, hrcEqA]
    have hSubA : LkHeapStrictSub H H_real
        (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q)) := by
      rw [hLocEq]; exact hSub
    let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
      if h : ∃ ke, LiveExprIn (lkExprSubHeap H) p ke then Classical.choose h else .bvar 0
    have hSlotKeys : ∀ e ∈ msA.es, e.state ≠ 0#32 → e.keyHash = lkDataHash kEE.data →
        LiveExprIn (lkExprSubHeap H) e.key (keyOf e.key) := fun e he hs _ => by
      obtain ⟨ke, _, hkeR, _⟩ := hmsAS e he hs
      obtain ⟨hkPos, _⟩ := sfMapSlotRc_pos_of_mem he hs
      have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q)) e.key :=
        TwoZoneReach.root (by
          have h1 := hkPos
          have h2 := khd_mapRc_ge_slot csA slot e.key
          change UnivTcCicUnifiedWpBase.sfMapSlotRc msA.es e.key ≤ sfTcCachesMapRc csA e.key at h2
          dsimp only [rcSupp, msLocRc]; omega)
      have hkeH : LiveExprIn H e.key ke := liveExprIn_of_strictSub hSubA hkR hkeR
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) e.key ke := ⟨ke, lkExprSubHeap_liveExpr hkeH⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have mkExt : ∀ (regs' : List RegionEntry) (m' : Mem 64),
        (MultiHeapInv cfg.rt regs' wA.live ⋆ Eq mR) m' →
        (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf csA.bufLive) ⋆
         (msA.mem (slot.addr cfg.st) ⋆ TcTail)) m' := fun regs' m' hm' => by
      have h2 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
      have hcore := lkZoneCore_pack { wA with regs := regs' }
        (F := LkPersistMem LkPersistMap.empty ⋆ msA.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, FtailA] at h2 ⊢; unfold SfMapState.mem; fperm h2)
      exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
    have hStA : LkAlgHeapInvLe cfg.M H_real
        (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p) := by
      rw [hLocEq]; exact ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    have hLiveA := hStA.2.2.2.2.2.2.2
    refine ⟨cfg.M, lkExprSubHeap H, H_real, keyOf, kEE, wA.regs, wA.live, wA.rm, wA.addrs,
      msA.entries, msA.cap, msA.len, msA.es, msA.allocCap, FtailA, mR, hwfA,
      (by rw [hcapA]; decide), hneA, (hmsAW.2.2.2 hneA).1, (hmsAW.2.2.2 hneA).2.1,
      sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr hkLive, hSlotKeys,
      fun regs' m' _ hm' => by
        have hExt' := mkExt regs' m' hm'
        have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hExt'; fperm hExt')
        exact hQ 2#32 H m' (msStep_refl _ _ _)
          (fun _ => ⟨mF, mExt, mEnv, H_real, dyn, csA, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
            lctxNodes, hCA, trivial, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubA, hdisjRE, hdisjRCA,
            hdisjECA, hdisjBAA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
            hStA.2.2.2.2.2.2.1, hLiveA,
            hcsA, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
            by dsimp only [Ftc, csA, extOf] at hmCs ⊢; fperm hmCs⟩)
          (fun h => absurd rfl h),
      fun dst hdst regs' m2 hst0 _ hm2 => ?_,
      fun dst hdst regs' m2 hstNe hkh heqv _ _ => ?_⟩
    · have hm2Ext := mkExt regs' m2 hm2
      refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hkLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
      refine ⟨LkTwoZoneExtInv cfg.rt (H_real.incAtN kE 1) LkPersistMap.empty
          (extOf csA.bufLive) ⋆ TcTail,
        by unfold SfMapState.mem at hm3; fperm hm3,
        lkAlgLe_inc hSt1 (liveExprIn_liveObjAtH (liveExprIn_mono hle1 hvLiveR)) hm3
          fun m4 hle12 hSt2 hm4 => ?_⟩
      let H2 := (H_real.incAtN kE 1).incAtN vVal 1; have hle2 := hle1.trans hle12
      refine ⟨LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
        by unfold SfMapState.mem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
      let msNew : SfMapState :=
        { msA with len := msA.len + 1#64,
                   es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }
      let csNew := sfSetMap cs slot msNew
      have hlen1 : (msA.len + 1#64).toNat = msA.len.toNat + 1 := by
        have hlt := (hmsAW.2.2.2 hneA).2.1
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hWNew : msNew.Wf := by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
        refine ⟨by dsimp only [msNew]; rw [hlen1, hcapA]; change msA.len.toNat + 1 ≤ 16; omega,
          hmsAW.2.1,
          fun h0 => absurd h0 hneA, fun _ =>
          ⟨by simp [msNew, h1], h2, by
            dsimp only [msNew]; rw [hlen1]
            exact Nat.le_trans (mapCountUsed_set_empty msA.es dst hdst _ hst0)
              (Nat.succ_le_succ h3), h4, h5, h6⟩⟩
      have hZNew : SfMapState01 msNew.es := fun e he => by
        rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp [msNew]
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)]
          exact hmsAZ (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _)
      have hSNew0 : SfMapSemOk (SfMemSafePairOk H_real) msNew.es := by
        intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
        by_cases hjd : j = dst
        · subst hjd; simp only [msNew, List.getElem_set_self]; exact ⟨kEE, vEE, hkLiveR, hvLiveR⟩
        · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact hmsAS (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst
      have hcsNew0 : SfMemSafeCachesWf H_real R_pin csNew := by
        rcases hcsA with ⟨w1, z1, s1, _, _, _, w3, z3, s3, w4, z4, s4, w5, z5, s5,
          w6, z6, s6, r6, w7, z7, s7, r7, hSl⟩
        exact ⟨w1, z1, s1, hWNew, hZNew, hSNew0, w3, z3, s3, w4, z4, s4, w5, z5, s5,
          w6, z6, s6, r6, w7, z7, s7, r7, hSl⟩
      have hblNew : csNew.bufLive = csA.bufLive := by
        dsimp only [csNew]; rw [← hcsSetId msNew]
        exact sfTcCaches_bufLive_same_map rfl rfl
      have hrcNewEq : sfTcCachesMapRc csNew = rcAdd1 (rcAdd1 (sfTcCachesMapRc csA) kE) vVal := by
        have hlenIgn : sfTcCachesMapRc csNew = sfTcCachesMapRc (sfSetMap csA slot
            { msA with es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }) := rfl
        rw [hlenIgn]
        exact sfTcCaches_mapRc_update_empty csA slot hdst hst0 kE vVal _ (fun _ => rfl)
      have hSt2Eq : rcAdd1 (rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
            rcFull cfg.R_env R p) kE) vVal =
          fun p => (msLocRc dyn csNew R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
        funext p; simp only [msLocRc]; rw [hrcNewEq]; simp only [rcAdd1]; omega
      have hB2Raw := khd_mpzOnReach_incAtN_pair hSubA hwf hnd hpayWf hmpzLe
        (liveExprIn_liveObjAtH hkLive) (liveExprIn_liveObjAtH hvLive)
      have hB2 : LkHeapMpzBoundWfOnReach H2
          (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
            rcFull cfg.R_env R q)) :=
        ⟨hB2Raw.1, fun p o a s d ls c hr hp hpay => hB2Raw.2 p o a s d ls c
          (heapReach_mono_root (fun q hq => by
            rw [← hSt2Eq] at hq
            by_cases hqv : q = vVal
            · exact Or.inr (Or.inr hqv)
            · by_cases hqk : q = kE
              · exact Or.inr (Or.inl hqk)
              · left; unfold rcSupp rcAdd1 at hq; simp only [hqv, hqk, ↓reduceIte] at hq; exact hq)
            p hr) hp hpay⟩
      let H2_sub := lkHeapReachPart H2
        (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
      have hSub2 := lkHeapReachPart_strictSub hB2
      have hst2 : MsStep cfg.R_env R H H2_sub :=
        lkHeapStrictSub_msStep hSubA hle2.to_on fun q hq => by
          rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> split <;> omega
      have hdisjRCNew : ∀ p, rawBase p = none ∨ csNew.bufLive p = none := by
        rw [hblNew]; exact hdisjRCA
      have hdisjECNew : ∀ p, A_ext p = none ∨ csNew.bufLive p = none := by
        rw [hblNew]; exact hdisjECA
      have hdisjBANew : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext csNew.bufLive) p = none ∨
          A p = none := by rw [hblNew]; exact hdisjBAA
      have hm5Cs : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csNew.bufLive) ⋆
          (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csNew.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
          m5 := by
        rw [hblNew]
        have h1 := sfTcCaches_map_unfocus slot (by
          unfold SfMapState.mem; dsimp only [msNew]; dsimp only [TcTail] at hm5; fperm hm5 :
          (msNew.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
            (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m5)
        dsimp only [csNew, Ftc, extOf] at h1 ⊢; fperm h1
      have hLiveNew0 : ∀ p, rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p := fun p hp => by
        rw [← hSt2Eq] at hp; by_cases hpv : p = vVal
        · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
        · by_cases hpk : p = kE
          · subst hpk; exact liveExprIn_liveObjAtH hkLiveR
          · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, hpk, ↓reduceIte] at hp ⊢; omega)
      have hP2New : P2 H2 msNew := by
        refine hStepP H_real H2 ms msNew hwf (fun e he hs => ?_) (liveExprIn_mono hle2 hkLiveR)
          hP1 hcapA (by dsimp only [msNew]; rw [hlen1, hlenA]; split <;> omega) ?_
        · obtain ⟨ke, _, hke, _⟩ := hmsS e he hs
          exact ⟨ke, hke, liveExprIn_mono hle2 hke⟩
        · intro e he hs
          rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
          by_cases hjd : j = dst
          · subst hjd; simp only [msNew, List.getElem_set_self]; exact Or.inl ⟨trivial, trivial⟩
          · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hs ⊢
            have hm0 := hNoEqvA _ (List.getElem_mem _) hs
            exact Or.inr ⟨hm0.1, hm0.2.1, hs⟩
      have hSt2' : LkAlgHeapInvLe cfg.M H2
          (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q) := by
        rw [← hSt2Eq]; exact hSt2
      exact hQ 1#32 H2_sub m5 (msStep_mask hst2) (fun h => absurd h (by decide)) fun _ =>
        khd_repack_sameCs_direct (cs := csNew) extMono hC hP2New hmF hAF hFr hmExt hmEnv hRaw
          hdisjRE hdisjRCNew hdisjECNew hdisjBANew hnd hLiveNew0 hcsNew0 hfl herr0 hlen hch hlp
          hng hngIdx hle2.to_on hSt2' hSub2 hm5Cs
    · exfalso
      have hMem := List.getElem_mem hdst
      obtain ⟨_, _, ke, hkeR, hneq⟩ := hNoEqvA _ hMem hstNe
      have hKeyLive := hSlotKeys _ hMem hstNe hkh
      have hKeyEq : keyOf (msA.es[dst]'hdst).key = ke :=
        lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf)
          (liveExprIn_mono (fun p o _ hp => ⟨o, hSub.1 p o (lkExprSubHeap_sub p o hp),
            rfl, rfl, rfl, rfl⟩) hKeyLive) hkeR
      rw [hKeyEq, hneq] at heqv; cases heqv
  have hmUnp0 : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkRtMetaMem cfg.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  refine ⟨ms.entries, ms.cap, ms.len, _, by unfold SfMapState.mem at hmUnp0; fperm hmUnp0, ?_⟩
  rcases hCapLen H_real ms hP1 with ⟨hc0, hes0⟩ | ⟨hc16, hlen2, hNoEqv⟩
  · rw [ite_eq_left hc0]
    have hent0 : ms.entries = 0#64 := hmsW.2.1.mpr hc0
    let RReh : Mem 64 → Prop := lkHeapObjsMem H_real w0.addrs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
      lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ TcTail
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun h0 => absurd hent0 h0,
      by unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0,
      fun ok m1 hbr => ?_⟩
    rcases hbr with ⟨rfl, _, hm1⟩ | ⟨rfl, hnc0, hpow0, _, hlenLt, regs1, ne, newEs, newAllocCap,
        _, hne0, _, hnone, hfit, hle64, hnelen, hcntEq, hstNew, hmemNew, hrcNew, hacNew, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      have hm1Full := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, RReh] at hm1 ⊢; unfold SfMapState.mem; fperm hm1)
      have hmExt1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hm1Full)⟩
      have hmCs1 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt1; fperm hmExt1)
      have hsetEq : sfSetMap cs slot ms = cs := rfl
      rw [hsetEq] at hmCs1
      exact hQ 2#32 H m1 (msStep_refl _ _ _)
        (fun _ => ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
          lctxNodes, hC, trivial, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
          hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
          hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
          by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1⟩)
        (fun h => absurd rfl h)
    · dsimp only; rw [ite_eq_right (by decide)]
      let ms1 : SfMapState := ⟨ne, 16#64, ms.len, newEs, newAllocCap⟩
      have hlen0 : ms.len.toNat = 0 := by
        have h := hmsW.1; rw [hc0] at h; change ms.len.toNat ≤ 0 at h; omega
      have hAllZ : ∀ e ∈ newEs, e.state = 0#32 := fun e he => by
        rcases hstNew e he with h0 | h1
        · exact h0
        · exfalso
          have h := (hmemNew e.key e.val e.keyHash).mp ⟨e, he, h1, rfl, rfl, rfl⟩
          exact h.1 hent0
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hnc0⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hnelen, by dsimp only [ms1]; decide,
           by rw [hcntEq, ite_eq_left hent0]; exact Nat.zero_le _, hfit, hle64,
           by dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk (SfMemSafePairOk H_real) newEs := fun e he hs =>
        absurd (hAllZ e he) hs
      have hNotInU : extOf cs.bufLive ne = none := by
        cases h : extOf cs.bufLive ne with
        | none => rfl | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNotInParts : rawBase ne = none ∧ A_ext ne = none ∧ cs.bufLive ne = none ∧
          A ne = none := by
        dsimp only [extOf] at hNotInU
        rw [allocMapUnion_none_iff, allocMapUnion_none_iff, allocMapUnion_none_iff] at hNotInU
        exact ⟨hNotInU.1.1, hNotInU.1.2.1, hNotInU.1.2.2, hNotInU.2⟩
      have hbl1 : (sfSetMap cs slot ms1).bufLive =
          AllocMap.insert cs.bufLive ne newAllocCap := by
        let ins (a : AllocMap) (p : BitVec 64) (c : Nat) : AllocMap :=
          if p = 0#64 then a else AllocMap.insert a p c
        have hnotIn : cs.bufLive ne = none := hNotInParts.2.2.1
        have hne_nz : ∀ (a : AllocMap) (p : BitVec 64) (c : Nat), ins a p c ne = none →
            p ≠ ne ∧ a ne = none := by
          intro a p c h; dsimp only [ins] at h
          by_cases hp0 : p = 0#64
          · rw [ite_eq_left hp0] at h; exact ⟨fun he => hne0 (he ▸ hp0), h⟩
          · rw [ite_eq_right hp0] at h
            by_cases hpe : p = ne
            · subst hpe; simp [AllocMap.insert] at h
            · simp [AllocMap.insert, Ne.symm hpe] at h; exact ⟨hpe, h⟩
        unfold SfTcCaches.bufLive at hnotIn
        change ins (ins (ins (ins (ins (ins (ins AllocMap.empty
          cs.mInfer.entries cs.mInfer.allocCap) cs.mInferOnly.entries cs.mInferOnly.allocCap)
          cs.mWhnf.entries cs.mWhnf.allocCap) cs.mWhnfCore.entries cs.mWhnfCore.allocCap)
          cs.mUnfold.entries cs.mUnfold.allocCap) cs.pDefEq.entries cs.pDefEq.allocCap)
          cs.pFail.entries cs.pFail.allocCap ne = none at hnotIn
        obtain ⟨h1, hnotIn⟩ := hne_nz _ _ _ hnotIn
        obtain ⟨h2, hnotIn⟩ := hne_nz _ _ _ hnotIn
        obtain ⟨h3, hnotIn⟩ := hne_nz _ _ _ hnotIn
        obtain ⟨h4, hnotIn⟩ := hne_nz _ _ _ hnotIn
        obtain ⟨h5, hnotIn⟩ := hne_nz _ _ _ hnotIn
        have hcomm : ∀ (a : AllocMap) (p : BitVec 64) (c : Nat), p ≠ ne →
            ins (AllocMap.insert a ne newAllocCap) p c =
              AllocMap.insert (ins a p c) ne newAllocCap := by
          intro a p c hp; funext q; dsimp only [ins]
          by_cases hp0 : p = 0#64
          · simp [hp0]
          · rw [ite_eq_right hp0, ite_eq_right hp0]
            by_cases hq : q = ne
            · subst hq; simp [AllocMap.insert, Ne.symm hp]
            · simp [AllocMap.insert, hq]
        have hmid : ins (ins AllocMap.empty cs.mInfer.entries cs.mInfer.allocCap) ne newAllocCap =
            AllocMap.insert (ins (ins AllocMap.empty cs.mInfer.entries cs.mInfer.allocCap)
              cs.mInferOnly.entries cs.mInferOnly.allocCap) ne newAllocCap := by
          have hent0' : cs.mInferOnly.entries = 0#64 := hent0
          dsimp only [ins]; rw [ite_eq_right hne0, ite_eq_left hent0']
        change ins (ins (ins (ins (ins (ins (ins AllocMap.empty
          cs.mInfer.entries cs.mInfer.allocCap) ne newAllocCap)
          cs.mWhnf.entries cs.mWhnf.allocCap) cs.mWhnfCore.entries cs.mWhnfCore.allocCap)
          cs.mUnfold.entries cs.mUnfold.allocCap) cs.pDefEq.entries cs.pDefEq.allocCap)
          cs.pFail.entries cs.pFail.allocCap =
          AllocMap.insert (ins (ins (ins (ins (ins (ins (ins AllocMap.empty
          cs.mInfer.entries cs.mInfer.allocCap) cs.mInferOnly.entries cs.mInferOnly.allocCap)
          cs.mWhnf.entries cs.mWhnf.allocCap) cs.mWhnfCore.entries cs.mWhnfCore.allocCap)
          cs.mUnfold.entries cs.mUnfold.allocCap) cs.pDefEq.entries cs.pDefEq.allocCap)
          cs.pFail.entries cs.pFail.allocCap) ne newAllocCap
        rw [hmid, hcomm _ _ _ h5, hcomm _ _ _ h4, hcomm _ _ _ h3, hcomm _ _ _ h2, hcomm _ _ _ h1]
      have hdisjRC1 : ∀ q, rawBase q = none ∨ (sfSetMap cs slot ms1).bufLive q = none := fun q => by
        rw [hbl1]; by_cases hqn : q = ne
        · subst hqn; exact Or.inl hNotInParts.1
        · simp only [AllocMap.insert, hqn, ↓reduceIte]; exact hdisjRC q
      have hdisjEC1 : ∀ q, A_ext q = none ∨ (sfSetMap cs slot ms1).bufLive q = none := fun q => by
        rw [hbl1]; by_cases hqn : q = ne
        · subst hqn; exact Or.inl hNotInParts.2.1
        · simp only [AllocMap.insert, hqn, ↓reduceIte]; exact hdisjEC q
      have hdisjBA1 : ∀ q, allocMapUnion rawBase
          (allocMapUnion A_ext (sfSetMap cs slot ms1).bufLive) q = none ∨ A q = none := fun q => by
        rw [hbl1]; by_cases hqn : q = ne
        · subst hqn; exact Or.inr hNotInParts.2.2.2
        · simp only [allocMapUnion, AllocMap.insert, hqn, ↓reduceIte]; exact hdisjBA q
      have hblU1 : extOf (sfSetMap cs slot ms1).bufLive =
          AllocMap.insert (extOf cs.bufLive) ne newAllocCap := by
        dsimp only [extOf]; rw [hbl1]
        exact khd_allocMapUnion_insert_mid hNotInParts.1 hNotInParts.2.1 hNotInParts.2.2.2
      have hrc1 : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        have hEqEs : ∀ q, UnivTcCicUnifiedWpBase.sfMapSlotRc newEs q =
            UnivTcCicUnifiedWpBase.sfMapSlotRc ms.es q := fun q => by
          rw [hrcNew q, ite_eq_left hent0, hes0]; rfl
        funext p; have h1 := sfTcCaches_mapRc_set cs slot ms1 p; have h2 := hEqEs p
        dsimp only [ms1, ms] at h1 h2 ⊢; omega
      have hcs1 : SfMemSafeCachesWf H_real R_pin (sfSetMap cs slot ms1) := by
        rcases hcsWf with ⟨w1, z1, s1, _, _, _, w3, z3, s3, w4, z4, s4, w5, z5, s5,
          w6, z6, s6, r6, w7, z7, s7, r7, hSl⟩
        exact ⟨w1, z1, s1, hW1, hstNew, hS1, w3, z3, s3, w4, z4, s4, w5, z5, s5,
          w6, z6, s6, r6, w7, z7, s7, r7, ⟨hSl.1, fun _ => ⟨hpow0, hacNew⟩, hSl.2.2⟩⟩
      have hblU1' : extOf (sfSetMap cs slot ms1).bufLive =
          (if ms.entries = 0#64 then AllocMap.insert (extOf cs.bufLive) ne newAllocCap
           else (AllocMap.insert (extOf cs.bufLive) ne newAllocCap).erase ms.entries) := by
        rw [ite_eq_left hent0]; exact hblU1
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone
        (fun h => absurd hent0 h) (F' := ms1.mem (slot.addr cfg.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1, RReh] at hm1 ⊢; fperm hm1)
      let w1 := khd_lkZoneCore_cast_ext hblU1'.symm w1Raw
      refine hAfter ms1 m1 w1 hdisjRC1 hdisjEC1 hdisjBA1 hrc1 hcs1 hne0 rfl
        (by rw [ite_eq_left hc0]; exact hlen0) (by dsimp only [ms1]; omega)
        (fun e he hs => absurd (hAllZ e he) hs) ?_
      have hcastF := khd_lkZoneCore_cast_ext_fields hblU1'.symm w1Raw
      rw [hcastF.1, hcastF.2.1, hcastF.2.2.1, hcastF.2.2.2.1, hcastF.2.2.2.2.1, hcastF.2.2.2.2.2]
      dsimp only [w1Raw, lkZoneCore_swap_ext, RReh] at hm1 ⊢
      unfold SfMapState.mem; dsimp only [ms1]; fperm hm1
  · have hne16 : ms.cap ≠ 0#64 := by rw [hc16]; decide
    rw [ite_eq_right hne16]
    have hNoReh : ms.cap.ult ((ms.len + 1#64) * 2#64) = false := by
      rw [hc16]; unfold BitVec.ult; simp only [decide_eq_false_iff_not, Nat.not_lt]
      have ha1 : (ms.len + 1#64).toNat = ms.len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hmul : ((ms.len + 1#64) * 2#64).toNat = (ms.len.toNat + 1) * 2 := by
        rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmul]; change (ms.len.toNat + 1) * 2 ≤ 16; omega
    rw [ite_eq_right (by rw [hNoReh]; decide)]
    have hne0 : ms.entries ≠ 0#64 := fun h => hne16 (hmsW.2.1.mp h)
    have hsetEq : sfSetMap cs slot ms = cs := rfl
    refine hAfter ms m w0 (hsetEq.symm ▸ hdisjRC) (hsetEq.symm ▸ hdisjEC)
      (hsetEq.symm ▸ hdisjBA) (by rw [hsetEq]) (hsetEq.symm ▸ hcsWf) hne0 hc16
      (by rw [ite_eq_right hne16]) (by omega)
      (fun e he hs => ⟨hne16, he, hNoEqv e he hs⟩) hmUnp0

end

private theorem khd_ui8_eq_of_setWidth32 (b c : UInt8) (v : BitVec 32)
    (h1 : b.toBitVec.setWidth 32 = v) (h2 : c.toBitVec.setWidth 32 = v) : b = c := by
  have hbv : b.toBitVec = c.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat (h1.trans h2.symm)
    have hbL := b.toBitVec.isLt; have hcL := c.toBitVec.isLt
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : b.toBitVec.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toBitVec.toNat < 2 ^ 32)] using ht
  cases b; cases c; exact congrArg UInt8.ofBitVec hbv

private theorem khd_bytes_eq_bool {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x000000006C6F6F42#64 0#64) : bs = "Bool".toUTF8.toList := by
  obtain ⟨hlen, hall⟩ := h
  have h1 : bs = [0x42, 0x6F, 0x6F, 0x6C] := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi1 _
    have hchk : ∀ j : Nat, (hj : j < 4) →
        (([0x42, 0x6F, 0x6F, 0x6C] : List UInt8)[j]'hj).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) 0x000000006C6F6F42#64 0#64 := by decide
    exact khd_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))
  rw [h1, Spec.byteArray_toList_eq_data_toList]; decide

private theorem khd_bytes_eq_true {bs : List UInt8}
    (h : lkBytesMatchU64Le bs 4 0x0000000065757274#64 0#64) : bs = "true".toUTF8.toList := by
  obtain ⟨hlen, hall⟩ := h
  have h1 : bs = [0x74, 0x72, 0x75, 0x65] := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi1 _
    have hchk : ∀ j : Nat, (hj : j < 4) →
        (([0x74, 0x72, 0x75, 0x65] : List UInt8)[j]'hj).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) 0x0000000065757274#64 0#64 := by decide
    exact khd_ui8_eq_of_setWidth32 _ _ _ (hall i (hlen ▸ hi1)) (hchk i (hlen ▸ hi1))
  rw [h1, Spec.byteArray_toList_eq_data_toList]; decide

public section

theorem khd_isBoolTrue_sem_ok {cfg rawBase extInv Ψ H R A F d k e eE m} {Q : Post [i32]}
    (hm : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ us, eE = .const (.str (.str .anonymous "Bool".toUTF8.toList)
        "true".toUTF8.toList) us) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  have hinv := msReach_to_liveHeapInv hm
  dsimp only [TypeChecker.EngineWpState2.lkTcIsBoolTrueSpec, TypeChecker.EngineWpState.lkCps]
  refine liveExprIn_lkObjTagSpec hinv he ?_; dsimp only
  cases eE with
  | const nm us =>
    have h4 : BitVec.ofNat 32 (lkExprTag (LkExpr.const nm us)) = 4#32 := rfl
    rw [h4, ite_eq_right (by decide)]
    rcases he with ⟨nmp, _, hc, hnm, _, _⟩
    refine liveCtor_ctorGetSpec hinv hc (i := 0) (by simp) (by decide) ?_
    simp only [List.getElem_cons_zero]
    cases nm with
    | anonymous =>
      have hnm1 : nmp = 1#64 := hnm; subst hnm1
      rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
    | str pre bs =>
      rcases hnm with ⟨prep, sp, hcNm, hpre, hbs⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine UnivTcCicEnvWpState.liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGetSpec hinv hcNm (i := 0) (by simp) (by decide) ?_
      simp only [List.getElem_cons_zero]
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isB hB => ?_; dsimp only
      by_cases hB0 : isB = 0#32
      · rw [ite_eq_left hB0]; exact hQ 0#32 fun h => absurd rfl h
      · rw [ite_eq_right hB0]
        obtain ⟨bsB, hpreEq, hMB⟩ := hB hB0
        have hBool : bsB = "Bool".toUTF8.toList := khd_bytes_eq_bool hMB
        refine liveCtor_ctorGetSpec hinv hcNm (i := 1) (by simp) (by decide) ?_
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact lkAlg_liveStr_eqU64Le hinv hbs (by decide) fun r hr =>
          hQ r fun hrNe => ⟨us, by
            have hTr : bs = "true".toUTF8.toList := khd_bytes_eq_true (hr hrNe)
            rw [hpreEq, hBool, hTr]⟩
    | num _ _ =>
      rcases hnm with ⟨_, _, hcNm, _, _⟩
      have hnmEv : (nmp &&& 1#64) = 0#64 := by
        have hns := hcNm.2.1; unfold isTaggedScalar at hns; simpa using hns
      rw [ite_eq_right (by simp [hnmEv])]
      refine UnivTcCicEnvWpState.liveCtor_objTag hinv hcNm (by decide) ?_; dsimp only
      rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    split
    · exact hQ 0#32 fun h => absurd rfl h
    · rename_i h4; dsimp only [lkExprTag] at h4; exact absurd h4 (by decide)

theorem khd_normZero_sem_ok {cfg rawBase extInv P_inf Ψ H R A F d k u uE m} {Q : Post [i32]}
    (hm : khdInvInf cfg rawBase extInv P_inf H R A F d k m) (hu : LiveLevelIn H u uE)
    (hQ : ∀ z m', khdInvInf cfg rawBase extInv P_inf H R A F d k m' →
      (z ≠ 2#32 → z ≠ 0#32 → uE.isAlwaysZero = true) → Q (z, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_level_normalizes_to_zero" [i64, i64] [i32]
      (cfg.rt, u, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_asm (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.normZero_has
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  obtain ⟨regs, live, addrsH, mR, _, _, hdomH, _, hwfOH, hmMH, hmR, _, hRep⟩ :=
    lkAlgLe_split_multiHeap_sub hwf hSub.1 hSub.2.1 hmem
  refine ⟨LiveNatIn H, uE, regs, live, mR, hmMH,
    lkHeapObjsMem_to_levelMemAt hdomH hwfOH hmR hu, fun res regs' m' _ hm' hres => ?_⟩
  refine hQ res m'
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hC, hP, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
     hch, hlp, hng, hngIdx, hRep regs' m' hm'⟩ fun hne2 hne0 => ?_
  rcases hres with rfl | rfl
  · cases hz : uE.isAlwaysZero with
    | true => rfl
    | false => rw [hz] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

end

#assert_std3 khdInvInf_to_cs
#assert_std3 khdInvInf_to_inv
#assert_std3 khdInvInf_of_cs
#assert_std3 khdInvInf_mono_Pinf
#assert_std3 khdInvInf_fuel_le
#assert_std3 khd_msReach_live_mask
#assert_std3 khd_msStep_mask_trans
#assert_std3 khd_msStep_mask_trans_add1
#assert_std3 khd_extInv_mono
#assert_std3 khd_extInv_framed
#assert_std3 khdPinfMono_true
#assert_std3 khdPinfMono_empty
#assert_std3 khdPinfMono_avoidConst
#assert_std3 khd_twoZoneExt_payWf
#assert_std3 khd_rcAdd1_eq
#assert_std3 khd_repack_sameCs_direct
#assert_std3 khd_repack_sameCs
#assert_std3 khd_rdErr
#assert_std3 khd_recExit
#assert_std3 khd_inc_ok
#assert_std3 khd_dec1_ok
#assert_std3 khd_dec_ok
#assert_std3 khd_setErr0_sameH
#assert_std3 khd_setErr_ok
#assert_std3 khd_ensureErr_ok
#assert_std3 khd_failOom_ok
#assert_std3 khd_exprEqv_ok
#assert_std3 khd_litEq_sem_ok
#assert_std3 khd_emptyPsetContains_spec
#assert_std3 khd_mapFind_miss_spec
#assert_std3 khd_inferOnly_insert_noOvr_spec
#assert_std3 khd_isBoolTrue_sem_ok
#assert_std3 khd_normZero_sem_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
