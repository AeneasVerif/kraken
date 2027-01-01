/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileTcApps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileCall5
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbExec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`hToCic` Live Kissat Single-File Theorem Checking — Shard 5a:
  All 5 Real Compiled `lk_sf_v2_ad_*` TC Adapter Calls over `KfAdPreInv`
  (`SingleFile/UnivV2LiveKissatFileAd`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Lifts all 5 real compiled `semL2 Γ1b` TC entrypoints (`TcApps` + `Call5`) directly through
`lk_sf_v2_alloc_tc` / `lk_sf_v2_free_tc` into **`sfV2AdTcEnv ro Ψ semL2 Γ1b`** over `KfAdPreInv`
(with **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO `hPrfTy`, ZERO `TcLower*InvH`**):
1. `kf_adCheck_thmType_ok` (`lk_sf_v2_ad_check` on `kfUnsatThmType claimRet` → `.sort .zero`),
2. `kf_adEnsureSort_prop_ok` (`lk_sf_v2_ad_ensure_sort` on `(.sort .zero, kfUnsatThmType)`),
3. `kf_adIsProp_thmType_ok` (`lk_sf_v2_ad_is_prop` on `kfUnsatThmType` → `1#32`),
4. `kf_adCheck_thmVal_ok` (`lk_sf_v2_ad_check` on `kfUnsatThmVal` → `kfUnsatValTy`),
5. **`kf_adIsDefEq_valTy_thmType_liveHit_ok`** (`lk_sf_v2_ad_is_def_eq` with REAL LIVE Kissat
   Mode-V `bv_solve_bytes_buf` HIT → Full-CIC `IsDefEqCastB ... (kfUnsatValTyV claimRet)
   (kfUnsatThmTypeV claimRet) (.sort .zero)`!).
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
    throwError "SingleFile.UnivV2LiveKissatFileAd leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileAd

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.ProofsWhnf
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (SpecMono lkCps lkTcEnvVerTag)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinMulti KissatWitness
open FullWpL3Plain (sfCtxMem)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp (UnivModeVBlob Bag)
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov
  lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn
  liveFootprint_reach LkHeapMpzWf LkRcInv)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcTotalTermBase (SfTcMemSafeCfg MsStep msStep_refl rcUnitOpt RcReachMs
  SfMemSafeCachesWf sfMemSafeCachesWf_mono_on diagRc)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapStrictSub_to_mpzOnReach msTcFixedMem SfEnvCovPinned
  RawBaseFramedIn SfTcMemSafeInvAtMemReachEx msReachEx_extFramed)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff msStep_mask)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open NativeBinWp (lkSfNativeBinsCodeSpec)
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel
  lkSfV2ClampMrd_bounds lkSfV2ClampFuel_bounds)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase
  (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono lkTcClearErrExtCoreSpec
   SfV2AdPreInv sfV2AdBridge_tcInit_mono
   sfV2AdBridge_tcMem_to_region120 sfV2AdBridge_writeOptU32_step sfV2AdBridge_extFramed_pre)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2KissatSoundCb
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_extInv_framed)
open UnivV2LiveKissatToCicBase (V2KissatPinnedEnvRecsOk)
open UnivV2LiveKissatFileBase
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileTcApps
open UnivV2LiveKissatFileCall5
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. `KfAdPreInv`, `kfaMkCfg`, & `alloc_tc` / `free_tc` Round-Trip -/

/-- Exact `SfTcMemSafeCfg` constructor carrying custom `envPin : Mem 64 → Prop` (used for both
`lkEnvCovPinsCacheSound` and `LkEnvProbeWf`!). -/
@[expose] public def kfaMkCfg (rt envP envVer stRaw tcRaw hooks : BitVec 64)
    (safety : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat) (envPin : Mem 64 → Prop)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) :
    SfTcMemSafeCfg :=
  { tc := tcRaw, st := stRaw, rt := rt, pool := 0#64, envP := envP, envVer := envVer,
    hooks := hooks, defSafety := safety, lkenv := lkenv, R_env := R_env,
    natMax := 134217728#64, M := 0, tc8Ne := htc8, rtNe := hrtNe, envPNe := henvNe,
    natMaxLt := by unfold Runtime.Spec.lkMaxMpzLimbs; decide,
    mGe := Or.inl rfl, recArityLt := hRecAr, envMemPin := envPin, heapEnvPin := fun _ => True }

/-- Pre-`lk_sf_v2_alloc_tc` V2 adapter state carrying `KfCacheInv` on `cs` AND `envPin` on `mEnv`
(exact refinement of `SfV2AdPreInv` with `M = 0`, `pool = 0#64`). -/
@[expose] public def KfAdPreInv (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (rt envP envVer stRaw ctxRaw hooks mrd fuel : BitVec 64)
    (le pad : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat) (rawBase : AllocMap)
    (envPin : Mem 64 → Prop)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envP ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  ∃ (mF mExt mEnv : Mem 64) (H_sub H_real : LkHeapMap) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    H = lkHeapMaskTwoZone H_sub ∧
    KfCacheInv bud env oc lkenv H_real cs ∧
    F mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
    extInv H_real R_ext A_ext mExt ∧
    lkEnvLiveMemVerCov H_real R_env envP envVer lkenv mEnv ∧ envPin mEnv ∧
    (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
    LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
    (∀ p, rawBase p = none ∨ A_ext p = none) ∧
    (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
    (∀ p, A_base p = none ∨ A p = none) ∧
    LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
    (∀ p e, LiveExprIn H_real p e → TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 0 ∧
      LkExprEmptyMData e) ∧
    LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
    (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
    LkRcInv H_real R_tot ∧
    (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
    SfMemSafeCachesWf H_real R_pin cs ∧
    LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
    (LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
     sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
     Eq mEnv ⋆ Eq mExt ⋆ Eq mF) m

private theorem kfa_payWf {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap := by
  obtain ⟨_, _, _, _, ⟨_, hZP⟩, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hZP
  rcases hC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _, _⟩
  exact fun p o hp => (hcore p o (Or.inl hp)).2.2.2.2.2.1

public theorem kfa_pre_live_mask
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
    R_env rawBase envPin extInv H R A F m}
    (h : KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F m) :
    LkHeapNoDanglingH H ∧ ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H q := by
  rcases h with ⟨_, _, _, _, _, _, _, _, H_sub, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, hHeq,
    _, _, _, _, _, _, _, _, hSub, _, _, _, _, hwf, hnd, _, _, _, _, _, hLive, _, _, _, hmem⟩
  subst hHeq
  refine ⟨UnivMpzBoundLeReach.lkHeapMaskTwoZone_noDangling hSub hwf hnd
    (kfa_payWf (by fperm hmem)), fun q hq => ?_⟩
  have hqTot : rcSupp (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p +
      rcUnit ngPfx p) + R_ext p) + rcFull R_env R p) q := by
    unfold rcSupp at hq ⊢; dsimp only; omega
  rcases hLive q hqTot with h0 | hsc | ⟨o, ho⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsc)
  · exact UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
      (Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root hqTot) ho⟩))

public theorem kfa_rcReachMs_step_pre
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
    R_env rawBase envPin extInv H H1 R A F m p}
    (h : KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F m)
    (hst : MsStep R_env R H H1) (hp : RcReachMs R_env R H p) :
    RcReachMs R_env R H1 p :=
  let ⟨hnd, hL⟩ := kfa_pre_live_mask h
  UnivTcTotalTermBase.rcReachMs_step hnd hL hst hp

public theorem kfa_msStep_trans_pre
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
    R_env rawBase envPin extInv H H1 H2 R A F m}
    (h : KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) :
    MsStep R_env R H H2 :=
  let ⟨hnd, hL⟩ := kfa_pre_live_mask h
  UnivTcTotalTermBase.msStep_trans hnd hL h01 h12

public theorem kfa_msStep_trans_pre_add1
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
     R_env rawBase envPin extInv H H1 H2 R x A F m}
    (h : KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H (rcAdd1 R x) A F m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) :
    MsStep R_env R H H2 :=
  let ⟨hnd, hL⟩ := kfa_pre_live_mask h
  UnivTcTotalTermBase.msStep_trans hnd (fun q hq => hL q (by
    unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; split <;> omega)) h01 h12

public theorem kfa_msStep_trans_pre_star
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
     R_env rawBase envPin extInv H H1 H2 R A F P m}
    (h : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆ P) m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) :
    MsStep R_env R H H2 := by
  obtain ⟨_, _, _, _, hPre, _⟩ := sep_iff.mp h
  exact kfa_msStep_trans_pre hPre h01 h12

public theorem kfa_msStep_trans_pre_star_add1
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad
    lkenv R_env rawBase envPin extInv H H1 H2 R x A F P m}
    (h : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H (rcAdd1 R x) A F ⋆ P) m)
    (h01 : MsStep R_env R H H1) (h12 : MsStep R_env R H1 H2) :
    MsStep R_env R H H2 := by
  obtain ⟨_, _, _, _, hPre, _⟩ := sep_iff.mp h
  exact kfa_msStep_trans_pre_add1 hPre h01 h12

public theorem kfAdPreInv_to_sfPre
    {bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
    R_env rawBase envPin extInv H R A F m}
    (h : KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F m) :
    SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase extInv H R A F m := by
  rcases h with ⟨h1, h2, h3, h4, h5, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, _, hmF, hAF, hFrA, hmExt, hmEnv, _, hRaw, hSub, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hm⟩
  exact ⟨h1, h2, h3, h4, Or.inl rfl, h5, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hmF, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hm⟩

private theorem kfa_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 := by
  obtain ⟨_, hm1⟩ := h1; obtain ⟨_, hm2⟩ := h2
  exact Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem kfa_allocTc_to_kf
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (_hFuel : fuel.toNat ≤ 128)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (hOom : ∀ m', (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv
      R_env rawBase envPin extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (mF0 mPack : Mem 64) (H_sub : LkHeapMap)
      (m' : Mem 64) (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub →
      tcRaw ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      rawBase tcRaw = none → A tcRaw = none →
      F mF0 → AllocFramedIn A mF0 → LkExtFramed A (Eq mF0) →
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack →
      KfTcInv bud env oc lkenv cfg (rawBase.insert tcRaw tcCap) extInv H_sub R A
        (Eq mPack) 0 128 m' →
      Q (tcRaw, ()) m') :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) c0MheapMallocSpec lkTcInitSpec
      (ctxRaw, envP, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mPre, mErr, huE, hdE, hPre0, hmErr⟩ := sep_iff.mp hPre
  rcases hPre0 with ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr,
    mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hCache, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE,
    hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng,
    hngIdx, hm0⟩
  have hm : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m := by
    have h1 := sep_iff.mpr ⟨mPre, mErr, huE, hdE, hm0, hmErr⟩; fperm h1
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hStNe]
  obtain ⟨⟨henvNe, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := kfa_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp) (by fperm hm : (Eq mEnv ⋆ _) m)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _, by rw [ite_eq_right henvNe]; fperm hComb, ?_⟩
  have hMix : lkTcEnvVerTag envP envVer = lkSfMixEnvVer envP envVer := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨rt, _, by fperm hm, ?_⟩
  refine lkTwoZoneExt_malloc_buf (by fperm hm) fun tcRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    obtain ⟨m1A, m1E, hu1, hd1, hm1A, hm1E⟩ := sep_iff.mp (by fperm hm1 :
      ((LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m1)
    exact hOom m1 (sep_iff.mpr ⟨m1A, m1E, hu1, hd1,
      ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext,
       A_ext, ngPfx, ngIdx, pfxNm, hHeq, hCache, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub,
       hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
       hng, hngIdx, hm1A⟩, hm1E⟩)
  · dsimp only; rw [ite_eq_right htc0]
    have htc8 : tcRaw + 8#64 ≠ 0#64 := fun h => by
      have h1 : (tcRaw + 8#64).toNat = tcRaw.toNat + 8 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h] at h1; simp at h1
    have hrawTc : rawBase tcRaw = none := by
      unfold allocMapUnion at htcExtNone
      cases hr : rawBase tcRaw with | none => rfl | some _ => simp [hr] at htcExtNone
    have hAextTc : A_ext tcRaw = none := by
      unfold allocMapUnion at htcExtNone; rw [hrawTc] at htcExtNone
      cases ha : A_ext tcRaw with | none => rfl | some _ => simp [ha] at htcExtNone
    have hcsTc : cs.bufLive tcRaw = none := by
      unfold allocMapUnion at htcExtNone; rw [hrawTc, hAextTc] at htcExtNone
      cases hc : cs.bufLive tcRaw with | none => rfl | some _ => simp [hc] at htcExtNone
    have hATc : A tcRaw = none := by
      unfold allocMapUnion at htcExtNone; rw [hrawTc, hAextTc, hcsTc] at htcExtNone
      exact htcExtNone
    have hInsEq : (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A).insert
        tcRaw tcCap =
        allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap) (allocMapUnion A_ext cs.bufLive))
          A := by
      funext q; by_cases hq : q = tcRaw
      · subst hq; simp [AllocMap.insert, allocMapUnion]
      · simp [AllocMap.insert, allocMapUnion, hq]
    rw [hInsEq] at hm1
    have hm1Sp : (region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m1 := by
      let Rtc : Mem 64 → Prop :=
        LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)
      have h0 : (region tcRaw tcCap ⋆ Rtc) m1 := by dsimp only [Rtc]; fperm hm1
      have h120 : 120 ≤ tcCap := by simpa using h120le
      rw [← region_merge_eq (a := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
        (by omega) (by omega)] at h0
      dsimp only [Rtc] at h0; fperm h0
    refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hm1Sp; fperm hm1Sp, ?_⟩
    dsimp only [lkCps, TypeChecker.EngineProofs.lkTcInitSpec]
    refine ⟨0#64, _, by fperm hm1Sp, fun m2 hm2 => ?_⟩
    have hMrdNe : lkSfV2ClampMrd mrd ≠ 0#64 := fun h => by
      have := (lkSfV2ClampMrd_bounds mrd).1; rw [h] at this; simp at this
    have hFlB := lkSfV2ClampFuel_bounds fuel
    have hFlNe : lkSfV2ClampFuel fuel ≠ 0#64 := fun h => by
      have := hFlB.1; rw [h] at this; simp at this
    rw [ite_eq_right hMrdNe, ite_eq_right hFlNe] at hm2
    have hm2Full : ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) ⋆
        (LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
         lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64
           (lkSfV2ClampMrd mrd) (lkSfV2ClampFuel fuel) 0#32 0#32
           0#64 0#64 0#64 hooks 134217728#64 ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv ⋆ Eq mExt)) m2 := by fperm hm2
    obtain ⟨mPack, mRest, huP, hdP, hmPack, hmRest⟩ := sep_iff.mp hm2Full
    have hAFPack : AllocFramedIn A mPack := fun q c hqc => by
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp (by fperm hmPack : (Eq mF ⋆ _) mPack)
      obtain ⟨hpos, hlt, hmA, hdisj⟩ := hA ▸ hAF q c hqc
      exact ⟨hpos, hlt, fun i hi => by
        rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hmA i hi)), hdisj⟩
    have hFrPack : LkExtFramed A (Eq mPack) :=
      UnivTcTotalTermEnv.allocFramedIn_to_extFramed hAFPack
    let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
      htc8 hrtNe henvNe hRecAr
    let dyn0 : SfTcDyn :=
      { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
        maxRecD := lkSfV2ClampMrd mrd, fl := lkSfV2ClampFuel fuel, err := 0#32, pad := 0#32,
        d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hLocEq : ∀ p, msLocRc dyn0 cs R_pin ngPfx p =
        rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p := fun p => by
      simp [msLocRc, dyn0, diagRc, rcUnitOpt]
    have hRtotEq : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
        fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
          rcFull R_env R p := by funext p; rw [hLocEq]
    refine hOk tcRaw tcCap mF mPack H_sub m2 htc8 hrtNe henvNe hRecAr hHeq htc0 h120le hfitTc
      hrawTc hATc hmF hAF hFrA hmPack
      ⟨mPack, mExt, mEnv, H_real, dyn0, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, [],
       hCache, rfl, hAFPack, hFrPack, hmExt, ⟨hmEnv, hPinE, trivial⟩,
       (UnivMpzBoundLeBase.rawBaseFramedIn_insert_tc (cfg := cfg) (cap := tcCap) fun q c hq => by
         rcases hRaw q c hq with rfl | hmE'
         · exact UnivMpzBoundLeBase.rawBaseFramedIn_insert_st (cfg := cfg) (cap := c)
             (UnivMpzBoundLeBase.rawBaseFramedIn_empty cfg mEnv) q c
             (by simp [AllocMap.insert, cfg, kfaMkCfg])
         · exact Or.inr hmE'),
       (by dsimp only [kfaMkCfg]; rw [hRtotEq]; exact hSub),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hAextTc
         · simp only [AllocMap.insert, hp, ↓reduceIte]; exact hdisjRE p),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hcsTc
         · simp only [AllocMap.insert, hp, ↓reduceIte]; exact hdisjRC p),
       hdisjEC,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hATc
         · simp only [allocMapUnion, AllocMap.insert, hp, ↓reduceIte]; exact hdisjBA p),
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
       (by dsimp only [kfaMkCfg]; rw [hRtotEq]; exact hrc),
       (by dsimp only [kfaMkCfg]; rw [hRtotEq]; exact hLive),
       hcsWf, hFlB.2,
       (fun _ => ⟨rfl, rfl, rfl⟩), Or.inl rfl, Or.inl rfl, Or.inl rfl,
       rfl, .nil, Or.inl rfl, hng, hngIdx, ?_⟩
    have hfin := sep_iff.mpr ⟨mPack, mRest, huP, hdP, rfl, hmRest⟩
    unfold msTcFixedMem; dsimp only [cfg, kfaMkCfg, dyn0]; fperm hfin

private theorem kfa_readErr_write_destroyFree_gen
    {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {P_cache : LkHeapMap → SfTcCaches → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPmono : ∀ {H1 H2 R_pin R_tot cs},
      (∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_tot q) →
      (∀ q, 0 < R_pin q → 0 < R_tot q) →
      SfMemSafeCachesWf H1 R_pin cs →
      LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H2 →
      P_cache H1 cs → P_cache H2 cs)
    {H_sub : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (_hCtxNe : ctxRaw ≠ 0#64) (_hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (_hmF0 : F mF0) (_hAF0 : AllocFramedIn A mF0) (hFrA0 : LkExtFramed A (Eq mF0))
    (hmPack0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack)
    (hInv : ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
        (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
        (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (nodes : List (BitVec 64)),
      let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
      let A_base : AllocMap := allocMapUnion (rawBase.insert tcRaw tcCap)
        (allocMapUnion A_ext cs.bufLive)
      P_cache H_real cs ∧
      Eq mPack mF ∧ AllocFramedIn A mF ∧ LkExtFramed A (Eq mF) ∧
      extInv H_real R_ext A_ext mExt ∧
      SfEnvCovPinned cfg H_real mEnv ∧
      RawBaseFramedIn cfg (rawBase.insert tcRaw tcCap) mEnv ∧
      LkHeapStrictSub H_sub H_real (rcSupp R_tot) ∧
      (∀ p, (rawBase.insert tcRaw tcCap) p = none ∨ A_ext p = none) ∧
      (∀ p, (rawBase.insert tcRaw tcCap) p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
      (∀ p, A_base p = none ∨ A p = none) ∧
      LkHeapWf H_real ∧ LkHeapNoDanglingH H_real ∧
      (∀ p e, LiveExprIn H_real p e → TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 0 ∧
        LkExprEmptyMData e) ∧
      LkHeapMpzWf H_real ∧ LkHeapMpzBoundLe H_real ∧
      (∀ p o, H_real p = some o → LkObjCsSzWf o) ∧
      LkRcInv H_real R_tot ∧
      (∀ p, rcSupp R_tot p → LkLiveObjAtH H_real p) ∧
      SfMemSafeCachesWf H_real R_pin cs ∧ dyn.fl.toNat ≤ 128 ∧
      (dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64) ∧
      LkLiveObjAtH H_real dyn.d1 ∧ LkLiveObjAtH H_real dyn.d2 ∧ LkLiveObjAtH H_real dyn.dn ∧
      nodes.length = 0 ∧ UnivTcTotalTermBase.LiveLctxChainMemSafe H_real nodes dyn.head ∧
      (dyn.lpP = 0#64 ∨ ∃ lps0, LiveLpsIn H_real dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp R_env) dyn.lpP)) ∧
      LiveNameIn H_real ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
      (LkTwoZoneExtInv rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
       (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
        Eq mExt ⋆ Eq mF)) m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      ((∃ mPre mErr, mPre.union mErr = m' ∧ mPre.inter mErr = ∅ ∧
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn errRaw)) mErr ∧
        ∃ (mExt mEnv : Mem 64) (H3_sub H3 : LkHeapMap) (cs : SfTcCaches)
          (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
          (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
          let R_loc : BitVec 64 → Nat := fun p =>
            (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
          let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
          let A_base0 : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
          H' = lkHeapMaskTwoZone H3_sub ∧ P_cache H3 cs ∧
          extInv H3 R_ext A_ext mExt ∧
          lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv ∧ envPin mEnv ∧
          (∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv) ∧
          LkHeapStrictSub H3_sub H3 (rcSupp R_tot) ∧
          (∀ p, rawBase p = none ∨ A_ext p = none) ∧
          (∀ p, rawBase p = none ∨ cs.bufLive p = none) ∧
          (∀ p, A_ext p = none ∨ cs.bufLive p = none) ∧
          (∀ p, A_base0 p = none ∨ A p = none) ∧
          LkHeapWf H3 ∧ LkHeapNoDanglingH H3 ∧
          (∀ p e, LiveExprIn H3 p e → TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 0 ∧
            LkExprEmptyMData e) ∧
          LkHeapMpzWf H3 ∧ LkHeapMpzBoundLe H3 ∧
          (∀ p o, H3 p = some o → LkObjCsSzWf o) ∧
          LkRcInv H3 R_tot ∧ (∀ p, rcSupp R_tot p → LkLiveObjAtH H3 p) ∧
          SfMemSafeCachesWf H3 R_pin cs ∧ LiveNameIn H3 ngPfx pfxNm ∧ ngIdx.toNat ≤ 0xFFFFFFFF ∧
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty (allocMapUnion A_base0 A) ⋆
           sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
           cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
           TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
           cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mF0) mPre)) →
      K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
    htc8 hrtNe henvNe hRecAr
  rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hCache, hmFEq, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, hdisjRE,
    hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, _hfl,
    _herr0, _hd1, _hd2, _hd3, hlen, hch, _hlp, hng, hngIdx, hm⟩
  cases hmFEq
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    refine ⟨dyn.err, _, by
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm
      fperm hm, ?_⟩
    have hmUnp : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
        (LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆
         sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0)) m := by
      have h0 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ hmPack0) (by fperm hm : (Eq mPack ⋆
        _) m)
      fperm h0
    refine sfV2AdBridge_writeOptU32_step (err := errFn dyn.err) hmUnp fun mW hmW => ?_
    obtain ⟨mPackW, mWRest, huPW, hdPW, hmPackW, hmWRest⟩ := sep_iff.mp
      (by fperm hmW : ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) ⋆ _) mW)
    have hFrAW : LkExtFramed A (Eq mPackW) := fun q c hqc m0 hm0 => by
      subst hm0
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp (by fperm hmPackW : (Eq mF0 ⋆ _) mPackW)
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hFrA0 q c hqc mF0 rfl))
    dsimp only [lkCps, lkSfFreeTcSpec]; rw [ite_eq_right htc0]
    let A_base := allocMapUnion (rawBase.insert tcRaw tcCap) (allocMapUnion A_ext cs.bufLive)
    let A_tot := allocMapUnion A_base A
    let R_base : BitVec 64 → Nat := fun p =>
      ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
      rcFull R_env R p
    have hru : ∀ x p, rcUnitOpt x p = if x ≠ 0#64 ∧ p = x then 1 else 0 := fun x p => by
      unfold rcUnitOpt rcUnit; by_cases hx : x = 0#64 <;> by_cases hp : p = x <;> simp [hx, hp]
    have hRtotEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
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
    have hFrClr : LkExtFramed A_tot
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
         Eq mExt ⋆ Eq mPackW) :=
      msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dynClr)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrAW
    have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
        (K0 : Mem 64 → Prop),
        LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty A_tot ⋆
          (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
           Eq mExt ⋆ Eq mPackW)) m0 →
        (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
          (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe 0 H1 Rx →
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty A_tot ⋆
            (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
             Eq mExt ⋆ Eq mPackW)) m1 → K0 m1) →
        (if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ => K0) m0 else K0 m0) := by
      intro x H0 Rx m0 K0 hSt0 hm0 hk0
      by_cases hx : x ≠ 0#64
      · rw [ite_eq_left hx]
        have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
          funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx, hp]
        exact lkAlgLe_dec hFrClr (hEqR ▸ hSt0) hm0 fun _ H1 m1 hle hsub hSt1 hm1 =>
          hk0 H1 m1 hle hsub hSt1 hm1
      · rw [ite_eq_right hx]
        have hEqR : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
          funext p; simp [hx]
        exact hk0 H0 m0 (LkHeapLeOn.refl _ H0) (fun _ o h => ⟨o, h, rfl⟩) (hEqR ▸ hSt0) hm0
    have hmWPack : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
         Eq mExt ⋆ Eq mPackW)) mW := by
      have h0 := sep_iff.mpr ⟨mPackW, mWRest, huPW, hdPW, rfl, hmWRest⟩; fperm h0
    refine ⟨stRaw, rt, _, by
      unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, ?_⟩
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨stRaw, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack,
      fun m1 hm1 => ?_⟩
    have hm1Fixed : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot ⋆
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆
         Eq mExt ⋆ Eq mPackW)) m1 := by
      unfold msTcFixedMem lkTypeCheckerMem; dsimp only [cfg, dynClr]; fperm hm1
    have hAlg0' : LkAlgHeapInvLe 0 H_real (fun p =>
        (R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
        (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by
      have hEq : (fun p => (R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
          (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) =
        (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) := by funext p; omega
      rwa [hEq]
    refine hDecOpt dyn.d1 H_real
      (fun p => R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
        (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) m1 _ hAlg0' hm1Fixed
      fun H1 m2 hle1 hsub1 hAlg1 hm2 => ?_
    have hAlg1' : LkAlgHeapInvLe 0 H1 (fun p =>
        (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
        (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) := by
      have hEq : (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) =
        (fun p => R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) := by funext p; omega
      rwa [hEq]
    refine hDecOpt dyn.d2 H1
      (fun p => R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) m2 _ hAlg1' hm2
      fun H2 m3 hle2 hsub2 hAlg2 hm3 => ?_
    refine hDecOpt dyn.dn H2 R_base m3 _ hAlg2 hm3 fun H3 m4 hle3 hsub3 hAlg3 hm4 => ?_
    have hle1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 := fun p o hp ho =>
      hle1 p o (heapReach_mono_root (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) p hp) ho
    have hle2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 := fun p o hp ho =>
      hle2 p o (heapReach_mono_root (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega) p hp) ho
    have hLiveB0 : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by
        have hEq := congrFun hRtotEq q
        dsimp only [rcSupp, cfg, kfaMkCfg] at hq ⊢; rw [hEq]; omega)
    have hLiveB1 : ∀ q, rcSupp R_base q → LkLiveObjAtH H1 q := fun q hq =>
      hAlg1.2.2.2.2.2.2.2 q (by dsimp only [rcSupp] at hq ⊢; omega)
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 := by
      intro p o hp ho
      have ⟨o1, h1, hp1, ht1, hot1, hcs1⟩ := hle1' p o hp ho
      have hp1R : HeapReach H1 (rcSupp R_base) p :=
        heapReach_of_heapLeOn (liveFootprint_reach hnd hLiveB0) hle1'
          (fun _ h => TwoZoneReach.root h) p hp
      have ⟨o2, h2, hp2, ht2, hot2, hcs2⟩ := hle2' p o1 hp1R h1
      have hp2R : HeapReach H2 (rcSupp R_base) p :=
        heapReach_of_heapLeOn (liveFootprint_reach hAlg1.2.1 hLiveB1) hle2'
          (fun _ h => TwoZoneReach.root h) p hp1R
      have ⟨o3, h3, hp3, ht3, hot3, hcs3⟩ := hle3 p o2 hp2R h2
      exact ⟨o3, h3, hp3.trans (hp2.trans hp1), ht3.trans (ht2.trans ht1),
        hot3.trans (hot2.trans hot1), hcs3.trans (hcs2.trans hcs1)⟩
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o3 h3 =>
        let ⟨o2, h2, e23⟩ := hsub3 p o3 h3
        let ⟨o1, h1, e12⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e01⟩ := hsub1 p o1 h1
        ⟨o0, h0, e23.trans (e12.trans e01)⟩
    refine ⟨stRaw, rt, _, by
      unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, ?_⟩
    dsimp only [lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
    refine ⟨dyn.head, dyn.numIdx, 0#64, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4,
      fun m5 hm5 => ?_⟩
    refine Or.inr ?_
    dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by rw [hHead1]; decide))]
    refine ⟨dyn.lpP, hooks, _, by fperm hm5, fun m6 hm6 => ?_⟩
    have hm6Unp : (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
        region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) m6 := by
      have h0 := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW)
        (by fperm hm6 : (Eq mPackW ⋆ _) m6)
      have h1 : (lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64 dyn.recD
            dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
             TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
             (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))) m6 := by
        unfold lkTypeCheckerMem; fperm h0
      have h2 := sep_mono (P := lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64
          dyn.recD dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64)
        (P' := region tcRaw 120) (fun _ h => sfV2AdBridge_tcMem_to_region120 h) h1
      fperm h2
    have hspMrg : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
         sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
         TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv ⋆ Eq mExt ⋆ Eq mF0 ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))) m6 := by
      fperm hm6Unp
    rw [region_merge_eq (a := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
      (by omega) (by omega)] at hspMrg
    have hTcDisjE : A_ext tcRaw = none := (hdisjRE tcRaw).resolve_left (by simp [AllocMap.insert])
    have hTcDisjC : cs.bufLive tcRaw = none :=
      (hdisjRC tcRaw).resolve_left (by simp [AllocMap.insert])
    have hAtotTc : A_tot tcRaw = some tcCap := by
      dsimp only [A_tot, A_base, allocMapUnion]; simp [AllocMap.insert]
    let A_base0 := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    have hEraseEq : A_tot.erase tcRaw = allocMapUnion A_base0 A := by
      funext q; by_cases hqt : q = tcRaw
      · subst hqt; simp [AllocMap.erase, A_base0, allocMapUnion, hrawTc, hTcDisjE, hTcDisjC, hATc]
      · simp [AllocMap.erase, A_tot, A_base, A_base0, allocMapUnion, AllocMap.insert, hqt]
    have hEnv3 : lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv :=
      lkEnvLiveMemVerCov_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega))
        (fun p o hp ho => hle13 p o
          (heapReach_mono_root (fun q hq => by
            dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega) p hp) ho) hmEnv.1
    have hExt3 : extInv H3 R_ext A_ext mExt :=
      extMono (fun p o hp ho => hle13 p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_base] at hq ⊢; omega) p hp) ho) hmExt
    have hcsWf3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base] at hq ⊢; omega))
        (fun p o hp ho => hle13 p o
          (heapReach_mono_root (fun q hq => by
            dsimp only [rcSupp, R_base] at hq ⊢; omega) p hp) ho) hcsWf
    have hCache3 : P_cache H3 cs :=
      hPmono (R_tot := R_base)
        (fun q hq => by dsimp only [R_base]; omega)
        (fun q hq => by dsimp only [R_base]; omega)
        hcsWf hle13 hCache
    have hng3 : LiveNameIn H3 ngPfx pfxNm := by
      have hngRoot : HeapReach H_real (rcSupp (rcUnit ngPfx)) ngPfx :=
        TwoZoneReach.root (by simp [rcSupp, rcUnit])
      exact liveNameIn_mono_on (fun p o hp ho => hle13 p o
        (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_base, rcUnit] at hq ⊢; omega) p hp) ho)
        (heapClosed_reach _ _) hngRoot hng
    have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := fun q c hq =>
      (hRawOrig q c hq).imp id fun hE => hE H_real mEnv hmEnv.1
    have hFrFree := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64)
      (envP := envP) (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx)
      (R_rest := sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)))
      hRawEnv (extFramed hExt3) hcsWf3 hFrA0
    refine lkTwoZoneExt_free_buf htc0 (by omega) hAtotTc (hEraseEq.symm ▸ hFrFree)
      (by fperm hspMrg) fun m7 hm7 => ?_
    rw [hEraseEq] at hm7
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) := by
      refine ⟨hAlg3.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
      obtain ⟨o0, h0, heqP⟩ := hsub13 p o hp
      have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      have hBackAll : ∀ q, HeapReach H3 (rcSupp R_base) q → HeapReach H_real (rcSupp R_base) q := by
        intro q hq
        induction hq with
        | root hrt => exact TwoZoneReach.root hrt
        | step _ hedge ih =>
          refine TwoZoneReach.step ih ?_
          rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩,
            hmem⟩ | ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
          · obtain ⟨ox0, hox0, heqPx⟩ := hsub13 _ ox hox
            obtain ⟨ox', hox', _, ht', hot', _⟩ := hle13 _ ox0 ih hox0
            rw [hox] at hox'; cases hox'
            exact Or.inl ⟨t, objs, sc, ⟨hx0, hns, Or.inl ⟨ox0, hox0, ht' ▸ ht, hot' ▸ hot,
              heqPx.symm.trans hpx⟩⟩, hmem⟩
          · cases hpe
          · obtain ⟨ox0, hox0, heqPx⟩ := hsub13 _ ox hox
            obtain ⟨ox', hox', _, ht', _, _⟩ := hle13 _ ox0 ih hox0
            rw [hox] at hox'; cases hox'
            exact Or.inr ⟨es, ⟨hx0, hns, Or.inl ⟨ox0, ac, hox0, ht' ▸ ht,
              heqPx.symm.trans hpx⟩⟩, hmem⟩
          · cases hpe
      have hr0 : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
          rcFull R_env R q)) p :=
        heapReach_mono_root (fun q hq => by
          have hEq := congrFun hRtotEq q
          dsimp only [rcSupp] at hq ⊢; rw [hEq]; omega) p (hBackAll p hr)
      exact hB0.2 p o0 a s d ls c hr0 h0 (heqP.symm.trans hpay)
    let H3_sub := lkHeapReachPart H3 (rcSupp R_base)
    have hSub3 := lkHeapReachPart_strictSub hB3
    have hSubBase : LkHeapStrictSub H_sub H_real (rcSupp R_base) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hq ho =>
        hSub.2.2.2 q o (heapReach_mono_root (fun p hp => by
          have hEq := congrFun hRtotEq p
          dsimp only [rcSupp] at hp ⊢; rw [hEq]; omega) q hq) ho⟩
    have hStep3 : MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H3_sub) :=
      msStep_mask (kfc_strictSub_msStep hSubBase hle13
        (fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega)
        (fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega))
    obtain ⟨m7A, m7E, hu7, hd7, hm7A, hm7E⟩ := sep_iff.mp (by fperm hm7 :
      ((LkTwoZoneExtInv rt H3 LkPersistMap.empty (allocMapUnion A_base0 A) ⋆
        sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mF0) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) m7)
    exact hK dyn.err (lkHeapMaskTwoZone H3_sub) m7 hStep3
      ⟨m7A, m7E, hu7, hd7, hm7E,
       mExt, mEnv, H3_sub, H3, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
       rfl, hCache3, hExt3, hEnv3, hmEnv.2.1, hRawEnv, hSub3,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inl hrawTc
         · have := hdisjRE p; simp only [AllocMap.insert, hp, ↓reduceIte] at this; exact this),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inl hrawTc
         · have := hdisjRC p; simp only [AllocMap.insert, hp, ↓reduceIte] at this; exact this),
       hdisjEC,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hATc
         · have := hdisjBA p
           simp only [allocMapUnion, AllocMap.insert, hp, ↓reduceIte] at this ⊢; exact this),
       hAlg3.1, hAlg3.2.1, hAlg3.2.2.1, hAlg3.2.2.2.1, hAlg3.2.2.2.2.1, hAlg3.2.2.2.2.2.1,
       hAlg3.2.2.2.2.2.2.1, hAlg3.2.2.2.2.2.2.2, hcsWf3, hng3, hngIdx, hm7A⟩

private theorem kfa_readErr_kf
    {bud env oc} {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H_sub : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hmF0 : F mF0) (hAF0 : AllocFramedIn A mF0) (hFrA0 : LkExtFramed A (Eq mF0))
    (hmPack0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack)
    (hInv : KfTcInv bud env oc lkenv
      (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H_sub R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase envPin extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn errRaw))) m' →
      K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  refine kfa_readErr_write_destroyFree_gen (extInv := extInv)
    (P_cache := KfCacheInv bud env oc lkenv) extMono
    extFramed (fun h1 h2 h3 h4 h5 => kfc_cacheInv_mono_on h1 h2 h3 h4 h5)
    hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0 hFrA0
    hmPack0 hInv fun errRaw H' m' hStep ⟨mA, mE, hu, hd, hmE, mExt, mEnv, H3_sub, H3, cs, R_pin,
      R_ext, A_ext, ngPfx, ngIdx, pfxNm, hHeq, hC3, hExt3, hEnv3, hPin3, hRaw3, hSub3, h1, h2, h3,
      h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hmA⟩ =>
    hK errRaw H' m' hStep (sep_iff.mpr ⟨mA, mE, hu, hd,
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr, mF0, mExt, mEnv, H3_sub, H3, cs, R_pin, R_ext, A_ext,
       ngPfx, ngIdx, pfxNm, hHeq, hC3, hmF0, hAF0, hFrA0, hExt3, hEnv3, hPin3, hRaw3, hSub3, h1,
       h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hmA⟩, hmE⟩)

private theorem kfa_readErr_ms
    {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H_sub : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hmF0 : F mF0) (hAF0 : AllocFramedIn A mF0) (hFrA0 : LkExtFramed A (Eq mF0))
    (hmPack0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mPack)
    (hInv : SfTcMemSafeInvAtMemReachEx
      (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H_sub R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
        rawBase extInv H' R A F ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn errRaw))) m' →
      K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hm⟩
  refine kfa_readErr_write_destroyFree_gen (extInv := extInv) (P_cache := fun _ _ => True)
    extMono extFramed
    (fun _ _ _ _ _ => trivial) hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc
    hRawOrig hmF0 hAF0 hFrA0 hmPack0
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes, trivial,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hm⟩
    fun errRaw H' m' hStep ⟨mA, mE, hu, hd, hmE, mExt3, mEnv3, H3_sub, H3, cs3, R_pin3, R_ext3,
      A_ext3, ngPfx3, ngIdx3, pfxNm3, hHeq, _, hExt3, hEnv3, _, hRaw3, hSub3, a1, a2, a3, a4, a5,
      a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, hmA⟩ =>
    hK errRaw H' m' hStep (sep_iff.mpr ⟨mA, mE, hu, hd,
      ⟨hCtxNe, hStNe, hrtNe, henvNe, Or.inl rfl, hRecAr, mF0, mExt3, mEnv3, H3_sub, H3, cs3,
       R_pin3, R_ext3, A_ext3, ngPfx3, ngIdx3, pfxNm3, hHeq, hmF0, hAF0, hFrA0, hExt3, hEnv3,
       hRaw3, hSub3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, hmA⟩, hmE⟩)

/-! ## 2. All 5 Real Compiled V2 TC Adapter Calls (`sfV2AdTcEnv ro Ψ semL2 Γ1b`) -/

/-- **Adapter Call 1 (`lk_sf_v2_ad_check` on `kfUnsatThmType claimRet`)** in `sfV2AdTcEnv`. -/
public theorem kf_adCheck_thmType_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB26 : minFloor + 26 * stepCost ≤ maxB)
    {bud env oc lkenv} {rt envP envVer stRaw ctxRaw hooks mrd fuel e lps outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i64]}
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64) (hFuel : fuel.toNat ≤ 128)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (he : LiveExprIn H e (kfUnsatThmType claimRet)) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lps [])
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort .zero) ∧
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' (rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      (r = 0#64 →
        (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, e, lps, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_ck : Spec [i64, i64, i64] [i64] := fun (tc, e0, lp0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub e0 (kfUnsatThmType claimRet) ∧ RcReachMs R_env R H_sub e0 ∧
      LiveLpsIn H_sub lp0 [] ∧
      ∀ r H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') →
        (r ≠ 0#64 → LiveExprIn H_sub' r (.sort .zero) ∧
          KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' (rcAdd1 R r) A
            (Eq mPack) 0 128 m') → Q0 (r, ()) m'
  have hS_ck : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_check"
      S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, he0, hre0, hlp0, hk0⟩
    have hlp1 : lp0 = 1#64 := hlp0; subst hlp1
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcCheck_thmType_ok
      (cfgMs := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr)
      api ro hΨM hΨLe hB26 rfl rfl hHooksNe hCb0 hPins hRecs hEqEnv hInv he0 hre0 hk0
  have hS_ckM : SpecMono S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ckM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ck
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfa_allocTc_to_kf hFuel hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
          fun _ => sep_mono (fun _ h => kfAdPreInv_to_sfPre h) (by fperm hm2))
    fun tcRaw tcCap mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have heS : LiveExprIn H_sub e (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ he)
  have hReS : RcReachMs R_env R H_sub e := UnivMpzBoundLeReach.rcReachMs_mask_iff.mp (hHeq ▸ hRe)
  have hlpS : LiveLpsIn H_sub lps [] := liveLpsIn_mask_iff.mp (hHeq ▸ hlp)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, heS, hReS, hlpS,
    fun r H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0
    exact kfa_readErr_ms (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
      hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun errRaw H' m3 hMs2 hPre3 =>
        hOut 0#64 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
          (fun h => absurd rfl h) fun _ => hPre3
  · obtain ⟨hrL, hI2⟩ := hT2 hr0
    exact kfa_readErr_kf (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
      hFrA0 hmPack hI2
      (errFn := fun te => if r = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun errRaw H' m3 hMs2 hPre3 =>
        have hMs03 : MsStep R_env R H H' := by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1
            (UnivTcTotalTermBase.msStep_weaken_add1 hMs2)
        have hrH' : LiveExprIn H' r (.sort .zero) :=
          UnivTcTotalTermBase.liveExprIn_msStep (p := r) hMs2
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hrL)
        hOut r _ H' m3 hMs03 (fun _ => ⟨hrH', hPre3⟩) (fun h => absurd h hr0)

/-- **Adapter Call 2 (`lk_sf_v2_ad_ensure_sort` on `(.sort .zero, orig)`)** in `sfV2AdTcEnv`. -/
public theorem kf_adEnsureSort_prop_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB7 : minFloor + 7 * stepCost ≤ maxB)
    {bud env oc lkenv} {rt envP envVer stRaw ctxRaw hooks mrd fuel se oe outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hFuel : fuel.toNat ≤ 128)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (hse : LiveExprIn H se (.sort .zero)) (hRse : RcReachMs R_env R H se)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → r = se ∧ LiveExprIn H' r (.sort .zero) ∧
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase envPin extInv H' (rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      (r = 0#64 →
        (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
          extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, se, oe, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_es : Spec [i64, i64, i64] [i64] := fun (tc, s0, o0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub s0 (.sort .zero) ∧
      ∀ H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' (rcAdd1 R s0) A
          (Eq mPack) 0 128 m' → Q0 (s0, ()) m'
  have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_ensure_sort" S_es := by
    rintro ⟨tc, s0, o0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, hs0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcEnsureSort_prop_ok (extInv := extInv) api ro hΨM hΨLe hB7 extMono hInv hs0 hk0
  have hS_esM : SpecMono S_es := by
    rintro ⟨tc, s0, o0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3,
      fun H' m' a b => hi _ _ (hk H' m' a b)⟩
  apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_esM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_es
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfa_allocTc_to_kf hFuel hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
          fun _ => sep_mono (fun _ h => kfAdPreInv_to_sfPre h) (by fperm hm2))
    fun tcRaw tcCap mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hseS : LiveExprIn H_sub se (.sort .zero) := liveExprIn_mask_iff.mp (hHeq ▸ hse)
  have hse0 : se ≠ 0#64 := UnivTcTotalTermBase.liveExprIn_ne_zero hseS
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, hseS,
    fun H_sub' m2 hMs1 hI2 => ?_⟩
  exact kfa_readErr_kf (extInv := extInv) extMono extFramed hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe
    hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0 hFrA0 hmPack hI2
    (errFn := fun te => if se = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 7#32
      else lkSfTcErrToAdErr te)
    fun errRaw H' m3 hMs2 hPre3 =>
      have hMs03 : MsStep R_env R H H' := by
        rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
          (kf_inv_to_ms hInv1)
        exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1
          (UnivTcTotalTermBase.msStep_weaken_add1 hMs2)
      have hseH' : LiveExprIn H' se (.sort .zero) :=
        UnivTcTotalTermBase.liveExprIn_msStep (p := se) hMs03 hRse hse
      hOut se _ H' m3 hMs03 (fun _ => ⟨rfl, hseH', hPre3⟩) (fun h => absurd h hse0)

/-- **Adapter Call 3 (`lk_sf_v2_ad_is_prop` on `kfUnsatThmType claimRet`)** in `sfV2AdTcEnv`. -/
public theorem kf_adIsProp_thmType_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB13 : minFloor + 13 * stepCost ≤ maxB)
    {bud env oc lkenv} {rt envP envVer stRaw ctxRaw hooks mrd fuel e outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hFuel : fuel.toNat ≤ 128)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin extInv H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (he : LiveExprIn H e (kfUnsatThmType claimRet)) (hRe : RcReachMs R_env R H e)
    (hOut : ∀ (res : BitVec 32) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (res = 1#32 →
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase envPin extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      (res ≠ 1#32 → res = 0#32 ∧
        (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
          extInv H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envP, safety, e, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_ip : Spec [i64, i64] [i32] := fun (tc, e0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub e0 (kfUnsatThmType claimRet) ∧ RcReachMs R_env R H_sub e0 ∧
      ∀ res H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        (res = 2#32 → SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') →
        (res ≠ 2#32 → res = 1#32 ∧
          KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' R A
            (Eq mPack) 0 128 m') → Q0 (res, ()) m'
  have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_is_prop"
      S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, he0, hre0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcIsProp_thmType_ok
      (cfgMs := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr) (extInv := extInv)
      api ro hΨM hΨLe hB13 rfl rfl extMono extFramed hPins hEqEnv hInv he0 hre0 hk0
  have hS_ipM : SpecMono S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ipM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ip
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdIsPropSpec]
  refine kfa_allocTc_to_kf hFuel hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (msStep_refl R_env R H) (fun h => by cases h)
          fun _ => ⟨rfl, sep_mono (fun _ h => kfAdPreInv_to_sfPre h) (by fperm hm2)⟩)
    fun tcRaw tcCap mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have heS : LiveExprIn H_sub e (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ he)
  have hReS : RcReachMs R_env R H_sub e := UnivMpzBoundLeReach.rcReachMs_mask_iff.mp (hHeq ▸ hRe)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, heS, hReS,
    fun res H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr2 : res = 2#32
  · subst hr2; rw [ite_eq_left rfl]
    exact kfa_readErr_ms (extInv := extInv) extMono extFramed hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe
      hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0 hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#32 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
          (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
  · obtain ⟨rfl, hI2⟩ := hT2 hr2; rw [ite_eq_right (by decide), ite_eq_left rfl]
    obtain ⟨_, _, _, hW⟩ := kfa_readErr_kf (extInv := extInv) extMono extFramed hCtxSt.1 hCtxSt.2
      htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0 hFrA0 hmPack hI2
      (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
        hOut 1#32 0#32 H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
          (fun _ => hPre3) (fun h => absurd rfl h)
    exact hW

/-- **Adapter Call 4 (`lk_sf_v2_ad_check` on `kfUnsatThmVal claimRet`)** in `sfV2AdTcEnv`. -/
public theorem kf_adCheck_thmVal_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB19 : minFloor + 19 * stepCost ≤ maxB)
    {bud env oc lkenv} {rt envP envVer stRaw ctxRaw hooks mrd fuel e lps outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i64]}
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64) (hFuel : fuel.toNat ≤ 128)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (he : LiveExprIn H e (kfUnsatThmVal claimRet)) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lps [])
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → LiveExprIn H' r (kfUnsatValTy claimRet) ∧
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' (rcAdd1 R r) A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      (r = 0#64 →
        (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_check"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, e, lps, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_ck : Spec [i64, i64, i64] [i64] := fun (tc, e0, lp0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub e0 (kfUnsatThmVal claimRet) ∧ RcReachMs R_env R H_sub e0 ∧
      LiveLpsIn H_sub lp0 [] ∧
      ∀ r H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') →
        (r ≠ 0#64 → LiveExprIn H_sub' r (kfUnsatValTy claimRet) ∧
          KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' (rcAdd1 R r) A
            (Eq mPack) 0 128 m') → Q0 (r, ()) m'
  have hS_ck : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_check"
      S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, he0, hre0, hlp0, hk0⟩
    have hlp1 : lp0 = 1#64 := hlp0; subst hlp1
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcCheck_thmVal_ok
      (cfgMs := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr)
      api ro hΨM hΨLe hB19 rfl rfl hHooksNe hCb0 hPins hRecs hEqEnv hInv he0 hre0 hk0
  have hS_ckM : SpecMono S_ck := by
    rintro ⟨tc, e0, lp0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_check ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ckM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ck
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfa_allocTc_to_kf hFuel hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h)
          fun _ => sep_mono (fun _ h => kfAdPreInv_to_sfPre h) (by fperm hm2))
    fun tcRaw tcCap mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have heS : LiveExprIn H_sub e (kfUnsatThmVal claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ he)
  have hReS : RcReachMs R_env R H_sub e := UnivMpzBoundLeReach.rcReachMs_mask_iff.mp (hHeq ▸ hRe)
  have hlpS : LiveLpsIn H_sub lps [] := liveLpsIn_mask_iff.mp (hHeq ▸ hlp)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, heS, hReS, hlpS,
    fun r H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0
    exact kfa_readErr_ms (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
      hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#64 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
          (fun h => absurd rfl h) fun _ => hPre3
  · obtain ⟨hrL, hI2⟩ := hT2 hr0
    exact kfa_readErr_kf (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
      hFrA0 hmPack hI2
      (errFn := fun te => if r = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        have hMs03 : MsStep R_env R H H' := by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1
            (UnivTcTotalTermBase.msStep_weaken_add1 hMs2)
        have hrH' : LiveExprIn H' r (kfUnsatValTy claimRet) :=
          UnivTcTotalTermBase.liveExprIn_msStep (p := r) hMs2
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hrL)
        hOut r _ H' m3 hMs03 (fun _ => ⟨hrH', hPre3⟩) (fun h => absurd h hr0)

/-- **Adapter Call 5 (`lk_sf_v2_ad_is_def_eq` on `(valTy, thmType)`)** in `sfV2AdTcEnv` with
REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT and **ZERO `hToCic`, ZERO `hHitToDyn`, ZERO
`hPrfTy`**! -/
public theorem kf_adIsDefEq_valTy_thmType_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b))
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ_in p a b xs m Q X)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (hB20 : minFloor + 20 * stepCost ≤ maxB)
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {okV : List LkName → Prop}
    (hTr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env oc lkenv)
    {rt envP envVer stRaw ctxRaw hooks mrd fuel t s outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase rawOuter : AllocMap} {envPin : Mem 64 → Prop}
    {pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH rsl ev csH pExec}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {rest : Bag} {F_outer F : Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (hBP : minFloorP + tcMemSafeDagConst 0 * 129 * stepCostP ≤ maxBP)
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64) (hFuel : fuel.toNat ≤ 128)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat →
        UnivAddDeclOwned.LkEnvProbeWf (slots.map UnivTcCicEnvWpBase.lkEnvEntryToSlot))
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hRawOrig : ∀ q c, rawBase q = some c → q = stRaw ∨ ∀ Hx mE,
      lkEnvLiveMemVerCov Hx R_env envP envVer lkenv mE → q ∈ mE)
    (hPre : (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
      rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m)
    (ht : LiveExprIn H t (kfUnsatValTy claimRet)) (hs : LiveExprIn H s (kfUnsatThmType claimRet))
    (hRt : RcReachMs R_env R H t) (hRs : RcReachMs R_env R H s)
    (hOut : ∀ (res : BitVec 32) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
        (KfAdPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env
          rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      (res ≠ 1#32 → res = 0#32 ∧
        (SfV2AdPreInv 0 rt 0#64 envP envVer stRaw ctxRaw hooks mrd fuel le pad lkenv R_env rawBase
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F ⋆
          (if outErr = 0#64 then emp else cell (t := i32) outErr errOut)) m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_is_def_eq"
      [i64, i64, i32, i64, i64, i64] [i32] (ctxRaw, envP, safety, t, s, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let extInv := SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig
    nbCtx pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_de : Spec [i64, i64, i64] [i32] := fun (tc, t0, s0, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      let cfgOut := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env
        (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins) htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub t0 (kfUnsatValTy claimRet) ∧
      LiveExprIn H_sub s0 (kfUnsatThmType claimRet) ∧
      RcReachMs R_env R H_sub t0 ∧ RcReachMs R_env R H_sub s0 ∧
      ∀ res H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        (res = 1#32 →
          IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
            (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
          KfTcInv bud env oc lkenv cfgOut (rawBase.insert tc tcCap) extInv H_sub' R A
            (Eq mPack) 0 128 m') →
        (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfgOut (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') → Q0 (res, ()) m'
  have hS_de : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_is_def_eq"
      S_de := by
    rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, ht0, hs0, hrt0, hrs0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    let cfgU : SfUnifiedTcCfg (fun k => k ≤ 8) bud env oc lkenv (fun _ => 0) okV :=
      { base :=
          { tc := tc, st := stRaw, rt := rt, pool := 0#64, envP := envP, envVer := envVer,
            hooks := hooks, defSafety := safety, natMax := 134217728#64, M := 0,
            tc8Ne := htc8, rtNe := hrtNe },
        R_env := R_env, envPNe := henvNe }
    exact kf_tcIsDefEq_valTy_thmType_liveHit_ok api apiP ro Ψ_in Ψ Ψ1b hΨinM hΨM hΨLe hΨNb hCkM
      hDqM hB20 cfgU
      (kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin htc8 hrtNe henvNe hRecAr)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      hTr hmE hBP hHooksNe hCb0 hCbBind hEnvPin hEnvProbe (fun _ => trivial)
      hPinsEq hEvEq hPins hRecs hEqEnv hInv ht0 hs0 hrt0 hrs0 hk0
  have hS_deM : SpecMono S_de := by
    rintro ⟨tc, t0, s0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, h6, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, h5, h6,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_is_def_eq ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_deM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_de
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := by
    obtain ⟨_, _, _, _, hP, _⟩ := sep_iff.mp hPre; exact ⟨hP.1, hP.2.1⟩
  dsimp only [lkSfAdIsDefEqSpec]
  refine kfa_allocTc_to_kf hFuel hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact sfV2AdBridge_writeOptU32_step (err := 15#32) (by fperm hm1) fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (msStep_refl R_env R H) (fun h => by cases h)
          fun _ => ⟨rfl, sep_mono (fun _ h => kfAdPreInv_to_sfPre h) (by fperm hm2)⟩)
    fun tcRaw tcCap mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc hrawTc hATc
      hmF0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have htS : LiveExprIn H_sub t (kfUnsatValTy claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ ht)
  have hsS : LiveExprIn H_sub s (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ hs)
  have hRtS : RcReachMs R_env R H_sub t := UnivMpzBoundLeReach.rcReachMs_mask_iff.mp (hHeq ▸ hRt)
  have hRsS : RcReachMs R_env R H_sub s := UnivMpzBoundLeReach.rcReachMs_mask_iff.mp (hHeq ▸ hRs)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, htS, hsS, hRtS, hRsS,
    fun res H_sub' m2 hMs1 hT2 hF2 => ?_⟩
  dsimp only
  by_cases hr2 : res = 2#32
  · subst hr2; rw [ite_eq_left rfl]
    exact kfa_readErr_ms (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
      hFrA0 hmPack (hF2 (by decide))
      (errFn := fun te => if lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#32 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
          (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
  · rw [ite_eq_right hr2]
    by_cases hr1 : res = 1#32
    · subst hr1; rw [ite_eq_left rfl]
      obtain ⟨hDef, hI2⟩ := hT2 rfl
      obtain ⟨_, _, _, hW⟩ := kfa_readErr_kf (extInv := extInv)
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
        hFrA0 hmPack hI2 (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 1#32 0#32 H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
            (fun _ => ⟨hDef, hPre3⟩) (fun h => absurd rfl h)
      exact hW
    · rw [ite_eq_right hr1]
      obtain ⟨_, _, _, hW⟩ := kfa_readErr_ms (extInv := extInv)
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hRawOrig hmF0 hAF0
        hFrA0 hmPack (hF2 hr1) (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 0#32 0#32 H' m3 (by
            rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
              (kf_inv_to_ms hInv1)
            exact UnivTcTotalTermBase.msStep_trans hnd hL hMs1 hMs2)
            (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
      exact hW

#assert_std3 kfaMkCfg
#assert_std3 KfAdPreInv
#assert_std3 kfa_pre_live_mask
#assert_std3 kfa_rcReachMs_step_pre
#assert_std3 kfa_msStep_trans_pre
#assert_std3 kfa_msStep_trans_pre_add1
#assert_std3 kfa_msStep_trans_pre_star
#assert_std3 kfa_msStep_trans_pre_star_add1
#assert_std3 kfAdPreInv_to_sfPre
#assert_std3 kf_adCheck_thmType_ok
#assert_std3 kf_adEnsureSort_prop_ok
#assert_std3 kf_adIsProp_thmType_ok
#assert_std3 kf_adCheck_thmVal_ok
#assert_std3 kf_adIsDefEq_valTy_thmType_liveHit_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileAd
