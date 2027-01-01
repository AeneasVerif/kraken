/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileAd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksSafeAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatMvNonIndQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeEnvBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2PinFullLink
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live Kissat `lk_sf_v2_check_decl_hooks` — Shard 2c: `ctxRaw`/`opsRaw`-Framed Live Kissat Adapters
  (`SingleFile/UnivV2LiveKissatDeclHooksCtx`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`KfCtxGenPreInv` / `KfCtxPreInv`**: `ctxRaw`/`opsRaw`-framed refinement of `KfAdPreInv`
   carrying `AllocFramedIn A mCtxOps ∧ LkExtFramed A (Eq mCtxOps)` (matching live `c0_mheap_malloc`
   allocations `ctxRaw` + `opsRaw` inside `lk_sf_v2_check_decl_hooks`) AND `KfCacheInv`.
2. **All `5` real compiled `sfV2AdTcEnv` live Kissat adapters over `KfCtxPreInv`** directly
   wrapping MR 220's `kf_tcCheck_thmType_ok`, `kf_tcEnsureSort_prop_ok`, `kf_tcIsProp_thmType_ok`,
   `kf_tcCheck_thmVal_ok`, and `kf_tcIsDefEq_valTy_thmType_liveHit_ok` (REAL LIVE Kissat Mode-V
   `bv_solve_bytes_buf` HIT at unrestricted `kf = 128`, ZERO `hToCic`, ZERO `hHitToDyn`,
   ZERO `hPrfTy`, ZERO `TcLower*InvH`!).
3. **Zero-extra-hyp pin/probe bridges**: `kfCtx_pinsMatch_to_cacheSound` derives
   `lkEnvCovPinsCacheSound` unconditionally from `LkEnvPinsMatch`, and
   `kfCtx_dlEnvPin_to_probeWf` derives `LkEnvProbeWf` from `v2AlignEnvInv` + `dl_envPin`
   (the `v2AdAlignRunMem → KfCtxPreInv` packer lives in `UnivV2LiveKissatDeclHooksStepBase` as
   `kfs_pack_ctxPre_from_runMem`).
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
    throwError "SingleFile.UnivV2LiveKissatDeclHooksCtx leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksCtx

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Spec Env.AddDeclProofs
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open TypeChecker.EngineWpState (SpecMono lkCps lkTcEnvVerTag)
open Kernel Wp Wp2 FullWpCanon FullWpL2Api NativeBinWp NativeBinMulti KissatWitness
open FullWpL3Plain (sfCtxMem)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase
open UnivAddDeclOwned (LkEnvProbeWf)
open UnivTcCicEnvWpBase (lkEnvEntryToSlot lkEnvEntriesMem_eq_slots)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicUnifiedWpBase (SfUnifiedTcCfg rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov
  lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn
  liveFootprint_reach LkHeapMpzWf LkRcInv)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_weaken_add1
  rcUnitOpt RcReachMs SfMemSafeCachesWf sfMemSafeCachesWf_mono_on diagRc liveExprIn_msStep)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeBase (LkHeapStrictSub LkHeapMpzBoundWfOnReach lkHeapReachPart
  lkHeapReachPart_strictSub lkHeapStrictSub_to_mpzOnReach msTcFixedMem SfEnvCovPinned
  RawBaseFramedIn SfTcMemSafeInvAtMemReachEx msReachEx_extFramed allocMapUnion_none_iff)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  rcReachMs_mask_iff msStep_mask)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (TcCastMeta)
open UnivTcFullCicCastEnv (TrEnvCastB)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel
  lkSfV2ClampMrd_bounds lkSfV2ClampFuel_bounds)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  lkTcClearErrExtCoreSpec sfV2AdBridge_tcInit_mono sfV2AdBridge_tcMem_to_region120
  sfV2AdBridge_extFramed_pre)
open UnivV2Layer1bGlue (sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2LoopInvAlignState (v2AlignEnvInv)
open UnivV2LoopAlignDriverLoopStepBase (dl_envPin)
open UnivV2PinRoDecode (LkEnvPinsMatch)
open UnivV2PinDynSem UnivV2PinDynKissat UnivV2PinFullLink
open UnivV2KissatSoundCbExec (lkEnvCovPinsCacheSound)
open UnivV2KissatSoundCb (SfV2KissatSoundExtInv)
open UnivV2LiveKissatHitDefEqBase (khd_extInv_mono khd_extInv_framed)
open UnivV2LiveKissatToCicBase (V2KissatPinnedEnvRecsOk)
open UnivV2LiveKissatFileBase
open UnivV2LiveKissatFileCache
open UnivV2LiveKissatFileTcApps
open UnivV2LiveKissatFileCall5
open UnivV2LiveKissatFileAd (kfaMkCfg)
open UnivV2LiveKissatDeclHooksSafe
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 1. `KfCtxGenPreInv` / `KfCtxPreInv` & Exact Pin/Probe Bridges -/

public section

/-- Parameterized `ctxRaw`/`opsRaw`-framed pre-`alloc_tc` invariant with cache predicate `P_cache`
(`KfCtxPreInv` sets `P_cache := KfCacheInv bud env oc lkenv`; failure paths use
`fun _ _ => True`). -/
@[expose] def KfCtxGenPreInv (P_cache : LkHeapMap → SfTcCaches → Prop)
    (rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64)
    (le pad oldErr : BitVec 32) (lkenv : LkEnv) (R_env : BitVec 64 → Nat) (rawBase : AllocMap)
    (envPin : Mem 64 → Prop)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ rt ≠ 0#64 ∧ envP ≠ 0#64 ∧
  (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
  ∃ (mCtxOps mF mExt mEnv : Mem 64) (H_sub H_real : LkHeapMap) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName),
    let R_loc : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    H = lkHeapMaskTwoZone H_sub ∧
    P_cache H_real cs ∧
    (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps ∧
    F mF ∧ AllocFramedIn A mCtxOps ∧ LkExtFramed A (Eq mCtxOps) ∧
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
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
     Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps) m

/-- Sound `ctxRaw`/`opsRaw`-framed Live Kissat pre-`alloc_tc` invariant (`KfCacheInv` enabled). -/
abbrev KfCtxPreInv (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) :=
  fun rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr lkenv =>
    KfCtxGenPreInv (KfCacheInv bud env oc lkenv) rt envP envVer stRaw ctxRaw hooks mrd fuel
      outErr le pad oldErr lkenv

/-- Unconditional `lkEnvCovPinsCacheSound` for EVERY `mEnv` whenever `LkEnvPinsMatch` holds! -/
theorem kfCtx_pinsMatch_to_cacheSound {lkenv : LkEnv} {envP pins np : BitVec 64}
    {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    (hPinsEq : mvPins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hPinsMatch : LkEnvPinsMatch lkenv
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (mEnv : Mem 64) :
    lkEnvCovPinsCacheSound lkenv envP pins np pes mvPins mEnv :=
  fun _ _ _ _ _ _ _ _ _ _ => hPinsEq ▸ hPinsMatch

/-- `v2AlignEnvInv` + `dl_envPin` directly imply `LkEnvProbeWf` on any `mEnv` satisfying
`dl_envPin ed envRaw` (ZERO extra probe hypothesis!). -/
theorem kfCtx_dlEnvPin_to_probeWf {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} (hEnv : v2AlignEnvInv (H, ext) envRaw ed) {mEnv : Mem 64}
    (hPin : dl_envPin ed envRaw mEnv) :
    ∀ es cap slots R0, (cell64 envRaw es ⋆ cell64 (envRaw + 8#64) cap ⋆
      Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
      slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot) := by
  obtain ⟨qi', upGen', _, hmE⟩ := hPin
  intro es cap slots R0 hm0 hsl
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) mEnv → (cell64 a v2 ⋆ P2) mEnv → v1 = v2 := fun h1 h2 =>
    Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hmE; unfold Env.ProofsEnv.lkEnvFullMem lkEnvStructMem at hmE
    have hCap : cap = ed.cap := eq64 (by fperm hm0) (by fperm hmE)
    rw [hCap, (hEnv.1.2.1 hes).1] at hsl
    have hnil : slots = [] := List.eq_nil_of_length_eq_zero hsl
    subst hnil; exact fun _ h => by simp at h
  · rw [ite_eq_right hes] at hmE; unfold Env.ProofsEnv.lkEnvFullMem lkEnvStructMem at hmE
    have hEs : es = ed.es := eq64 (by fperm hm0) (by fperm hmE)
    have hCap : cap = ed.cap := eq64 (by fperm hm0) (by fperm hmE)
    subst hEs; subst hCap
    have hSlLen : ed.slots.length = ed.cap.toNat := (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    rw [lkEnvEntriesMem_eq_slots] at hm0
    have hDetS : ∀ {base : BitVec 64} {s1 s2 : List Env.ProofsEnv.LkEnvSlot}
        {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
        (Env.ProofsEnv.lkEnvSlots base s1 ⋆ R1) mEnv →
        (Env.ProofsEnv.lkEnvSlots base s2 ⋆ R2) mEnv → s1 = s2 := by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 R1 R2 hl h1 h2; cases s2 with
        | nil => simp at hl
        | cons b bs =>
          simp only [Env.ProofsEnv.lkEnvSlots] at h1 h2
          rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
          unfold Env.ProofsEnv.LkEnvSlot.atPtr at h1 h2; dsimp only at h1 h2
          have e0 := eq64 (a := base) (by fperm h1) (by fperm h2)
          have e1 := eq64 (a := base + 8#64) (by fperm h1) (by fperm h2)
          have e2 := eq64 (a := base + 16#64) (by fperm h1) (by fperm h2)
          have e3 := eq64 (a := base + 24#64) (by fperm h1) (by fperm h2)
          subst e0 e1 e2 e3
          exact congrArg (List.cons _) (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
    have hEqSl : slots.map lkEnvEntryToSlot = ed.slots :=
      hDetS (by simp [hsl, hSlLen]) (by fperm hm0) (by fperm hmE)
    rw [hEqSl]; exact (hEnv.1.2.2 hes).2.2.2.2.2.2.2.2.2.1

end

/-! ## 2. Private `KfCtxGenPreInv` Round-Trip (`alloc_tc` / `readErr` / `destroy_tc` / `free_tc`) -/

private theorem kfcx_cell64_det {a v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 a v1 ⋆ R1) m) (h2 : ∃ R2, (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  let ⟨_, hm1⟩ := h1; let ⟨_, hm2⟩ := h2
  Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm2))

private theorem kfcx_cell32_sameDom {p : BitVec 64} {v1 v2 : BitVec 32} {m1 m2 : Mem 64}
    (h1 : cell (t := i32) p v1 m1) (h2 : cell (t := i32) p v2 m2) (k : BitVec 64) :
    k ∈ m1 ↔ k ∈ m2 :=
  (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) h1) k).trans
    (UnivAddDeclIndWpBase.region_mem_iff (cell_to_region (b := 4) h2) k).symm

private theorem kfcx_writeOptU32_sameDom {p : BitVec 64} {oldV newV : BitVec 32}
    {mBase m0 : Mem 64} {K : Mem 64 → Prop}
    (h0 : ((if p = 0#64 then emp else cell (t := i32) p oldV) ⋆ Eq mBase) m0)
    (hK : ∀ m1, (∀ k, k ∈ m1 ↔ k ∈ m0) →
      ((if p = 0#64 then emp else cell (t := i32) p newV) ⋆ Eq mBase) m1 → K m1) :
    sfWriteOptU32 p newV m0 K := by
  dsimp only [sfWriteOptU32]
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h0 ⊢; exact hK m0 (fun _ => Iff.rfl) (by rw [ite_eq_left hp]; exact h0)
  · rw [ite_eq_right hp] at h0 ⊢
    refine ⟨oldV, Eq mBase, h0, fun m1 hm1 =>
      hK m1 (fun k => ?_) (by rw [ite_eq_right hp]; exact hm1)⟩
    obtain ⟨mC0, mB0, hu0, _, hC0, hB0⟩ := sep_iff.mp h0
    obtain ⟨mC1, mB1, hu1, _, hC1, hB1⟩ := sep_iff.mp hm1
    subst hB0; subst hB1
    rw [← hu1, ← hu0, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff, kfcx_cell32_sameDom hC1 hC0 k]

private theorem kfcx_allocFramed_sameDom {A : AllocMap} {m0 m1 : Mem 64}
    (hAF : AllocFramedIn A m0) (hFr : LkExtFramed A (Eq m0))
    (hsd : ∀ k, k ∈ m1 ↔ k ∈ m0) :
    AllocFramedIn A m1 ∧ LkExtFramed A (Eq m1) :=
  ⟨fun q c hq =>
     let ⟨h1, h2, h3, h4⟩ := hAF q c hq; ⟨h1, h2, fun i hi => (hsd _).mpr (h3 i hi), h4⟩,
   fun q c hq _ hmx => hmx ▸ (hsd q).mpr (hFr q c hq m0 rfl)⟩

private theorem kfcx_oom_write {P_cache}
    {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hPre : KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hK : ∀ m', KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr
      le pad 15#32 lkenv R_env rawBase envPin extInv H R A F m' → K m') :
    sfWriteOptU32 outErr 15#32 m K := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, _, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hEnvPin, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hm0⟩
  obtain ⟨mBaseCO, mErr0, huCO, hdCO, hmBaseCO, hmErr0⟩ := sep_iff.mp (by fperm hmCtxOps :
    ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF) ⋆
     (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps)
  obtain ⟨mCO', mZRest, huZR, hdZR, hmCO', hmZRest⟩ := sep_iff.mp (by fperm hm0 :
    (Eq mCtxOps ⋆ (LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt)) m)
  subst hmCO'
  have hmErrSep : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
      (Eq mBaseCO ⋆ Eq mZRest)) m := by
    have hCO : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ Eq mBaseCO)
        mCtxOps := by
      have h := sep_iff.mpr ⟨mBaseCO, mErr0, huCO, hdCO, rfl, hmErr0⟩; fperm h
    have h1 := sep_iff.mpr ⟨mCtxOps, mZRest, huZR, hdZR, hCO, rfl⟩; fperm h1
  obtain ⟨mErrA, mRestB, huEB, hdEB, hmErrA, hmRestB⟩ := sep_iff.mp hmErrSep
  refine kfcx_writeOptU32_sameDom (mBase := mRestB)
    (sep_iff.mpr ⟨mErrA, mRestB, huEB, hdEB, hmErrA, rfl⟩) fun mW _ hmW => ?_
  have hmW2 := sep_mono (P := Eq mRestB) (fun _ hx => hx ▸ hmRestB)
    (by fperm hmW : (Eq mRestB ⋆ _) mW)
  obtain ⟨mCtxOpsW, mW1, huCW, hdCW, hmCtxOpsW0, hmW1⟩ := sep_iff.mp (by fperm hmW2 :
    (((if outErr = 0#64 then emp else cell (t := i32) outErr 15#32) ⋆ Eq mBaseCO) ⋆ Eq mZRest) mW)
  have hsdCO : ∀ k, k ∈ mCtxOpsW ↔ k ∈ mCtxOps := fun k => by
    obtain ⟨mE1, mB1, hu1, _, hE1, hB1⟩ := sep_iff.mp hmCtxOpsW0; subst hB1
    rw [← hu1, ← huCO, ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
    by_cases ho : outErr = 0#64
    · rw [ite_eq_left ho] at hE1 hmErr0
      have h1 := emp_iff.mp hE1; have h2 := emp_iff.mp hmErr0; subst h1; subst h2; simp [or_comm]
    · rw [ite_eq_right ho] at hE1 hmErr0; rw [kfcx_cell32_sameDom hE1 hmErr0 k, or_comm]
  have ⟨hAFW, hFrAW⟩ := kfcx_allocFramed_sameDom hAF hFrA hsdCO
  have hmCtxOpsW : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr 15#32)) mCtxOpsW := by
    have h1 := sep_mono (P := Eq mBaseCO) (fun _ hx => hx ▸ hmBaseCO)
      (by fperm hmCtxOpsW0 : (Eq mBaseCO ⋆ _) mCtxOpsW)
    fperm h1
  have hmWFinal : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
     cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
     lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW) mW := by
    have h1 := sep_iff.mpr ⟨mCtxOpsW, mW1, huCW, hdCW, rfl, hmW1 ▸ hmZRest⟩; fperm h1
  exact hK mW ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
    mCtxOpsW, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    hHeq, trivial, hmCtxOpsW, hmF, hAFW, hFrAW, hmExt, hmEnv, hEnvPin, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx, hmWFinal⟩

private theorem kfcx_allocTc_to_kf
    {bud env oc} {rt envP envVer stRaw ctxRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hOom : ∀ m', KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
      oldErr lkenv R_env rawBase envPin extInv H R A F m' → Q (0#64, ()) m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (mCtxOps mF0 mPack : Mem 64) (H_sub : LkHeapMap)
      (m' : Mem 64) (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub →
      tcRaw ≠ 0#64 → 120 ≤ tcCap → tcRaw.toNat + tcCap < 2 ^ 64 →
      rawBase tcRaw = none → A tcRaw = none →
      (∀ q c, rawBase q = some c → q ≠ stRaw →
        ∃ dyn ngP ngI m0, msTcFixedMem cfg dyn ngP ngI m0 ∧ q ∉ m0) →
      F mF0 →
      (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps →
      AllocFramedIn A mCtxOps → LkExtFramed A (Eq mCtxOps) →
      (Eq mCtxOps ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack →
      KfTcInv bud env oc lkenv cfg (rawBase.insert tcRaw tcCap) extInv H_sub R A
        (Eq mPack) 0 128 m' →
      Q (tcRaw, ()) m') :
    lkSfV2AllocTcSpec (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) c0MheapMallocSpec lkTcInitSpec
      (ctxRaw, envP, 0#64, safety, ()) m Q (fun _ _ _ _ => False) := by
  rcases hPre with ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr,
    mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, hHeq, hCache, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub,
    hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hng, hngIdx, hm0⟩
  have hmUnp : (LkTwoZoneExtInv rt H_real LkPersistMap.empty
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆
      cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
      lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
      cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) m := by
    have h1 := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmCtxOps)
      (by fperm hm0 : (Eq mCtxOps ⋆ _) m)
    fperm h1
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold sfCtxMem at hmUnp; fperm hmUnp, ?_⟩
  rw [ite_eq_right hStNe]
  obtain ⟨⟨henvNe, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := kfcx_cell64_det ⟨_, by fperm hmE⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp) (by fperm hm0 : (Eq mEnv ⋆ _) m)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _, by rw [ite_eq_right henvNe]; fperm hComb, ?_⟩
  have hMix : lkTcEnvVerTag envP envVer = lkSfMixEnvVer envP envVer := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨rt, _, by fperm hm0, ?_⟩
  refine lkTwoZoneExt_malloc_buf (by fperm hm0) fun tcRaw m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom m1 ⟨hCtxNe, hStNe, hrtNe, henvNe0, hRecAr,
      mCtxOps, mF, mExt, mEnv, H_sub, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      hHeq, hCache, hmCtxOps, hmF, hAF, hFrA, hmExt, hmEnv, hPinE, hRaw, hSub, hdisjRE, hdisjRC,
      hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hng, hngIdx,
      by fperm hm1⟩
  · dsimp only; rw [ite_eq_right htc0]
    have h120 : (120#64 : BitVec 64).toNat = 120 := rfl; rw [h120] at h120le
    have htc8 : tcRaw + 8#64 ≠ 0#64 := fun h => by
      have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
    have hTcParts : rawBase tcRaw = none ∧ A_ext tcRaw = none ∧
        cs.bufLive tcRaw = none ∧ A tcRaw = none := by
      simp only [allocMapUnion_none_iff] at htcExtNone
      exact ⟨htcExtNone.1.1, htcExtNone.1.2.1, htcExtNone.1.2.2, htcExtNone.2⟩
    have hAeq : (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A).insert
        tcRaw tcCap =
        allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
          (allocMapUnion A_ext cs.bufLive)) A := by
      funext q; by_cases hqt : q = tcRaw <;> simp [allocMapUnion, AllocMap.insert, hqt]
    rw [hAeq] at hm1
    have hsp : (region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps) m1 := by
      have h0 : (region tcRaw tcCap ⋆
          (LkTwoZoneExtInv rt H_real LkPersistMap.empty
            (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
              (allocMapUnion A_ext cs.bufLive)) A) ⋆
           cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
           lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
           cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOps)) m1 := by fperm hm1
      rw [← region_merge_eq (a := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
        (by omega) (by omega)] at h0; fperm h0
    have hspUnp := sep_mono (P := Eq mCtxOps) (fun _ hx => hx ▸ hmCtxOps)
      (by fperm hsp : (Eq mCtxOps ⋆ _) m1)
    refine ⟨hooks, mrd, fuel, _, by unfold sfCtxMem at hspUnp; fperm hspUnp, ?_⟩
    obtain ⟨_, hflHi⟩ := lkSfV2ClampFuel_bounds fuel
    have hmrdNe0 : lkSfV2ClampMrd mrd ≠ 0#64 := fun h => by
      have := (lkSfV2ClampMrd_bounds mrd).1; rw [h] at this; simp at this
    have hflNe0 : lkSfV2ClampFuel fuel ≠ 0#64 := fun h => by
      have := (lkSfV2ClampFuel_bounds fuel).1; rw [h] at this; simp at this
    dsimp only [lkCps, lkTcInitSpec]
    refine ⟨0#64, _, by fperm hsp, fun m2 hm2 => ?_⟩
    rw [ite_eq_right hmrdNe0, ite_eq_right hflNe0] at hm2
    obtain ⟨mPack, m2Rest, huP, hdP, hmPack, hm2Rest⟩ := sep_iff.mp
      (by fperm hm2 : ((Eq mCtxOps ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆ _) m2)
    have hmSub : ∀ q, q ∈ mCtxOps → q ∈ mPack := fun q hq => by
      obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp hmPack
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hq))
    have hAF' : AllocFramedIn A mPack := fun q c hqc =>
      let ⟨h1, h2, h3, h4⟩ := hAF q c hqc; ⟨h1, h2, fun i hi => hmSub _ (h3 i hi), h4⟩
    have hFrA' : LkExtFramed A (Eq mPack) := fun q c hqc m0 hm0 =>
      hm0 ▸ hmSub q (hFrA q c hqc mCtxOps rfl)
    let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
      htc8 hrtNe henvNe0 hRecAr
    let dyn0 : SfTcDyn :=
      { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
        maxRecD := lkSfV2ClampMrd mrd, fl := lkSfV2ClampFuel fuel, err := 0#32, pad := 0#32,
        d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hTotEq : (fun p => (msLocRc dyn0 cs R_pin ngPfx p + R_ext p) + rcFull R_env R p) =
        (fun p => ((rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + R_ext p) +
          rcFull R_env R p) := by funext p; simp [msLocRc, diagRc, rcUnitOpt, dyn0]
    have hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
        ∃ dyn ngP ngI m0, msTcFixedMem cfg dyn ngP ngI m0 ∧ q ∉ m0 := by
      intro q c hq hneSt
      have hqE : q ∈ mEnv := (hRaw q c hq).resolve_left hneSt
      have hfin0 := sep_iff.mpr ⟨mPack, m2Rest, huP, hdP, rfl, hm2Rest⟩
      have hmSep : (msTcFixedMem cfg dyn0 ngPfx ngIdx ⋆ (Eq mEnv ⋆
          (LkTwoZoneExtInv rt H_real LkPersistMap.empty
            (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
              (allocMapUnion A_ext cs.bufLive)) A) ⋆
           cs.mem stRaw ⋆ Eq mExt ⋆ Eq mPack))) m2 := by
        unfold msTcFixedMem; dsimp only [cfg, kfaMkCfg, dyn0]; fperm hfin0
      obtain ⟨m0, mR, _, hd0, hm0, hR⟩ := sep_iff.mp hmSep
      refine ⟨dyn0, ngPfx, ngIdx, m0, hm0, fun hq0 => ?_⟩
      obtain ⟨mE0, _, huE0, _, hE0, _⟩ := sep_iff.mp hR
      have hqR : q ∈ mR := by
        rw [← huE0, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl (hE0 ▸ hqE)
      have := ExtHashMap.mem_inter_iff.mpr ⟨hq0, hqR⟩
      rw [← ExtHashMap.inter_eq, hd0] at this; exact ExtHashMap.not_mem_empty this
    refine hOk tcRaw tcCap mCtxOps mF mPack H_sub m2 htc8 hrtNe henvNe0 hRecAr hHeq htc0 h120le
      hfitTc hTcParts.1 hTcParts.2.2.2 hNoFix hmF hmCtxOps hAF hFrA hmPack
      ⟨mPack, mExt, mEnv, H_real, dyn0, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, [],
       hCache, rfl, hAF', hFrA', hmExt, ⟨hmEnv, hPinE, trivial⟩,
       (UnivMpzBoundLeBase.rawBaseFramedIn_insert_tc (cfg := cfg) (cap := tcCap) fun q c hq => by
         rcases hRaw q c hq with rfl | hmE'
         · exact UnivMpzBoundLeBase.rawBaseFramedIn_insert_st (cfg := cfg) (cap := c)
             (UnivMpzBoundLeBase.rawBaseFramedIn_empty cfg mEnv) q c
             (by simp [AllocMap.insert, cfg, kfaMkCfg])
         · exact Or.inr hmE'),
       (by dsimp only [kfaMkCfg]; rw [hTotEq]; exact hSub),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hTcParts.2.1
         · simp only [AllocMap.insert, hp, ↓reduceIte]; exact hdisjRE p),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hTcParts.2.2.1
         · simp only [AllocMap.insert, hp, ↓reduceIte]; exact hdisjRC p),
       hdisjEC,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hTcParts.2.2.2
         · simp only [allocMapUnion, AllocMap.insert, hp, ↓reduceIte]; exact hdisjBA p),
       hwf, hnd, hmd, hmpz, hmpzLe, hcsSz,
       (by dsimp only [kfaMkCfg]; rw [hTotEq]; exact hrc),
       (by dsimp only [kfaMkCfg]; rw [hTotEq]; exact hLive),
       hcsWf, hflHi, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl,
       rfl, .nil, Or.inl rfl, hng, hngIdx, ?_⟩
    have hfin := sep_iff.mpr ⟨mPack, m2Rest, huP, hdP, rfl, hm2Rest⟩
    unfold msTcFixedMem; dsimp only [cfg, kfaMkCfg, dyn0]; fperm hfin

private theorem kfcx_readErr_write_destroyFree_gen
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
    {F : Mem 64 → Prop} {mCtxOps0 mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
      ∃ dyn ngP ngI m0, msTcFixedMem
        (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
          htc8 hrtNe henvNe hRecAr) dyn ngP ngI m0 ∧ q ∉ m0)
    (hmF0 : F mF0)
    (hmCtxOps0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    (hAF0 : AllocFramedIn A mCtxOps0) (hFrA0 : LkExtFramed A (Eq mCtxOps0))
    (hmPack0 : (Eq mCtxOps0 ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack)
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
       (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      KfCtxGenPreInv P_cache rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad (errFn errRaw)
        lkenv R_env rawBase envPin extInv H' R A F m' → K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  let cfg := kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
    htc8 hrtNe henvNe hRecAr
  rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hCache, hmFEq, _, _, hmExt, hmEnv, hRaw, hSub, hdisjRE,
    hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, _hfl,
    _herr0, _hd1, _hd2, _hd3, hlen, hch, _hlp, hng, hngIdx, hm⟩
  cases hmFEq
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    refine ⟨dyn.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm, ?_⟩
    obtain ⟨mBaseCO, mErr0, huCO, hdCO, hmBaseCO, hmErr0⟩ := sep_iff.mp (by fperm hmCtxOps0 :
      ((sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0) ⋆
       (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    obtain ⟨mSlk0, mRest0, huS, hdS, hmSlk0, hmRest0⟩ := sep_iff.mp (by
      have h0 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ hmPack0)
        (by fperm hm : (Eq mPack ⋆ _) m)
      fperm h0 : (region (tcRaw + 120#64) (tcCap - 120) ⋆
        (Eq mCtxOps0 ⋆ (LkTwoZoneExtInv rt H_real LkPersistMap.empty
          (allocMapUnion (allocMapUnion (rawBase.insert tcRaw tcCap)
            (allocMapUnion A_ext cs.bufLive)) A) ⋆
         msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt))) m)
    obtain ⟨mCO', mZRest, huZR, hdZR, hmCO', hmZRest⟩ := sep_iff.mp hmRest0; subst hmCO'
    have hmErrSep : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
        Eq mBaseCO ⋆ Eq mSlk0 ⋆ Eq mZRest) m := by
      have hCO : ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆ Eq mBaseCO)
          mCtxOps0 := by
        have h := sep_iff.mpr ⟨mBaseCO, mErr0, huCO, hdCO, rfl, hmErr0⟩; fperm h
      have h1 := sep_iff.mpr ⟨mSlk0, mRest0, huS, hdS, rfl,
        sep_iff.mpr ⟨mCtxOps0, mZRest, huZR, hdZR, hCO, rfl⟩⟩; fperm h1
    obtain ⟨mErrA, mRestB, huEB, hdEB, hmErrA, hmRestB⟩ := sep_iff.mp (by fperm hmErrSep :
      ((if outErr = 0#64 then emp else cell (t := i32) outErr oldErr) ⋆
       (Eq mBaseCO ⋆ Eq mSlk0 ⋆ Eq mZRest)) m)
    refine kfcx_writeOptU32_sameDom (mBase := mRestB)
      (sep_iff.mpr ⟨mErrA, mRestB, huEB, hdEB, hmErrA, rfl⟩) fun mW _ hmW => ?_
    have hmW2 := sep_mono (P := Eq mRestB) (fun _ hx => hx ▸ hmRestB)
      (by fperm hmW : (Eq mRestB ⋆ _) mW)
    obtain ⟨mCtxOpsW, mW1, huCW, hdCW, hmCtxOpsW0, hmW1⟩ := sep_iff.mp (by fperm hmW2 :
      (((if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err)) ⋆ Eq mBaseCO) ⋆
       (Eq mSlk0 ⋆ Eq mZRest)) mW)
    have hsdCO : ∀ k, k ∈ mCtxOpsW ↔ k ∈ mCtxOps0 := fun k => by
      obtain ⟨mE1, mB1, hu1, _, hE1, hB1⟩ := sep_iff.mp hmCtxOpsW0; subst hB1
      rw [← hu1, ← huCO, ExtHashMap.union_eq, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.mem_union_iff]
      by_cases ho : outErr = 0#64
      · rw [ite_eq_left ho] at hE1 hmErr0
        have h1 := emp_iff.mp hE1; have h2 := emp_iff.mp hmErr0; subst h1; subst h2; simp [or_comm]
      · rw [ite_eq_right ho] at hE1 hmErr0; rw [kfcx_cell32_sameDom hE1 hmErr0 k, or_comm]
    have ⟨hAFW, hFrACOW⟩ := kfcx_allocFramed_sameDom hAF0 hFrA0 hsdCO
    have hmCtxOpsW : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
        (if outErr = 0#64 then emp else cell (t := i32) outErr (errFn dyn.err))) mCtxOpsW := by
      have h1 := sep_mono (P := Eq mBaseCO) (fun _ hx => hx ▸ hmBaseCO)
        (by fperm hmCtxOpsW0 : (Eq mBaseCO ⋆ _) mCtxOpsW)
      fperm h1
    obtain ⟨mPackW, mWRest, huPW, hdPW, hmPackW, hmWRest⟩ := sep_iff.mp (by
      have h1 := sep_iff.mpr ⟨mCtxOpsW, mW1, huCW, hdCW, rfl, hmW1⟩
      fperm h1 : ((Eq mCtxOpsW ⋆ Eq mSlk0) ⋆ Eq mZRest) mW)
    have hFrAW : LkExtFramed A (Eq mPackW) := fun q c hqc mx hmx => by
      subst hmx; obtain ⟨mA, _, hU, _, hA, _⟩ := sep_iff.mp hmPackW
      rw [← hU]; exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hA ▸ hFrACOW q c hqc mCtxOpsW rfl))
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
        (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW) :=
      msReachEx_extFramed (cfg := cfg) (H_real := H_real) (dyn := dynClr)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed hmExt) hcsWf hFrAW
    have hDecOpt : ∀ (x : BitVec 64) (H0 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
        (K0 : Mem 64 → Prop),
        LkAlgHeapInvLe 0 H0 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty A_tot ⋆
          (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW)) m0 →
        (∀ H1 m1, LkHeapLeOn (HeapReach H0 (rcSupp Rx)) H0 H1 →
          (∀ p o', H1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe 0 H1 Rx →
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty A_tot ⋆
            (msTcFixedMem cfg dynClr ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW))
            m1 → K0 m1) →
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
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem stRaw ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mPackW)) mW := by
      have h0 := sep_iff.mpr ⟨mPackW, mWRest, huPW, hdPW, rfl, hmWRest ▸ hmZRest⟩; fperm h0
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, ?_⟩
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨stRaw, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hmWPack; fperm hmWPack, fun m1 hm1 => ?_⟩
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
    refine hDecOpt dyn.d1 H_real _ m1 _ hAlg0' hm1Fixed fun H1 m2 hle1 hsub1 hAlg1 hm2 => ?_
    have hAlg1' : LkAlgHeapInvLe 0 H1 (fun p =>
        (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
        (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) := by
      have hEq : (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) =
        (fun p => R_base p + (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) := by funext p; omega
      rwa [hEq]
    refine hDecOpt dyn.d2 H1 _ m2 _ hAlg1' hm2 fun H2 m3 hle2 hsub2 hAlg2 hm3 => ?_
    refine hDecOpt dyn.dn H2 R_base m3 _ hAlg2 hm3 fun H3 m4 hle3 hsub3 hAlg3 hm4 => ?_
    have hle1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hle2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 :=
      hle2.anti (heapReach_mono_root fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hLiveB0 : ∀ q, rcSupp R_base q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by
        have hEq := congrFun hRtotEq q
        dsimp only [rcSupp, cfg, kfaMkCfg] at hq ⊢; rw [hEq]; omega)
    have hLiveB1 : ∀ q, rcSupp R_base q → LkLiveObjAtH H1 q := fun q hq =>
      hAlg1.2.2.2.2.2.2.2 q (by dsimp only [rcSupp] at hq ⊢; omega)
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 := fun p o hp ho => by
      obtain ⟨o1, h1, hp1, ht1, hot1, hcs1⟩ := hle1' p o hp ho
      have hp1R := heapReach_of_heapLeOn (liveFootprint_reach hnd hLiveB0) hle1'
        (fun _ h => TwoZoneReach.root h) p hp
      obtain ⟨o2, h2, hp2, ht2, hot2, hcs2⟩ := hle2' p o1 hp1R h1
      have hp2R := heapReach_of_heapLeOn (liveFootprint_reach hAlg1.2.1 hLiveB1) hle2'
        (fun _ h => TwoZoneReach.root h) p hp1R
      obtain ⟨o3, h3, hp3, ht3, hot3, hcs3⟩ := hle3 p o2 hp2R h2
      exact ⟨o3, h3, hp3.trans (hp2.trans hp1), ht3.trans (ht2.trans ht1),
        hot3.trans (hot2.trans hot1), hcs3.trans (hcs2.trans hcs1)⟩
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o3 h3 =>
        let ⟨o2, h2, e23⟩ := hsub3 p o3 h3; let ⟨o1, h1, e12⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e01⟩ := hsub1 p o1 h1; ⟨o0, h0, e23.trans (e12.trans e01)⟩
    refine ⟨stRaw, rt, _, by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, ?_⟩
    dsimp only [lkCps, TypeChecker.LocalCtxProofs.lkLctxDestroySpec]
    refine ⟨dyn.head, dyn.numIdx, 0#64, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by rw [hHead1]; decide))]
    refine ⟨dyn.lpP, hooks, _, by fperm hm5, fun m6 hm6 => ?_⟩
    have hm6Unp : (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
        region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW) m6 := by
      have h0 := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW)
        (by fperm hm6 : (Eq mPackW ⋆ _) m6)
      have h1 := sep_mono (P := Eq mSlk0) (fun _ hx => hx ▸ hmSlk0)
        (by fperm h0 : (Eq mSlk0 ⋆ _) m6)
      have h2 : (lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64 dyn.recD
            dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
            (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
             region (tcRaw + 120#64) (tcCap - 120) ⋆
             cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
             lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
             cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
             Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW)) m6 := by unfold lkTypeCheckerMem; fperm h1
      have h3 := sep_mono (P := lkTypeCheckerMem tcRaw stRaw 1#64 0#64 0#64 safety dyn.er 0#64
          dyn.recD dyn.maxRecD dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64)
        (P' := region tcRaw 120) (fun _ h => sfV2AdBridge_tcMem_to_region120 h) h2
      fperm h3
    have hspMrg : ((region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120)) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW)) m6 := by fperm hm6Unp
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
        (hle13.anti (heapReach_mono_root fun q hq => by
          dsimp only [rcSupp, R_base, rcFull] at hq ⊢; omega)) hmEnv.1
    have hExt3 : extInv H3 R_ext A_ext mExt :=
      extMono (hle13.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_base] at hq ⊢; omega)) hmExt
    have hcsWf3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd
        (fun q hq => hLiveB0 q (by dsimp only [rcSupp, R_base] at hq ⊢; omega))
        (hle13.anti (heapReach_mono_root fun q hq => by
          dsimp only [rcSupp, R_base] at hq ⊢; omega)) hcsWf
    have hCache3 : P_cache H3 cs :=
      hPmono (R_tot := R_base)
        (fun q hq => by dsimp only [R_base]; omega) (fun q hq => by dsimp only [R_base]; omega)
        hcsWf hle13 hCache
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on (hle13.anti (heapReach_mono_root fun q hq => by
        dsimp only [rcSupp, R_base, rcUnit] at hq ⊢; omega))
        (heapClosed_reach _ _) (TwoZoneReach.root (by
          show 0 < R_base ngPfx; dsimp only [R_base, rcUnit]; simp only [↓reduceIte]; omega)) hng
    have hRawEnv : ∀ q c, rawBase q = some c → q = stRaw ∨ q ∈ mEnv := by
      intro q c hq; by_cases hqs : q = stRaw
      · exact Or.inl hqs
      · right
        have hneTc : q ≠ tcRaw := fun he => by subst he; rw [hrawTc] at hq; cases hq
        rcases hRaw q c (by rw [AllocMap.insert_ne _ hneTc]; exact hq) with hFix | hE
        · obtain ⟨d0, np0, ni0, m0, hm0, hq0⟩ := hNoFix q c hq hqs
          exact absurd (hFix d0 np0 ni0 m0 hm0) hq0
        · exact hE
    have hFrFree := sfV2AdBridge_extFramed_pre (stRaw := stRaw) (rt := rt) (pool := 0#64)
      (envP := envP) (envVer := envVer) (ngPfx := ngPfx) (ngIdx := ngIdx) (R_rest := emp)
      hRawEnv (extFramed hExt3) hcsWf3 hFrACOW
    refine lkTwoZoneExt_free_buf
      (F := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envP ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx ngIdx ⋆ cs.mem stRaw ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv ⋆ Eq mExt ⋆ Eq mCtxOpsW)
      htc0 (by omega) hAtotTc
      (by rw [hEraseEq]; exact fun q c hq mx hmx => hFrFree q c hq mx (by fperm hmx))
      (by fperm hspMrg) fun m7 hm7 => ?_
    rw [hEraseEq] at hm7
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) := by
      refine ⟨hAlg3.2.2.2.2.1, fun p o a s d ls c hr hp hpay => ?_⟩
      obtain ⟨o0, h0, heqP⟩ := hsub13 p o hp
      have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
      have hBackAll : ∀ q, HeapReach H3 (rcSupp R_base) q → HeapReach H_real (rcSupp R_base) q := by
        intro q hq; induction hq with
        | root hrt => exact TwoZoneReach.root hrt
        | step _ hedge ih =>
          refine TwoZoneReach.step ih ?_
          rcases hedge with ⟨t, objs, sc, ⟨hx0, hns, ⟨ox, hox, ht, hot, hpx⟩ | ⟨_, hpe, _⟩⟩, hmem⟩ |
            ⟨es, ⟨hx0, hns, ⟨ox, ac, hox, ht, hpx⟩ | ⟨_, _, _, hpe, _⟩⟩, hmem⟩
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
          have hEq := congrFun hRtotEq q; dsimp only [rcSupp] at hq ⊢; rw [hEq]; omega)
          p (hBackAll p hr)
      exact hB0.2 p o0 a s d ls c hr0 h0 (heqP.symm.trans hpay)
    let H3_sub := lkHeapReachPart H3 (rcSupp R_base)
    have hSub3 := lkHeapReachPart_strictSub hB3
    have hSubBase : LkHeapStrictSub H_sub H_real (rcSupp R_base) :=
      ⟨hSub.1, hSub.2.1, hSub.2.2.1, fun q o hq ho =>
        hSub.2.2.2 q o (heapReach_mono_root (fun p hp => by
          have hEq := congrFun hRtotEq p; dsimp only [rcSupp] at hp ⊢; rw [hEq]; omega) q hq) ho⟩
    have hStep3 : MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H3_sub) :=
      msStep_mask (kfc_strictSub_msStep hSubBase hle13
        (fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega)
        (fun q hq => by dsimp only [rcSupp, R_base] at hq ⊢; omega))
    exact hK dyn.err (lkHeapMaskTwoZone H3_sub) m7 hStep3
      ⟨hCtxNe, hStNe, hrtNe, henvNe, hRecAr,
       mCtxOpsW, mF0, mExt, mEnv, H3_sub, H3, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
       rfl, hCache3, hmCtxOpsW, hmF0, hAFW, hFrACOW, hExt3, hEnv3, hmEnv.2.1, hRawEnv, hSub3,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inl hrawTc
         · simpa [AllocMap.insert, hp] using hdisjRE p),
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inl hrawTc
         · simpa [AllocMap.insert, hp] using hdisjRC p),
       hdisjEC,
       (fun p => by
         by_cases hp : p = tcRaw
         · subst hp; exact Or.inr hATc
         · rcases hdisjBA p with h1 | h2
           · left; simpa [A_base0, allocMapUnion_none_iff, AllocMap.insert, hp] using h1
           · exact Or.inr h2),
       hAlg3.1, hAlg3.2.1, hAlg3.2.2.1, hAlg3.2.2.2.1, hAlg3.2.2.2.2.1, hAlg3.2.2.2.2.2.1,
       hAlg3.2.2.2.2.2.2.1, hAlg3.2.2.2.2.2.2.2, hcsWf3, hng3, hngIdx, by fperm hm7⟩

private theorem kfcx_readErr_kf
    {bud env oc} {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H_sub : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mCtxOps0 mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
      ∃ dyn ngP ngI m0, msTcFixedMem
        (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
          htc8 hrtNe henvNe hRecAr) dyn ngP ngI m0 ∧ q ∉ m0)
    (hmF0 : F mF0)
    (hmCtxOps0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    (hAF0 : AllocFramedIn A mCtxOps0) (hFrA0 : LkExtFramed A (Eq mCtxOps0))
    (hmPack0 : (Eq mCtxOps0 ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack)
    (hInv : KfTcInv bud env oc lkenv
      (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H_sub R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad (errFn errRaw)
        lkenv R_env rawBase envPin extInv H' R A F m' → K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW :=
  kfcx_readErr_write_destroyFree_gen (extInv := extInv) (P_cache := KfCacheInv bud env oc lkenv)
    extMono extFramed (fun h1 h2 h3 h4 h5 => kfc_cacheInv_mono_on h1 h2 h3 h4 h5)
    hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0 hmCtxOps0
    hAF0 hFrA0 hmPack0 hInv hK

private theorem kfcx_readErr_ms
    {rt envP envVer stRaw ctxRaw tcRaw hooks mrd fuel outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    {H_sub : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap}
    {F : Mem 64 → Prop} {mCtxOps0 mF0 mPack m : Mem 64}
    {errFn : BitVec 32 → BitVec 32} {K : BitVec 32 → Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hStNe : stRaw ≠ 0#64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (hrawTc : rawBase tcRaw = none) (hATc : A tcRaw = none)
    (hNoFix : ∀ q c, rawBase q = some c → q ≠ stRaw →
      ∃ dyn ngP ngI m0, msTcFixedMem
        (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin
          htc8 hrtNe henvNe hRecAr) dyn ngP ngI m0 ∧ q ∉ m0)
    (hmF0 : F mF0)
    (hmCtxOps0 : (sfCtxMem ctxRaw stRaw hooks mrd fuel le pad ⋆ Eq mF0 ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oldErr)) mCtxOps0)
    (hAF0 : AllocFramedIn A mCtxOps0) (hFrA0 : LkExtFramed A (Eq mCtxOps0))
    (hmPack0 : (Eq mCtxOps0 ⋆ region (tcRaw + 120#64) (tcCap - 120)) mPack)
    (hInv : SfTcMemSafeInvAtMemReachEx
      (kfaMkCfg rt envP envVer stRaw tcRaw hooks safety lkenv R_env envPin htc8 hrtNe henvNe hRecAr)
      (rawBase.insert tcRaw tcCap) extInv H_sub R A (Eq mPack) 0 128 m)
    (hK : ∀ errRaw H' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) H' →
      KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
        (errFn errRaw) lkenv R_env rawBase envPin extInv H' R A F m' → K errRaw m') :
    ∃ (tcErr : BitVec 32) (Re : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) tcErr ⋆ Re) m ∧
      sfWriteOptU32 outErr (errFn tcErr) m fun mW =>
        lkCps (lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec) (tcRaw, ())
          (fun () mEnd => K tcErr mEnd) mW := by
  rcases hInv with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hm⟩
  exact kfcx_readErr_write_destroyFree_gen (extInv := extInv) (P_cache := fun _ _ => True)
    extMono extFramed (fun _ _ _ _ _ => trivial) hCtxNe hStNe htc8 hrtNe henvNe hRecAr htc0 h120
    hfitTc hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack0
    ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes, trivial,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
     h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, hm⟩ hK

/-! ## 3. All `5` Real Compiled Live Kissat `sfV2AdTcEnv` Adapters Over `KfCtxPreInv` -/

public section

/-- **Adapter Call 1 (`lk_sf_v2_ad_check` on `kfUnsatThmType claimRet`)** over `KfCtxPreInv`. -/
theorem kfCtx_adCheck_thmType_ok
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
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F m)
    (he : LiveExprIn H e (kfUnsatThmType claimRet)) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lps [])
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort .zero) ∧
        KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' (rcAdd1 R r) A F m') →
      (r = 0#64 →
        KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
          errOut lkenv R_env rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F m') →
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
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfcx_allocTc_to_kf hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact kfcx_oom_write hm1 fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h) fun _ => hm2)
    fun tcRaw tcCap mCtxOps0 mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc
      hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have heS : LiveExprIn H_sub e (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ he)
  have hReS : RcReachMs R_env R H_sub e := rcReachMs_mask_iff.mp (hHeq ▸ hRe)
  have hlpS : LiveLpsIn H_sub lps [] := liveLpsIn_mask_iff.mp (hHeq ▸ hlp)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, heS, hReS, hlpS,
    fun r H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0
    exact kfcx_readErr_ms (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#64 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 hMs2) (fun h => absurd rfl h) fun _ => hPre3
  · obtain ⟨hrL, hI2⟩ := hT2 hr0
    exact kfcx_readErr_kf (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack hI2
      (errFn := fun te => if r = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        have hMs03 : MsStep R_env R H H' := by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 (msStep_weaken_add1 hMs2)
        have hrH' : LiveExprIn H' r (.sort .zero) :=
          liveExprIn_msStep (p := r) hMs2
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hrL)
        hOut r _ H' m3 hMs03 (fun _ => ⟨hrH', hPre3⟩) (fun h => absurd h hr0)

/-- **Adapter Call 2 (`lk_sf_v2_ad_ensure_sort` on `(.sort .zero, orig)`)** over `KfCtxPreInv`. -/
theorem kfCtx_adEnsureSort_prop_ok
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
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hse : LiveExprIn H se (.sort .zero)) (hRse : RcReachMs R_env R H se)
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → r = se ∧ LiveExprIn H' r (.sort .zero) ∧
        KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env rawBase envPin extInv H' (rcAdd1 R r) A F m') →
      (r = 0#64 →
        KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
          errOut lkenv R_env rawBase envPin extInv H' R A F m') →
      Q (r, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_ensure_sort"
      [i64, i64, i32, i64, i64, i64] [i64] (ctxRaw, envP, safety, se, oe, outErr, ()) m Q
      (fun _ _ _ _ => False) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  obtain ⟨hMal, hFree, hInc, hInit, hDest⟩ :=
    sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b (by omega)
  let S_es : Spec [i64, i64, i64] [i64] := fun (tc, e0, _, ()) m0 Q0 _ =>
    ∃ (tcCap : Nat) (mPack : Mem 64) (H_sub : LkHeapMap) (htc8 : tc + 8#64 ≠ 0#64)
      (hrtNe : rt ≠ 0#64) (henvNe : envP ≠ 0#64)
      (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64),
      let cfg := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr
      H = lkHeapMaskTwoZone H_sub ∧
      KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub R A (Eq mPack) 0 128 m0 ∧
      LiveExprIn H_sub e0 (.sort .zero) ∧ RcReachMs R_env R H_sub e0 ∧
      ∀ r H_sub' m', MsStep R_env R (lkHeapMaskTwoZone H_sub) (lkHeapMaskTwoZone H_sub') →
        (r = 0#64 → SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') →
        (r ≠ 0#64 → r = e0 ∧ LiveExprIn H_sub' r (.sort .zero) ∧
          KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' (rcAdd1 R r) A
            (Eq mPack) 0 128 m') → Q0 (r, ()) m'
  have hS_es : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has
      "lk_tc_ensure_sort" S_es := by
    rintro ⟨tc, e0, _, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, he0, hre0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcEnsureSort_prop_ok (bud := bud) (env := env) (oc := oc) (lkenv := lkenv)
      (cfgMs := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr)
      (rawBase := rawBase.insert tc tcCap) (extInv := extInv) (A := A) (F := Eq mPack)
      api ro hΨM hΨLe hB7 extMono hInv he0 fun H_sub' m' hMs hInv' =>
        hk0 e0 H_sub' m' hMs (fun h0 => False.elim (by rcases he0 with ⟨_, hc, _⟩; exact hc.1 h0))
          fun _ => ⟨rfl, liveExprIn_mask_iff.mp (liveExprIn_msStep hMs
            (rcReachMs_mask_iff.mpr hre0) (liveExprIn_mask_iff.mpr he0)), hInv'⟩
  have hS_esM : SpecMono S_es := by
    rintro ⟨tc, e0, _, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_ensure_sort ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_esM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_es
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfcx_allocTc_to_kf hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact kfcx_oom_write hm1 fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h) fun _ => hm2)
    fun tcRaw tcCap mCtxOps0 mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc
      hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have hseS : LiveExprIn H_sub se (.sort .zero) := liveExprIn_mask_iff.mp (hHeq ▸ hse)
  have hRseS : RcReachMs R_env R H_sub se := rcReachMs_mask_iff.mp (hHeq ▸ hRse)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, hseS, hRseS,
    fun r H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0
    exact kfcx_readErr_ms (extInv := extInv) extMono extFramed
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 7#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#64 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 hMs2) (fun h => absurd rfl h) fun _ => hPre3
  · obtain ⟨hreq, hrL, hI2⟩ := hT2 hr0
    exact kfcx_readErr_kf (extInv := extInv) extMono extFramed
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack hI2
      (errFn := fun te => if r = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 7#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        have hMs03 : MsStep R_env R H H' := by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 (msStep_weaken_add1 hMs2)
        have hrH' : LiveExprIn H' r (.sort .zero) :=
          liveExprIn_msStep (p := r) hMs2
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hrL)
        hOut r _ H' m3 hMs03 (fun _ => ⟨hreq, hrH', hPre3⟩) (fun h => absurd h hr0)

/-- **Adapter Call 3 (`lk_sf_v2_ad_is_prop` on `kfUnsatThmType claimRet`)** over `KfCtxPreInv`. -/
theorem kfCtx_adIsProp_thmType_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hB22 : minFloor + 22 * stepCost ≤ maxB)
    {bud env oc lkenv} {rt envP envVer stRaw ctxRaw hooks mrd fuel ty outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {R_env : BitVec 64 → Nat}
    {rawBase : AllocMap} {envPin : Mem 64 → Prop}
    {extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {A : AllocMap} {F : Mem 64 → Prop} {claimRet : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin extInv H R A F m)
    (hty : LiveExprIn H ty (kfUnsatThmType claimRet)) (hRty : RcReachMs R_env R H ty)
    (hOut : ∀ (res errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (res = 1#32 →
        KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env rawBase envPin extInv H' R A F m') →
      (res ≠ 1#32 → res = 0#32 ∧
        KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
          errOut lkenv R_env rawBase envPin extInv H' R A F m') →
      Q (res, ()) m') :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    sfV2AdTcEnv ro Ψ semL2 Γ1b "lk_sf_v2_ad_is_prop"
      [i64, i64, i32, i64, i64] [i32] (ctxRaw, envP, safety, ty, outErr, ()) m Q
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
        (res = 1#32 → KfTcInv bud env oc lkenv cfg (rawBase.insert tc tcCap) extInv H_sub' R A
          (Eq mPack) 0 128 m') →
        (res ≠ 1#32 → SfTcMemSafeInvAtMemReachEx cfg (rawBase.insert tc tcCap)
          extInv H_sub' R A (Eq mPack) 0 128 m') → Q0 (res, ()) m'
  have hS_ip : (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b).Has "lk_tc_is_prop"
      S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q0 _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, _, hInv, he0, hre0, hk0⟩
    dsimp only [extendSemEnv]; rw [ite_eq_left (by decide)]
    exact kf_tcIsProp_thmType_ok (bud := bud) (env := env) (oc := oc) (lkenv := lkenv)
      (cfgMs := kfaMkCfg rt envP envVer stRaw tc hooks safety lkenv R_env envPin
        htc8 hrtNe henvNe hRecAr)
      (rawBase := rawBase.insert tc tcCap) (extInv := extInv) (A := A) (F := Eq mPack)
      api ro hΨM hΨLe (by omega) rfl rfl extMono extFramed hPins hEqEnv hInv he0 hre0
      fun res H_sub' m' hMs hErr hOk =>
        hk0 res H_sub' m' hMs
          (fun h1 => (hOk (by rw [h1]; decide)).2)
          (fun hn1 => hErr (Classical.byContradiction fun hn2 => hn1 (hOk hn2).1))
  have hS_ipM : SpecMono S_ip := by
    rintro ⟨tc, e0, ⟨⟩⟩ m0 Q1 Q2 _ _
      ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4, hk⟩ hi
    exact ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, h1, h2, h3, h4,
      fun r H' m' a b c => hi _ _ (hk r H' m' a b c)⟩
  apply sfV2AdTcEnv_has_ad_is_prop ro Ψ semL2 Γ1b (S_clr := fun _ _ _ _ => False)
    (fun _ _ _ _ _ _ h => False.elim h) c0MheapMallocSpec_mono_d2 sfV2AdBridge_tcInit_mono
    lkTcDestroyExtCoreSpec_mono c0MheapFreeSpec_mono_d2 hS_ipM
    (fun _ _ _ _ h => False.elim h) hMal hInit hInc hDest hFree hS_ip
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
  dsimp only [lkSfAdIsPropSpec]
  refine kfcx_allocTc_to_kf hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact kfcx_oom_write hm1 fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (msStep_refl R_env R H) (fun h => by cases h) fun _ => ⟨rfl, hm2⟩)
    fun tcRaw tcCap mCtxOps0 mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc
      hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have htyS : LiveExprIn H_sub ty (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ hty)
  have hRtyS : RcReachMs R_env R H_sub ty := rcReachMs_mask_iff.mp (hHeq ▸ hRty)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, htyS, hRtyS,
    fun res H_sub' m2 hMs1 hT2 hF2 => ?_⟩
  dsimp only
  by_cases hr2 : res = 2#32
  · subst hr2; rw [ite_eq_left rfl]
    exact kfcx_readErr_ms (extInv := extInv) extMono extFramed
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack (hF2 (by decide))
      (errFn := fun te => if lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#32 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 hMs2) (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
  · rw [ite_eq_right hr2]
    by_cases hr1 : res = 1#32
    · subst hr1; rw [ite_eq_left rfl]
      obtain ⟨_, _, _, hW⟩ := kfcx_readErr_kf (extInv := extInv) extMono extFramed
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
        hmCtxOps0 hAF0 hFrA0 hmPack (hT2 rfl) (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 1#32 0#32 H' m3 (by
            rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
              (kf_inv_to_ms hInv1)
            exact msStep_trans hnd hL hMs1 hMs2) (fun _ => hPre3) (fun h => absurd rfl h)
      exact hW
    · rw [ite_eq_right hr1]
      obtain ⟨_, _, _, hW⟩ := kfcx_readErr_ms (extInv := extInv) extMono extFramed
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
        hmCtxOps0 hAF0 hFrA0 hmPack (hF2 hr1) (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 0#32 0#32 H' m3 (by
            rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
              (kf_inv_to_ms hInv1)
            exact msStep_trans hnd hL hMs1 hMs2) (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
      exact hW

/-- **Adapter Call 4 (`lk_sf_v2_ad_check` on `kfUnsatThmVal claimRet`)** over `KfCtxPreInv`. -/
theorem kfCtx_adCheck_thmVal_ok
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
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F m)
    (he : LiveExprIn H e (kfUnsatThmVal claimRet)) (hRe : RcReachMs R_env R H e)
    (hlp : LiveLpsIn H lps [])
    (hOut : ∀ (r : BitVec 64) (errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (r ≠ 0#64 → LiveExprIn H' r (kfUnsatValTy claimRet) ∧
        KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' (rcAdd1 R r) A F m') →
      (r = 0#64 →
        KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
          errOut lkenv R_env rawBase envPin
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F m') →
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
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
  dsimp only [lkSfAdExprCbSpec]
  refine kfcx_allocTc_to_kf hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact kfcx_oom_write hm1 fun m2 hm2 =>
        hOut 0#64 15#32 H m2 (msStep_refl R_env R H) (fun h => absurd rfl h) fun _ => hm2)
    fun tcRaw tcCap mCtxOps0 mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc
      hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have heS : LiveExprIn H_sub e (kfUnsatThmVal claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ he)
  have hReS : RcReachMs R_env R H_sub e := rcReachMs_mask_iff.mp (hHeq ▸ hRe)
  have hlpS : LiveLpsIn H_sub lps [] := liveLpsIn_mask_iff.mp (hHeq ▸ hlp)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, heS, hReS, hlpS,
    fun r H_sub' m2 hMs1 hF2 hT2 => ?_⟩
  by_cases hr0 : r = 0#64
  · subst hr0
    exact kfcx_readErr_ms (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack (hF2 rfl)
      (errFn := fun te => if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#64 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 hMs2) (fun h => absurd rfl h) fun _ => hPre3
  · obtain ⟨hrL, hI2⟩ := hT2 hr0
    exact kfcx_readErr_kf (extInv := extInv) (fun hle h => khd_extInv_mono hle h)
      (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack hI2
      (errFn := fun te => if r = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
        else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        have hMs03 : MsStep R_env R H H' := by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 (msStep_weaken_add1 hMs2)
        have hrH' : LiveExprIn H' r (kfUnsatValTy claimRet) :=
          liveExprIn_msStep (p := r) hMs2
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))
            (liveExprIn_mask_iff.mpr hrL)
        hOut r _ H' m3 hMs03 (fun _ => ⟨hrH', hPre3⟩) (fun h => absurd h hr0)

/-- **Adapter Call 5 (`lk_sf_v2_ad_is_def_eq` on `(valTy, thmType)`)** over `KfCtxPreInv` with
REAL LIVE Kissat Mode-V `bv_solve_bytes_buf` HIT at unrestricted `kf = 128`! -/
theorem kfCtx_adIsDefEq_valTy_thmType_liveHit_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) (Ψ_in Ψ Ψ1b : CodeSpecEnv)
    (hΨinM : ∀ p a b, SpecMono (Ψ_in p a b)) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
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
    (hHooksNe : hooks ≠ 0#64) (hCb0 : pAccelCb ≠ 0#64)
    (hCbBind : ∀ xs m0 Q0 X0,
      sfV2AccelCbEnv ro Ψ_in (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
        "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0 →
      Ψ pAccelCb [i64, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hEnvPin : ∀ mEnv, envPin mEnv →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins mEnv)
    (hEnvProbe : ∀ mEnv, envPin mEnv →
      ∀ es cap slots R0, (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
        Env.Spec.lkEnvEntriesMem es slots ⋆ R0) mEnv →
        slots.length = cap.toNat → LkEnvProbeWf (slots.map lkEnvEntryToSlot))
    (hPinsEq : mvM.pins =
      ((kwPinSpecs kissatWorkCap8K 20).map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hEvEq : mvM.evalWpName = some (lkStrName1 "evalNativeBinRc"))
    (hPins : lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20))
    (hRecs : V2KissatPinnedEnvRecsOk bud env) (hEqEnv : KfEqEnvOk bud lkenv)
    (hPre : KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad oldErr
      lkenv R_env rawBase envPin
      (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
      H R A F m)
    (ht : LiveExprIn H t (kfUnsatValTy claimRet)) (hs : LiveExprIn H s (kfUnsatThmType claimRet))
    (hRt : RcReachMs R_env R H t) (hRs : RcReachMs R_env R H s)
    (hOut : ∀ (res errOut : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      MsStep R_env R H H' →
      (res = 1#32 →
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) []
          (kfUnsatValTyV claimRet) (kfUnsatThmTypeV claimRet) (.sort .zero) ∧
        KfCtxPreInv bud env oc rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad errOut
          lkenv R_env rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F m') →
      (res ≠ 1#32 → res = 0#32 ∧
        KfCtxGenPreInv (fun _ _ => True) rt envP envVer stRaw ctxRaw hooks mrd fuel outErr le pad
          errOut lkenv R_env rawBase (lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
          (SfV2KissatSoundExtInv ro rt 0#64 hooks pAccelCb actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
            pins np tbl singH rsl ev csH pExec R_env pes mvM rest rawOuter F_outer 0#32)
          H' R A F m') →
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
      LiveExprIn H_sub t0 (kfUnsatValTy claimRet) ∧ LiveExprIn H_sub s0 (kfUnsatThmType claimRet) ∧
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
  have hCtxSt : ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 := ⟨hPre.1, hPre.2.1⟩
  dsimp only [lkSfAdIsDefEqSpec]
  refine kfcx_allocTc_to_kf hPre
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact kfcx_oom_write hm1 fun m2 hm2 =>
        hOut 0#32 15#32 H m2 (msStep_refl R_env R H) (fun h => by cases h) fun _ => by
          rcases hm2 with ⟨a1, a2, a3, a4, a5, mC, mF, mE, mEnv, Hs, Hr, cs, Rp, Re, Ae, np, ni, pn,
            b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
            b20, b21, b22, b23, b24, b25, b26, hm2'⟩
          exact ⟨rfl, a1, a2, a3, a4, a5, mC, mF, mE, mEnv, Hs, Hr, cs, Rp, Re, Ae, np, ni, pn,
            b1, b2, b3, b4, b5, b6, b7, b8, hEnvPin mEnv b9, b10, b11, b12, b13, b14, b15, b16, b17,
            b18, b19, b20, b21, b22, b23, b24, b25, b26, hm2'⟩)
    fun tcRaw tcCap mCtxOps0 mF0 mPack H_sub m1 htc8 hrtNe henvNe hRecAr hHeq htc0 h120 hfitTc
      hrawTc hATc hNoFix hmF0 hmCtxOps0 hAF0 hFrA0 hmPack hInv1 => ?_
  dsimp only; rw [ite_eq_right htc0]
  have htS : LiveExprIn H_sub t (kfUnsatValTy claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ ht)
  have hsS : LiveExprIn H_sub s (kfUnsatThmType claimRet) := liveExprIn_mask_iff.mp (hHeq ▸ hs)
  have hRtS : RcReachMs R_env R H_sub t := rcReachMs_mask_iff.mp (hHeq ▸ hRt)
  have hRsS : RcReachMs R_env R H_sub s := rcReachMs_mask_iff.mp (hHeq ▸ hRs)
  refine ⟨tcCap, mPack, H_sub, htc8, hrtNe, henvNe, hRecAr, hHeq, hInv1, htS, hsS, hRtS, hRsS,
    fun res H_sub' m2 hMs1 hT2 hF2 => ?_⟩
  dsimp only
  by_cases hr2 : res = 2#32
  · subst hr2; rw [ite_eq_left rfl]
    exact kfcx_readErr_ms (envPin := lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins)
      (extInv := extInv) (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
      hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
      hmCtxOps0 hAF0 hFrA0 hmPack (hF2 (by decide))
      (errFn := fun te => if lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te)
      fun _ H' m3 hMs2 hPre3 =>
        hOut 0#32 _ H' m3 (by
          rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
            (kf_inv_to_ms hInv1)
          exact msStep_trans hnd hL hMs1 hMs2) (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
  · rw [ite_eq_right hr2]
    by_cases hr1 : res = 1#32
    · subst hr1; rw [ite_eq_left rfl]
      obtain ⟨hDef, hI2⟩ := hT2 rfl
      obtain ⟨_, _, _, hW⟩ := kfcx_readErr_kf
        (envPin := lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins) (extInv := extInv)
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
        hmCtxOps0 hAF0 hFrA0 hmPack hI2 (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 1#32 0#32 H' m3 (by
            rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
              (kf_inv_to_ms hInv1)
            exact msStep_trans hnd hL hMs1 hMs2) (fun _ => ⟨hDef, hPre3⟩) (fun h => absurd rfl h)
      exact hW
    · rw [ite_eq_right hr1]
      obtain ⟨_, _, _, hW⟩ := kfcx_readErr_ms
        (envPin := lkEnvCovPinsCacheSound lkenv envP pins np pes mvM.pins) (extInv := extInv)
        (fun hle h => khd_extInv_mono hle h) (fun h => khd_extInv_framed h)
        hCtxSt.1 hCtxSt.2 htc8 hrtNe henvNe hRecAr htc0 h120 hfitTc hrawTc hATc hNoFix hmF0
        hmCtxOps0 hAF0 hFrA0 hmPack (hF2 hr1) (errFn := fun _ => 0#32) fun _ H' m3 hMs2 hPre3 =>
          hOut 0#32 0#32 H' m3 (by
            rw [hHeq]; let ⟨hnd, hL⟩ := UnivV2LiveKissatHitDefEqBase.khd_msReach_live_mask
              (kf_inv_to_ms hInv1)
            exact msStep_trans hnd hL hMs1 hMs2) (fun h => by cases h) fun _ => ⟨rfl, hPre3⟩
      exact hW

end

#assert_std3 KfCtxGenPreInv
#assert_std3 KfCtxPreInv
#assert_std3 kfCtx_pinsMatch_to_cacheSound
#assert_std3 kfCtx_dlEnvPin_to_probeWf
#assert_std3 kfCtx_adCheck_thmType_ok
#assert_std3 kfCtx_adEnsureSort_prop_ok
#assert_std3 kfCtx_adIsProp_thmType_ok
#assert_std3 kfCtx_adCheck_thmVal_ok
#assert_std3 kfCtx_adIsDefEq_valTy_thmType_liveHit_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatDeclHooksCtx
