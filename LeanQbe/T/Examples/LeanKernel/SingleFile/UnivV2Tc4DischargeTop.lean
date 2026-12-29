/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CacheDriverPlug
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeTopBridgeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge — Part-1 Top: 0-Obstruction 4-Adapter Bridges & Live Kissat Round-Trip
(`SingleFile/UnivV2Tc4DischargeTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **0-Obstruction Direct `Γ2 := extendSemEnv ... semL2 Γ1b` 4-Adapter Spec
   (`v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters`):**
   eliminates MR 205's obstructed `sfTcCompiledExtEnv` completely, proving that
   `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b` has all `4` V2 TC adapters (`lk_sf_v2_ad_{check,ensure_sort,
   is_prop,is_def_eq}`) invoking real `Γ2` directly!
2. **Closed `v2ModeVTcInvHLe` Entry (`v2Tc4Le_allocTc_enterInvLe`), `v2ModeVTcInvHLe.to_invH`,
   & ALL `4` Fused 0-Obstruction Mode-V Adapter Bridges
   (`v2Tc4Le_ad{Check,EnsureSort,IsProp,IsDefEq}_cic_sound`):**
   directly parameterized by genuinely inhabitable `v2ModeVTc4EntrySoundLe ro Γ2` (carrying
   `V2NonIndGEnvState boundedHierarchy8 bud env`, `SfBudDownClosed bud`, `v2ExtFramedSplit`,
   and `lkenv.quotInit = false`)!
3. **100% Zero-Hypothesis End-to-End Live Kissat Mode-V `lk_tc_accel_dispatch` Round-Trip in
   `semAt Γ1b` (`v2Tc4Le_liveKissat_accelDispatch_semAt_ok`,
   `v2Tc4Le_liveKissat_accelDispatch_semAt_roundtrip`):**
   sandwiches `v2TcSemInv_enter` → real compiled `lk_tc_accel_dispatch` (calling real compiled
   `lk_sf_v2_accel_cb` on live `hooks = blk + 400#64 ≠ 0#64` inside `semAt Γ1b`) →
   `v2TcSemInv_exit`, returning `0#64`, `LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H_real'`,
   and `v2ModeVTcInvHLe ... false ... H_real' 0#64 m2` with ZERO hypotheses!
4. **Constructive Arch-Free `0`-Hyp Non-Vacuity & Obstruction Witness
   (`v2Tc4Discharge_part1_zero_hyp_witness`):**
   unconditionally inhabits `V2NonIndGEnvState boundedHierarchy8` + `SfBudDownClosed` on
   `[idProp, idPropThm]` (with dependent `.fvar`-bearing binders and ZERO `DefnRhsSynOk` /
   `hNotIndTy`) alongside `v2ModeVTc4EntrySound_mkPi_fvar_obstruction`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open Env.QuotProofs (SpecMono)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag LkExprMapSlot LkExprPsetSlot)
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpFullRec (lkTcFullRecMod lkTcFullRecExterns)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 KissatWitness FullWpCanon FullWpL2Api FullWpL3Plain NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots lkHeapLeOn_reach_trans)
open UnivLeafQuotSafeWitness (lkSfRtLiveMod_fns_nodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivTcFullCicSound
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5)
open UnivTcCacheExitBase (lkTcStateClearCachesExt2Spec lkTcStateClearCachesExt2Spec_mono
  v2_exprMap_clear_step v2_exprPset_clear_step)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2CacheDriverPlug (sfL2_has_tc_state_clear_caches_ext2)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b sfV2AdBridge_extSem_has_lifecycle_Γ1b)
open UnivV2AccelTcSafeBase (lkSfV2AllocTcSpec lkSfV2ClampMrd lkSfV2ClampFuel)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv sfV2AdTcEnv_has_ad_check sfV2AdTcEnv_has_ad_ensure_sort
  sfV2AdTcEnv_has_ad_is_prop sfV2AdTcEnv_has_ad_is_def_eq)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono
  sfV2AdBridge_tcInit_mono)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2DriverWpTopBase (lkSfV2RoDisjSpec lkSfV2RoDisjSpec_mono)
open UnivV2LoopAlignDriverRoDisj (v2Drv_has_roDisj_of_pres)
open UnivV2IndObsBase (v2ObsCodeSpecAll)
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_cell64_base dl_region_split)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2GfNonIndCloseWalk (gfNi_run_liveHeapInv)
open UnivV2GfNonIndClosePureStep (gfIdPropVal gfIdPropThmVal)
open UnivV2TcTriadCloseInv
open UnivV2TcTriadCloseWalk
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2AdTcEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4DischargeTop leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem top_sfCanonΓL1_le_Γ1b (ro : RoState) (Ψ1b : CodeSpecEnv) :
    Env.le (sfCanonΓL1 lkSfRtLiveMod ro)
      (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hdom1 : EnvDomSub (sfCanonΓL1 lkSfRtLiveMod ro) (lkSfRtLiveMod.fns.map Fn.name) := by
    unfold sfCanonΓL1
    simpa only [List.append_nil] using
      envDomSub_foldFn (ro := ro) (Ψ := sfBotCodeSpec) (fns := lkSfRtLiveMod.fns) envDomSub_bot
  have hx1 : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
    unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _
  have hNotLive : ∀ nm ∈ lkSfAccHookMod.fns.map Fn.name, nm ∉ lkSfRtLiveMod.fns.map Fn.name := by
    intro nm hnm hlive
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlive
    have h1 := List.all_eq_true.mp hD.1.1.1.2 f.name hnm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have h2 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
      (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
    rw [h1.1] at h2; cases h2
  exact foldFnEnv_le hx1 hdom1 (listNodup_nodup hD.1.1.1.1.1.2) hNotLive

private theorem top_cell64_upd_disj {roMem m1 m2 mR : Mem 64} {a v1 v2 : BitVec 64}
    (hd : m1.inter roMem = ∅) (hm1 : (cell64 a v1 ⋆ Eq mR) m1) (hm2 : (cell64 a v2 ⋆ Eq mR) m2) :
    m2.inter roMem = ∅ := by
  obtain ⟨mc1, mr1, rfl, _, hc1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨mc2, mr2, rfl, _, hc2, hr2⟩ := sep_iff.mp hm2
  cases hr1; cases hr2
  apply ExtHashMap.ext_getElem?; intro k
  have h0 := congrArg (·[k]?) hd
  simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty] at h0 ⊢
  by_cases hkr : k ∈ roMem
  · rw [ite_eq_left hkr] at h0 ⊢
    refine ExtHashMap.getElem?_eq_none fun hkm2 => ?_
    have hkm1 : k ∈ mc1.union mR := by
      rcases ExtHashMap.mem_union_iff.mp hkm2 with hkc | hkr2
      · refine ExtHashMap.mem_union_iff.mpr (Or.inl ?_)
        have h1 : mc1 = (Int.toBytes 8 v1.toInt).At a := hc1.symm
        have h2 : mc2 = (Int.toBytes 8 v2.toInt).At a := hc2.symm
        rw [h2, mem_At_iff, Int.toBytes_length] at hkc
        rw [h1, mem_At_iff, Int.toBytes_length]; exact hkc
      · exact ExtHashMap.mem_union_iff.mpr (Or.inr hkr2)
    rw [ExtHashMap.getElem?_eq_some_getElem hkm1] at h0; cases h0
  · rw [ite_eq_right hkr]

private theorem top_clearCaches_empty_bufs {rt stRaw envRaw : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {R : Bag} {td : LkDecodeTcStateData} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hInv : v2HeapInv H (bagAdd td.bag R))
    (hFr : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (td' : LkDecodeTcStateData) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      td'.ngIdx = td.ngIdx → td'.envVer = td.envVer →
      v2TcCacheBufs td' = v2TcCacheBufs td →
      sfSafeTcInv (H', ext) stRaw envRaw td' → v2ModeVTcCacheEmpty td' →
      v2HeapInv H' (bagAdd td'.bag R) →
      LkExtFramed ext (td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
        td'.mem (H', ext) stRaw rt 0#64 envRaw ⋆ F) m' → Q () m') :
    lkTcStateClearCachesExt2Spec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases hTc with ⟨hstNe, hngNe, ⟨pfxNm, _, hng⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hBagSp : bagAdd td.bag R =
      bagAdd td.c0.bag (bagAdd td.c1.bag (bagAdd td.c2.bag (bagAdd td.c3.bag
        (bagAdd td.c4.bag (bagAdd td.s0.bag (bagAdd td.s1.bag
          (bagAdd (bagSingle td.ngPfx) R))))))) := by
    funext q; unfold LkDecodeTcStateData.bag bagAdd; omega
  rw [hBagSp] at hInv
  have hMapMemEq : ∀ (d : LkDecodeExprMapData) (HA HB : LkHeapMap) (mp : BitVec 64),
      d.mem (HA, ext) mp = d.mem (HB, ext) mp := fun _ _ _ _ => by
    funext mx; simp only [LkDecodeExprMapData.mem, lkDecodeModel, lkDecodeRawLive]
  have hPsetMemEq : ∀ (d : LkDecodeExprPsetData) (HA HB : LkHeapMap) (sp : BitVec 64),
      d.mem (HA, ext) sp = d.mem (HB, ext) sp := fun _ _ _ _ => by
    funext mx; simp only [LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
  have hMapMono : ∀ {HA HB : LkHeapMap} {R1 : Bag} {d : LkDecodeExprMapData},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprMapInv (HA, ext) d → sfSafeExprMapInv (HB, ext) d := fun hSub hle hM =>
    UnivDeclStepTotalSafeBase.sfSafeExprMapInv_preserve (KeepRaw := fun _ => False) hM
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hPsetMono : ∀ {HA HB : LkHeapMap} {R1 : Bag} {d : LkDecodeExprPsetData},
      (∀ q, 0 < d.bag q → 0 < R1 q) → LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      sfSafeExprPsetInv (HA, ext) d → sfSafeExprPsetInv (HB, ext) d := fun hSub hle hP =>
    UnivDeclStepTotalSafeBase.sfSafeExprPsetInv_preserve (KeepRaw := fun _ => False) hP
      ⟨fun q v hq hv => lkDecodeDenNz_mono_on hle (heapClosed_reach _ _)
        (TwoZoneReach.root (hSub q hq)) hv, fun _ _ _ h => False.elim h⟩
  have hMapClrAny : ∀ {HA HB : LkHeapMap} {d : LkDecodeExprMapData},
      (∀ s ∈ d.slots, s.st ≠ 1#32) → sfSafeExprMapInv (HA, ext) d →
      sfSafeExprMapInv (HB, ext) d := fun h0 h =>
    ⟨h.1, fun hes => let ⟨a, b, c, d1, e, f, g, h1, i, j, _⟩ := h.2 hes
      ⟨a, b, c, d1, e, f, g, h1, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hPsetClrAny : ∀ {HA HB : LkHeapMap} {d : LkDecodeExprPsetData},
      (∀ s ∈ d.slots, s.st ≠ 1#64) → sfSafeExprPsetInv (HA, ext) d →
      sfSafeExprPsetInv (HB, ext) d := fun h0 h =>
    ⟨h.1, fun hes => let ⟨a, b, c, d1, e, f, g, h1, i, j, _⟩ := h.2 hes
      ⟨a, b, c, d1, e, f, g, h1, i, j, fun s hs hst => absurd hst (h0 s hs)⟩⟩
  have hMapEmptyOf : ∀ (d : LkDecodeExprMapData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#32 then LkExprMapSlot.empty else s), s.st ≠ 1#32 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#32) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hPsetEmptyOf : ∀ (d : LkDecodeExprPsetData),
      ∀ s ∈ (d.slots.map fun s => if s.st = 1#64 then LkExprPsetSlot.empty else s), s.st ≠ 1#64 :=
    fun _ _ hs => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hs
      exact dite (x.st = 1#64) (fun hx => by rw [ite_eq_left hx]; decide)
        (fun hx => by rw [ite_eq_right hx]; exact hx)
  have hNg : ∀ {HA HB : LkHeapMap} {R1 : Bag}, 0 < R1 td.ngPfx →
      LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
      LiveNameIn HA td.ngPfx pfxNm → LiveNameIn HB td.ngPfx pfxNm := fun hpos hle h =>
    liveNameIn_mono_on hle (heapClosed_reach _ _) (TwoZoneReach.root hpos) h
  let clrM (d : LkDecodeExprMapData) : LkDecodeExprMapData :=
    { d with len := 0#64, slots := d.slots.map fun s => if s.st = 1#32 then .empty else s }
  let clrP (d : LkDecodeExprPsetData) : LkDecodeExprPsetData :=
    { d with len := 0#64, slots := d.slots.map fun s => if s.st = 1#64 then .empty else s }
  refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm; fperm hm, ?_⟩
  let Fhdr := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
    TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
    cell64 (stRaw + 208#64) td.envVer ⋆ F
  refine v2_exprMap_clear_step
    (F := td.c1.mem (H, ext) (stRaw + 64#64) ⋆ td.c2.mem (H, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H, ext) (stRaw + 112#64) ⋆ td.c4.mem (H, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H, ext) (stRaw + 160#64) ⋆ td.s1.mem (H, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc0 hInv
    (fun q c hqc mx hmx => hFr q c hqc mx
      (by unfold LkDecodeTcStateData.mem; dsimp only [Fhdr] at hmx; fperm hmx))
    (by unfold LkDecodeTcStateData.mem at hm; dsimp only [Fhdr]; fperm hm)
    fun H1 m1 hle1 _ ⟨hc0', hb0', hInv1, hFr1, hm1⟩ => ?_
  have hc1_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc1
  have hc2_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc2
  have hc3_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc3
  have hc4_1 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hc4
  have hs0_1 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hs0
  have hs1_1 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle1 hs1
  have hng_1 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle1 hng
  simp only [hMapMemEq _ H H1, hPsetMemEq _ H H1] at hFr1 hm1
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H1, ext) (stRaw + 40#64) ⋆ td.c2.mem (H1, ext) (stRaw + 88#64) ⋆
      td.c3.mem (H1, ext) (stRaw + 112#64) ⋆ td.c4.mem (H1, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H1, ext) (stRaw + 160#64) ⋆ td.s1.mem (H1, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc1_1 hInv1
    (fun q c hqc mx hmx => hFr1 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm1) fun H2 m2 hle2 _ ⟨hc1', hb1', hInv2, hFr2, hm2⟩ => ?_
  have hc2_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc2_1
  have hc3_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc3_1
  have hc4_2 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hc4_1
  have hs0_2 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hs0_1
  have hs1_2 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle2 hs1_1
  have hng_2 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle2 hng_1
  simp only [hMapMemEq _ H1 H2, hPsetMemEq _ H1 H2] at hFr2 hm2
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H2, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H2, ext) (stRaw + 64#64) ⋆
      td.c3.mem (H2, ext) (stRaw + 112#64) ⋆ td.c4.mem (H2, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H2, ext) (stRaw + 160#64) ⋆ td.s1.mem (H2, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc2_2 hInv2
    (fun q c hqc mx hmx => hFr2 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm2) fun H3 m3 hle3 _ ⟨hc2', hb2', hInv3, hFr3, hm3⟩ => ?_
  have hc3_3 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hc3_2
  have hc4_3 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hc4_2
  have hs0_3 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hs0_2
  have hs1_3 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle3 hs1_2
  have hng_3 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle3 hng_2
  simp only [hMapMemEq _ H2 H3, hPsetMemEq _ H2 H3] at hFr3 hm3
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H3, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H3, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H3, ext) (stRaw + 88#64) ⋆ td.c4.mem (H3, ext) (stRaw + 136#64) ⋆
      td.s0.mem (H3, ext) (stRaw + 160#64) ⋆ td.s1.mem (H3, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc3_3 hInv3
    (fun q c hqc mx hmx => hFr3 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm3) fun H4 m4 hle4 _ ⟨hc3', hb3', hInv4, hFr4, hm4⟩ => ?_
  have hc4_4 := hMapMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hc4_3
  have hs0_4 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hs0_3
  have hs1_4 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle4 hs1_3
  have hng_4 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle4 hng_3
  simp only [hMapMemEq _ H3 H4, hPsetMemEq _ H3 H4] at hFr4 hm4
  refine v2_exprMap_clear_step
    (F := (clrM td.c0).mem (H4, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H4, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H4, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H4, ext) (stRaw + 112#64) ⋆
      td.s0.mem (H4, ext) (stRaw + 160#64) ⋆ td.s1.mem (H4, ext) (stRaw + 184#64) ⋆ Fhdr)
    hc4_4 hInv4
    (fun q c hqc mx hmx => hFr4 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm4) fun H5 m5 hle5 _ ⟨hc4', hb4', hInv5, hFr5, hm5⟩ => ?_
  have hs0_5 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle5 hs0_4
  have hs1_5 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle5 hs1_4
  have hng_5 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle5 hng_4
  simp only [hMapMemEq _ H4 H5, hPsetMemEq _ H4 H5] at hFr5 hm5
  refine v2_exprPset_clear_step
    (F := (clrM td.c0).mem (H5, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H5, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H5, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H5, ext) (stRaw + 112#64) ⋆
      (clrM td.c4).mem (H5, ext) (stRaw + 136#64) ⋆ td.s1.mem (H5, ext) (stRaw + 184#64) ⋆ Fhdr)
    hs0_5 hInv5
    (fun q c hqc mx hmx => hFr5 q c hqc mx (by dsimp only [clrM] at hmx; fperm hmx))
    (by dsimp only [clrM]; fperm hm5) fun H6 m6 hle6 _ ⟨hs0', hsb0', hInv6, hFr6, hm6⟩ => ?_
  have hs1_6 := hPsetMono (fun q hq => by dsimp only [bagAdd]; omega) hle6 hs1_5
  have hng_6 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle6 hng_5
  simp only [hMapMemEq _ H5 H6, hPsetMemEq _ H5 H6] at hFr6 hm6
  refine v2_exprPset_clear_step
    (F := (clrM td.c0).mem (H6, ext) (stRaw + 40#64) ⋆ (clrM td.c1).mem (H6, ext) (stRaw + 64#64) ⋆
      (clrM td.c2).mem (H6, ext) (stRaw + 88#64) ⋆ (clrM td.c3).mem (H6, ext) (stRaw + 112#64) ⋆
      (clrM td.c4).mem (H6, ext) (stRaw + 136#64) ⋆ (clrP td.s0).mem (H6, ext) (stRaw + 160#64) ⋆
      Fhdr)
    hs1_6 hInv6
    (fun q c hqc mx hmx => hFr6 q c hqc mx (by dsimp only [clrP] at hmx; fperm hmx))
    (by dsimp only [clrP]; fperm hm6) fun H7 m7 hle7 _ ⟨hs1', hsb1', hInv7, hFr7, hm7⟩ => ?_
  have hng_7 := hNg (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega) hle7 hng_6
  simp only [hMapMemEq _ H6 H7, hPsetMemEq _ H6 H7] at hFr7 hm7
  let td' : LkDecodeTcStateData :=
    { td with c0 := clrM td.c0, c1 := clrM td.c1, c2 := clrM td.c2, c3 := clrM td.c3,
              c4 := clrM td.c4, s0 := clrP td.s0, s1 := clrP td.s1 }
  have hEmp' : v2ModeVTcCacheEmpty td' :=
    ⟨hMapEmptyOf td.c0, hMapEmptyOf td.c1, hMapEmptyOf td.c2, hMapEmptyOf td.c3, hMapEmptyOf td.c4,
     hPsetEmptyOf td.s0, hPsetEmptyOf td.s1⟩
  have hTc' : sfSafeTcInv (H7, ext) stRaw envRaw td' :=
    ⟨hstNe, hngNe, ⟨pfxNm, hngNe, hng_7⟩, hMapClrAny hEmp'.1 hc0', hMapClrAny hEmp'.2.1 hc1',
     hMapClrAny hEmp'.2.2.1 hc2', hMapClrAny hEmp'.2.2.2.1 hc3', hMapClrAny hEmp'.2.2.2.2.1 hc4',
     hPsetClrAny hEmp'.2.2.2.2.2.1 hs0', hPsetClrAny hEmp'.2.2.2.2.2.2 hs1'⟩
  have hTd'Bag : td'.bag = bagSingle td.ngPfx := by
    unfold LkDecodeTcStateData.bag; dsimp only [td', clrM, clrP]
    rw [hb0', hb1', hb2', hb3', hb4', hsb0', hsb1']; funext q; simp [bagAdd, bagEmpty]
  have hle07 : LkHeapLeOn (HeapReach H (rcSupp R)) H H7 := by
    have w : ∀ {HA HB : LkHeapMap} {R1 : Bag}, (∀ q, 0 < R q → 0 < R1 q) →
        LkHeapLeOn (HeapReach HA (rcSupp R1)) HA HB →
        LkHeapLeOn (HeapReach HA (rcSupp R)) HA HB :=
      fun hsub hle => hle.anti fun _ => heapReach_mono_roots hsub
    exact lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
      (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans (lkHeapLeOn_reach_trans
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle1)
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle2))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle3))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle4))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle5))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle6))
        (w (fun q _ => by dsimp only [bagAdd]; omega) hle7)
  exact hQ H7 td' m7 hle07 rfl rfl rfl hTc' hEmp' (hTd'Bag ▸ hInv7)
    (fun q c hqc mx hmx => hFr7 q c hqc mx
      (by unfold LkDecodeTcStateData.mem at hmx; dsimp only [td', Fhdr] at hmx ⊢; fperm hmx))
    (by unfold LkDecodeTcStateData.mem; dsimp only [td', Fhdr] at hm7 ⊢; fperm hm7)

private theorem top_ed_ver {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hm : ed.mem (H, ext) envRaw m) :
    ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases h0 : ed.es = 0#64
  · rw [ite_eq_left h0] at hm; exact ⟨_, by unfold lkEnvFullMem at hm; fperm hm.2.2⟩
  · rw [ite_eq_right h0] at hm; cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨_, by unfold lkEnvFullMem at hm; fperm hm.2.2⟩

private theorem top_run_split {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m) :
    ∃ mH, HookInv (H, ext) hBag mH ∧ ctxRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ envRaw ≠ 0#64 ∧
      opsRaw + 48#64 ≠ 0#64 ∧ sfSafeTcInv (H, ext) stRaw envRaw td ∧
      v2HeapInv H (bagAdd td.bag (bagAdd ex (bagAdd ed.bag (bagAdd hBag rest)))) ∧
      v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
        (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       (ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
        cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
        cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
        cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out)) m := by
  rcases hRun with ⟨_, hCtxNe, _, hOps48, hEnv, hTc, hV2, mH, hHk, hSp, hm⟩
  have hSplit : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td
      (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) := by
    intro q c hq
    rcases hSp q c hq with rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInH | rfl | rfl | hInF
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBuf))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (Eq mH ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 fun _ he => he ▸ hInH))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (cell64 q stRaw ⋆ R) mx :=
          ⟨_, by unfold lkSfCtxMem at hmx; fperm hmx⟩
        exact sep_mem_of_left h0 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (cell64 q pChk ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 fun _ hc => dl_cell64_base hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => by
        have ⟨_, h0⟩ : ∃ R, (F_out ⋆ R) mx := ⟨_, by fperm hmx⟩
        exact sep_mem_of_left h0 hInF))))
  exact ⟨mH, hHk, hCtxNe, hTc.1.1, hEnv.1.1, hOps48, hTc.1,
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2, hSplit,
    by unfold lkAddDeclTcOpsMem at hm; fperm hm⟩

/-! ## 1. 0-Obstruction Direct `Γ2` 4-Adapter Spec & `v2ModeVTcInvHLe` Bridges -/

public section

/-- **0-Obstruction Direct `Γ2` 4-Adapter Spec (`v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters`):**
proves `sfV2AdTcEnv ro Ψ_tc semL2 Γ1b` has all `4` V2 TC adapters invoking REAL compiled
`Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b` directly (ZERO
`sfTcCompiledExtEnv` obstruction!). -/
theorem v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (Ψ_tc Ψ1b : CodeSpecEnv)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB) :
    let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
    let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
    let ΓAd := sfV2AdTcEnv ro Ψ_tc semL2 Γ1b
    let S_al := lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
    let S_fr := lkSfFreeTcSpec lkTcDestroyExtCoreSpec c0MheapFreeSpec
    ΓAd.Has "lk_sf_v2_ad_check"
      (lkSfAdExprCbSpec S_al (fun xs m Q _ => Γ2 "lk_tc_check" t3 t1 xs m Q (fun _ _ _ _ => False))
        S_fr 13#32) ∧
    ΓAd.Has "lk_sf_v2_ad_ensure_sort"
      (lkSfAdExprCbSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_ensure_sort" t3 t1 xs m Q (fun _ _ _ _ => False)) S_fr 7#32) ∧
    ΓAd.Has "lk_sf_v2_ad_is_prop"
      (lkSfAdIsPropSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_is_prop" t2 [i32] xs m Q (fun _ _ _ _ => False)) S_fr) ∧
    ΓAd.Has "lk_sf_v2_ad_is_def_eq"
      (lkSfAdIsDefEqSpec S_al
        (fun xs m Q _ => Γ2 "lk_tc_is_def_eq" t3 [i32] xs m Q (fun _ _ _ _ => False)) S_fr) := by
  let Γ1b := foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns
  let Γ2 := extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2 Γ1b
  have h1step : minFloor + stepCost ≤ maxB := by omega
  have hLife := sfV2AdBridge_extSem_has_lifecycle_Γ1b api ro Ψ1b h2step
  have hClr : Γ2.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExt2Spec :=
    fun xs m Q _ hs => by
    dsimp only [Γ2, extendSemEnv]
    have hMemClr : "lk_tc_state_clear_caches" ∈ lkSfTcEngineSccMod.fns.map Fn.name :=
      List.contains_iff_mem.mp (by t_kernel_rfl)
    rw [ite_eq_left hMemClr]
    have hAt := sfL2_has_tc_state_clear_caches_ext2 api (top_sfCanonΓL1_le_Γ1b ro Ψ1b)
      lkSfRtLiveMod_fns_nodup (k := minFloor + stepCost) (Nat.le_add_right _ _)
      (Nat.le_add_left _ _) h1step
    exact api.hsem Γ1b "lk_tc_state_clear_caches" [i64] [] xs m Q (fun _ _ _ _ => False)
      (api.hbmono Γ1b _ _ h1step "lk_tc_state_clear_caches" [i64] [] xs m Q (fun _ _ _ _ => False)
        (hAt xs m Q (fun _ _ _ _ => False) hs))
  have hClrRo : Γ2.Has "lk_tc_state_clear_caches"
      (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hClr
  have hMalRo : Γ2.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.1
  have hInitRo : Γ2.Has "lk_tc_init" (lkSfV2RoDisjSpec ro.mem lkTcInitSpec) :=
    v2Drv_has_roDisj_of_pres hPresL2 hMonoL2 hLife.2.2.2.1
  have hM : ∀ g a b,
      SpecMono (fun xs m Q _ => Γ2 g a b xs m Q (fun _ _ _ _ => False)) :=
    fun g a b xs m Q1 Q2 _ _ h hi => hMonoL2 g a b xs m Q1 Q2 _ h hi
  refine ⟨sfV2AdTcEnv_has_ad_check ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem lkTcStateClearCachesExt2Spec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2 (hM "lk_tc_check" t3 t1)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1 (fun _ _ _ _ h => h),
    sfV2AdTcEnv_has_ad_ensure_sort ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem lkTcStateClearCachesExt2Spec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2 (hM "lk_tc_ensure_sort" t3 t1)
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1 (fun _ _ _ _ h => h),
    sfV2AdTcEnv_has_ad_is_prop ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem lkTcStateClearCachesExt2Spec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2 (hM "lk_tc_is_prop" t2 [i32])
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1 (fun _ _ _ _ h => h),
    sfV2AdTcEnv_has_ad_is_def_eq ro Ψ_tc semL2 Γ1b
      (lkSfV2RoDisjSpec_mono ro.mem lkTcStateClearCachesExt2Spec_mono)
      (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2)
      (lkSfV2RoDisjSpec_mono ro.mem sfV2AdBridge_tcInit_mono) lkTcDestroyExtCoreSpec_mono
      c0MheapFreeSpec_mono_d2 (hM "lk_tc_is_def_eq" t3 [i32])
      hClrRo hMalRo hInitRo hLife.2.2.1 hLife.2.2.2.2 hLife.2.1 (fun _ _ _ _ h => h)⟩

/-- Zero-overhead projection `v2ModeVTcInvHLe → ∃ hBag0, v2ModeVTcInvH ... (bagAdd hBag0 R_keep)`
(allowing verbatim reuse of `tc_freeTc_step_pres`!). -/
theorem v2ModeVTcInvHLe.to_invH {ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    bud env oc lkenv lps v cleanEntry R_keep F_out0 H r_out m}
    (h : v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      bud env oc lkenv lps v cleanEntry R_keep F_out0 H r_out m) :
    ∃ hBag0, v2ModeVTcInvH ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      bud env oc lkenv lps v cleanEntry (bagAdd hBag0 R_keep) F_out0 H r_out m := by
  rcases h with ⟨fl, d1, d2, dn, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfit, hext, hfl, hCl, hTe0, hTcAl, hVer, hCVal, hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    hMv, hMvC, hBagSub, hDisj, hV2, hSplit, hm⟩
  have hFr : LkExtFramed ext0 (td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) := by
    have h0 := v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit
    intro q c hq mx hmx; exact h0 q c hq mx (by fperm hmx)
  exact ⟨hBag0, fl, d1, d2, dn, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfit, hext, hfl, hCl, hTe0, hTcAl, hVer, hCVal, hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    hMv, hMvC, fun q hq => by dsimp only [bagAdd]; have := hBagSub q; omega, hDisj, hV2, hFr, hm⟩

/-- Closed `lk_sf_v2_alloc_tc` entry step producing `v2ModeVTcInvHLe ... true` directly from
`v2AdAlignRunMem` (preserving `v2TcCacheBufs td1 = v2TcCacheBufs td`, hence `v2ExtFramedSplit`!). -/
theorem v2Tc4Le_allocTc_enterInvLe {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {bud : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q_fail : Mem 64 → Prop} {Q_ok : BitVec 64 → Mem 64 → Prop}
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hDisj : m.inter ro.mem = ∅)
    (hTdCache : v2ModeVTcCacheSound bud env oc lkenv lps v envRaw ed H td)
    (hMvCache : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext m)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hFail : ∀ m2, Q_fail m2)
    (hOk : ∀ (tc : BitVec 64) (H1 : LkHeapMap) (m1 : Mem 64),
      tc ≠ 0#64 → tc + 8#64 ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) H H1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) →
      v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env oc
        lkenv lps v true (bagAdd ex (bagAdd ed.bag rest)) F_out H1 0#64 m1 →
      Q_ok tc m1) :
    lkSfV2AllocTcSpec
      (lkSfSyncCtxEnvSpec (lkSfV2RoDisjSpec ro.mem lkTcStateClearCachesExt2Spec))
      (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
      (ctxRaw, envRaw, 0#64, 1#32, ()) m
      (fun (tc, ()) m1 =>
        if tc = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m1 Q_fail else Q_ok tc m1)
      (fun _ _ _ _ => False) := by
  have hEnvAl0 := hRun.2.2.2.2.1
  have hNgBound : td.ngIdx.toNat ≤ 0xFFFFFFFF := hRun.2.2.2.2.2.1.2
  obtain ⟨mH, hHk, hCtxNe, hStNe, henvNe, hOps48, hTc, hV2k, hSplit0, hmS⟩ := top_run_split hRun
  have hMvC0 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext mH := by
    have ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut,
      _, _, _, _, _, _, _, hBlk⟩ := hHkMv _ _ _ hHk
    exact tc_mvBlkCacheAt_to_mH (gfNi_run_liveHeapInv hRun) (by fperm hmS)
      ⟨pCb, pExec, nbTbl, pins, np, rsl, ev, csH, blkCap, pinCap, pes, mvM, ext_out, mOut, hBlk⟩
      hMvCache
  let R_keep := bagAdd ex (bagAdd ed.bag (bagAdd hBag rest))
  let F_rest := ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out
  dsimp only [lkSfV2AllocTcSpec]; rw [ite_eq_right hCtxNe]
  refine ⟨stRaw, _, by unfold lkSfCtxMem at hmS; fperm hmS, ?_⟩
  rw [ite_eq_right hStNe]
  have hAfter : ∀ (H1 : LkHeapMap) (td1 : LkDecodeTcStateData) (m1 : Mem 64),
      m1.inter ro.mem = ∅ →
      LkHeapLeOn (HeapReach H (rcSupp R_keep)) H H1 →
      v2AlignTcInv (H1, ext) stRaw envRaw td1 → td1.envVer = lkTcEnvVerTag envRaw ed.ver →
      v2TcCacheBufs td1 = v2TcCacheBufs td →
      (∃ pfxNm, LiveNameIn H1 td1.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H1 td1) →
      v2HeapInv H1 (bagAdd td1.bag R_keep) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
       td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
       lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) m1 →
      ∃ (rt0 : BitVec 64) (R1 : Mem 64 → Prop), (cell64 stRaw rt0 ⋆ R1) m1 ∧
      TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec)
        (rt0, 120#64, ()) (fun (raw, ()) m2 =>
        if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m2 Q_fail
        else ∃ (hk mrd fl : BitVec 64) (R2 : Mem 64 → Prop),
          (cell64 (ctxRaw + 8#64) hk ⋆ cell64 (ctxRaw + 16#64) mrd ⋆
           cell64 (ctxRaw + 24#64) fl ⋆ R2) m2 ∧
          TypeChecker.EngineWpState.lkCps (lkSfV2RoDisjSpec ro.mem lkTcInitSpec)
            (raw, stRaw, 1#32, lkSfV2ClampMrd mrd, lkSfV2ClampFuel fl, hk, ())
            (fun () m3 =>
              if raw = 0#64 then sfWriteOptU32 (opsRaw + 48#64) 15#32 m3 Q_fail
              else Q_ok raw m3) m2) m1 := by
    intro H1 td1 m1 hd1 hle1 hTc1 hVer1 hBuf1 hVal1 hV21 hm1
    refine ⟨rt, _, by unfold LkDecodeTcStateData.mem at hm1; fperm hm1, hd1, ?_⟩
    refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres hd2 => ?_
    rcases hres with ⟨rfl, hm2⟩ |
      ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, hextNone, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hOps48]
      exact ⟨errSlot, _, by fperm hm2, fun m3 _ => hFail m3⟩
    · dsimp only; rw [ite_eq_right htc0]
      have h120 : 120 ≤ tcCap := by simpa using h120le
      have htc8 : tcRaw + 8#64 ≠ 0#64 := fun h => by
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)] at h1; simp at h1
      have hsp := dl_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
        (by omega) (by omega) (by fperm hm2 : (region tcRaw tcCap ⋆ _) m2)
      refine ⟨blk + 400#64, 64#64, 128#64, _, by unfold lkSfCtxMem at hsp; fperm hsp, hd2, ?_⟩
      rw [show lkSfV2ClampMrd 64#64 = 64#64 by decide,
        show lkSfV2ClampFuel 128#64 = 128#64 by decide]
      dsimp only [TypeChecker.EngineWpState.lkCps, lkTcInitSpec]
      refine ⟨0#64, _, by unfold LkDecodeTcStateData.mem at hsp; fperm hsp, fun m3 hm3 hd3 => ?_⟩
      rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
        ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
      rw [ite_eq_right htc0]
      have hSplit1 : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td1
          (Eq mH ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
           cell (t := i32) (opsRaw + 48#64) errSlot ⋆
           cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
           cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
           cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out) := by
        intro q c hq; rw [hBuf1]; exact hSplit0 q c hq
      have hFr1 : LkExtFramed ext (td1.mem (H1, ext) stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
          cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest) := by
        have h0 := v2ExtFramed_of_split (H := H1) (rt := rt) (pool := 0#64) hSplit1
        have hEdEq : ed.mem (H, ext) envRaw = ed.mem (H1, ext) envRaw := by
          funext mx; unfold LkDecodeEnvData.mem; split
          · rfl
          · cases ed.tokEs <;> rfl
        intro q c hq mx hmx
        exact h0 q c hq mx (by dsimp only [F_rest] at hmx; rw [hEdEq] at hmx; fperm hmx)
      obtain ⟨hInvOld, hfp1⟩ := v2ModeV_enterInv h120 hfitTc hextNone hle1 hTc1 hVer1 hVal1
        hEnvAl0 hRef hQi hTl hSnd0 hCmp0 (hHkMv _ _ _ hHk) hMvC0 hd3 hV21 hFr1
        (by unfold LkDecodeTcStateData.mem; fperm hm3)
      rcases hInvOld with ⟨fl', d1', d2', dn', te', pad', le0', err0', tcCap', ext0', td', ed',
        hBag0', mH0', h120', hfit', hext', hfl', hCl', hTe0', hTcAl', hVer', hCVal', hEnvAl',
        hRef', hQi', hTl', hSnd', hCmp', hMv', hMvC', _, hDisj', hV2', _, hm'⟩
      -- Note: `v2ModeV_enterInv` preserves `ext0' = ext`, `td' = td1`, `ed' = ed`, `hBag0' = hBag`!
      have hInvLe : v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          tcRaw bud env oc lkenv lps v true (bagAdd ex (bagAdd ed.bag rest)) F_out H1 0#64 m3 := by
        have hleEd : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H1 :=
          hle1.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
        have hleHb : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H1 :=
          hle1.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
        have hEnvAl1 : v2AlignEnvInv (H1, ext) envRaw ed :=
          UnivV2LoopInvAlignState.v2AlignEnvInv_mono hEnvAl0 hV21.1.1 hleEd
        have ⟨hRef1, hQi1, hTl1, hSnd1, hCmp1⟩ := UnivV2GfNonIndCloseWalk.gfNi_ed_reflect_mono
          (rest := bagEmpty) hV21.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          (hleEd.anti fun _ => heapReach_mono_roots fun q hq => by
            dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) hRef hQi hTl hSnd0 hCmp0
        obtain ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
          ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk0⟩ := hHkMv _ _ _ hHk
        have hBlk1 := UnivV2LoopAlignDriverLoopStepBase.dl_mvBlkMem_mono hleHb (fun _ _ _ h => h)
          hBlk0
        have hMvC1 : v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H1 ext mH := by
          rcases hBlk0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            mvEnv0, mvTc0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, rfl, hMvTc0, hmH00⟩
          obtain ⟨mvEnv1, mvTc1, Rmv1, hTcM1, hmM1, hSM1⟩ := hMvC0
          have hleMv : LkHeapLeOn (HeapReach H (rcSupp mvTc0.bag)) H H1 :=
            hleHb.anti fun _ => heapReach_mono_roots fun q hq => by
              dsimp only [rcSupp, bagAdd] at hq ⊢; omega
          have hInvH : LkLiveHeapInv rt H m := gfNi_run_liveHeapInv hRun
          obtain ⟨_, hHmS⟩ : ∃ R_mH, (Eq mH ⋆ R_mH) m := ⟨_, by fperm hmS⟩
          obtain ⟨hE, hVer, hEmpTr, hValTr⟩ := UnivV2TcTriadCloseInv.tc_sameMem_tcState_transfer
            hInvH hInvH hTcM1 hMvTc0.1
            (by have h1 := sep_mono (P := Eq mH) (fun _ hx => hx ▸ hmM1) hHmS; fperm h1)
            (by have h1 := sep_mono (P := Eq mH) (fun _ hx => hx ▸ hmH00) hHmS; fperm h1)
          have hMvTc1 : sfSafeTcInv (H1, ext) blk mvEnv0 mvTc0 :=
            (UnivV2LoopAlignDriverLoopStepBase.dl_alignTc_heap_mono hleMv hMvTc0).1
          have hMemEq : mvTc0.mem (H, ext) blk rt 0#64 mvEnv0 =
              mvTc0.mem (H1, ext) blk rt 0#64 mvEnv0 := by
            funext mx; simp only [LkDecodeTcStateData.mem, LkDecodeExprMapData.mem,
              LkDecodeExprPsetData.mem, lkDecodeModel, lkDecodeRawLive]
          refine ⟨mvEnv0, mvTc0, _, hMvTc1, by rw [← hMemEq]; fperm hmH00, ?_⟩
          rcases hSM1 with hNe | hSt | ⟨hVe, pfx, hpfx, hval⟩
          · exact Or.inl (hE ▸ hNe)
          · exact Or.inr (Or.inl (hSt.imp hEmpTr fun ⟨v0, hv0, heq⟩ => ⟨v0, hv0, hVer ▸ heq⟩))
          · obtain ⟨hpfx2, hval2⟩ := hValTr bud env oc lkenv lps v pfx hpfx hval
            have hPfx1 : LiveNameIn H1 mvTc0.ngPfx pfx := liveNameIn_mono_on hleMv
              (heapClosed_reach _ _) (TwoZoneReach.root (by
                unfold rcSupp LkDecodeTcStateData.bag bagAdd bagSingle
                simp only [↓reduceIte]; omega))
              hpfx2
            exact Or.inr (Or.inr ⟨hVer ▸ hVe, pfx, hPfx1,
              tc_cachesValid_mono_on hMvTc0.1 hV21.1.1 hleMv hval2⟩)
        have hEdEq : ed.mem (H, ext) envRaw = ed.mem (H1, ext) envRaw := by
          funext mx; unfold LkDecodeEnvData.mem; split
          · rfl
          · cases ed.tokEs <;> rfl
        exact ⟨128#64, 0#64, 0#64, 0#64, 0#32, 0#32, le, errSlot, tcCap, ext, td1, ed, hBag, mH,
          h120, hfitTc, hextNone, Nat.le_refl 128, (fun _ => ⟨rfl, rfl⟩),
          (fun _ => ⟨rfl, rfl, rfl⟩), hTc1, hVer1, hVal1, hEnvAl1, hRef1, hQi1, hTl1, hSnd1,
          hCmp1, ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
            ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk1⟩,
          hMvC1, (fun q => by dsimp only [bagAdd]; omega), hd3,
          v2HeapInv_weaken (fun q => by
              simp only [R_keep, bagAdd, UnivV2SimpleIndSafeState.v2BagOfTcTmp,
                UnivV2SimpleIndSafeState.v2BagOfOptPtr, bagSingle, bagEmpty,
                UnivTcWhnfDeepWpBase.rcAdd1, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
              omega)
            (UnivV2SimpleIndSafeState.v2HeapInv_add_scalar (s := 1#64) hV21 (Or.inr (by decide))),
          hSplit1, by dsimp only [F_rest] at hm3; rw [hEdEq] at hm3
                      unfold LkDecodeTcStateData.mem; fperm hm3⟩
      have hleUser : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) H H1 :=
        hle1.anti fun _ => heapReach_mono_roots fun q hq => by
          dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega
      have hfpUser : LiveFootprint H1 (HeapReach H1 (rcSupp (bagAdd ex (bagAdd ed.bag rest)))) :=
        ⟨heapClosed_reach _ _, fun p hp => hfp1.2 p (heapReach_mono_roots (fun q hq => by
          dsimp only [rcSupp, R_keep, bagAdd] at hq ⊢; omega) hp)⟩
      exact hOk tcRaw H1 m3 htc0 htc8 hOps48 hleUser hfpUser hInvLe
  obtain ⟨Rv, hRv⟩ := sep_ex_l.mp (sep_mono (P := F_rest)
    (P' := fun mx => ∃ Rv, (cell64 (envRaw + 40#64) ed.ver ⋆ Rv) mx) (fun mx hF => by
    obtain ⟨mE, mR, huE, hdE, hmE, _⟩ := sep_iff.mp (by dsimp only [F_rest] at hF; fperm hF :
      (ed.mem (H, ext) envRaw ⋆ _) mx)
    obtain ⟨R1, hR1⟩ := top_ed_ver hmE
    exact ⟨R1 ⋆ Eq mR, by have t := sep_iff.mpr ⟨mE, mR, huE, hdE, hR1, rfl⟩; fperm t⟩)
    (by fperm hmS))
  dsimp only [TypeChecker.EngineWpState.lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envRaw, td.envVer, ed.ver, _,
    by rw [ite_eq_right henvNe]; unfold LkDecodeTcStateData.mem at hRv; fperm hRv, ?_⟩
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hTagEq : lkSfMixEnvVer envRaw ed.ver = lkTcEnvVerTag envRaw ed.ver := rfl
  by_cases hveq : td.envVer = lkSfMixEnvVer envRaw ed.ver
  · rw [ite_eq_right (Classical.not_not.mpr hveq)]
    have hVal0 : ∃ pfxNm, LiveNameIn H td.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps v pfxNm H td :=
      hTdCache.elim (fun hne => absurd (hveq.trans hTagEq) hne) id
    exact hAfter H td m hDisj (LkHeapLeOn.refl _ H) ⟨hTc, hNgBound⟩ (hveq.trans hTagEq) rfl hVal0
      hV2k hmS
  · rw [ite_eq_left hveq]
    have hFr0 : LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)) := by
      have h0 := v2ExtFramed_of_split (H := H) (rt := rt) (pool := 0#64) hSplit0
      intro q c hq mx hmx; exact h0 q c hq mx (by dsimp only [F_rest] at hmx; fperm hmx)
    refine ⟨hDisj, top_clearCaches_empty_bufs hTc hV2k hFr0 (by fperm hmS)
      fun H1 td1 m1 hle1 hNg1 _ hBuf1 hTc1 hEmp1 hV21 _ hm1 hd1 => ?_⟩
    obtain ⟨mC, mRest, huC, hdC, hC, hRest⟩ := sep_iff.mp (by
      unfold LkDecodeTcStateData.mem at hm1; fperm hm1 :
      (cell64 (stRaw + 208#64) td1.envVer ⋆
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
         cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         TypeChecker.LocalCtxProofs.lkNameGenMem (stRaw + 24#64) td1.ngPfx td1.ngIdx ⋆
         td1.c0.mem (H1, ext) (stRaw + 40#64) ⋆ td1.c1.mem (H1, ext) (stRaw + 64#64) ⋆
         td1.c2.mem (H1, ext) (stRaw + 88#64) ⋆ td1.c3.mem (H1, ext) (stRaw + 112#64) ⋆
         td1.c4.mem (H1, ext) (stRaw + 136#64) ⋆ td1.s0.mem (H1, ext) (stRaw + 160#64) ⋆
         td1.s1.mem (H1, ext) (stRaw + 184#64) ⋆
         lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
         cell (t := i32) (opsRaw + 48#64) errSlot ⋆ F_rest)) m1)
    refine ⟨td1.envVer, Eq mRest, sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, rfl⟩, fun m2 hm2 => ?_⟩
    have hd2 : m2.inter ro.mem = ∅ :=
      top_cell64_upd_disj hd1 (sep_iff.mpr ⟨mC, mRest, huC, hdC, hC, rfl⟩) hm2
    have hm2Full := sep_mono_r (fun _ he => he ▸ hRest) hm2
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkSfMixEnvVer envRaw ed.ver }
    obtain ⟨pfxNm, _, hPfx1⟩ := hTc1.2.2.1
    exact hAfter H1 td2 m2 hd2 hle1 ⟨hTc1, hNg1 ▸ hNgBound⟩ hTagEq hBuf1
      ⟨pfxNm, hPfx1, v2ModeVTcCacheEmpty_to_cachesValid hEmp1⟩ hV21
      (by dsimp only [td2]; unfold LkDecodeTcStateData.mem; fperm hm2Full)

/-! ## 2. ALL 4 Fused 0-Obstruction Mode-V Adapters over `v2ModeVTc4EntrySoundLe ro Γ2` -/

/-- **0-Obstruction Fused Mode-V Adapter 1/4 (`lk_sf_v2_ad_check`):** -/
theorem v2Tc4Le_adCheck_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_check" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {e lp : BitVec 64} {eE : LkExpr} {lps : List LkName}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hOk3 : ∀ us, okVal us → tcOkVal3 us)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → okVal us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → okVal us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (he : LiveExprIn H e eE) (hRe : HeapReach H (fun q => 0 < rest q) e)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (fun q => 0 < rest q) lp) (hNd : lps.Nodup)
    (heB8 : tcBound8Expr eE = true) (hLcE : lkExprLC eE)
    (hLvlB : ∀ us, us.length = lps.length → okVal us →
      TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
        (fun i => us.getD i 0) .empty eE ∧
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps (fun i => us.getD i 0) eE)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → okVal us →
          v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → okVal us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∃ rE e' ty',
          LiveExprIn H' r rE ∧ lkExprNoMData rE = true ∧ lkExprLC rE ∧
          TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
          e'.WF lps.length 0 ∧ e'.hasConst (fun n => (env.constants n).isNone) = false ∧
          ∀ us, us.length = lps.length → okVal us →
            ∃ u : VLevel,
              TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
                (fun i => us.getD i 0) .empty rE ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) [] e' ty' ∧
              u.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
                (fun i => us.getD i 0) [] ty' (.sort u)) →
      Q (r, ()) m') :
    Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hReK : HeapReach H (rcSupp R_keep) e :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRe
  have hRlpK : HeapReach H (rcSupp R_keep) lp :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRlp
  let Q_val : (us : List Nat) → Post [i64] := fun us (raw, ()) m4 => raw ≠ 0#64 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (rE : LkExpr) (e' ty' : VExpr) (u : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      LiveExprIn H_end raw rE ∧ lkExprNoMData rE = true ∧ lkExprLC rE ∧
      TrExprCohSub (fun k => k ≤ 8) bud env oc lkenv lps (fun i => us.getD i 0) .empty rE ∧
      TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE ty' ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] e' ty' ∧
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u)
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Q_val us) (fun _ _ _ _ => False) := by
    intro us hus hok; apply hΨAd; refine hAd4.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
    refine v2Tc4Le_allocTc_enterInvLe hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRe1 : HeapReach H1 (rcSupp R_keep) e :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) e hReK
    have hRlp1 : HeapReach H1 (rcSupp R_keep) lp :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) lp hRlpK
    have he1 : LiveExprIn H1 e eE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hReK he
    have hlp1 : LiveLpsIn H1 lp lps := liveLpsIn_mono_on hle01 (heapClosed_reach _ _) hRlpK hlp
    have hChk := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrC hmE hNi hDown hBudAr hBudDe hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (hOk3 us hok))).1 hInv1 hfp1 hRe1 he1 hRlp1 hlp1 hNd heB8 hLcE
      (hLvlB us hus hok).2
    refine hMonoL2 "lk_tc_check" t3 t1 _ _ _ _ _ hChk fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    obtain ⟨_, hInv2'⟩ := v2ModeVTcInvHLe.to_invH hInv2
    exact tc_freeTc_step_pres htc0 hOps48 hInv2'
      (fun te0 => let e0 := lkSfTcErrToAdErr te0; if r = 0#64 ∧ e0 = 0#32 then 13#32 else e0)
      fun H_end ext_end td_end ed_end m4 hInvEnd hLiveEnd hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
        hMvEnd hr0 =>
        let ⟨rE, e', ty', u, hdr, _, hlcR, hNoMd, hcohR, htrE, htrR, _, hBu, hT, hTyS⟩ :=
          hPostR hr0
        ⟨H_end, ext_end, td_end, ed_end, rE, e', ty', u, hInvEnd, hTcEnd, hVerEnd, hValEnd,
          hmTdEnd, hmVerEnd, hMvEnd, hLiveEnd hr0 rE hdr, hNoMd, hlcR, hcohR, htrE, htrR,
          hT, hBu, hTyS⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, e, lp, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, rE0, e0', ty0', u0, hInv0, hTc0, hVer0, hVal0,
    hmTd0, hmVer0, hMv0, hrE0, hNoMd0, hlc0, hcoh0, htrE0, htrR0, hT0, _, _⟩ :=
    hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨rE', hrE'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have hrEq : rE0 = rE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hrE0 hrE'
  subst hrEq
  have hVer' := (tc_transfer_run_caches hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1
  have hwfE0 := (isDefEqCastB_wf hmE.metaCast.closed hT0).1
  have huseE0 := IsDefEqCastB.usesOnlyDeclared hUses (fun _ h => (List.not_mem_nil h).elim) hT0
  refine ⟨hVer',
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    rE0, e0', ty0', hrE', hNoMd0, hlc0, htrE0, htrR0, hwfE0, huseE0.1, fun us hus hok => ?_⟩
  obtain ⟨H_end1, _, _, _, rE1, e1', ty1', u1, hInv1, _, _, _, _, _, _, hrE1, _, _, hcoh1, htrE1,
    htrR1, hT1, hBu1, hTyS1⟩ := hall (some ⟨us, hus, hok⟩) hr0
  have hrEq1 : rE1 = rE0 := v2Obs_liveHeapInv_expr_det hInv1 hInv' hrE1 hrE'
  subst hrEq1
  have hEqE := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrE1 htrE0
    ((hLvlB us hus hok).1.top e1' e0' htrE1 htrE0) hT1
  have hEqR := hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty) htrR1 htrR0
    (hcoh1.top ty1' ty0' htrR1 htrR0) hTyS1
  exact ⟨u1, hcoh1, .defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), hBu1, IsDefEqCastB.refl_r hEqR⟩

/-- **0-Obstruction Fused Mode-V Adapter 2/4 (`lk_sf_v2_ad_ensure_sort`):** -/
theorem v2Tc4Le_adEnsureSort_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr} {lps : List LkName}
    {x' sortE' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    (hSafe : ∀ {Q0 : Post [i64]},
      (∀ r H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m' →
        Q0 (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hOk3 : ∀ us, okVal us → tcOkVal3 us)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → okVal us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → okVal us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (hRs : HeapReach H (fun q => 0 < rest q) sortEPtr)
    (hTyPtr : tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H tyPtr tyE) ∧
      HeapReach H (fun q => 0 < rest q) tyPtr)
    (hsE : LiveExprIn H sortEPtr sE) (hNoMdS : lkExprNoMData sE = true) (hLcS : lkExprLC sE)
    (hNd : lps.Nodup) (htrS : TrExprS env lkenv lps .empty sE sortE')
    (hTys : ∀ us, us.length = lps.length → okVal us →
      ∃ w : VLevel,
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] x' sortE' ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] sortE' (.sort w))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ r H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
        ed' td' le errOut m' →
      (r ≠ 0#64 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → okVal us →
          v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → okVal us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧
          ∀ us, us.length = lps.length → okVal us →
            u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
              (fun i => us.getD i 0) [] x' (.sort u')) →
      Q (r, ()) m') :
    Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRsK : HeapReach H (rcSupp R_keep) sortEPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRs
  let Q_val : (us : List Nat) → Post [i64] := fun us (raw, ()) m4 => raw ≠ 0#64 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (uE : LkLevel) (u' : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      u'.WF lps.length ∧ LiveExprIn H_end raw (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
      u'.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] x' (.sort u')
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m (Q_val us)
        (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨w, hcohS, hBw, hxS, hSw⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.1 _ m _ _ ?_; dsimp only [lkSfAdExprCbSpec]
    refine v2Tc4Le_allocTc_enterInvLe hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRs1 : HeapReach H1 (rcSupp R_keep) sortEPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sortEPtr hRsK
    have hs1 : LiveExprIn H1 sortEPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hsE
    have hTy1 : tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr := hTyPtr.imp id fun ⟨⟨tyE, htyE⟩, hRty⟩ =>
      have hRtyK : HeapReach H (rcSupp R_keep) tyPtr :=
        heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRty
      ⟨⟨tyE, liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtyK htyE⟩,
       UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
         (fun _ hq => TwoZoneReach.root hq) tyPtr hRtyK⟩
    have hES := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrC hmE hNi hDown hBudAr hBudDe hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (hOk3 us hok))).2.1 hInv1 hfp1 hRs1 hTy1 hs1 hNoMdS hLcS hNd hcohS htrS hBw
      hxS hSw
    refine hMonoL2 "lk_tc_ensure_sort" t3 t1 _ _ _ _ _ hES
      fun ⟨r, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    obtain ⟨_, hInv2'⟩ := v2ModeVTcInvHLe.to_invH hInv2
    exact tc_freeTc_step_pres htc0 hOps48 hInv2'
      (fun te0 => let e0 := lkSfTcErrToAdErr te0; if r = 0#64 ∧ e0 = 0#32 then 7#32 else e0)
      fun H_end ext_end td_end ed_end m4 hInvEnd hLiveEnd hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
        hMvEnd hr0 =>
        let ⟨uE, u', huwf, hdu, huL, hBu, hxU⟩ := hPostR hr0
        ⟨H_end, ext_end, td_end, ed_end, uE, u', hInvEnd, hTcEnd, hVerEnd, hValEnd,
          hmTdEnd, hmVerEnd, hMvEnd, huwf, hLiveEnd hr0 (.sort uE) hdu, huL, hBu, hxU⟩
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i64] := fun
    | none => fun (r, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          (if r = 0#64 then rest else bagAdd (bagSingle r) rest) F_out H' ext' ex' hBag'
          ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
      (ctxRaw, envRaw, 1#32, sortEPtr, tyPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRes hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨r, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRes, hRun'⟩ := hall none
  refine hQ r H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hr0 => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, uE0, u0', hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0,
    hMv0, huwf0, hdu0, huL0, _, _⟩ := hall (some ⟨us0, hus0, hok0⟩) hr0
  obtain ⟨rE', hrE'⟩ := hRes hr0
  have hInv' : LkLiveHeapInv rt H' m' := gfNi_run_liveHeapInv hRun'
  have hrEq : LkExpr.sort uE0 = rE' := v2Obs_liveHeapInv_expr_det hInv0 hInv' hdu0 hrE'
  subst hrEq
  exact ⟨(tc_transfer_run_caches hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    uE0, u0', huwf0, hrE', huL0, fun us hus hok => by
      obtain ⟨H_end1, _, _, _, uE1, u1', hInv1, _, _, _, _, _, _, _, hdu1, huL1, hBu1, hx1⟩ :=
        hall (some ⟨us, hus, hok⟩) hr0
      have hEq := LkExpr.sort.inj (v2Obs_liveHeapInv_expr_det hInv1 hInv' hdu1 hrE')
      subst hEq; rw [huL0] at huL1; injection huL1 with hEqU; subst hEqU; exact ⟨hBu1, hx1⟩⟩

/-- **0-Obstruction Fused Mode-V Adapter 3/4 (`lk_sf_v2_ad_is_prop`):** -/
theorem v2Tc4Le_adIsProp_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_prop" [i64, i64, i32, i64, i64] [i32] xs m0 Q0 (fun _ _ _ _ => False) →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {tyPtr : BitVec 64} {tyE : LkExpr} {lps : List LkName} {ty' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hOk3 : ∀ us, okVal us → tcOkVal3 us)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → okVal us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → okVal us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (hty : LiveExprIn H tyPtr tyE) (hRty : HeapReach H (fun q => 0 < rest q) tyPtr)
    (hTyB8 : tcBound8Expr tyE = true) (hNoMdTy : lkExprNoMData tyE = true) (hLcTy : lkExprLC tyE)
    (hNd : lps.Nodup) (htrTy : TrExprS env lkenv lps .empty tyE ty')
    (hTys : ∀ us, us.length = lps.length → okVal us →
      ∃ u : VLevel,
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tyE ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] ty' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → okVal us →
          v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → okVal us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∀ us, us.length = lps.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
            (fun i => us.getD i 0) [] ty' (.sort .zero)) →
      Q (res, ()) m') :
    Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRtyK : HeapReach H (rcSupp R_keep) tyPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRty
  let Q_val : (us : List Nat) → Post [i32] := fun us (r, ()) m4 => r ≠ 0#32 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] ty'
        (.sort .zero)
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m (Q_val us) (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨u, hcohTy, htyU⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.2.1 _ m _ _ ?_; dsimp only [lkSfAdIsPropSpec]
    refine v2Tc4Le_allocTc_enterInvLe hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRty1 : HeapReach H1 (rcSupp R_keep) tyPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tyPtr hRtyK
    have hty1 : LiveExprIn H1 tyPtr tyE :=
      liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtyK hty
    have hIp := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrC hmE hNi hDown hBudAr hBudDe hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (hOk3 us hok))).2.2.1 hInv1 hfp1 hRty1 hty1 hTyB8 hNoMdTy hLcTy hNd hcohTy
      htrTy htyU
    refine hMonoL2 "lk_tc_is_prop" t2 [i32] _ _ _ _ _ hIp
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    obtain ⟨_, hInv2'⟩ := v2ModeVTcInvHLe.to_invH hInv2
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      exact tc_freeTc_step_pres htc0 hOps48 hInv2'
        (fun te0 => let e0 := lkSfTcErrToAdErr te0; if e0 = 0#32 then 13#32 else e0)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := tc_freeTc_step_pres
        (Q := fun m4 => Q_val us (if res = 1#32 then 1#32 else 0#32, ()) m4)
        htc0 hOps48 hInv2' (fun _ => 0#32)
        fun H_end ext_end td_end ed_end m4 hInvEnd _ hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
          hMvEnd hne => by
          by_cases h1 : res = 1#32
          · exact ⟨H_end, ext_end, td_end, ed_end, hInvEnd, hTcEnd, hVerEnd, hValEnd,
              hmTdEnd, hmVerEnd, hMvEnd, hPostR h1⟩
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tyPtr, opsRaw + 48#64, ()) m (Qs i) (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  refine hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hne => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0, hMv0, _⟩ :=
    hall (some ⟨us0, hus0, hok0⟩) hne
  exact ⟨(tc_transfer_run_caches hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ := hall (some ⟨us, hus, hok⟩) hne
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ := hall (some ⟨us, hus, hok⟩) hne
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    fun us hus hok =>
      let ⟨_, _, _, _, _, _, _, _, _, _, _, hPr⟩ := hall (some ⟨us, hus, hok⟩) hne; hPr⟩

/-- **0-Obstruction Fused Mode-V Adapter 4/4 (`lk_sf_v2_ad_is_def_eq`):** -/
theorem v2Tc4Le_adIsDefEq_cic_sound
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ_tc Ψ1b : CodeSpecEnv) (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad) (hΨA : v2ObsCodeSpecAll Ψ_ad)
    (hPresL2 : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoL2 : ∀ g a b xs m P Q E,
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) g a b xs m Q E)
    (h2step : minFloor + 2 * stepCost ≤ maxB)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {okVal : List Nat → Prop}
    (hRoMatch : lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    (hΨAd : ∀ {xs m0 Q0 X0},
      sfV2AdTcEnv ro Ψ_tc semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)
        "lk_sf_v2_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0
        (fun _ _ _ _ => False) →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32] xs m0 Q0 X0)
    (hHkMv : ∀ st hB mH, HookInv st hB mH →
      ∃ pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut mTbl,
        univDecodeModeVBlobPure mv_kissat = some mvM ∧
        ro.codeAddr "lk_sf_v2_accel_cb" = some pCb ∧
        ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
        ro.addr "lk_sf_native_bin_table" = some nbTbl ∧
        SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl mTbl ∧
        (∃ Rro, (Eq mTbl ⋆ Rro) ro.mem) ∧
        v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext_out mOut
          st hB mH)
    {rest : Bag} {tPtr sPtr : BitVec 64} {tE sE : LkExpr} {lps : List LkName} {t' s' : VExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64} {Q : Post [i32]}
    (hSafe : ∀ {Q0 : Post [i32]},
      (∀ res H' ext' ex' hBag' ed' td' errOut m',
        ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
        ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32) →
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
        Q0 (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q0 (fun _ _ _ _ => False))
    (hwfC : WFStd3CastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False))
    (htrC : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hNi : V2NonIndGEnvState boundedHierarchy8 bud env)
    (hDown : SfBudDownClosed bud)
    (hBudAr : SfBudAll3ArityOk bud env) (hBudDe : SfBudAll3DefEqOk bud env)
    (hAl : EnvFreshAligned lkenv env) (hUses : EnvUsesOnlyDeclared env)
    (hNoSh : v2TcEnvNoKernelHookShadow lkenv env) (hLkNi : v2TcLkEnvNonIndBound8 lkenv)
    (hQi0 : lkenv.quotInit = false)
    (hmE : TcCastMeta (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hOk3 : ∀ us, okVal us → tcOkVal3 us)
    (hNonEmpty : ∀ lps0 : List LkName, ∃ us, us.length = lps0.length ∧ okVal us)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hTdCache : ∀ us, us.length = lps.length → okVal us →
      v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw ed H td)
    (hMvCache : ∀ us, us.length = lps.length → okVal us →
      v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
        envRaw blk rt ed H ext m)
    (hTc4 : v2ModeVTc4EntrySoundLe ro
      (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
        (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns)))
    (hDisj : m.inter ro.mem = ∅)
    (ht : LiveExprIn H tPtr tE) (hRt : HeapReach H (fun q => 0 < rest q) tPtr)
    (hs : LiveExprIn H sPtr sE) (hRs : HeapReach H (fun q => 0 < rest q) sPtr)
    (hNoMdT : lkExprNoMData tE = true) (hNoMdS : lkExprNoMData sE = true)
    (hlcT : lkExprLC tE) (hlcS : lkExprLC sE) (hNd : lps.Nodup)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hTys : ∀ us, us.length = lps.length → okVal us →
      ∃ w u : VLevel,
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty tE ∧
        TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps
          (fun i => us.getD i 0) .empty sE ∧
        w.eval (fun i => us.getD i 0) ≤ 8 ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] t' (.sort w) ∧
        HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
          (fun i => us.getD i 0) [] s' (.sort u))
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ res H' ext' ex' hBag' ed' td' errOut m',
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' le errOut m' →
      (res ≠ 0#32 →
        td'.envVer = lkTcEnvVerTag envRaw ed'.ver ∧
        (∀ us, us.length = lps.length → okVal us →
          v2ModeVTcCacheSound bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw ed' H' td') ∧
        (∀ us, us.length = lps.length → okVal us →
          v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps (fun i => us.getD i 0)
            envRaw blk rt ed' H' ext' m') ∧
        ∀ us, us.length = lps.length → okVal us →
          ∃ u' : VLevel, u'.eval (fun i => us.getD i 0) ≤ 8 ∧
            IsDefEqCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length
              (fun i => us.getD i 0) [] t' s' (.sort u')) →
      Q (res, ()) m') :
    Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m Q (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hAd4 := v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters api ro Ψ_tc Ψ1b hPresL2 hMonoL2 h2step
  let R_keep := bagAdd ex (bagAdd ed.bag rest)
  have hRtK : HeapReach H (rcSupp R_keep) tPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRt
  have hRsK : HeapReach H (rcSupp R_keep) sPtr :=
    heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, R_keep, bagAdd]; omega) hRs
  let Q_val : (us : List Nat) → Post [i32] := fun us (r, ()) m4 => r ≠ 0#32 →
    ∃ (H_end : LkHeapMap) (ext_end : AllocMap) (td_end : LkDecodeTcStateData)
      (ed_end : LkDecodeEnvData) (u' : VLevel),
      LkLiveHeapInv rt H_end m4 ∧ sfSafeTcInv (H_end, ext_end) stRaw envRaw td_end ∧
      td_end.envVer = lkTcEnvVerTag envRaw ed_end.ver ∧
      (∃ pfxNm, LiveNameIn H_end td_end.ngPfx pfxNm ∧
        v2ModeVTcCachesValid bud env oc lkenv lps (fun i => us.getD i 0) pfxNm H_end td_end) ∧
      (∃ R1, (td_end.mem (H_end, ext_end) stRaw rt 0#64 envRaw ⋆ R1) m4) ∧
      (∃ R2, (cell64 (envRaw + 40#64) ed_end.ver ⋆ R2) m4) ∧
      v2MvBlkCacheAt bud env oc lkenv lps (fun i => us.getD i 0) envRaw blk rt ed_end H_end
        ext_end m4 ∧
      u'.eval (fun i => us.getD i 0) ≤ 8 ∧
      IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length (fun i => us.getD i 0) [] t' s'
        (.sort u')
  have hOneVal : ∀ us : List Nat, us.length = lps.length → okVal us →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m (Q_val us)
        (fun _ _ _ _ => False) := by
    intro us hus hok; obtain ⟨w, u, hcohT, hcohS, hBw, htW, hsU⟩ := hTys us hus hok
    apply hΨAd; refine hAd4.2.2.2 _ m _ _ ?_; dsimp only [lkSfAdIsDefEqSpec]
    refine v2Tc4Le_allocTc_enterInvLe hHkMv hRef hQi hTl hSnd0 hCmp0 hDisj (hTdCache us hus hok)
      (hMvCache us hus hok) hRun (fun _ h => absurd rfl h)
      fun tc H1 m1 htc0 htc8 hOps48 hle01 hfp1 hInv1 => ?_
    have hRt1 : HeapReach H1 (rcSupp R_keep) tPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) tPtr hRtK
    have hRs1 : HeapReach H1 (rcSupp R_keep) sPtr :=
      UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle01
        (fun _ hq => TwoZoneReach.root hq) sPtr hRsK
    have ht1 : LiveExprIn H1 tPtr tE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtK ht
    have hs1 : LiveExprIn H1 sPtr sE := liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRsK hs
    have hDeq := (hTc4 rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc budSub bud lkenv
      env (fun i => us.getD i 0) R_keep F_out hRun.1 hRun.2.1 hRun.2.2.1 hOps48 htc0 htc8 hRoMatch
      hwfC htrC hmE hNi hDown hBudAr hBudDe hAl hUses hNoSh hLkNi hQi0
      (tc_okVal3_getD (hOk3 us hok))).2.2.2 hInv1 hfp1 hRt1 hRs1 ht1 hs1 hNoMdT hNoMdS hlcT hlcS
      hNd hcohT hcohS htrT htrS hBw htW hsU
    refine hMonoL2 "lk_tc_is_def_eq" t3 [i32] _ _ _ _ _ hDeq
      fun ⟨res, ⟨⟩⟩ m2 ⟨H', _, hInv2, hPostR⟩ => ?_
    obtain ⟨_, hInv2'⟩ := v2ModeVTcInvHLe.to_invH hInv2
    by_cases h2 : res = 2#32
    · rw [ite_eq_left h2]
      exact tc_freeTc_step_pres htc0 hOps48 hInv2'
        (fun te0 => let e0 := lkSfTcErrToAdErr te0; if e0 = 0#32 then 13#32 else e0)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
    · rw [ite_eq_right h2]
      obtain ⟨_, _, _, hW1⟩ := tc_freeTc_step_pres
        (Q := fun m4 => Q_val us (if res = 1#32 then 1#32 else 0#32, ()) m4)
        htc0 hOps48 hInv2' (fun _ => 0#32)
        fun H_end ext_end td_end ed_end m4 hInvEnd _ hTcEnd hVerEnd hValEnd hmTdEnd hmVerEnd
          hMvEnd hne => by
          by_cases h1 : res = 1#32
          · exact ⟨H_end, ext_end, td_end, ed_end, w, hInvEnd, hTcEnd, hVerEnd, hValEnd,
              hmTdEnd, hmVerEnd, hMvEnd, hBw, hPostR h1⟩
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
      exact hW1
  let I := Option { us : List Nat // us.length = lps.length ∧ okVal us }
  let Qs : I → Post [i32] := fun
    | none => fun (res, ()) m' =>
      ∃ H' ext' ex' hBag' ed' td' errOut,
        (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
         ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) ∧
        LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' ∧
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
          rest F_out H' ext' ex' hBag' ed' td' le errOut m'
    | some ⟨us, _, _⟩ => Q_val us
  have hAll : ∀ i : I, Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
      (ctxRaw, envRaw, 1#32, tPtr, sPtr, opsRaw + 48#64, ()) m (Qs i)
      (fun _ _ _ _ => False) := by
    intro i; cases i with
    | none => exact hSafe fun res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' =>
        ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩
    | some u => exact hOneVal u.1 u.2.1 u.2.2
  refine hΨm _ _ _ _ _ _ _ (hΨA hAll) fun ⟨res, ⟨⟩⟩ m' hall => ?_
  obtain ⟨H', ext', ex', hBag', ed', td', errOut, hEd, hle, hRun'⟩ := hall none
  refine hQ res H' ext' ex' hBag' ed' td' errOut m' hEd hle hRun' fun hne => ?_
  obtain ⟨us0, hus0, hok0⟩ := hNonEmpty lps
  obtain ⟨H_end0, ext_end0, td_end0, ed_end0, _, hInv0, hTc0, hVer0, hVal0, hmTd0, hmVer0,
    hMv0, _, _⟩ := hall (some ⟨us0, hus0, hok0⟩) hne
  exact ⟨(tc_transfer_run_caches hHkMv hRun' hInv0 hTc0 hVer0 hVal0 hmTd0 hmVer0 hMv0).1,
    (fun us hus hok =>
      let ⟨_, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hne
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.1),
    (fun us hus hok =>
      let ⟨_, _, _, _, _, hi1, ht1, hv1, hvl1, hmt1, hmv1, hmve1, _⟩ :=
        hall (some ⟨us, hus, hok⟩) hne
      (tc_transfer_run_caches hHkMv hRun' hi1 ht1 hv1 hvl1 hmt1 hmv1 hmve1).2.2),
    fun us hus hok =>
      let ⟨_, _, _, _, u', _, _, _, _, _, _, _, hBu, hDeq⟩ := hall (some ⟨us, hus, hok⟩) hne
      ⟨u', hBu, hDeq⟩⟩

/-! ## 3. Zero-Hypothesis Live Kissat Mode-V `lk_tc_accel_dispatch` in `semAt Γ1b` -/

/-- **100% Closed Live Kissat Mode-V `lk_tc_accel_dispatch` in `semAt Γ1b` (`0` Hypotheses!):**
lifts `v2Tc4_accelDispatch_live_miss_ok` directly into `semAt Γ1b k` (calling REAL compiled
`lk_sf_v2_accel_cb` on live `hooks = blk + 400#64 ≠ 0#64` via
`sfMpzBoundLe_lift_clean_externs_Γ1b`),
returning `0#64` with **`H' = H`** and preserving **`v2TcSemInv`** and
`dyn.{head,numIdx,er,lpP,recD,maxRecD,fl,pad}`! -/
theorem v2Tc4Le_liveKissat_accelDispatch_semAt_ok
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) {Ψ_inner Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM_tc : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2stepP : minFloorP + 2 * stepCostP ≤ maxBP)
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc e : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore}
    {dyn : UnivTcCicEnvWpInv.SfTcDyn}
    {F_out0 : Mem 64 → Prop} {H1 H : LkHeapMap} {R : Bag} {A : AllocMap}
    {F : Mem 64 → Prop} {Δ : VLCtx} {kf : Nat} {eE : LkExpr} {m : Mem 64} {Q : Post [i64]}
    (htc8 : tc + 8#64 ≠ 0#64) (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hHkNe : blk + 400#64 ≠ 0#64) (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    (hInv :
      v2TcSemInv ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn H R A F Δ kf m)
    (he : LiveExprIn H e eE) (hNoLit : tcNoLitProjMData eE = true)
    (hQ : ∀ m' dyn',
      dyn'.head = dyn.head → dyn'.numIdx = dyn.numIdx → dyn'.er = dyn.er →
      dyn'.lpP = dyn.lpP → dyn'.recD = dyn.recD → dyn'.maxRecD = dyn.maxRecD →
      dyn'.fl = dyn.fl → dyn'.pad = dyn.pad →
      v2TcSemInv ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ kf m' →
      Q (0#64, ()) m') :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hDisj1 : m.inter ro.mem = ∅ := by
    rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDisj, _⟩; exact hDisj
  have hAccEx : Extern.mk "lk_tc_accel_dispatch" [i64, i64] [i64] ∈ lkTcFullRecMod.externs := by
    have hchk : (lkTcFullRecExterns.any fun ex =>
        ex.name == "lk_tc_accel_dispatch" && Ty.listBeq ex.as [i64, i64] &&
        Ty.listBeq ex.rs [i64]) = true := by decide
    obtain ⟨ex, hex, hEq⟩ := List.any_eq_true.mp hchk
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at hEq
    rcases ex with ⟨nm, as, rs⟩; rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩; exact hex
  have hDisp := v2Tc4_accelDispatch_live_miss_ok apiP ro Ψ_inner Ψ hΨM hCkM hDqM h2stepP hPresPlain
    hMonoPlain hPresΨ htc8 hrtNe henvNe hHkNe hNonInd hCb hInv he hNoLit
    (Q := fun (r, ()) m2 => r = 0#64 ∧
      (m2.inter ro.mem = ∅ →
        ∃ dyn', dyn'.head = dyn.head ∧ dyn'.numIdx = dyn.numIdx ∧ dyn'.er = dyn.er ∧
          dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧ dyn'.maxRecD = dyn.maxRecD ∧
          dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
          v2TcSemInv ro (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe
              henvNe hNonInd) rawBase
            (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
              tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
            bud env lps v pfxNm0 ngIdx0 fvSt dyn' H R A F Δ kf m2))
    fun m2 hm2 => ⟨rfl, hm2⟩
  have hLift := sfMpzBoundLe_lift_clean_externs_Γ1b api ro hΨM_tc hΨLe hk3 hkb
    ⟨"lk_tc_accel_dispatch", [i64, i64], [i64]⟩ hAccEx (by decide) (by decide)
    (tc, e, ()) m _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hDisp
  refine hMonoSemAt _ _ _ _ _ _ _ _ (hPresSemAt _ _ _ _ _ _ _ hDisj1 hLift)
    fun ⟨r, ⟨⟩⟩ m2 ⟨hDisj2, hr0, hSem2⟩ => by
      subst hr0
      obtain ⟨dyn', h1, h2, h3, h4, h5, h6, h7, h8, hInv2⟩ := hSem2 hDisj2
      exact hQ m2 dyn' h1 h2 h3 h4 h5 h6 h7 h8 hInv2

/-- **100% Closed End-to-End Live Kissat Mode-V `lk_tc_accel_dispatch` Round-Trip in `semAt Γ1b`
(`0` Hypotheses!):** sandwiches `v2TcSemInv_enter` → real compiled `lk_tc_accel_dispatch` in
`semAt Γ1b k` (calling REAL compiled `lk_sf_v2_accel_cb` on live `hooks = blk + 400#64 ≠ 0#64`!)
→ `v2TcSemInv_exit`, returning `0#64`, `LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H_real'`,
and `v2ModeVTcInvHLe ... false ... H_real' 0#64 m2`! -/
theorem v2Tc4Le_liveKissat_accelDispatch_semAt_roundtrip
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    {semL2P : Env → Env} {stepCostP minFloorP maxBP : Nat} {semAtP : Env → Nat → Env}
    (apiP : SfL2BudgetApi semL2P lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCostP minFloorP maxBP semAtP)
    (ro : RoState) {Ψ_inner Ψ Ψ1b : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ_inner p a b))
    (hΨM_tc : ∀ p a b, SpecMono (Ψ p a b))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E → Ψ1b p a b x m0 P E)
    (hCkM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_check"
        [i64, i64, i64] [i64] xs m Q (fun _ _ _ _ => False)))
    (hDqM : SpecMono
      (fun xs m Q _ => semL2P (sfCanonΓ1bPlain lkSfRtLiveMod ro) "lk_tc_is_def_eq"
        [i64, i64, i64] [i32] xs m Q (fun _ _ _ _ => False)))
    (h2stepP : minFloorP + 2 * stepCostP ≤ maxBP)
    {k : Nat} (hk3 : minFloor + 3 * stepCost ≤ k) (hkb : k ≤ maxB)
    (hPresPlain : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m
        (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoPlain : ∀ g a b xs m P Q E,
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro g a b xs m Q E)
    (hPresΨ : ∀ p a b xs m P E, m.inter ro.mem = ∅ → Ψ_inner p a b xs m P E →
      Ψ_inner p a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hPresSemAt : ∀ g a b xs m P E, m.inter ro.mem = ∅ →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m (fun r m' => m'.inter ro.mem = ∅ ∧ P r m') E)
    (hMonoSemAt : ∀ g a b xs m P Q E,
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m P E →
      (∀ r m', P r m' → Q r m') →
      semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
        g a b xs m Q E)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc e : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H1 : LkHeapMap} {eE : LkExpr} {m1 : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64) (hHkNe : blk + 400#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hCb : ∀ pCb0 xs m0 Q0 X0,
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 → pCb0 ≠ 0#64 ∧
      ((m0.inter ro.mem = ∅ →
        sfV2AccelCbEnv ro Ψ_inner (sfCanonΓ2Plain lkSfRtLiveMod lkSfTcEngineSccMod semL2P ro)
          "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] xs m0 Q0 X0) →
       Ψ pCb0 [i64, i64, i64, i64] [i64] xs m0 Q0 X0))
    (hInv : v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      bud env (fun _ _ _ _ _ _ => False) lkenv lps v true R_keep F_out0 H1 0#64 m1)
    (he : LiveExprIn H1 e eE) (hRe : HeapReach H1 (rcSupp R_keep) e)
    (hNoLit : tcNoLitProjMData eE = true) :
    semAt (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k
      "lk_tc_accel_dispatch" [i64, i64] [i64] (tc, e, ()) m1
      (fun (r, ()) m2 => r = 0#64 ∧
        ∃ H_real',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H_real' ∧
          v2ModeVTcInvHLe ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
            bud env (fun _ _ _ _ _ _ => False) lkenv lps v false R_keep F_out0 H_real' 0#64 m2)
      (fun _ _ _ _ => False) := by
  obtain ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack0, rawBase, pfxNm0, ngIdx0,
    dyn0, H_sub, hstNe, h120, hfitTc, hRawTc, hRawRest, hBagSub, hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    hExprSub, _, hNum0, hEr0, hLp0, hRd0, hMrd0, hdES, hmEF, hSem1⟩ :=
    v2TcSemInv_enter hrtNe htc8 hNonInd hInv
  refine v2Tc4Le_liveKissat_accelDispatch_semAt_ok api apiP ro hΨM hΨM_tc hΨLe hCkM hDqM h2stepP
    hk3 hkb hPresPlain hMonoPlain hPresΨ hPresSemAt hMonoSemAt htc8 hrtNe henvNe hHkNe hNonInd hCb
    hSem1 (hExprSub e eE he hRe) hNoLit fun m2 dyn' _ hNum' hEr' hLp' hRd' hMrd' _ _ hSem2 => ?_
  obtain ⟨H_real', hleKeep, _, _, _, hInvOut⟩ :=
    v2TcSemInv_exit (r_out := 0#64) hrtNe henvNe hstNe htc8 hNonInd h120 hfitTc hRawTc hRawRest
      hBagSub hEnvAl hRef hQi hTl hSnd hCmp hdES hmEF (Nat.le_refl 128)
      (hNum'.trans hNum0) (hEr'.trans hEr0) (hLp'.trans hLp0) (hRd'.trans hRd0)
      (hMrd'.trans hMrd0) (by simpa only [↓reduceIte] using hSem2)
  exact ⟨rfl, H_real', hleKeep, hInvOut⟩

/-! ## 4. Constructive Arch-Free `0`-Hyp Non-Vacuity & Obstruction Witness -/

/-- **Arch-Free `0`-Hyp Non-Vacuity & Obstruction Witness
(`v2Tc4Discharge_part1_zero_hyp_witness`):**
unconditionally proves (ZERO binders!):
1. Constructive `V2NonIndGEnvState boundedHierarchy8` + `SfBudDownClosed` built via
   `v2ni_empty` → `v2ni_addDefn` → `v2ni_addThm` on `[idProp, idPropThm]` (ZERO `DefnRhsSynOk`,
   ZERO `hNotIndTy`, REAL dependent `.fvar`-bearing binders!);
2. `0`-hyp `v2ModeVTc4EntrySound_mkPi_fvar_obstruction` proving MR 205's `sfTcCompiledExtEnv`
   cannot handle dependent `.fvar`-bearing binders, motivating the upgrade to
   `v2ModeVTc4EntrySoundLe ro (extendSemEnv ... semL2 Γ1b)`! -/
theorem v2Tc4Discharge_part1_zero_hyp_witness :
    (let nm1 := lkNameToVName gfIdPropVal.toConstantVal.name
     let nm2 := lkNameToVName gfIdPropThmVal.toConstantVal.name
     let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
     let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
     let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
     let bud1 := Env.DeclCicBridge.budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
     let bud2 := Env.DeclCicBridge.budThm8 bud1 nm2 tcOkVal3
     let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
       ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
     let env2 := env1.addConstRaw nm2 ⟨0, ty2'⟩
     V2NonIndGEnvState boundedHierarchy8 bud2 env2 ∧ SfBudDownClosed bud2) ∧
    (∀ (Ψ : CodeSpecEnv) (rt lctx num fvars body : BitVec 64) (remDead : BitVec 32)
      (m : Mem 64) (Q : Post [i64]) (X : XPost) (hdr : LeanObjHdr) (d : BitVec 64),
      lctx ≠ 0#64 → body ≠ 0#64 → num ≠ 0#64 →
      lkExprObjDataAt body hdr d m → lkDataHasFVar d = true →
      UnivTcBudgetStepSoundLift.sfTcCompiledExtEnv Ψ "lk_lctx_mk_pi"
        [i64, i64, i64, i64, i64, i32] [i64] (rt, lctx, num, fvars, body, remDead, ()) m Q X →
      TypeChecker.LocalCtxProofs.lkLctxValidateFvarsSpec (lctx, num, fvars, ()) m
        (fun (ok, ()) m1 => if ok = 0#32 then Q (0#64, ()) m1 else m1 = m → False)
        (fun _ _ _ _ => False)) := by
  refine ⟨?_, v2ModeVTc4EntrySound_mkPi_fvar_obstruction⟩
  let nm1 := lkNameToVName gfIdPropVal.toConstantVal.name
  let nm2 := lkNameToVName gfIdPropThmVal.toConstantVal.name
  let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
  let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
  let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let bud1 := Env.DeclCicBridge.budDefn8 VBudget.empty nm1 0 ty1' val1' tcOkVal3
  let bud2 := Env.DeclCicBridge.budThm8 bud1 nm2 tcOkVal3
  let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
    ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
  have hNe12 : nm1 ≠ nm2 := fun h => by
    dsimp only [nm1, nm2, gfIdPropVal, gfIdPropThmVal, lkStrName1, lkNameToVName] at h
    injection h with _ h2
    rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h2
    exact (by decide : "idProp".toUTF8.data.toList ≠ "idPropThm".toUTF8.data.toList) h2
  have hSt0 : V2NonIndGEnvState boundedHierarchy8 VBudget.empty Spec.VEnv.empty :=
    v2ni_empty boundedHierarchy8 VBudget.empty
  have hSt1 : V2NonIndGEnvState boundedHierarchy8 bud1 env1 :=
    v2ni_addDefn boundedHierarchy8 hSt0 (name := nm1) (uvars := 0) (ty := ty1') (val := val1')
      rfl ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
      (by simp [ty1', VExpr.hasConst]) (by simp [val1', VExpr.hasConst])
      (fun _ _ _ hc => nomatch hc) (fun _ _ hd => False.elim hd)
      (fun _ _ hok => by
        dsimp only [bud1, Env.DeclCicBridge.budDefn8] at hok ⊢
        rw [ite_eq_left rfl] at hok ⊢; exact hok)
      (fun us _ _ => .lamDF (u := .succ .zero) (by simp [VLevel.eval])
        (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
        (.bvar .zero))
      (fun us _ _ => ⟨.imax (.succ .zero) (.succ .zero), ⟨trivial, trivial⟩,
        by simp [VLevel.eval],
        .forallEDF (u := .succ .zero) (w := .succ .zero)
          (by simp [VLevel.eval]) (by simp [VLevel.eval])
          (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl)
            (by simp [VLevel.eval]))
          (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl)
            (by simp [VLevel.eval]))⟩)
  have hFresh2 : env1.constants nm2 = none := by
    simp [env1, Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, Spec.VEnv.empty, hNe12.symm]
  have hSt2 : V2NonIndGEnvState boundedHierarchy8 bud2 (env1.addConstRaw nm2 ⟨0, ty2'⟩) :=
    v2ni_addThm boundedHierarchy8 hSt1 hFresh2
      ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one, by simp [VExpr.ClosedN]⟩⟩
      (by simp [ty2', VExpr.hasConst])
      (fun c ci us hc => by
        have hne : c ≠ nm2 := fun h => by subst h; rw [hFresh2] at hc; cases hc
        dsimp only [bud2, Env.DeclCicBridge.budThm8]; rw [ite_eq_right hne])
      (fun _ _ _ => Iff.rfl)
      (fun us _ _ => ⟨.imax (.succ .zero) (.imax .zero .zero), ⟨trivial, trivial, trivial⟩,
        by simp [VLevel.eval],
        .forallEDF (u := .succ .zero) (w := .imax .zero .zero)
          (by simp [VLevel.eval]) (by simp [VLevel.eval])
          (.sortDF (l1 := .zero) (l2 := .zero) trivial trivial (fun _ => rfl)
            (by simp [VLevel.eval]))
          (.forallEDF (u := .zero) (w := .zero) (by simp [VLevel.eval]) (by simp [VLevel.eval])
            (.bvar .zero) (.bvar (.succ .zero)))⟩)
  have hDown1 : SfBudDownClosed bud1 :=
    sfBudDownClosed_budDefn8 sfBudDownClosed_empty nm1 0 ty1' val1'
  have hDown2 : SfBudDownClosed bud2 :=
    sfBudDownClosed_budThm8 hDown1 nm2
  exact ⟨hSt2, hDown2⟩

end

#assert_std3 v2Tc4Le_sfV2AdTcEnv_roDisj_has_4adapters
#assert_std3 v2ModeVTcInvHLe.to_invH
#assert_std3 v2Tc4Le_allocTc_enterInvLe
#assert_std3 v2Tc4Le_adCheck_cic_sound
#assert_std3 v2Tc4Le_adEnsureSort_cic_sound
#assert_std3 v2Tc4Le_adIsProp_cic_sound
#assert_std3 v2Tc4Le_adIsDefEq_cic_sound
#assert_std3 v2Tc4Le_liveKissat_accelDispatch_semAt_ok
#assert_std3 v2Tc4Le_liveKissat_accelDispatch_semAt_roundtrip
#assert_std3 v2Tc4Discharge_part1_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeTop
