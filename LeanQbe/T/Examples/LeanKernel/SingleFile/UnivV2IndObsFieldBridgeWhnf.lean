/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnfCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepMemSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Layer1bGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart3b
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFinalCloseTcBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Field Bridge — `semAt Γ1b` Extern Lifters & `v2HeapInv` Map/Cache Transfer
  (`SingleFile/UnivV2IndObsFieldBridgeWhnf`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Same-Memory `LkLiveHeapInv` Cache Transfer (`v2Obs_fb_td_cachesOk_transfer`):**
   transfers `v2ObsTcCachesOk H1 ed lctxN td1` to `v2ObsTcCachesOk H2 ed lctxN td2` across any two
   `LkLiveHeapInv` realizations of the same memory `m`!
2. **`semAt Γ1b k` Extern Lifters (`v2Obs_fb_lift_ext`, `v2Obs_fb_lift_lower_extra`,
   `v2Obs_fb_lift_mpz_extra`, `v2Obs_fb_lift_unfoldCore`, `v2Obs_fb_lift_envIsQuotInit`):**
   lift compiled Layer-1/1b/2 extern specs into `semAt (foldFnEnv ... lkSfAccHookMod.fns) k`.
3. **`v2HeapInv` Map Find & Insert Bridges (`v2Obs_fb_mapFind_v2`, `v2Obs_fb_mapInsert_v2`):**
   discharge `lkExprMapFindRcLeSpec` and `lkExprMapInsertRcLeSpec lkDecExtCoreSpec` directly from
   `v2HeapInv` + `sfSafeExprMapInv`, returning exact slot provenance!
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFieldBridgeWhnf leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap Core.ProofsCoreAlgExprMap2
open Env.Spec Env.Decl Env.ProofsEnv
open TypeChecker.State TypeChecker.LocalCtxProofs TypeChecker.Engine TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpCore TypeChecker.EngineWpWhnf
open TypeChecker.EngineWpRecursor TypeChecker.EngineWpFullRec
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep lkLctxIsLetFvarSpec lkEnvLiveMem_to_sfEnvFindLocal
  lkSfEnvFindRtLocalSpec)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkTwoZoneExt_to_liveHeapInv
  lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicEnvWpInv (SfMapState SfMapSemOk)
open UnivTcCicEnvWpCacheBase (mapCountUsed_set_empty mapCountUsed_set_used lkZoneCore_swap_ext)
open UnivTcCacheExitBase (ce_ext_some_bounds)
open UnivTcCicUnifiedWpBase (sfMapSlotRc)
open UnivTcCicEnvWpCompiled (sfLowerExtraSpecs sfLowerBaseEnv)
open UnivTcCicEnvWpMaps (lkTcUnfoldCoreLiveSpec lkTcUnfoldDefinitionLiveSpec)
open UnivTcCicUnifiedWpMapRc (lkExprMapRehashRcSpec)
open UnivTcDefEqDeltaWpBase (LkLiveObjAtH lkExprTag liveExprIn_lkObjTagSpec liveExprIn_appSpine)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp liveExprIn_ne_zero liveExprIn_liveObjAtH)
open UnivTcWhnfDeepWpInstBase (lkEnvLiveMemCov_to_liveMem)
open UnivTcTotalTermBase (LiveLctxChainMemSafe LiveLctxEntryMemSafe lkExprGetAppFn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeBase (heapReach_mono_leOn_sub lkHeapStrictSub_le lkHeapStrictSub_to_mpzOnReach
  lkHeapReachPart lkHeapReachPart_strictSub)
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprMapFindRcLeSpec lkExprMapInsertRcLeSpec
  lkExprMapInsertAfterRcLeSpec)
open UnivMpzBoundLePart1Cache (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_tcWf
  lkExprSubHeap_liveExpr lkExprSubHeap_liveExpr_rev liveExprIn_of_strictSub)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLeExtraSpecs sfMpzBoundLe_lift_extra
  sfMpzBoundLe_lift_asm sfMsUnfoldCoreLe2Spec)
open UnivSafeSnapTcTotalBase (lkDecodeMapToSfMap sfSafeExprMapInv_to_sfMapState
  sfSafeEnvInv_to_lkEnvLiveMemVerCov)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepMemSafeBase (lkTcFullRecMod_fns_sub_lkSfTcEngineSccMod
  lk_sf_tc_unfold_app_spine_cCall_wp lk_sf_tc_unfold_definition_cCall_wp)
open UnivV2Layer1bGlue (sfMpzBoundLe_lift_clean_externs_Γ1b
  sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeState UnivV2SimpleIndSafeTcAdapters
open UnivV2IndObsBase UnivV2IndObsCalleesCloseEnv UnivV2IndObsCalleesCloseSafe
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det v2Obs_canon_has_alloc_free_err_dec)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain

/-! ## 0. Map Slot Determinism & `LkLiveHeapInv` Cache Transfer -/

private theorem fb_cell64_det {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem fb_cell32_det {a : BitVec 64} {v1 v2 : BitVec 32} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i32) a v1 ⋆ R1) m) (h2 : (cell (t := i32) a v2 ⋆ R2) m) :
    v1 = v2 := by
  have l1 : loadVal m i32 a = some v1 := loadVal_cell (t := i32) (by decide) h1
  have l2 : loadVal m i32 a = some v2 := loadVal_cell (t := i32) (by decide) h2
  rw [l1] at l2; exact Option.some.inj l2

private theorem fb_ctor_mono_on {H H' : LkHeapMap} {P : BitVec 64 → Prop}
    (hle : LkHeapLeOn P H H') {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} (hp : P p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h0, hns, ⟨o, ho, htg, hsz, hpay⟩ | ⟨_, hpe, _⟩⟩
  · obtain ⟨o', ho', hp', ht', hoEq, _⟩ := hle p o hp ho
    exact ⟨h0, hns, Or.inl ⟨o', ho', by rw [ht']; exact htg,
      by rw [hoEq]; exact hsz, by rw [hp']; exact hpay⟩⟩
  · cases hpe

private theorem fb_mapSlots_to_entriesMem (base : BitVec 64) :
    ∀ (ss : List LkExprMapSlot),
      lkExprMapSlotsMem base ss =
        lkExprMapEntriesMem base (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩)
  | [] => rfl
  | s :: ss => by
    funext m; apply propext
    simp only [List.map_cons]
    unfold lkExprMapSlotsMem lkExprMapEntriesMem LkExprMapSlot.atPtr LkExprMapEntryVal.atPtr
    rw [fb_mapSlots_to_entriesMem (base + 24#64) ss]

private theorem fb_bagOfEnvSlots_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hs : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hu]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
    · by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]; have ⟨h1, h2⟩ := ih htl; unfold bagAdd; omega
      · rw [ite_eq_right hx]; exact ih htl

private theorem fb_bagOfMapSlots_pos {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hs : s ∈ ss) (hst : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hst]; unfold bagAdd bagSingle; simp only [↓reduceIte]; omega
    · by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]; have ⟨h1, h2⟩ := ih htl; unfold bagAdd; omega
      · rw [ite_eq_right hx]; exact ih htl

private theorem fb_exprMapEntries_det :
    ∀ {xs ys : List LkExprMapEntryVal} {p : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length →
      (lkExprMapEntriesMem p xs ⋆ R1) m → (lkExprMapEntriesMem p ys ⋆ R2) m → xs = ys
  | [], [], _, _, _, _, _, _, _ => rfl
  | x :: xs, y :: ys, p, R1, R2, m, hlen, h1, h2 => by
    unfold lkExprMapEntriesMem LkExprMapEntryVal.atPtr at h1 h2
    have hk : x.key = y.key := fb_cell64_det (by fperm h1) (by fperm h2)
    have hv : x.val = y.val := fb_cell64_det (by fperm h1) (by fperm h2)
    have hh : x.keyHash = y.keyHash := fb_cell32_det (by fperm h1) (by fperm h2)
    have hs : x.state = y.state := fb_cell32_det (by fperm h1) (by fperm h2)
    have hxy : x = y := by cases x; cases y; simp_all
    rw [hxy, fb_exprMapEntries_det (Nat.succ.inj hlen) (by fperm h1) (by fperm h2)]

private theorem fb_exprMap_slots_det {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {d1 d2 : LkDecodeExprMapData} {mp : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hInv1 : sfSafeExprMapInv (H1, ext1) d1) (hInv2 : sfSafeExprMapInv (H2, ext2) d2)
    (hm1 : (d1.mem (H1, ext1) mp ⋆ R1) m) (hm2 : (d2.mem (H2, ext2) mp ⋆ R2) m) :
    d1.slots = d2.slots := by
  obtain ⟨m1, mR1, hu1, hdj1, hd1, hr1⟩ := sep_iff.mp hm1
  obtain ⟨m2, mR2, hu2, hdj2, hd2, hr2⟩ := sep_iff.mp hm2
  obtain ⟨_, _, _, hsp1, _⟩ := sfSafeExprMapInv_to_sfMapState hInv1 hd1
  obtain ⟨_, _, _, hsp2, _⟩ := sfSafeExprMapInv_to_sfMapState hInv2 hd2
  have hm1' : ((lkDecodeMapToSfMap d1).mem mp ⋆ R1) m :=
    sep_iff.mpr ⟨m1, mR1, hu1, hdj1, hsp1, hr1⟩
  have hm2' : ((lkDecodeMapToSfMap d2).mem mp ⋆ R2) m :=
    sep_iff.mpr ⟨m2, mR2, hu2, hdj2, hsp2, hr2⟩
  unfold SfMapState.mem lkExprMapHdrMem at hm1' hm2'
  dsimp only [lkDecodeMapToSfMap] at hm1' hm2'
  have hes : d1.es = d2.es := fb_cell64_det (by fperm hm1') (by fperm hm2')
  have hcap : d1.cap = d2.cap := fb_cell64_det (by fperm hm1') (by fperm hm2')
  by_cases h0 : d1.es = 0#64
  · have h02 : d2.es = 0#64 := hes ▸ h0
    rw [(hInv1.1 h0).2.2.1, (hInv2.1 h02).2.2.1]
  · have h02 : d2.es ≠ 0#64 := hes ▸ h0
    unfold lkExprMapBufFoot at hm1' hm2'
    rw [ite_eq_right h0] at hm1'; rw [ite_eq_right h02] at hm2'; rw [← hes] at hm2'
    have hlen : (d1.slots.map fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)).length =
        (d2.slots.map fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)).length := by
      simp [(hInv1.2 h0).2.2.2.2.2.2.1, (hInv2.2 h02).2.2.2.2.2.2.1, hcap]
    have hEq := fb_exprMapEntries_det hlen (by fperm hm1') (by fperm hm2')
    have inj : ∀ {a b : List LkExprMapSlot},
        (a.map fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) =
        (b.map fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) → a = b := by
      intro a; induction a with
      | nil => intro b h; cases b <;> simp at h; rfl
      | cons x xs ih =>
        intro b h; cases b with
        | nil => simp at h
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          rcases x with ⟨k1, v1, h1, s1⟩; rcases y with ⟨k2, v2, h2, s2⟩
          simp only [LkExprMapEntryVal.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, htl⟩
          exact congrArg (List.cons _) (ih htl)
    exact inj hEq

public section

/-- If `m` simultaneously carries `LkLiveHeapInv rt H1 m` + `td1.mem` (`v2ObsTcCachesOk H1`) AND
`LkLiveHeapInv rt H2 m` + `td2.mem` (`sfSafeTcInv`), then `v2ObsTcCachesOk H2 ed lctxN td2` holds
whenever `H1`/`H2` agree with `H0` on `ed` and `lctxN`! -/
theorem v2Obs_fb_td_cachesOk_transfer {rt stRaw pool envRaw : BitVec 64}
    {H0 H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {ed : LkDecodeEnvData}
    {td1 td2 : LkDecodeTcStateData} {lctxN : List (BitVec 64)} {lh : BitVec 64} {rest : Bag}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hm1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R2) m)
    (hle01 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H1)
    (hle02 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      H0 H2)
    (hEnv0 : sfSafeEnvInv (H0, ext1) envRaw ed) (hLctx0 : LiveLctxChainMemSafe H0 lctxN lh)
    (hwf1 : LkHeapWf H1) (hwf2 : LkHeapWf H2)
    (hCok1 : v2ObsTcCachesOk H1 ed lctxN td1) :
    v2ObsTcCachesOk H2 ed lctxN td2 := by
  unfold LkDecodeTcStateData.mem at hm1 hm2
  have hc1 : td1.c1.slots = td2.c1.slots :=
    fb_exprMap_slots_det hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 (by fperm hm1) (by fperm hm2)
  have hc2 : td1.c2.slots = td2.c2.slots :=
    fb_exprMap_slots_det hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2)
  have hc3 : td1.c3.slots = td2.c3.slots :=
    fb_exprMap_slots_det hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 (by fperm hm1) (by fperm hm2)
  have hDet : ∀ {p : BitVec 64} {e1 e2 : LkExpr},
      LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2 :=
    fun h1 h2 => v2Obs_liveHeapInv_expr_det hLh1 hLh2 h1 h2
  have hInert21 : ∀ {kE : LkExpr}, v2ObsWhnfInert H2 ed kE → v2ObsWhnfInert H1 ed kE := by
    intro kE h2
    have hSlotEq : ∀ {s : LkEnvSlot}, s ∈ ed.slots → (s.state &&& 3#64) = 1#64 →
        (∀ nm, LiveNameIn H1 s.name nm → LiveNameIn H2 s.name nm) ∧
        (∀ ci, LiveCInfoIn H1 s.cinfo ci → LiveCInfoIn H2 s.cinfo ci) := by
      intro s hs hu
      have ⟨hpN, hpC⟩ := fb_bagOfEnvSlots_pos hs hu
      have hRnm : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
          s.name := TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hRci : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))
          s.cinfo := TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeEnvData.bag; omega)
      have hneEd : ed.es ≠ 0#64 := fun he => by
        have := (hEnv0.2.1 he).2.2.2.1; rw [this] at hs; cases hs
      have ⟨nm0, ci0, hnm0, _, hci0, _⟩ :=
        (hEnv0.2.2 hneEd).2.2.2.2.2.2.2.2.2.2.1 s hs hu
      have hnm1 := liveNameIn_mono_on hle01 (heapClosed_reach _ _) hRnm hnm0
      have hnm2 := liveNameIn_mono_on hle02 (heapClosed_reach _ _) hRnm hnm0
      have hci1 := liveCInfoIn_mono_on hle01 (heapClosed_reach _ _) hRci hci0
      have hci2 := liveCInfoIn_mono_on hle02 (heapClosed_reach _ _) hRci hci0
      exact ⟨fun nm h => by rw [liveNameIn_func hwf1 h hnm1]; exact hnm2,
        fun ci h => by rw [liveCInfoIn_func hwf1 h hci1]; exact hci2⟩
    have hNd : ∀ nm, v2ObsEnvNoDef H2 ed nm → v2ObsEnvNoDef H1 ed nm :=
      fun nm h s hs hu hnm ci hci =>
      h s hs hu ((hSlotEq hs hu).1 nm hnm) ci ((hSlotEq hs hu).2 ci hci)
    have hNdr : ∀ nm, v2ObsEnvNoDefRec H2 ed nm → v2ObsEnvNoDefRec H1 ed nm :=
      fun nm h s hs hu hnm ci hci =>
      h s hs hu ((hSlotEq hs hu).1 nm hnm) ci ((hSlotEq hs hu).2 ci hci)
    cases kE with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact h2
    | const nm _ => exact hNd nm h2
    | app f a =>
      dsimp only [v2ObsWhnfInert] at h2 ⊢
      cases hd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 <;> rw [hd] at h2 <;>
        first | exact h2 | exact ⟨h2.1, h2.2.1, hNdr _ h2.2.2⟩
  have hMapStep : ∀ (d1 d2 : LkDecodeExprMapData),
      sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 → d1.slots = d2.slots →
      (∀ s ∈ d1.slots, s.st = 1#32 → ∀ kE, LiveExprIn H1 s.key kE → v2ObsWhnfInert H1 ed kE →
        ∃ vE, LiveExprIn H1 s.val vE ∧ kE.eqv vE = true) →
      (∀ s ∈ d2.slots, s.st = 1#32 → ∀ kE, LiveExprIn H2 s.key kE → v2ObsWhnfInert H2 ed kE →
        ∃ vE, LiveExprIn H2 s.val vE ∧ kE.eqv vE = true) := by
    intro d1 d2 hI1 hI2 hEq hOk1 s hs hst kE hk2 hIn2
    have hs1 : s ∈ d1.slots := hEq ▸ hs
    have hne1 : d1.es ≠ 0#64 := fun h0 => by rw [(hI1.1 h0).2.2.1] at hs1; cases hs1
    have hne2 : d2.es ≠ 0#64 := fun h0 => by rw [(hI2.1 h0).2.2.1] at hs; cases hs
    obtain ⟨⟨kE1, hk1⟩, _⟩ := (hI1.2 hne1).2.2.2.2.2.2.2.2.2.2 s hs1 hst
    obtain ⟨_, ⟨vE2, hv2⟩⟩ := (hI2.2 hne2).2.2.2.2.2.2.2.2.2.2 s hs hst
    have hkEq : kE1 = kE := hDet hk1 hk2; subst hkEq
    obtain ⟨vE1, hv1, heqv⟩ := hOk1 s hs1 hst kE1 hk1 (hInert21 hIn2)
    have hvEq : vE1 = vE2 := hDet hv1 hv2; subst hvEq
    exact ⟨vE1, hv2, heqv⟩
  refine ⟨hMapStep td1.c2 td2.c2 hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hc2 hCok1.1,
    hMapStep td1.c3 td2.c3 hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hc3 hCok1.2.1, ?_⟩
  intro s hs hst fid tyE hk2 hTy2
  have hs1 : s ∈ td1.c1.slots := hc1 ▸ hs
  have hne1 : td1.c1.es ≠ 0#64 := fun h0 => by rw [(hTc1.2.2.2.2.1.1 h0).2.2.1] at hs1; cases hs1
  have hne2 : td2.c1.es ≠ 0#64 := fun h0 => by rw [(hTc2.2.2.2.2.1.1 h0).2.2.1] at hs; cases hs
  obtain ⟨⟨kE1, hk1⟩, _⟩ := (hTc1.2.2.2.2.1.2 hne1).2.2.2.2.2.2.2.2.2.2 s hs1 hst
  obtain ⟨_, ⟨vE2, hv2⟩⟩ := (hTc2.2.2.2.2.1.2 hne2).2.2.2.2.2.2.2.2.2.2 s hs hst
  have hkEq : kE1 = .fvar fid := hDet hk1 hk2; subst hkEq
  have hTy1 : v2ObsLctxFvarTy H1 lctxN fid tyE := by
    have hP0 : ∀ p ∈ lctxN,
        HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) p := by
      have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64},
          LiveLctxChainMemSafe H0 ns q →
          (q = 1#64 ∨ HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) q) →
          ∀ p ∈ ns, HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) p := by
        intro ns; induction ns with
        | nil => intro _ _ _ _ hp; cases hp
        | cons nd tl ih =>
          intro q hch hq p hp
          cases hch with
          | cons _ hc _ hrest =>
            have hqR : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) nd :=
              hq.resolve_left (fun h => by subst h; exact absurd hc.2.1 (by decide))
            rcases List.mem_cons.mp hp with rfl | htl
            · exact hqR
            · refine ih hrest ?_ p htl
              cases hrest with
              | nil => exact Or.inl rfl
              | cons _ _ _ _ =>
                right; exact TwoZoneReach.step hqR (Or.inl ⟨0, _, _, hc, by simp⟩)
      exact go hLctx0 (by
        cases hLctx0 with
        | nil => exact Or.inl rfl
        | cons _ hc _ _ =>
          right; refine TwoZoneReach.root ?_
          unfold rcSupp bagAdd v2BagOfOptPtr bagSingle; rw [ite_eq_right hc.1]
          simp only [↓reduceIte]; omega)
    obtain ⟨p, dp, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTp⟩ := hTy2
    have hRp := hP0 p hp
    have hEnt0 : ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H0 LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
        LiveLctxEntryMemSafe H0 dp0 fid0 := by
      have go : ∀ {ns : List (BitVec 64)} {q : BitVec 64},
          LiveLctxChainMemSafe H0 ns q → p ∈ ns →
          ∃ dp0 np0 sc0 fid0, LkTwoZoneCtor H0 LkPersistMap.empty p 0 [dp0, np0] sc0 ∧
            LiveLctxEntryMemSafe H0 dp0 fid0 := by
        intro ns; induction ns with
        | nil => intro _ _ h; cases h
        | cons nd tl ih =>
          intro q hch hm; cases hch with
          | cons _ hc hent hrest =>
            rcases List.mem_cons.mp hm with rfl | htl
            · exact ⟨_, _, _, _, hc, hent⟩
            · exact ih hrest htl
      exact go hLctx0 hp
    obtain ⟨dp0, np0, sc0, fid0, hcP0, hent0⟩ := hEnt0
    have hcP2 := fb_ctor_mono_on hle02 hRp hcP0
    have hOsScEq : [dp0, np0] = [dp, np] ∧ sc0 = scalarToBytes i64 fid.hash := by
      rcases hcP2.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
      · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with h1 h2; exact ⟨h1, h2⟩
        · cases hpe
      · cases hpe
    rcases hOsScEq with ⟨hOsEq, hScP⟩
    injection hOsEq with hdpEq htlEq; injection htlEq with hnpEq _; subst hdpEq hnpEq hScP
    have hRdp : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) dp0 :=
      TwoZoneReach.step hRp (Or.inl ⟨0, [dp0, np0], _, hcP0, by simp⟩)
    rcases hent0 with ⟨ip0, fp0, up0, tp0, idx0, un0, tyE0, bi0, hcD0, hIdx0, hFp0, hUp0,
        hTp0⟩ | ⟨_, _, _, _, _, _, _, _, _, hcD0, _⟩
    · have hcD2 := fb_ctor_mono_on hle02 hRdp hcD0
      have hDsScEq : [ip0, fp0, up0, tp0] = [ip, fp, up, tp] ∧
          [bi0.toU8.toNat.toUInt8] = [bi.toU8.toNat.toUInt8] := by
        rcases hcD2.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩
        · rcases hcD.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; injection hp2 with h1 h2; exact ⟨h1, h2⟩
          · cases hpe
        · cases hpe
      rcases hDsScEq with ⟨hDsEq, _⟩
      injection hDsEq with hipEq h1; injection h1 with hfpEq h2
      injection h2 with hupEq h3; injection h3 with htpEq _
      subst hipEq hfpEq hupEq htpEq
      have hRfp : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) fp0 :=
        TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)
      have hRtp : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) tp0 :=
        TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)
      have hRip : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) ip0 :=
        TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)
      have hRup : HeapReach H0 (rcSupp (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))) up0 :=
        TwoZoneReach.step hRdp (Or.inl ⟨0, [ip0, fp0, up0, tp0], _, hcD0, by simp⟩)
      have hFidEq : fid0 = fid :=
        liveNameIn_func hwf2 (liveNameIn_mono_on hle02 (heapClosed_reach _ _) hRfp hFp0) hFp
      have hTyEq : tyE0 = tyE :=
        liveExprIn_func hwf2 (liveExprIn_mono_on hle02 (heapClosed_reach _ _) hRtp hTp0) hTp
      subst hFidEq hTyEq
      exact ⟨p, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hp,
        fb_ctor_mono_on hle01 hRp hcP0, fb_ctor_mono_on hle01 hRdp hcD0,
        liveNatIn_mono_on hle01 hRip hIdx0,
        liveNameIn_mono_on hle01 (heapClosed_reach _ _) hRfp hFp0,
        liveNameIn_mono_on hle01 (heapClosed_reach _ _) hRup hUp0,
        liveExprIn_mono_on hle01 (heapClosed_reach _ _) hRtp hTp0⟩
    · exfalso
      have hcD2 := fb_ctor_mono_on hle02 hRdp hcD0
      rcases hcD2.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hpe, _⟩
      · rcases hcD.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hpe, _⟩
        · rw [ho1] at ho2; cases ho2; omega
        · cases hpe
      · cases hpe
  obtain ⟨vE1, hv1, heqv⟩ := hCok1.2.2 s hs1 hst fid tyE hk1 hTy1
  have hvEq : vE1 = vE2 := hDet hv1 hv2; subst hvEq
  exact ⟨vE1, hv2, heqv⟩

end

/-! ## 1. `semAt Γ1b k` Extern Lifters & `v2HeapInv` Cache / Env / Unfold Helpers -/

private theorem fb_l2_mem_clean_ext {nm : Sym} {as bs : List Ty}
    (hMem : (lkTcFullRecMod.externs.map Extern.sig).contains (nm, as, bs) = true) :
    Extern.mk nm as bs ∈ lkTcFullRecMod.externs := by
  obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp (List.contains_iff_mem.mp hMem)
  cases ex; dsimp only [Extern.sig] at hsig
  rcases Prod.mk.inj hsig with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact hex

public section

theorem v2Obs_fb_lift_ext {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hMem : (lkTcFullRecMod.externs.map Extern.sig).contains (nm, as, bs) = true)
    (hneU : nm ≠ "lk_tc_unfold_definition") (hneQ : nm ≠ "lk_env_is_quot_init")
    (hHas : (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S) :
    (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k).Has
      nm S := fun xs m Q X hs =>
  sfMpzBoundLe_lift_clean_externs_Γ1b api ro (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    (fun _ _ _ _ _ _ _ h => h) hk hmb ⟨nm, as, bs⟩ (fb_l2_mem_clean_ext hMem) hneU hneQ
    xs m Q X X (hHas xs m Q X hs)

theorem v2Obs_fb_lift_lower_extra {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (idx : Nat) (hGet : (sfLowerExtraSpecs sfBotCodeSpec)[idx]? = some ⟨nm, as, bs, S, false⟩) :
    (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S := by
  have hnd : ((sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name).Nodup := by
    have h : (sfLowerExtraSpecs sfBotCodeSpec).map SpecEntry.name =
        [ "lk_drop_children", "lk_dec", "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str"
        , "lk_expr_mk_const", "lk_expr_mk_app", "lk_list_cons", "lk_mk_const_str1"
        , "lk_mk_const_str2", "lk_level_mk_succ", "lk_expr_mk_sort", "lk_nat_sub"
        , "lk_expr_instantiate_lparams", "lk_expr_eq_core", "lk_expr_eqv", "lk_hmap_insert"
        , "lk_level_check_with_vis", "lk_level_check_structural", "lk_str_lit_to_ctor"
        , "lk_expr_map_find", "lk_expr_map_insert", "lk_expr_pset_contains_ordered"
        , "lk_expr_pset_contains", "lk_expr_pset_insert", "lk_lit_type", "lk_is_str_oflist_app"
        , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar", "lk_lctx_is_let_fvar"
        , "lk_lctx_get_let_value", "lk_lctx_whnf_fvar", "lk_sf_env_is_quot_init"
        , "lk_sf_env_find_local", "lk_env_find_rt", "lk_tc_check_level", "lk_tc_is_nat_succ"
        , "lk_tc_is_delta", "lk_apply_rev_args", "lk_tc_unfold_definition_core"
        , "lk_tc_unfold_definition", "lk_sf_tc_unfold_app_spine", "lk_cpp0_try_reduce_accel"
        , "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
        , "lk_sf_tc_unfold_definition" ] := rfl
    rw [h]; decide
  intro xs m Q X hs
  exact sfMpzBoundLe_lift_asm (fun xs' m' Q' X' hs' => Or.inl (Or.inl (Or.inr
    (Env.Sat.has_of_noExit_false (Env.Sat.ofTable_self hnd) (List.mem_of_getElem? hGet) rfl
      xs' m' Q' X' hs')))) xs m Q X hs

theorem v2Obs_fb_lift_mpz_extra {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (idx : Nat) (hGet : sfMpzBoundLeExtraSpecs[idx]? = some ⟨nm, as, bs, S, false⟩) :
    (sfMpzBoundLeCompiledEnv sfBotCodeSpec).Has nm S := by
  intro xs m Q X hs
  exact sfMpzBoundLe_lift_extra (List.mem_of_getElem? hGet) xs m Q X hs

theorem v2Obs_fb_lift_unfoldCore {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) {k : Nat} (hk : minFloor + 3 * stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k).Has
      "lk_tc_unfold_definition_core" sfMsUnfoldCoreLe2Spec := by
  have hMem : lk_tc_unfold_definition_core ∈ lkSfTcEngineSccMod.fns := by
    have : lk_tc_unfold_definition_core ∈ lkTcState_fns := by
      dsimp only [lkTcState_fns]; repeat (first | exact List.mem_cons_self | apply
        List.mem_cons_of_mem)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨by
        simp only [lkTcEngineOwn_fns,
          List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl this))),
       rfl⟩, rfl⟩)
  intro xs m Q X hs
  exact api.hbmono _ _ k hk _ _ _ xs m Q X
    (sfMpzBoundLeCompiledEnv_l2Depth_le_semAt_Γ1b api ro (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
      (fun _ _ _ _ _ _ _ h => h) (D := 3) (by omega) (by omega) hMem (by decide) (by decide)
      (v2Obs_fb_lift_mpz_extra 37 rfl xs m Q X hs))

theorem v2Obs_fb_lift_envIsQuotInit {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (ro : RoState) (k : Nat) :
    (semAt (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns) k).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec := by
  have hC := UnivTcBudgetStepSoundL1.sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  have hExt : ("lk_env_is_quot_init", [i64], [i32]) ∈ lkSfTcEngineSccMod.externs.map Extern.sig :=
    List.mem_of_elem_eq_true hC.1
  have hNotL2 : "lk_env_is_quot_init" ∉ lkSfTcEngineSccMod.fns.map Fn.name := fun h => by
    rw [List.contains_iff_mem.mpr h] at hC; cases hC.2
  have hNot1b : "lk_env_is_quot_init" ∉ lkSfAccHookMod.fns.map Fn.name := by decide
  intro xs m Q X hs
  refine api.hext _ k _ _ _ hExt hNotL2 xs m Q X ?_
  have h0 := UnivLeafQuotSafeBase.sfCanonΓL1_has_env_is_quot_init ro
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup xs m Q (fun _ _ _ _ => False) hs
  generalize lkSfAccHookMod.fns = fns1b at hNot1b ⊢
  rw [foldFnEnv_eq_of_not_mem hNot1b]
  exact h0

/-- Discharge `lkExprMapFindRcLeSpec` directly from `v2HeapInv H R` + `sfSafeExprMapInv`, framing
`d.mem` and `F` completely unchanged! -/
theorem v2Obs_fb_mapFind_v2 {rt pool mp e : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeExprMapData} {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]}
    (hInv : v2HeapInv H R) (hMap : sfSafeExprMapInv (H, ext) d)
    (hBagLe : ∀ p, d.bag p ≤ R p) (he : LiveExprIn H e eE) (heR : HeapReach H (rcSupp R) e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m)
    (hQ : ∀ hit m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m' →
      (hit = 0#64 ∨ hit = 2#64 ∨
        ∃ s ∈ d.slots, s.st = 1#32 ∧ s.val = hit ∧
          ∃ kE, LiveExprIn H s.key kE ∧ kE.eqv eE = true) →
      Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (rt, pool, mp, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨mZ, mDF, hu0, hd0, hmZ, hmDF⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) mp ⋆ F)) m)
  obtain ⟨mD, mF, hu1, hd1, hmD, hmF⟩ := sep_iff.mp hmDF
  obtain ⟨hmsW, _, _, hmsMem, _⟩ := sfSafeExprMapInv_to_sfMapState hMap hmD
  let ms := lkDecodeMapToSfMap d
  unfold LkTwoZoneExtInv at hmZ
  obtain ⟨_, hmZcore⟩ := hmZ
  have hmZ1 : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ ms.mem mp ⋆ Eq mF)) m := by
    have h0 := sep_iff.mpr ⟨mZ, mDF, hu0, hd0, hmZcore, sep_iff.mpr ⟨mD, mF, hu1, hd1, hmsMem, rfl⟩⟩
    fperm h0
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack hmZ1
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ Eq mF
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv rt w0.regs w0.live ⋆
     (lkRtMetaMem rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  let Hsub := lkHeapReachPart H (rcSupp R)
  have hSub := lkHeapReachPart_strictSub (H_real := H) (roots := rcSupp R) hInv.2
  have hwf0 : LkMapHeapRcWfLe 0 w0.live (lkExprSubHeap Hsub) H w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hInv.1.1 hInv.1.2.1 hpayWf hInv.1.2.2.1, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
       hInv.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩⟩
  have hEntInH : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ s ∈ d.slots, s.st = 1#32 ∧ ent = ⟨s.key, s.val, s.kh, s.st⟩ ∧
        ∃ kE, LiveExprIn Hsub s.key kE := by
    intro ent hmE hsE
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmE
    have hne0 : d.es ≠ 0#64 := fun h0 => by rw [(hMap.1 h0).2.2.1] at hs; cases hs
    have h01 := (hMap.2 hne0).2.2.2.2.2.2.2.2.2.1 s hs
    have hs1 : s.st = 1#32 := h01.resolve_left hsE
    obtain ⟨⟨kE, hk⟩, _⟩ := (hMap.2 hne0).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hkR : HeapReach H (rcSupp R) s.key := TwoZoneReach.root (by
      have h1 := (fb_bagOfMapSlots_pos hs hs1).1
      have h2 := hBagLe s.key
      dsimp only [LkDecodeExprMapData.bag] at h2; unfold rcSupp; omega)
    exact ⟨s, hs, hs1, rfl, kE, liveExprIn_of_strictSub hSub hkR hk⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) p ke then Classical.choose h else .bvar 0
  refine ⟨0, lkExprSubHeap Hsub, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub heR he),
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      obtain ⟨s, _, _, rfl, kE, hk⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) s.key ke :=
        ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmBack : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem mp ⋆ Eq mF)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hZ' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (ms.mem mp ⋆ Eq mF)) m' := by
      obtain ⟨mC', mR', hu', hd', hmC', hmR'⟩ := sep_iff.mp (by fperm hcore' :
        ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
         (ms.mem mp ⋆ Eq mF)) m')
      exact sep_iff.mpr ⟨mC', mR', hu', hd', ⟨fun _ => Or.inr rfl, hmC'⟩, hmR'⟩
    obtain ⟨mZ', mRest', hu', hd', hmZ', hmRest'⟩ := sep_iff.mp hZ'
    have hDF' : (d.mem (H, ext) mp ⋆ F) mRest' := by
      obtain ⟨m1', m2', hu2', hd2', hm1', hm2'⟩ := sep_iff.mp hmRest'
      subst hm2'
      have hm1D : d.mem (H, ext) mp m1' := by
        unfold LkDecodeExprMapData.mem at hmD ⊢
        unfold SfMapState.mem lkExprMapHdrMem lkExprMapBufFoot at hm1'
        dsimp only [ms, lkDecodeMapToSfMap] at hm1'
        by_cases hes : d.es = 0#64
        · simp only [hes, ↓reduceIte] at hmD hm1' ⊢
          rw [sep_emp] at hm1'; exact ⟨hmD.1, hmD.2.1, hm1'⟩
        · simp only [hes, ↓reduceIte] at hmD hm1' ⊢
          obtain ⟨_, _, _, _, _, htok, _⟩ := hMap.2 hes
          rw [htok] at hmD hm1' ⊢; dsimp only [Option.getD] at hm1'
          rw [← fb_mapSlots_to_entriesMem] at hm1'
          exact ⟨hmD.1, hmD.2.1, hmD.2.2.1, by
            unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hm1'⟩
      exact sep_iff.mpr ⟨m1', mF, hu2', hd2', hm1D, hmF⟩
    have hFin := sep_iff.mpr ⟨mZ', mRest', hu', hd', hmZ', hDF'⟩
    fperm hFin
  refine hQ ret m' hmBack ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, hEqv, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · right; right
    obtain ⟨s, hs, hs1, rfl, kE, hkSub⟩ := hEntInH ent hmE hsE
    have hKeyOf : LiveExprIn (lkExprSubHeap Hsub) s.key (keyOf s.key) := by
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) s.key ke :=
        ⟨kE, lkExprSubHeap_liveExpr hkSub⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨s, hs, hs1, rfl, keyOf s.key,
      liveExprIn_mono (lkHeapStrictSub_le hSub) (lkExprSubHeap_liveExpr_rev hKeyOf), hEqv⟩

end

private theorem fb_cell64_mem_base {a v : BitVec 64} {m : Mem 64} (hm : cell64 a v m) : a ∈ m := by
  have h1 : m = (Int.toBytes 8 v.toInt).At a := hm.symm
  rw [h1, ExtHashMap.mem_iff_isSome_getElem?,
    get?_At _ _ _ (by rw [Int.toBytes_length]; decide)]
  simp [BitVec.sub_self, Int.toBytes_length]

private theorem fb_mapBufFoot_to_region {es cap : BitVec 64} {xs : List LkExprMapEntryVal}
    {ac : Nat} {m : Mem 64} (hne : es ≠ 0#64) (hlen : xs.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ ac) (hfit : ac ≤ 2 ^ 64)
    (hm : lkExprMapBufFoot es cap xs ac m) : region es ac m := by
  unfold lkExprMapBufFoot at hm; rw [ite_eq_right hne] at hm
  have h1 : (region es (xs.length * 24) ⋆ region (es + BitVec.ofNat 64 (cap.toNat * 24))
      (ac - cap.toNat * 24)) m :=
    lkExprMapEntriesMem_to_region es xs _ m (by omega) hm
  rw [hlen] at h1
  rw [region_merge_eq (n := ac) (by omega) hfit] at h1; exact h1

private theorem fb_countUsed_map_slots (ss : List LkExprMapSlot)
    (h01 : ∀ s ∈ ss, s.st = 0#32 ∨ s.st = 1#32) :
    lkExprMapCountUsed (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩) = sfExprMapCountUsed ss := by
  induction ss with
  | nil => rfl
  | cons s tl ih =>
    have htl := ih fun x hx => h01 x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, lkExprMapCountUsed, sfExprMapCountUsed]
    rcases h01 s List.mem_cons_self with h0 | h1
    · simp only [h0, show (0#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte, htl]
    · simp only [h1, ↓reduceIte, htl]

private theorem fb_bag_eq_sfMapSlotRc (ss : List LkExprMapSlot)
    (h01 : ∀ s ∈ ss, s.st = 0#32 ∨ s.st = 1#32) :
    sfMapSlotRc (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩) = bagOfExprMapSlots ss := by
  induction ss with
  | nil => funext p; rfl
  | cons s tl ih =>
    have htl := ih fun x hx => h01 x (List.mem_cons_of_mem _ hx)
    funext p
    simp only [List.map_cons, sfMapSlotRc, bagOfExprMapSlots]
    rcases h01 s List.mem_cons_self with h0 | h1
    · simp only [h0, show (0#32 : BitVec 32) ≠ 1#32 by decide, ↓reduceIte, ← htl]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.zero_add]
    · simp only [h1, ↓reduceIte, ← htl]
      rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      unfold UnivTcCicUnifiedWpBase.rcUnit bagAdd bagSingle
      have hk : (if p = s.key then 1 else 0) = (if s.key = p then 1 else 0) := by
        by_cases h : p = s.key
        · rw [h]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      have hv : (if p = s.val then 1 else 0) = (if s.val = p then 1 else 0) := by
        by_cases h : p = s.val
        · rw [h]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [hk, hv]; omega

private theorem fb_entries_to_slots_mem (es : List LkExprMapEntryVal) :
    (es.map fun e => (⟨e.key, e.val, e.keyHash, e.state⟩ : LkExprMapSlot)).map
      (fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) = es := by
  induction es with
  | nil => rfl
  | cons e tl ih => simp only [List.map_cons, ih]

private theorem fb_extFramed_of_split {ext : AllocMap} {d : LkDecodeExprMapData}
    {H : LkHeapMap} {mp : BitVec 64} {F : Mem 64 → Prop}
    (hMap : sfSafeExprMapInv (H, ext) d)
    (hSplit : ∀ q c, ext q = some c → (d.es ≠ 0#64 ∧ q = d.es) ∨ (∀ mF, F mF → q ∈ mF)) :
    LkExtFramed ext (d.mem (H, ext) mp ⋆ F) := by
  intro q c hq mx hmx
  obtain ⟨mD, mF, hu, _, hmD, hmF⟩ := sep_iff.mp hmx
  rcases hSplit q c hq with ⟨hne, rfl⟩ | hF
  · rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; left
    unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hne] at hmD
    obtain ⟨hcapPos, _, _, _, _, htok, hslen, _⟩ := hMap.2 hne
    rw [htok] at hmD
    have hneSl : d.slots ≠ [] := fun hnil => by rw [hnil] at hslen; simp at hslen; omega
    exact sep_mem_of_left (by fperm hmD.2.2.2 : (lkExprMapSlotsMem d.es d.slots ⋆ _) mD)
      fun _ hS => by
        cases hsl : d.slots with
        | nil => exact absurd hsl hneSl
        | cons s ss =>
          rw [hsl] at hS; unfold lkExprMapSlotsMem LkExprMapSlot.atPtr at hS
          exact sep_mem_of_left (by fperm hS : (cell64 d.es s.key ⋆ _) _)
            fun _ => fb_cell64_mem_base
  · rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr (hF mF hmF)

private theorem fb_bag_set_empty {ss : List LkExprMapSlot} {dst : Nat} (hdst : dst < ss.length)
    (hst0 : (ss[dst]'hdst).st = 0#32) (k v : BitVec 64) (kh : BitVec 32) :
    bagOfExprMapSlots (ss.set dst ⟨k, v, kh, 1#32⟩) =
      rcAdd1 (rcAdd1 (bagOfExprMapSlots ss) k) v := by
  induction ss generalizing dst with
  | nil => simp at hdst
  | cons x xs ih =>
    cases dst with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hst0
      funext q; simp only [List.set_cons_zero, bagOfExprMapSlots, ↓reduceIte]
      rw [ite_eq_right (by rw [hst0]; decide)]
      unfold bagAdd bagSingle rcAdd1; split <;> split <;> omega
    | succ d' =>
      dsimp only [List.getElem_cons_succ] at hst0
      have hlt : d' < xs.length := Nat.lt_of_succ_lt_succ hdst
      funext q; simp only [List.set_cons_succ, bagOfExprMapSlots]
      rw [ih hlt hst0]
      by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx, ite_eq_left hx]; unfold bagAdd bagSingle rcAdd1; dsimp only
        split <;> split <;> omega
      · rw [ite_eq_right hx, ite_eq_right hx]

private theorem fb_bag_set_overwrite {ss : List LkExprMapSlot} {dst : Nat} (hdst : dst < ss.length)
    (hst1 : (ss[dst]'hdst).st = 1#32) (v : BitVec 64) :
    rcAdd1 (bagOfExprMapSlots ss) v =
      rcAdd1 (bagOfExprMapSlots (ss.set dst { ss[dst]'hdst with val := v }))
        (ss[dst]'hdst).val := by
  induction ss generalizing dst with
  | nil => simp at hdst
  | cons x xs ih =>
    cases dst with
    | zero =>
      dsimp only [List.getElem_cons_zero] at hst1 ⊢
      funext q; simp only [List.set_cons_zero, bagOfExprMapSlots]
      rw [ite_eq_left hst1, ite_eq_left hst1]
      unfold bagAdd bagSingle rcAdd1; dsimp only; split <;> split <;> omega
    | succ d' =>
      dsimp only [List.getElem_cons_succ] at hst1 ⊢
      have hlt : d' < xs.length := Nat.lt_of_succ_lt_succ hdst
      have hsub := ih hlt hst1
      funext q; have hq := congrFun hsub q
      simp only [List.set_cons_succ, bagOfExprMapSlots]
      by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx, ite_eq_left hx]
        simp only [bagAdd, bagSingle, rcAdd1] at hq ⊢; split <;> split <;> omega
      · rw [ite_eq_right hx, ite_eq_right hx]; exact hq

private theorem fb_heapReach_mono_le {H H' : LkHeapMap} (hle : H ⊆_heap H')
    {S : BitVec 64 → Prop} {p : BitVec 64} (hr : HeapReach H S p) : HeapReach H' S p := by
  induction hr with
  | root hs => exact TwoZoneReach.root hs
  | step _ hedge ih =>
    refine TwoZoneReach.step ih ?_
    rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · left; refine ⟨tag, objs, sc, fb_ctor_mono_on (hle.to_on (S := fun _ => True)) trivial hc,
        hmem⟩
    · right; refine ⟨elems, ?_, hmem⟩
      rcases ha with ⟨h0, hns, ⟨o, ac, ho, hsz, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩
      · obtain ⟨o', ho', hp', ht', hoEq, _⟩ := hle.to_on (S := fun _ => True) _ o trivial ho
        exact ⟨h0, hns, Or.inl ⟨o', ac, ho', by rw [ht']; exact hsz, by rw [hp']; exact hpay⟩⟩
      · cases hpe

private theorem fb_mapInsert_after {rt pool mp k v : BitVec 64} {H : LkHeapMap}
    {ext ext1 : AllocMap} {R : Bag} {d d1 : LkDecodeExprMapData} {kE vE : LkExpr}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i32]}
    (hInv : v2HeapInv H (bagAdd d.bag R))
    (hk : LiveExprIn H k kE) (hv : LiveExprIn H v vE)
    (hkR : HeapReach H (rcSupp R) k) (hvR : HeapReach H (rcSupp R) v)
    (hQ : ∀ (ins : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (d' : LkDecodeExprMapData)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd d'.bag R))) H H' →
      (∀ q c, ext q = some c → q ≠ d.es → ext' q = some c) →
      (∀ q c, ext' q = some c →
        (d'.es ≠ 0#64 ∧ q = d'.es ∧ d'.tokEs = some c) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨ (∀ mF, F mF → q ∈ mF)) →
      sfSafeExprMapInv (H', ext') d' →
      v2HeapInv H' (bagAdd d'.bag R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ d'.mem (H', ext') mp ⋆ F) m' →
      (∀ s ∈ d'.slots, s.st = 1#32 →
        (∃ s0 ∈ d.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
        (s.val = v ∧ ∃ kE', LiveExprIn H' s.key kE' ∧ kE'.eqv kE = true)) →
      Q (ins, ()) m')
    (hne1 : d1.es ≠ 0#64) (hcap1 : d1.cap ≠ 0#64) (hLenLt1 : d1.len.toNat < d1.cap.toNat)
    (hbag1 : d1.bag = d.bag)
    (hExt1 : ∀ q c, ext q = some c → q ≠ d.es → ext1 q = some c)
    (hExtNew1 : ∀ q c, ext1 q = some c →
      (d1.es ≠ 0#64 ∧ q = d1.es ∧ d1.tokEs = some c) ∨
      ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c))
    (hSpl1 : ∀ q c, ext1 q = some c → (d1.es ≠ 0#64 ∧ q = d1.es) ∨ (∀ mF, F mF → q ∈ mF))
    (hMap1 : sfSafeExprMapInv (H, ext1) d1)
    (hm1 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ d1.mem (H, ext1) mp ⋆ F) m1)
    (hProv1 : ∀ s ∈ d1.slots, s.st = 1#32 →
      ∃ s0 ∈ d.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) :
    lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec rt pool mp k v m1 Q := by
  have hInv1 : v2HeapInv H (bagAdd d1.bag R) := hbag1.symm ▸ hInv
  obtain ⟨mZ, mDF, hu0, hd0, hmZ, hmDF⟩ := sep_iff.mp (by fperm hm1 :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ (d1.mem (H, ext1) mp ⋆ F)) m1)
  obtain ⟨mD, mF, hu1, hd1, hmD, hmF⟩ := sep_iff.mp hmDF
  obtain ⟨hmsW, _, _, hmsMem, _⟩ := sfSafeExprMapInv_to_sfMapState hMap1 hmD
  let ms := lkDecodeMapToSfMap d1
  unfold LkTwoZoneExtInv at hmZ; obtain ⟨_, hmZcore⟩ := hmZ
  have hmZ1 : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext1 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ ms.mem mp ⋆ Eq mF)) m1 := by
    have h0 := sep_iff.mpr ⟨mZ, mDF, hu0, hd0, hmZcore, sep_iff.mpr ⟨mD, mF, hu1, hd1, hmsMem, rfl⟩⟩
    fperm h0
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack hmZ1
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ Eq mF
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv rt w0.regs w0.live ⋆
     (lkRtMetaMem rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m1)
  have hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  let Hsub := lkHeapReachPart H (rcSupp (bagAdd d1.bag R))
  have hSub := lkHeapReachPart_strictSub (H_real := H) (roots := rcSupp (bagAdd d1.bag R)) hInv1.2
  have hwf0 : LkMapHeapRcWfLe 0 w0.live (lkExprSubHeap Hsub) H w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hInv1.1.1 hInv1.1.2.1 hpayWf hInv1.1.2.2.1, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
       hInv1.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩⟩
  have hEntInH : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ s ∈ d1.slots, s.st = 1#32 ∧ ent = ⟨s.key, s.val, s.kh, s.st⟩ ∧
        ∃ kE', LiveExprIn Hsub s.key kE' := by
    intro ent hmE hsE
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmE
    have h01 := (hMap1.2 hne1).2.2.2.2.2.2.2.2.2.1 s hs
    have hs1 : s.st = 1#32 := h01.resolve_left hsE
    obtain ⟨⟨kE', hk'⟩, _⟩ := (hMap1.2 hne1).2.2.2.2.2.2.2.2.2.2 s hs hs1
    have hkR' : HeapReach H (rcSupp (bagAdd d1.bag R)) s.key := TwoZoneReach.root (by
      have h1 := (fb_bagOfMapSlots_pos hs hs1).1
      unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)
    exact ⟨s, hs, hs1, rfl, kE', liveExprIn_of_strictSub hSub hkR' hk'⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) p ke then Classical.choose h else .bvar 0
  have mkZ : ∀ regs' m', (MultiHeapInv rt regs' w0.live ⋆ Eq mR) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
       lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
       lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ F) m' := by
    intro regs' m' hm'
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0 := { w0 with regs := regs' }
    have hcore' := lkZoneCore_pack w'
      (F := LkPersistMem LkPersistMap.empty ⋆
        lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
        lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Eq mF)
      (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; fperm h1)
    obtain ⟨mC', mR', hu', hd', hmC', hmR'⟩ := sep_iff.mp (by fperm hcore' :
      ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext1 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
       (lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
        lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Eq mF)) m')
    have hR2 : (lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
        lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ F) mR' := by
      have h0 : ((lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
          lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap) ⋆ F) mR' :=
        sep_mono_r (fun mx (heq : mF = mx) => heq ▸ hmF) (by fperm hmR' :
          ((lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
            lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap) ⋆ Eq mF) mR')
      fperm h0
    have hFin : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆
        (lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
         lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ F)) m' :=
      sep_iff.mpr ⟨mC', mR', hu', hd', ⟨fun _ => Or.inr rfl, hmC'⟩, hR2⟩
    fperm hFin
  have hkR1 : HeapReach H (rcSupp (bagAdd d1.bag R)) k :=
    heapReach_mono_roots (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hkR
  have hvR1 : HeapReach H (rcSupp (bagAdd d1.bag R)) v :=
    heapReach_mono_roots (fun q hq => by unfold rcSupp at hq ⊢; unfold bagAdd; omega) hvR
  have hmsCapLt : ms.cap.toNat < 2 ^ 59 := (hmsW.2.2.2 hne1).2.1
  have hmsLen : ms.es.length = ms.cap.toNat := (hmsW.2.2.2 hne1).1
  obtain ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, hslen, hlenLe, hcntLe, h01, hlive⟩ :=
    hMap1.2 hne1
  have hRaw1 : lkDecodeModel.rawLive (H, ext1) d1.es (d1.cap.toNat * 24)
      (Slab.allocCap (d1.cap.toNat * 24)) := by
    unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hne1, htok] at hmD; exact hmD.2.2.1
  refine ⟨0, lkExprSubHeap Hsub, H, keyOf, kE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0, hcap1, hne1,
    hmsLen, hmsCapLt, sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub hkR1 hk),
    fun ent hmE hsE _ => by
      obtain ⟨s, _, _, rfl, kE', hk'⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) s.key ke :=
        ⟨kE', lkExprSubHeap_liveExpr hk'⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex,
    fun regs' m' _ hm' => ?_, fun dst hdst regs' m2 hst0 _ hm2 => ?_,
    fun dst hdst regs' m2 hstNe hkh heqv _ hm2 => ?_⟩
  · -- OOM branch
    have hZ' := mkZ regs' m' hm'
    have hmD' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ d1.mem (H, ext1) mp ⋆ F) m' := by
      have h1 := sep_mono (P := lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
          lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap)
        (P' := d1.mem (H, ext1) mp) (fun mx hmx => by
          unfold LkDecodeExprMapData.mem; simp only [hne1, ↓reduceIte, htok]
          unfold lkExprMapHdrMem lkExprMapBufFoot at hmx
          dsimp only [ms, lkDecodeMapToSfMap] at hmx
          simp only [hne1, ↓reduceIte, htok, Option.getD] at hmx
          rw [← fb_mapSlots_to_entriesMem] at hmx
          exact ⟨hslen, by omega, hRaw1, by
            unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hmx⟩)
        (by fperm hZ')
      fperm h1
    exact hQ 2#32 H ext1 d1 m' (LkHeapLeOn.refl _ H) hExt1 hExtNew1 hSpl1 hMap1 hInv1 hmD'
      fun s hs hst => Or.inl (hProv1 s hs hst)
  · -- Empty-slot insert branch
    have hZ2 := mkZ regs' m2 hm2
    refine v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH hk) (Or.inr (Or.inr hkR1))
      (by fperm hZ2) fun m3 hle1 hInv2 hm3 => ?_
    refine ⟨LkTwoZoneExtInv rt (H.incAtN k 1) LkPersistMap.empty ext1 ⋆ F,
      by fperm hm3, ?_⟩
    have hv2 : LiveExprIn (H.incAtN k 1) v vE := liveExprIn_mono hle1 hv
    have hvR2 : HeapReach (H.incAtN k 1) (rcSupp (rcAdd1 (bagAdd d1.bag R) k)) v :=
      heapReach_mono_roots (fun q hq => by unfold rcSupp at hq ⊢; unfold rcAdd1; split <;> omega)
        (fb_heapReach_mono_le hle1 hvR1)
    refine v2HeapInv_inc hInv2 (liveExprIn_liveObjAtH hv2) (Or.inr (Or.inr hvR2))
      (by fperm hm3) fun m4 hle2 hInv3 hm4 => ?_
    let H2 := (H.incAtN k 1).incAtN v 1
    have hle12 : H ⊆_heap H2 := hle1.trans hle2
    refine ⟨LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ F, by fperm hm4, fun m5 hm5 => ?_⟩
    have hdstSl : dst < d1.slots.length := by simpa [ms, lkDecodeMapToSfMap] using hdst
    have hst0Sl : (d1.slots[dst]'hdstSl).st = 0#32 := by
      simpa [ms, lkDecodeMapToSfMap, List.getElem_map] using hst0
    let slNew := d1.slots.set dst ⟨k, v, lkDataHash kE.data, 1#32⟩
    let d2 : LkDecodeExprMapData := { d1 with len := d1.len + 1#64, slots := slNew }
    have hlen1 : (d1.len + 1#64).toNat = d1.len.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h01New : ∀ s ∈ slNew, s.st = 0#32 ∨ s.st = 1#32 := fun s hs => by
      rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp [slNew]
      · simp only [slNew, List.getElem_set_ne (Ne.symm hjd)]
        exact h01 _ (List.getElem_mem _)
    have hCntNew : sfExprMapCountUsed slNew ≤ (d1.len + 1#64).toNat := by
      rw [← fb_countUsed_map_slots slNew h01New, hlen1]
      have hSetMap : slNew.map (fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) =
          ms.es.set dst ⟨k, v, lkDataHash kE.data, 1#32⟩ := by
        simp [slNew, ms, lkDecodeMapToSfMap, List.map_set]
      rw [hSetMap]
      exact Nat.le_trans (mapCountUsed_set_empty ms.es dst hdst _ hst0)
        (Nat.succ_le_succ (by
          dsimp only [ms,
            lkDecodeMapToSfMap]; rw [fb_countUsed_map_slots d1.slots h01]; exact hcntLe))
    have hMap2 : sfSafeExprMapInv (H2, ext1) d2 := ⟨fun h => absurd h hne1, fun _ =>
      ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, by simp [d2, slNew, hslen],
       by dsimp only [d2]; rw [hlen1]; omega, hCntNew, h01New,
       fun s hs hst => by
         rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
         have hj1 : j < d1.slots.length := by simpa [d2, slNew] using hj
         by_cases hjd : j = dst
         · subst hjd; simp only [d2, slNew, List.getElem_set_self]
           exact ⟨⟨kE, liveExprIn_mono hle12 hk⟩, ⟨vE, liveExprIn_mono hle12 hv⟩⟩
         · simp only [d2, slNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
           have ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hlive _ (List.getElem_mem hj1) hst
           exact ⟨⟨ek, liveExprIn_mono hle12 hek⟩, ⟨ev, liveExprIn_mono hle12 hev⟩⟩⟩⟩
    have hBag2 : bagAdd d2.bag R = rcAdd1 (rcAdd1 (bagAdd d1.bag R) k) v := by
      funext q; dsimp only [d2, LkDecodeExprMapData.bag]
      rw [fb_bag_set_empty hdstSl hst0Sl]; unfold bagAdd rcAdd1; dsimp only
      split <;> split <;> omega
    have hmD2 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ d2.mem (H2, ext1) mp ⋆ F) m5 := by
      have hSetMap : ms.es.set dst ⟨k, v, lkDataHash kE.data, 1#32⟩ =
          slNew.map (fun s => ⟨s.key, s.val, s.kh, s.st⟩) := by
        simp [slNew, ms, lkDecodeMapToSfMap, List.map_set]
      have h1 := sep_mono (P := lkExprMapHdrMem mp ms.entries ms.cap (ms.len + 1#64) ⋆
          lkExprMapBufFoot ms.entries ms.cap (ms.es.set dst ⟨k, v, lkDataHash kE.data, 1#32⟩)
            ms.allocCap)
        (P' := d2.mem (H2, ext1) mp) (fun mx hmx => by
          unfold LkDecodeExprMapData.mem; dsimp only [d2]; simp only [hne1, ↓reduceIte, htok]
          rw [hSetMap] at hmx
          unfold lkExprMapHdrMem lkExprMapBufFoot at hmx
          dsimp only [ms, lkDecodeMapToSfMap] at hmx
          simp only [hne1, ↓reduceIte, htok, Option.getD] at hmx
          rw [← fb_mapSlots_to_entriesMem] at hmx
          exact ⟨by simp [slNew, hslen], by omega, hRaw1, by
            unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hmx⟩)
        (by fperm hm5)
      fperm h1
    exact hQ 1#32 H2 ext1 d2 m5 hle12.to_on hExt1 hExtNew1 hSpl1 hMap2 (hBag2.symm ▸ hInv3) hmD2
      fun s hs hst => by
        rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
        have hj1 : j < d1.slots.length := by simpa [d2, slNew] using hj
        by_cases hjd : j = dst
        · subst hjd; simp only [d2, slNew, List.getElem_set_self]
          exact Or.inr ⟨trivial, kE, liveExprIn_mono hle12 hk, v2Obs_eqv_refl kE⟩
        · simp only [d2, slNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
          exact Or.inl (hProv1 _ (List.getElem_mem hj1) hst)
  · -- Overwrite branch
    have hZ2 := mkZ regs' m2 hm2
    refine v2HeapInv_inc hInv1 (liveExprIn_liveObjAtH hv) (Or.inr (Or.inr hvR1))
      (by fperm hZ2) fun m3 hle1 hInv2 hm3 => ?_
    let H1 := H.incAtN v 1
    refine ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆ F, by fperm hm3, fun m4 hm4 => ?_⟩
    have hdstSl : dst < d1.slots.length := by simpa [ms, lkDecodeMapToSfMap] using hdst
    have hst1Sl : (d1.slots[dst]'hdstSl).st = 1#32 := by
      have hne0 : (d1.slots[dst]'hdstSl).st ≠ 0#32 := by
        simpa [ms, lkDecodeMapToSfMap, List.getElem_map] using hstNe
      exact (h01 _ (List.getElem_mem hdstSl)).resolve_left hne0
    let entSl := d1.slots[dst]'hdstSl
    let slNew := d1.slots.set dst { entSl with val := v }
    let d2 : LkDecodeExprMapData := { d1 with slots := slNew }
    have hEntKeyLive1 : LiveExprIn H1 entSl.key (keyOf entSl.key) := by
      have hEqEnt : (ms.es[dst]'hdst).key = entSl.key := by
        simp [entSl, ms, lkDecodeMapToSfMap, List.getElem_map]
      have hmemEnt : ms.es[dst]'hdst ∈ ms.es := List.getElem_mem hdst
      obtain ⟨s, hs, hs1, hEqS, kE', hkSub⟩ := hEntInH (ms.es[dst]'hdst) hmemEnt hstNe
      have hks : s.key = entSl.key := by rw [← hEqEnt, hEqS]
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap Hsub) entSl.key ke :=
        ⟨kE', hks ▸ lkExprSubHeap_liveExpr hkSub⟩
      have hkey : LiveExprIn (lkExprSubHeap Hsub) entSl.key (keyOf entSl.key) := by
        dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact liveExprIn_mono hle1
        (liveExprIn_mono (lkHeapStrictSub_le hSub) (lkExprSubHeap_liveExpr_rev hkey))
    have h01Upd : ∀ s ∈ slNew, s.st = 0#32 ∨ s.st = 1#32 := fun s hs => by
      rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
      have hj1 : j < d1.slots.length := by simpa [slNew] using hj
      by_cases hjd : j = dst
      · subst hjd; right; simp only [slNew, List.getElem_set_self]; exact hst1Sl
      · simp only [slNew, List.getElem_set_ne (Ne.symm hjd)]
        exact h01 _ (List.getElem_mem hj1)
    have hCntNew : sfExprMapCountUsed slNew ≤ d1.len.toNat := by
      rw [← fb_countUsed_map_slots slNew h01Upd]
      have hSetMap : slNew.map (fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) =
          ms.es.set dst { ms.es[dst]'hdst with val := v } := by
        simp [slNew, entSl, ms, lkDecodeMapToSfMap, List.map_set, List.getElem_map]
      rw [hSetMap, mapCountUsed_set_used]
      dsimp only [ms, lkDecodeMapToSfMap]; rw [fb_countUsed_map_slots d1.slots h01]; exact hcntLe
    have hMap2_H1 : sfSafeExprMapInv (H1, ext1) d2 := ⟨fun h => absurd h hne1, fun _ =>
      ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, by simp [d2, slNew, hslen], hlenLe, hCntNew,
       h01Upd, fun s hs hst => by
         rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
         have hj1 : j < d1.slots.length := by simpa [d2, slNew] using hj
         by_cases hjd : j = dst
         · subst hjd; simp only [d2, slNew, List.getElem_set_self]
           exact ⟨⟨keyOf entSl.key, hEntKeyLive1⟩, ⟨vE, liveExprIn_mono hle1 hv⟩⟩
         · simp only [d2, slNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
           have ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hlive _ (List.getElem_mem hj1) hst
           exact ⟨⟨ek, liveExprIn_mono hle1 hek⟩, ⟨ev, liveExprIn_mono hle1 hev⟩⟩⟩⟩
    have hBag2 : rcAdd1 (bagAdd d1.bag R) v = rcAdd1 (bagAdd d2.bag R) (ms.es[dst]'hdst).val := by
      have hvEq : (ms.es[dst]'hdst).val = entSl.val := by
        simp [entSl, ms, lkDecodeMapToSfMap, List.getElem_map]
      rw [hvEq]; funext q
      have hq := congrFun (fb_bag_set_overwrite hdstSl hst1Sl v) q
      change rcAdd1 (bagAdd (bagOfExprMapSlots d1.slots) R) v q =
        rcAdd1 (bagAdd (bagOfExprMapSlots slNew) R) entSl.val q
      dsimp only [slNew, entSl]
      by_cases hqv : q = v <;> by_cases hqe : q = (d1.slots[dst]'hdstSl).val <;>
        simp only [bagAdd, rcAdd1, hqv, hqe, ↓reduceIte] at hq ⊢ <;> omega
    have hmD2_H1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
        (d2.mem (H1, ext1) mp ⋆ F)) m4 := by
      have hSetMap : ms.es.set dst { ms.es[dst]'hdst with val := v } =
          slNew.map (fun s => ⟨s.key, s.val, s.kh, s.st⟩) := by
        simp [slNew, entSl, ms, lkDecodeMapToSfMap, List.map_set, List.getElem_map]
      have h1 := sep_mono (P := lkExprMapHdrMem mp ms.entries ms.cap ms.len ⋆
          lkExprMapBufFoot ms.entries ms.cap (ms.es.set dst { ms.es[dst]'hdst with val := v })
            ms.allocCap)
        (P' := d2.mem (H1, ext1) mp) (fun mx hmx => by
          unfold LkDecodeExprMapData.mem; dsimp only [d2]; simp only [hne1, ↓reduceIte, htok]
          rw [hSetMap] at hmx
          unfold lkExprMapHdrMem lkExprMapBufFoot at hmx
          dsimp only [ms, lkDecodeMapToSfMap] at hmx
          simp only [hne1, ↓reduceIte, htok, Option.getD] at hmx
          rw [← fb_mapSlots_to_entriesMem] at hmx
          exact ⟨by simp [slNew, hslen], by omega, hRaw1, by
            unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hmx⟩)
        (by fperm hm4)
      fperm h1
    have hFr2 : LkExtFramed ext1 (d2.mem (H1, ext1) mp ⋆ F) :=
      fb_extFramed_of_split hMap2_H1 hSpl1
    refine v2HeapInv_dec hFr2 (hBag2 ▸ hInv2) hmD2_H1 fun _ H2 m5 hle2 _ hInv3 hm5 => ?_
    have hle02 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd d2.bag R))) H H2 := by
      have hR12 : ∀ q, HeapReach H (rcSupp (bagAdd d2.bag R)) q →
          HeapReach H1 (rcSupp (bagAdd d2.bag R)) q := fun q hq =>
        fb_heapReach_mono_le hle1 hq
      exact hle1.to_on.trans (hle2.anti hR12)
    have hMap2_H2 : sfSafeExprMapInv (H2, ext1) d2 := ⟨fun h => absurd h hne1, fun _ =>
      ⟨hcapPos, hpow, hcapLt, hleAc, hfitAc, htok, by simp [d2, slNew, hslen], hlenLe, hCntNew,
       (hMap2_H1.2 hne1).2.2.2.2.2.2.2.2.2.1,
       fun s hs hst => by
         have ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := (hMap2_H1.2 hne1).2.2.2.2.2.2.2.2.2.2 s hs hst
         have ⟨hkP, hvP⟩ := fb_bagOfMapSlots_pos hs hst
         exact ⟨⟨ek, liveExprIn_mono_on hle2 (heapClosed_reach _ _)
             (TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)) hek⟩,
           ⟨ev, liveExprIn_mono_on hle2 (heapClosed_reach _ _)
             (TwoZoneReach.root (by unfold rcSupp bagAdd LkDecodeExprMapData.bag; omega)) hev⟩⟩⟩⟩
    have hm5' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ d2.mem (H2, ext1) mp ⋆ F) m5 := by
      have h1 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext1 ⋆ (d2.mem (H2, ext1) mp ⋆ F)) m5 :=
        sep_mono_r (fun _ hx => sep_mono (fun _ hd' => by
          unfold LkDecodeExprMapData.mem at hd' ⊢; dsimp only [d2] at hd' ⊢
          simp only [hne1, ↓reduceIte, htok] at hd' ⊢; exact hd') hx) hm5
      fperm h1
    exact hQ 0#32 H2 ext1 d2 m5 hle02 hExt1 hExtNew1 hSpl1 hMap2_H2 hInv3 hm5' fun s hs hst => by
      rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
      have hj1 : j < d1.slots.length := by simpa [d2, slNew] using hj
      by_cases hjd : j = dst
      · have hKeyR2 : HeapReach H1 (rcSupp (bagAdd d2.bag R)) entSl.key := TwoZoneReach.root (by
          have hmemS : { entSl with val := v } ∈ slNew := by
            have := List.getElem_mem (l := slNew) (n := dst) (by simp [slNew, hdstSl])
            simpa [slNew] using this
          have h1 := (fb_bagOfMapSlots_pos hmemS hst1Sl).1
          change 0 < bagAdd (bagOfExprMapSlots slNew) R entSl.key
          unfold bagAdd; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
        have hEqKey : (ms.es[dst]'hdst).key = entSl.key := by
          simp [entSl, ms, lkDecodeMapToSfMap, List.getElem_map]
        subst hjd; simp only [d2, slNew, List.getElem_set_self]
        exact Or.inr ⟨trivial, keyOf entSl.key,
          liveExprIn_mono_on hle2 (heapClosed_reach _ _) hKeyR2 hEntKeyLive1, hEqKey ▸ heqv⟩
      · simp only [d2, slNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact Or.inl (hProv1 _ (List.getElem_mem hj1) hst)

public section

/-- Discharge `lkExprMapInsertRcLeSpec lkDecExtCoreSpec` directly from `v2HeapInv H (bagAdd d.bag
R)` + `sfSafeExprMapInv`, returning `(ins, H', ext', d', m')` with exact slot provenance! -/
theorem v2Obs_fb_mapInsert_v2 {rt pool mp k v : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {R : Bag} {d : LkDecodeExprMapData} {kE vE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hInv : v2HeapInv H (bagAdd d.bag R)) (hMap : sfSafeExprMapInv (H, ext) d)
    (hSplit : ∀ q c, ext q = some c → (d.es ≠ 0#64 ∧ q = d.es) ∨ (∀ mF, F mF → q ∈ mF))
    (hk : LiveExprIn H k kE) (hv : LiveExprIn H v vE)
    (hkR : HeapReach H (rcSupp R) k) (hvR : HeapReach H (rcSupp R) v)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m)
    (hQ : ∀ (ins : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap) (d' : LkDecodeExprMapData)
        (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd d'.bag R))) H H' →
      (∀ q c, ext q = some c → q ≠ d.es → ext' q = some c) →
      (∀ q c, ext' q = some c →
        (d'.es ≠ 0#64 ∧ q = d'.es ∧ d'.tokEs = some c) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      (∀ q c, ext' q = some c → (d'.es ≠ 0#64 ∧ q = d'.es) ∨ (∀ mF, F mF → q ∈ mF)) →
      sfSafeExprMapInv (H', ext') d' →
      v2HeapInv H' (bagAdd d'.bag R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ d'.mem (H', ext') mp ⋆ F) m' →
      (∀ s ∈ d'.slots, s.st = 1#32 →
        (∃ s0 ∈ d.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) ∨
        (s.val = v ∧ ∃ kE', LiveExprIn H' s.key kE' ∧ kE'.eqv kE = true)) →
      Q (ins, ()) m') :
    lkExprMapInsertRcLeSpec lkDecExtCoreSpec (rt, pool, mp, k, v, ()) m Q
      (fun _ _ _ _ => False) := by
  have hAfter : ∀ (ext1 : AllocMap) (d1 : LkDecodeExprMapData) (m1 : Mem 64),
      d1.es ≠ 0#64 → d1.cap ≠ 0#64 → d1.len.toNat < d1.cap.toNat →
      d1.bag = d.bag →
      (∀ q c, ext q = some c → q ≠ d.es → ext1 q = some c) →
      (∀ q c, ext1 q = some c →
        (d1.es ≠ 0#64 ∧ q = d1.es ∧ d1.tokEs = some c) ∨
        ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c)) →
      (∀ q c, ext1 q = some c → (d1.es ≠ 0#64 ∧ q = d1.es) ∨ (∀ mF, F mF → q ∈ mF)) →
      sfSafeExprMapInv (H, ext1) d1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ d1.mem (H, ext1) mp ⋆ F) m1 →
      (∀ s ∈ d1.slots, s.st = 1#32 →
        ∃ s0 ∈ d.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val) →
      lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec rt pool mp k v m1 Q :=
    fun _ _ _ => fb_mapInsert_after hInv hk hv hkR hvR hQ
  -- Outer `lkExprMapInsertRcLeSpec` dispatch (rehash vs direct)
  obtain ⟨mZ, mDF, hu0, hd0, hmZ, hmDF⟩ := sep_iff.mp (by fperm hm :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) mp ⋆ F)) m)
  obtain ⟨mD, mF, hu1, hd1, hmD, hmF⟩ := sep_iff.mp hmDF
  obtain ⟨hmsW, hms01, _, hmsMem, _⟩ := sfSafeExprMapInv_to_sfMapState hMap hmD
  let ms := lkDecodeMapToSfMap d
  have hmHdr : (lkExprMapHdrMem mp d.es d.cap d.len ⋆
      (lkExprMapBufFoot d.es d.cap ms.es ms.allocCap ⋆
       LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F)) m := by
    have h0 := sep_iff.mpr ⟨mZ, mDF, hu0, hd0, hmZ, sep_iff.mpr ⟨mD, mF, hu1, hd1, hmsMem, hmF⟩⟩
    unfold SfMapState.mem at h0; dsimp only [ms, lkDecodeMapToSfMap] at h0; fperm h0
  have doRehash : ∀ (newCap : BitVec 64),
      lkCps lkExprMapRehashRcSpec (rt, mp, newCap, ()) (fun (ok, ()) m1 =>
        if ok = 0#64 then Q (2#32, ()) m1
        else lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec rt pool mp k v m1 Q) m := fun newCap =>
          by
    unfold LkTwoZoneExtInv at hmZ; obtain ⟨_, hmZcore⟩ := hmZ
    have hmZ1 : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ ms.mem mp ⋆ Eq mF)) m := by
      have h0 := sep_iff.mpr ⟨mZ, mDF, hu0, hd0, hmZcore, sep_iff.mpr ⟨mD, mF, hu1, hd1, hmsMem,
        rfl⟩⟩
      fperm h0
    obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack hmZ1
    let RReh : Mem 64 → Prop :=
      lkHeapObjsMem H w0.addrs ⋆ lkRtMetaMem rt w0.rm ⋆
      lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ Eq mF
    have hOldDisj : d.es ≠ 0#64 →
        d.es ∉ w0.addrs ∧ (0 < w0.rm.delCap → d.es ≠ w0.rm.delStack) ∧
        (∀ q o lc, H q = some o → o.pay.mpzBuf? = some (d.es, lc) → False) ∧
        ext d.es = some ms.allocCap := fun hne => by
      obtain ⟨_, _, _, _, _, htok, _, _, _, _, _⟩ := hMap.2 hne
      have hExtE : ext d.es = some ms.allocCap := by
        unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hne, htok] at hmD
        simpa [ms, lkDecodeMapToSfMap, htok] using hmD.2.2.1.1
      have hreg : (region d.es ms.allocCap ⋆ w0.mem ⋆
          (lkExprMapHdrMem mp d.es d.cap d.len ⋆ LkPersistMem LkPersistMap.empty ⋆ Eq mF)) m := by
        have h1 := sep_mono (P' := region d.es ms.allocCap)
          (fun _ hx => fb_mapBufFoot_to_region hne (hmsW.2.2.2 hne).1
            (hmsW.2.2.2 hne).2.2.2.1 (hmsW.2.2.2 hne).2.2.2.2.1 hx)
          (by unfold SfMapState.mem at hmW0; dsimp only [ms, lkDecodeMapToSfMap] at hmW0
              fperm hmW0 :
            (lkExprMapBufFoot d.es d.cap ms.es ms.allocCap ⋆
              (w0.mem ⋆ lkExprMapHdrMem mp d.es d.cap d.len ⋆
               LkPersistMem LkPersistMap.empty ⋆ Eq mF)) m)
        fperm h1
      obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hmsW.2.2.2 hne).2.2.2.2.2 hreg
      exact ⟨h1, h2, fun q o lc hq hm' => h3 q o lc (Or.inl hq) hm', hExtE⟩
    refine ⟨w0.regs, w0.live, d.es, d.cap, d.len, ms.es, ms.allocCap, RReh,
      fun hne => let x := hmsW.2.2.2 hne
        ⟨hms01, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ (hOldDisj hne).2.2.2⟩,
      by dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0
         dsimp only [ms, lkDecodeMapToSfMap, RReh] at hmW0 ⊢; fperm hmW0,
      fun ok m1 hbr => ?_⟩
    rcases hbr with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, hpow0, hncMax, hlenLt, regs1, ne, newEs, newAllocCap, _, hne0, _, hnone,
         hfit, hle64, hnelen, hcntEq, hstNew, hmemNew, hrcNew, hacNew, hm1⟩
    · simp only [↓reduceIte]
      have hcore' := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem mp ⋆ Eq mF)
        (by dsimp only [LkZoneCoreData.mem, RReh] at hm1 ⊢; unfold SfMapState.mem
            dsimp only [ms, lkDecodeMapToSfMap] at hm1 ⊢; fperm hm1)
      obtain ⟨mC', mR', hu', hd', hmC', hmR'⟩ := sep_iff.mp (by fperm hcore' :
        ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
         (ms.mem mp ⋆ Eq mF)) m1)
      obtain ⟨mD', mF', hu2', hd2', hmD', hmF'⟩ := sep_iff.mp hmR'
      subst hmF'
      have hmD1 : d.mem (H, ext) mp mD' := by
        unfold LkDecodeExprMapData.mem at hmD ⊢
        unfold SfMapState.mem lkExprMapHdrMem lkExprMapBufFoot at hmD'
        dsimp only [ms, lkDecodeMapToSfMap] at hmD'
        by_cases hes : d.es = 0#64
        · simp only [hes, ↓reduceIte] at hmD hmD' ⊢; rw [sep_emp] at hmD'
          exact ⟨hmD.1, hmD.2.1, hmD'⟩
        · simp only [hes, ↓reduceIte] at hmD hmD' ⊢
          obtain ⟨_, _, _, _, _, htok, _⟩ := hMap.2 hes
          rw [htok] at hmD hmD' ⊢; dsimp only [Option.getD] at hmD'
          rw [← fb_mapSlots_to_entriesMem] at hmD'
          exact ⟨hmD.1, hmD.2.1, hmD.2.2.1, by
            unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hmD'⟩
      have hmFin : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ d.mem (H, ext) mp ⋆ F) m1 := by
        have h0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (d.mem (H, ext) mp ⋆ F)) m1 :=
          sep_iff.mpr ⟨mC', mR', hu', hd', ⟨fun _ => Or.inr rfl, hmC'⟩,
            sep_iff.mpr ⟨mD', mF, hu2', hd2', hmD1, hmF⟩⟩
        fperm h0
      have hExtSelf : ∀ q c, ext q = some c →
          (d.es ≠ 0#64 ∧ q = d.es ∧ d.tokEs = some c) ∨
          ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := fun q c hq => by
        by_cases hqe : d.es ≠ 0#64 ∧ q = d.es
        · left; refine ⟨hqe.1, hqe.2, ?_⟩
          obtain ⟨_, _, _, _, _, htok, _⟩ := hMap.2 hqe.1
          have hExtE : ext d.es = some (Slab.allocCap (d.cap.toNat * 24)) := by
            unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hqe.1, htok] at hmD
            exact hmD.2.2.1.1
          rw [hqe.2, hExtE] at hq; injection hq with hc; rw [← hc, htok]
        · exact Or.inr ⟨fun hne hEq => hqe ⟨hne, hEq⟩, hq⟩
      exact hQ 2#32 H ext d m1 (LkHeapLeOn.refl _ H) (fun _ _ h _ =>
        h) hExtSelf hSplit hMap hInv hmFin
        fun s hs hst => Or.inl ⟨s, hs, hst, rfl, rfl⟩
    · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
      let ext1 : AllocMap :=
        if d.es = 0#64 then AllocMap.insert ext ne newAllocCap
        else (AllocMap.insert ext ne newAllocCap).erase d.es
      let newSlots : List LkExprMapSlot := newEs.map fun e => ⟨e.key, e.val, e.keyHash, e.state⟩
      let d1 : LkDecodeExprMapData :=
        { es := ne, cap := newCap, len := d.len, slots := newSlots, tokEs := some newAllocCap }
      have hneNeOld : ne ≠ d.es := fun heq => by
        by_cases h0 : d.es = 0#64
        · exact hne0 (heq.trans h0)
        · rw [heq, w0.extra d.es ms.allocCap (hOldDisj h0).2.2.2] at hnone; cases hnone
      have hExt1_ne : ext1 ne = some newAllocCap := by
        dsimp only [ext1]; split
        · exact AllocMap.insert_self ext ne newAllocCap
        · simp [AllocMap.erase, hneNeOld, AllocMap.insert]
      have hExt1_keep : ∀ q c, ext q = some c → q ≠ d.es → ext1 q = some c := fun q c hq hne' => by
        have hqne : q ≠ ne := fun heq => by
          subst heq; rw [w0.extra q c hq] at hnone; cases hnone
        dsimp only [ext1]; split
        · simp [AllocMap.insert, hqne, hq]
        · simp [AllocMap.erase, hne', AllocMap.insert, hqne, hq]
      have hExtNew1 : ∀ q c, ext1 q = some c →
          (d1.es ≠ 0#64 ∧ q = d1.es ∧ d1.tokEs = some c) ∨
          ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := fun q c hq => by
        by_cases hqn : q = ne
        · left; subst hqn; rw [hExt1_ne] at hq; injection hq with hc; subst hc
          exact ⟨hne0, rfl, rfl⟩
        · right; dsimp only [ext1] at hq
          by_cases h0 : d.es = 0#64
          · rw [ite_eq_left h0] at hq; simp [AllocMap.insert, hqn] at hq
            exact ⟨fun h => absurd h0 h, hq⟩
          · rw [ite_eq_right h0] at hq
            by_cases hqe : q = d.es
            · subst hqe; simp [AllocMap.erase] at hq
            · simp [AllocMap.erase, hqe, AllocMap.insert, hqn] at hq; exact ⟨fun _ => hqe, hq⟩
      have hSpl1 : ∀ q c, ext1 q = some c → (d1.es ≠ 0#64 ∧ q = d1.es) ∨ (∀ mF, F mF → q ∈ mF) := by
        intro q c hq
        by_cases hqn : q = ne
        · exact Or.inl ⟨hne0, hqn⟩
        · right; dsimp only [ext1] at hq
          by_cases h0 : d.es = 0#64
          · rw [ite_eq_left h0] at hq; simp [AllocMap.insert, hqn] at hq
            exact (hSplit q c hq).resolve_left (fun h => h.1 h0)
          · rw [ite_eq_right h0] at hq
            by_cases hqe : q = d.es
            · subst hqe; simp [AllocMap.erase] at hq
            · simp [AllocMap.erase, hqe, AllocMap.insert, hqn] at hq
              exact (hSplit q c hq).resolve_left (fun h => hqe h.2)
      have hProv1 : ∀ s ∈ d1.slots, s.st = 1#32 →
          ∃ s0 ∈ d.slots, s0.st = 1#32 ∧ s0.key = s.key ∧ s0.val = s.val := by
        intro s hs hst
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
        obtain ⟨hneOld, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
          ⟨e, he, hst, rfl, rfl, rfl⟩
        obtain ⟨s0, hs0m, hEq0⟩ := List.mem_map.mp he0
        have hk0' : s0.key = e.key := by rw [← hk0, ← hEq0]
        have hv0' : s0.val = e.val := by rw [← hv0, ← hEq0]
        have hst0' : s0.st = 1#32 := by rw [← hs0, ← hEq0]
        exact ⟨s0, hs0m, hst0', hk0', hv0'⟩
      have hncPos : 0 < newCap.toNat :=
        Nat.pos_of_ne_zero fun h => hnc0 (BitVec.eq_of_toNat_eq h)
      have hMap1 : sfSafeExprMapInv (H, ext1) d1 := ⟨fun h => absurd h hne0, fun _ =>
        ⟨hncPos, hpow0, by dsimp only [d1]; omega, by rw [← hacNew]; exact hfit,
         by rw [← hacNew]; exact hle64, by dsimp only [d1]; rw [hacNew],
         by simp [d1, newSlots, hnelen], Nat.le_of_lt hlenLt,
         by dsimp only [d1, newSlots]
            rw [← fb_countUsed_map_slots newSlots (fun s hs => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs; exact hstNew e he),
              fb_entries_to_slots_mem, hcntEq]
            by_cases h0 : d.es = 0#64
            · rw [ite_eq_left h0]; exact Nat.zero_le _
            · rw [ite_eq_right h0]; exact (hmsW.2.2.2 h0).2.2.1,
         fun s hs => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs; exact hstNew e he,
         fun s hs hst => by
           obtain ⟨s0, hs0m, hs01, hk0, hv0⟩ := hProv1 s hs hst
           have hneOld : d.es ≠ 0#64 := fun h0 => by rw [(hMap.1 h0).2.2.1] at hs0m; cases hs0m
           rw [← hk0, ← hv0]; exact (hMap.2 hneOld).2.2.2.2.2.2.2.2.2.2 s0 hs0m hs01⟩⟩
      have hBag1 : d1.bag = d.bag := by
        dsimp only [d1, LkDecodeExprMapData.bag]
        rw [← fb_bag_eq_sfMapSlotRc newSlots (fun s hs => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs; exact hstNew e he),
          fb_entries_to_slots_mem]
        funext q; rw [hrcNew q]
        by_cases h0 : d.es = 0#64
        · rw [ite_eq_left h0, (hMap.1 h0).2.2.1]; rfl
        · rw [ite_eq_right h0]
          have h01' := (hMap.2 h0).2.2.2.2.2.2.2.2.2.1
          exact congrFun (fb_bag_eq_sfMapSlotRc d.slots h01') q
      let w1 := lkZoneCore_swap_ext w0 regs1 d.es ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := lkExprMapHdrMem mp ne newCap d.len ⋆ lkExprMapBufFoot ne newCap newEs newAllocCap ⋆
          Eq mF) (by dsimp only [RReh] at hm1 ⊢; fperm hm1)
      have hcore1 := lkZoneCore_pack w1
        (F := LkPersistMem LkPersistMap.empty ⋆ lkExprMapHdrMem mp ne newCap d.len ⋆
          lkExprMapBufFoot ne newCap newEs newAllocCap ⋆ Eq mF)
        (by dsimp only [LkZoneCoreData.mem, w1, lkZoneCore_swap_ext, RReh] at hm1 ⊢; fperm hm1)
      obtain ⟨mC1, mR1, hu1', hd1', hmC1, hmR1⟩ := sep_iff.mp (by fperm hcore1 :
        ((LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext1 0 ⋆ LkPersistMem LkPersistMap.empty) ⋆
         ((lkExprMapHdrMem mp ne newCap d.len ⋆ lkExprMapBufFoot ne newCap newEs newAllocCap) ⋆
          Eq mF)) m1)
      have hmZ1Ext : LkTwoZoneExtInv rt H LkPersistMap.empty ext1 mC1 := ⟨fun _ => Or.inr rfl, hmC1⟩
      have ⟨hNe16, hNeFit⟩ := ce_ext_some_bounds hmZ1Ext hExt1_ne
      have hmR1F : ((lkExprMapHdrMem mp ne newCap d.len ⋆
          lkExprMapBufFoot ne newCap newEs newAllocCap) ⋆ F) mR1 :=
        sep_mono_r (fun mx (heq : mF = mx) => heq ▸ hmF) hmR1
      have hmR1' : (d1.mem (H, ext1) mp ⋆ F) mR1 :=
        sep_mono (P := lkExprMapHdrMem mp ne newCap d.len ⋆
            lkExprMapBufFoot ne newCap newEs newAllocCap)
          (P' := d1.mem (H, ext1) mp) (fun mx hmx => by
            unfold LkDecodeExprMapData.mem; dsimp only [d1]; simp only [hne0, ↓reduceIte]
            unfold lkExprMapHdrMem lkExprMapBufFoot at hmx
            simp only [hne0, ↓reduceIte] at hmx
            rw [← fb_entries_to_slots_mem newEs, ← fb_mapSlots_to_entriesMem] at hmx
            exact ⟨by simp [newSlots, hnelen], by omega,
              ⟨hExt1_ne, hne0, hfit, hNe16, hNeFit⟩,
              by unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack; fperm hmx⟩) hmR1F
      have hm1Full : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ d1.mem (H, ext1) mp ⋆ F) m1 :=
        by
        have h0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ (d1.mem (H, ext1) mp ⋆ F)) m1 :=
          sep_iff.mpr ⟨mC1, mR1, hu1', hd1', hmZ1Ext, hmR1'⟩
        fperm h0
      exact hAfter ext1 d1 m1 hne0 hnc0 hlenLt hBag1 hExt1_keep hExtNew1 hSpl1 hMap1 hm1Full hProv1
  refine ⟨d.es, d.cap, d.len, _, hmHdr, ?_⟩
  by_cases hcap0 : d.cap = 0#64
  · rw [ite_eq_left hcap0]; exact doRehash 16#64
  · rw [ite_eq_right hcap0]
    by_cases hgrow : d.cap.ult ((d.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgrow]; exact doRehash (d.cap <<< (1#64 : BitVec 64))
    · rw [ite_eq_right hgrow]
      have hne0 : d.es ≠ 0#64 := fun h => hcap0 (hMap.1 h).1
      obtain ⟨_, _, hcapLt, _, _, _, _, hlenLe, _, _, _⟩ := hMap.2 hne0
      have hLenLt : d.len.toNat < d.cap.toNat := by
        have hnot : ¬ d.cap.toNat < ((d.len + 1#64) * 2#64).toNat := by
          simpa [BitVec.ult] using hgrow
        have hl1 : (d.len + 1#64).toNat = d.len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hl2 : ((d.len + 1#64) * 2#64).toNat = (d.len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, hl1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hExtSelf : ∀ q c, ext q = some c →
          (d.es ≠ 0#64 ∧ q = d.es ∧ d.tokEs = some c) ∨
          ((d.es ≠ 0#64 → q ≠ d.es) ∧ ext q = some c) := fun q c hq => by
        by_cases hqe : d.es ≠ 0#64 ∧ q = d.es
        · left; refine ⟨hqe.1, hqe.2, ?_⟩
          obtain ⟨_, _, _, _, _, htok, _⟩ := hMap.2 hqe.1
          have hExtE : ext d.es = some (Slab.allocCap (d.cap.toNat * 24)) := by
            unfold LkDecodeExprMapData.mem at hmD; rw [ite_eq_right hqe.1, htok] at hmD
            exact hmD.2.2.1.1
          rw [hqe.2, hExtE] at hq; injection hq with hc; rw [← hc, htok]
        · exact Or.inr ⟨fun hne hEq => hqe ⟨hne, hEq⟩, hq⟩
      exact hAfter ext d m hne0 hcap0 hLenLt rfl (fun _ _ h _ => h) hExtSelf hSplit hMap hm
        fun s hs hst => ⟨s, hs, hst, rfl, rfl⟩

end

#assert_std3 v2Obs_fb_td_cachesOk_transfer
#assert_std3 v2Obs_fb_lift_ext
#assert_std3 v2Obs_fb_lift_lower_extra
#assert_std3 v2Obs_fb_lift_mpz_extra
#assert_std3 v2Obs_fb_lift_unfoldCore
#assert_std3 v2Obs_fb_lift_envIsQuotInit
#assert_std3 v2Obs_fb_mapFind_v2
#assert_std3 v2Obs_fb_mapInsert_v2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeWhnf
