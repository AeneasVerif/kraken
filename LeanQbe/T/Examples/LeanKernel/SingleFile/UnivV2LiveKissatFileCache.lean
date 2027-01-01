/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatHitDefEqBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Live Kissat Theorem File — Sound TC Cache & Invariant Layer
(`SingleFile/UnivV2LiveKissatFileCache`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option framecalc.check true`, `set_option autoImplicit false`, `XPost := False`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

Provides `KfTcInv` (refining `SfTcMemSafeInvAtMemReachEx` with
`KfCacheInv bud env oc lkenv H_real cs`) and sound, arbitrary-capacity cache operations:
1. `kf_inv_to_ms`, `kf_inv_fuel_le`, `kf_repack_sameCs_direct`, `kf_algLe_add1`.
2. `kf_eqv_eq_of_expectedTy`: syntactic equality on binder-free `kfExpectedTy` keys.
3. `kf_mapFind_infer_ok`, `kf_mapFind_whnfEmpty_ok`, `kf_mapInsert_infer_ok`.
4. `kf_psetContains_defEq_ok` (`.defEq`) plus shared slab helpers for `kf_psetInsert_defEq_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileCache

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (MultiHeapInv RegionEntry)
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
  Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap
  (LkExprMapEntryVal LkExprPairEntryVal lkExprMapHdrMem lkExprMapBufFoot
   lkExprPsetHdrMem lkExprPsetBufFoot)
open Env.Spec
open Env.QuotProofs (lkCps)
open Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.EngineWpFullCic (lkMDataDepth)
open UnivHeapDen hiding LkHeapDen
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpBase (trExprS_of_eqv)
open UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfMapState SfPsetState SfCacheSlot SfPsetSlot
   SfMapSemOk SfPsetSemOk)
open UnivTcCicEnvWpCacheBase (lkExpr_eqv_symm sfGetMap sfSetMap sfRestMapMem sfGetPset sfSetPset
  sfRestPsetMem sfTcCaches_map_focus sfTcCaches_map_unfocus sfTcCaches_pset_focus
  sfTcCaches_pset_unfocus sfTcCaches_bufLive_same_map mapBufFoot_to_region psetBufFoot_to_region
  mapCountUsed_set_empty mapCountUsed_set_used lkZoneCore_swap_ext)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase
  (rcUnit sfTcCachesMapRc sfMapSlotRc sfPsetSlotRc SfMapState01 SfPsetState01
   SfMapSlabWf SfPsetSlabWf sfCachesSlabRcWf_pin_mono
   sfTcCaches_mapRc_set sfTcCaches_mapRc_update_empty sfTcCaches_mapRc_update_overwrite)
open UnivTcCicUnifiedWpMapRc (lkExprMapRehashRcSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn
  LkRcInv LkHeapMpzWf)
open UnivTcWhnfDeepWpInstBase (allocMapUnion lkRcAcc_inc)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveFootprint_reach
  liveExprIn_liveObjAtH lkLiveObjAtH_mono_on)
open UnivTcTotalTermBase
  (SfTcMemSafeCfg MsStep msStep_refl SfMemSafeCachesWf SfMemSafePairOk
   sfMemSafeCachesWf_mono_on LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcTotalTermEnv (msLocRc AllocFramedIn)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe LkHeapMpzBoundLe)
open UnivMpzBoundLeBase
open UnivMpzBoundLeReach
open UnivMpzBoundLeMapRc (LkMapHeapRcWfLe lkExprMapFindRcLeSpec lkExprMapInsertRcLeSpec
  lkExprMapInsertAfterRcLeSpec lkExprPsetContainsRcLeSpec)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLePart1Cache
  (lkExprSubHeap lkExprSubHeap_sub lkExprSubHeap_liveExpr lkExprSubHeap_liveExpr_rev
   lkExprSubHeap_tcWf liveExprIn_of_strictSub)
open UnivV2LiveKissatHitDefEqBase
open UnivV2LiveKissatFileBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LiveKissatFileCache leaked arch imports: {arch.toList}"

/-! ## 1. `KfTcInv` Definition & Core Invariant/Repacking Lemmas -/

public section

/-- `SfTcMemSafeInvAtMemReachEx` refined with `KfCacheInv bud env oc lkenv H_real cs`. -/
@[expose] def KfTcInv (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (H : LkHeapMap) (R : BitVec 64 → Nat) (A : AllocMap) (F : Mem 64 → Prop)
    (d k : Nat) (m : Mem 64) : Prop :=
  ∃ (mF mExt mEnv : Mem 64) (H_real : LkHeapMap) (dyn : SfTcDyn) (cs : SfTcCaches)
    (R_pin R_ext : BitVec 64 → Nat) (A_ext : AllocMap)
    (ngPfx ngIdx : BitVec 64) (pfxNm : LkName) (lctxNodes : List (BitVec 64)),
    let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn cs R_pin ngPfx p + R_ext p
    let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
    let A_base : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
    KfCacheInv bud env oc lkenv H_real cs ∧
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

theorem kf_inv_to_ms {bud env oc lkenv cfg rawBase extInv H R A F d k m}
    (h : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m) :
    SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, _, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, rest⟩

theorem kf_inv_fuel_le {bud env oc lkenv cfg rawBase extInv H R A F d k1 k2 m}
    (hle : k1 ≤ k2) (h : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k1 m) :
    KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k2 m := by
  rcases h with ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, hfl, rest⟩
  exact ⟨mF, mE, mEnv, Hr, dy, cs, Rp, Re, Ae, np, ni, pn, nd, hC,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, Nat.le_trans hfl hle, rest⟩

end

/-! ## 2. Private Cache Bookkeeping & `KfCacheInv` Monotonicity Helpers -/

private theorem kfc_mapSlotRc_pos_of_mem {es : List LkExprMapEntryVal} {e : LkExprMapEntryVal}
    (hm : e ∈ es) (hst : e.state ≠ 0#32) :
    0 < sfMapSlotRc es e.key ∧ 0 < sfMapSlotRc es e.val := by
  induction es with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [sfMapSlotRc, rcUnit, ite_eq_left hst]; constructor <;> (simp; omega)
    · have ⟨h1, h2⟩ := ih htl
      simp only [sfMapSlotRc]; constructor <;> omega

private theorem kfc_mapRc_ge_slot (cs : SfTcCaches) (slot : SfCacheSlot) (q : BitVec 64) :
    sfMapSlotRc (sfGetMap cs slot).es q ≤ sfTcCachesMapRc cs q := by
  cases slot <;> simp only [sfGetMap, sfTcCachesMapRc] <;> omega

public section

theorem kfc_allocMapUnion_none_iff {A B : AllocMap} {p : BitVec 64} :
    allocMapUnion A B p = none ↔ A p = none ∧ B p = none := by
  unfold allocMapUnion; cases hA : A p <;> simp

theorem kfc_cacheInv_mono_on {bud env oc lkenv}
    {H1 H2 : LkHeapMap} {R_pin R_tot : BitVec 64 → Nat} {cs : SfTcCaches}
    (hMapSub : ∀ q, 0 < sfTcCachesMapRc cs q → 0 < R_tot q)
    (hPinSub : ∀ q, 0 < R_pin q → 0 < R_tot q)
    (hcsWf : SfMemSafeCachesWf H1 R_pin cs)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H2)
    (hC : KfCacheInv bud env oc lkenv H1 cs) :
    KfCacheInv bud env oc lkenv H2 cs := by
  have hcl : HeapClosed H1 (HeapReach H1 (rcSupp R_tot)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hMapMono : ∀ (slot : SfCacheSlot),
      (∀ ent ∈ (sfGetMap cs slot).es, ent.state ≠ 0#32 →
        ∃ kE vE, LiveExprIn H1 ent.key kE ∧ LiveExprIn H1 ent.val vE ∧
          kfExpectedTy kE = some vE) →
      ∀ ent ∈ (sfGetMap cs slot).es, ent.state ≠ 0#32 →
        ∃ kE vE, LiveExprIn H2 ent.key kE ∧ LiveExprIn H2 ent.val vE ∧
          kfExpectedTy kE = some vE := by
    intro slot h0 ent hm hs
    obtain ⟨kE, vE, hk, hv, hty⟩ := h0 ent hm hs
    have ⟨hkP, hvP⟩ := kfc_mapSlotRc_pos_of_mem hm hs
    have hkR : HeapReach H1 (rcSupp R_tot) ent.key :=
      TwoZoneReach.root (hMapSub _ (Nat.lt_of_lt_of_le hkP (kfc_mapRc_ge_slot cs slot ent.key)))
    have hvR : HeapReach H1 (rcSupp R_tot) ent.val :=
      TwoZoneReach.root (hMapSub _ (Nat.lt_of_lt_of_le hvP (kfc_mapRc_ge_slot cs slot ent.val)))
    exact ⟨kE, vE, liveExprIn_mono_on hle hcl hkR hk, liveExprIn_mono_on hle hcl hvR hv, hty⟩
  have hRDef : ∀ ent ∈ cs.pDefEq.es, ent.state ≠ 0#64 →
      HeapReach H1 (rcSupp R_pin) ent.a ∧ HeapReach H1 (rcSupp R_pin) ent.b := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR, _⟩; exact hR
  refine ⟨hMapMono .infer hC.1, hMapMono .inferOnly hC.2.1, hC.2.2.1, hC.2.2.2.1, ?_⟩
  intro ent hm hs
  obtain ⟨aE, bE, a', b', T, ha, hb, hta, htb, hdef⟩ := hC.2.2.2.2 ent hm hs
  have ⟨hra, hrb⟩ := hRDef ent hm hs
  exact ⟨aE, bE, a', b', T,
    liveExprIn_mono_on hle hcl (heapReach_mono_root hPinSub _ hra) ha,
    liveExprIn_mono_on hle hcl (heapReach_mono_root hPinSub _ hrb) hb,
    hta, htb, hdef⟩

theorem kfc_allocMapUnion_swap_cs {rawBase A_ext bl1 bl2 A : AllocMap}
    {oldP newP : BitVec 64} {newCap : Nat}
    (hRC : ∀ p, rawBase p = none ∨ bl1 p = none)
    (hEC : ∀ p, A_ext p = none ∨ bl1 p = none)
    (hBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext bl1) p = none ∨ A p = none)
    (hNotInU : allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext bl1)) A newP = none)
    (hOldBl : oldP ≠ 0#64 → ∃ c, bl1 oldP = some c)
    (hBl : bl2 = if oldP = 0#64 then bl1.insert newP newCap
      else (bl1.insert newP newCap).erase oldP) :
    (∀ p, rawBase p = none ∨ bl2 p = none) ∧
    (∀ p, A_ext p = none ∨ bl2 p = none) ∧
    (∀ p, allocMapUnion rawBase (allocMapUnion A_ext bl2) p = none ∨ A p = none) ∧
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext bl2)) A =
      if oldP = 0#64 then
        (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext bl1)) A).insert newP newCap
      else ((allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext bl1)) A).insert newP
        newCap).erase oldP := by
  have hU0 := hNotInU
  rw [kfc_allocMapUnion_none_iff, kfc_allocMapUnion_none_iff,
    kfc_allocMapUnion_none_iff] at hU0
  obtain ⟨⟨hRN, hEN, hBN⟩, hAN⟩ := hU0
  have hBlAt : ∀ p, bl2 p = none ∨ (p = newP ∧ bl2 p = some newCap) ∨
      (p ≠ newP ∧ bl2 p = bl1 p) := by
    intro p; rw [hBl]
    by_cases h0 : oldP = 0#64
    · rw [ite_eq_left h0]
      by_cases hpn : p = newP
      · subst hpn; exact Or.inr (Or.inl ⟨rfl, AllocMap.insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨hpn, AllocMap.insert_ne _ hpn _⟩)
    · rw [ite_eq_right h0]
      by_cases hpo : p = oldP
      · subst hpo; exact Or.inl (AllocMap.erase_self _ _)
      · rw [AllocMap.erase_ne _ hpo]
        by_cases hpn : p = newP
        · subst hpn; exact Or.inr (Or.inl ⟨rfl, AllocMap.insert_self _ _ _⟩)
        · exact Or.inr (Or.inr ⟨hpn, AllocMap.insert_ne _ hpn _⟩)
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, ?_⟩
  · rcases hBlAt p with h | ⟨rfl, _⟩ | ⟨_, he⟩
    · exact Or.inr h
    · exact Or.inl hRN
    · rw [he]; exact hRC p
  · rcases hBlAt p with h | ⟨rfl, _⟩ | ⟨_, he⟩
    · exact Or.inr h
    · exact Or.inl hEN
    · rw [he]; exact hEC p
  · rcases hBlAt p with h | ⟨rfl, _⟩ | ⟨_, he⟩
    · by_cases hA : A p = none
      · exact Or.inr hA
      · left; rcases hBA p with h1 | h2
        · rw [kfc_allocMapUnion_none_iff, kfc_allocMapUnion_none_iff] at h1 ⊢
          exact ⟨h1.1, h1.2.1, h⟩
        · exact absurd h2 hA
    · exact Or.inr hAN
    · rcases hBA p with h1 | h2
      · left; rw [kfc_allocMapUnion_none_iff, kfc_allocMapUnion_none_iff] at h1 ⊢
        exact ⟨h1.1, h1.2.1, he ▸ h1.2.2⟩
      · exact Or.inr h2
  · funext p
    by_cases h0 : oldP = 0#64
    · rw [ite_eq_left h0, hBl, ite_eq_left h0]
      by_cases hpn : p = newP
      · subst hpn; simp [allocMapUnion, hRN, hEN, AllocMap.insert_self]
      · simp [allocMapUnion, AllocMap.insert_ne _ hpn]
    · rw [ite_eq_right h0, hBl, ite_eq_right h0]
      by_cases hpo : p = oldP
      · subst p; obtain ⟨_, hc⟩ := hOldBl h0
        have hro : rawBase oldP = none := (hRC oldP).elim id (fun h => by rw [hc] at h; cases h)
        have heo : A_ext oldP = none := (hEC oldP).elim id (fun h => by rw [hc] at h; cases h)
        have hao : A oldP = none := (hBA oldP).elim
          (fun h => by simp [allocMapUnion, hro, heo, hc] at h) id
        simp [allocMapUnion, hro, heo, hao, AllocMap.erase_self]
      · simp only [allocMapUnion, AllocMap.erase_ne _ hpo]
        by_cases hpn : p = newP
        · subst hpn; simp [hRN, hEN, AllocMap.insert_self]
        · simp [AllocMap.insert_ne _ hpn]; rfl

end

private theorem kfc_buf_disj_ne {p1 p2 : BitVec 64} {c1 c2 : Nat} {P1 P2 R : Mem 64 → Prop}
    {m : Mem 64} (h1 : ∀ m1, P1 m1 → region p1 c1 m1) (h2 : ∀ m2, P2 m2 → region p2 c2 m2)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hm : (P1 ⋆ P2 ⋆ R) m) : p1 ≠ p2 := by
  intro heq; subst heq
  obtain ⟨m1, m23, _, hd12, hm1, hm23⟩ := sep_iff.mp (by fperm hm : (P1 ⋆ (P2 ⋆ R)) m)
  obtain ⟨m2, w, rfl, _, hm2, _⟩ := sep_iff.mp hm23
  have hmem : p1 ∈ m1.inter (m2.union w) :=
    Std.ExtHashMap.mem_inter_iff.mpr ⟨mem_dom_of_region_pos hc1 (h1 m1 hm1),
      Std.ExtHashMap.mem_union_iff.mpr (Or.inl (mem_dom_of_region_pos hc2 (h2 m2 hm2)))⟩
  rw [hd12] at hmem; simp at hmem

private def kfcBufList : List (BitVec 64 × Nat) → AllocMap
  | [] => AllocMap.empty
  | (b, c) :: tl => if b = 0#64 then kfcBufList tl else AllocMap.insert (kfcBufList tl) b c

private theorem kfc_bufLive_eq_list (cs : SfTcCaches) :
    cs.bufLive = kfcBufList
      [(cs.pFail.entries, cs.pFail.allocCap), (cs.pDefEq.entries, cs.pDefEq.allocCap),
       (cs.mUnfold.entries, cs.mUnfold.allocCap), (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap),
       (cs.mWhnf.entries, cs.mWhnf.allocCap), (cs.mInferOnly.entries, cs.mInferOnly.allocCap),
       (cs.mInfer.entries, cs.mInfer.allocCap)] := rfl

private theorem kfcBufList_get {pre post : List (BitVec 64 × Nat)} {b : BitVec 64} {c : Nat}
    (hb : b ≠ 0#64) (hpre : ∀ x ∈ pre, x.1 ≠ b) :
    kfcBufList (pre ++ (b, c) :: post) b = some c := by
  induction pre with
  | nil => simp only [List.nil_append, kfcBufList, ite_eq_right hb, AllocMap.insert, ↓reduceIte]
  | cons hd tl ih =>
    simp only [List.cons_append, kfcBufList]
    have hne : b ≠ hd.1 := Ne.symm (hpre hd List.mem_cons_self)
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0]; exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)
    · rw [ite_eq_right h0, AllocMap.insert_ne _ hne]
      exact ih fun x hx => hpre x (List.mem_cons_of_mem hd hx)

private theorem kfcBufList_none_mem {xs : List (BitVec 64 × Nat)} {b : BitVec 64}
    (h : kfcBufList xs b = none) : ∀ x ∈ xs, x.1 ≠ b ∨ b = 0#64 := by
  induction xs with
  | nil => intro _ hx; cases hx
  | cons hd tl ih =>
    intro x hx; simp only [kfcBufList] at h
    by_cases h0 : hd.1 = 0#64
    · rw [ite_eq_left h0] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · by_cases hb0 : b = 0#64
        · exact Or.inr hb0
        · exact Or.inl (by rw [h0]; exact Ne.symm hb0)
      · exact ih h x htl
    · rw [ite_eq_right h0] at h
      have hne : b ≠ hd.1 := fun heq => by subst heq; simp [AllocMap.insert] at h
      rw [AllocMap.insert_ne _ hne] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact Or.inl hne.symm
      · exact ih h x htl

private theorem kfcBufList_swap {pre post : List (BitVec 64 × Nat)} {oldB newB : BitVec 64}
    {oldC newC : Nat} (hne : newB ≠ 0#64)
    (hnone : kfcBufList (pre ++ (oldB, oldC) :: post) newB = none)
    (hold : oldB ≠ 0#64 → (∀ x ∈ pre, x.1 ≠ oldB) ∧ (∀ x ∈ post, x.1 ≠ oldB)) :
    kfcBufList (pre ++ (newB, newC) :: post) =
      if oldB = 0#64 then AllocMap.insert (kfcBufList (pre ++ (oldB, oldC) :: post)) newB newC
      else (AllocMap.insert (kfcBufList (pre ++ (oldB, oldC) :: post)) newB newC).erase oldB := by
  have hall := kfcBufList_none_mem hnone
  have hnewPre : ∀ x ∈ pre, x.1 ≠ newB := fun x hx =>
    (hall x (List.mem_append_left _ hx)).elim id fun h => absurd h hne
  have hnewOld : oldB ≠ newB :=
    (hall (oldB, oldC) (List.mem_append_right _ List.mem_cons_self)).elim id fun h => absurd h hne
  have hpostErase : ∀ (xs : List (BitVec 64 × Nat)) (q : BitVec 64),
      (∀ x ∈ xs, x.1 ≠ q) → kfcBufList xs q = none := by
    intro xs q h; induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [kfcBufList]
      have hne1 : q ≠ hd.1 := Ne.symm (h hd List.mem_cons_self)
      by_cases h0 : hd.1 = 0#64
      · rw [ite_eq_left h0]; exact ih fun x hx => h x (List.mem_cons_of_mem hd hx)
      · rw [ite_eq_right h0, AllocMap.insert_ne _ hne1]
        exact ih fun x hx => h x (List.mem_cons_of_mem hd hx)
  funext p
  by_cases hpNew : p = newB
  · subst hpNew
    have hL := kfcBufList_get (post := post) (c := newC) hne hnewPre
    rw [hL]
    by_cases ho0 : oldB = 0#64
    · rw [ite_eq_left ho0, AllocMap.insert_self]
    · rw [ite_eq_right ho0, AllocMap.erase_ne _ (Ne.symm hnewOld), AllocMap.insert_self]
  · by_cases hpOld : oldB ≠ 0#64 ∧ p = oldB
    · obtain ⟨ho0, rfl⟩ := hpOld
      rw [ite_eq_right ho0, AllocMap.erase_self]
      have ⟨hPreO, hPostO⟩ := hold ho0
      exact hpostErase (pre ++ (newB, newC) :: post) p fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hPreO x h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact Ne.symm hnewOld
          · exact hPostO x h3
    · have hSame : ∀ (xs ys : List (BitVec 64 × Nat)) (a b : BitVec 64) (ca cb : Nat),
          p ≠ a → p ≠ b →
          kfcBufList (xs ++ (a, ca) :: ys) p = kfcBufList (xs ++ (b, cb) :: ys) p := by
        intro xs ys a b ca cb hpa hpb; induction xs with
        | nil =>
          simp only [List.nil_append, kfcBufList]
          by_cases ha : a = 0#64 <;> by_cases hb : b = 0#64 <;>
            simp [ha, hb, AllocMap.insert_ne _ hpa, AllocMap.insert_ne _ hpb]
        | cons hd tl ih =>
          simp only [List.cons_append, kfcBufList]
          by_cases h0 : hd.1 = 0#64
          · simp only [h0, ↓reduceIte]; exact ih
          · simp only [h0, ↓reduceIte]
            by_cases hph : p = hd.1
            · subst hph; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hph, AllocMap.insert_ne _ hph]; exact ih
      by_cases ho0 : oldB = 0#64
      · rw [ite_eq_left ho0, AllocMap.insert_ne _ hpNew]
        subst ho0; clear hnone hold hall hnewPre hnewOld hpostErase hSame hpOld
        induction pre with
        | nil => simp [kfcBufList, hne, AllocMap.insert_ne _ hpNew]
        | cons hd tl ih =>
          simp only [List.cons_append, kfcBufList]
          by_cases h0 : hd.1 = 0#64
          · simp only [h0, ↓reduceIte]; exact ih
          · simp only [h0, ↓reduceIte]
            by_cases hph : p = hd.1
            · subst hph; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hph, AllocMap.insert_ne _ hph]; exact ih
      · have hpo : p ≠ oldB := fun h => hpOld ⟨ho0, h⟩
        rw [ite_eq_right ho0, AllocMap.erase_ne _ hpo, AllocMap.insert_ne _ hpNew]
        exact hSame pre post newB oldB newC oldC hpNew hpo

private theorem kfc_bufs_disj {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcs : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m) :
    let m1 := cs.mInfer; let m2 := cs.mInferOnly; let m3 := cs.mWhnf
    let m4 := cs.mWhnfCore; let m5 := cs.mUnfold; let p6 := cs.pDefEq; let p7 := cs.pFail
    (m1.entries ≠ 0#64 → m1.entries ≠ m2.entries ∧ m1.entries ≠ m3.entries ∧
      m1.entries ≠ m4.entries ∧ m1.entries ≠ m5.entries ∧ m1.entries ≠ p6.entries ∧
      m1.entries ≠ p7.entries) ∧
    (m2.entries ≠ 0#64 → m2.entries ≠ m1.entries ∧ m2.entries ≠ m3.entries ∧
      m2.entries ≠ m4.entries ∧ m2.entries ≠ m5.entries ∧ m2.entries ≠ p6.entries ∧
      m2.entries ≠ p7.entries) ∧
    (p6.entries ≠ 0#64 → p6.entries ≠ m1.entries ∧ p6.entries ≠ m2.entries ∧
      p6.entries ≠ m3.entries ∧ p6.entries ≠ m4.entries ∧ p6.entries ≠ m5.entries ∧
      p6.entries ≠ p7.entries) := by
  rcases hcs with ⟨w1, _, _, w2, _, _, w3, _, _, w4, _, _, w5, _, _, w6, _, _, _, w7, _, _, _, _⟩
  let b1 := lkExprMapBufFoot cs.mInfer.entries cs.mInfer.cap cs.mInfer.es cs.mInfer.allocCap
  let b2 := lkExprMapBufFoot cs.mInferOnly.entries cs.mInferOnly.cap cs.mInferOnly.es
    cs.mInferOnly.allocCap
  let b3 := lkExprMapBufFoot cs.mWhnf.entries cs.mWhnf.cap cs.mWhnf.es cs.mWhnf.allocCap
  let b4 := lkExprMapBufFoot cs.mWhnfCore.entries cs.mWhnfCore.cap cs.mWhnfCore.es
    cs.mWhnfCore.allocCap
  let b5 := lkExprMapBufFoot cs.mUnfold.entries cs.mUnfold.cap cs.mUnfold.es cs.mUnfold.allocCap
  let b6 := lkExprPsetBufFoot cs.pDefEq.entries cs.pDefEq.cap cs.pDefEq.es cs.pDefEq.allocCap
  let b7 := lkExprPsetBufFoot cs.pFail.entries cs.pFail.cap cs.pFail.es cs.pFail.allocCap
  have hb' : ∃ Rh, (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh) m := by
    unfold SfTcCaches.mem SfMapState.mem SfPsetState.mem at hm
    exact ⟨_, by dsimp only [b1, b2, b3, b4, b5, b6, b7]; fperm hm⟩
  obtain ⟨Rh, hb⟩ := hb'
  have mm : ∀ {a b : SfMapState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprMapBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries :=
    fun {a b _} ha hb hne hsep => by
      by_cases h0 : b.entries = 0#64
      · exact h0 ▸ hne
      · exact kfc_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
          (fun _ => mapBufFoot_to_region hb h0)
          (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have mp : ∀ {a : SfMapState} {b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf →
      a.entries ≠ 0#64 → (lkExprMapBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries :=
    fun {a b _} ha hb hne hsep => by
      by_cases h0 : b.entries = 0#64
      · exact h0 ▸ hne
      · exact kfc_buf_disj_ne (fun _ => mapBufFoot_to_region ha hne)
          (fun _ => psetBufFoot_to_region hb h0)
          (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have pp : ∀ {a b : SfPsetState} {Q : Mem 64 → Prop}, a.Wf → b.Wf → a.entries ≠ 0#64 →
      (lkExprPsetBufFoot a.entries a.cap a.es a.allocCap ⋆
       lkExprPsetBufFoot b.entries b.cap b.es b.allocCap ⋆ Q) m → a.entries ≠ b.entries :=
    fun {a b _} ha hb hne hsep => by
      by_cases h0 : b.entries = 0#64
      · exact h0 ▸ hne
      · exact kfc_buf_disj_ne (fun _ => psetBufFoot_to_region ha hne)
          (fun _ => psetBufFoot_to_region hb h0)
          (ha.2.2.2 hne).2.2.2.2.2 (hb.2.2.2 h0).2.2.2.2.2 hsep
  have flp : ∀ {x y : BitVec 64}, (x ≠ 0#64 → x ≠ y) → y ≠ 0#64 → y ≠ x :=
    fun h hy heq => h (heq ▸ hy) heq.symm
  have d12 := fun h => mm w1 w2 h (by fperm hb : (b1 ⋆ b2 ⋆ (b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d13 := fun h => mm w1 w3 h (by fperm hb : (b1 ⋆ b3 ⋆ (b2 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d14 := fun h => mm w1 w4 h (by fperm hb : (b1 ⋆ b4 ⋆ (b2 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d15 := fun h => mm w1 w5 h (by fperm hb : (b1 ⋆ b5 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d16 := fun h => mp w1 w6 h (by fperm hb : (b1 ⋆ b6 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d17 := fun h => mp w1 w7 h (by fperm hb : (b1 ⋆ b7 ⋆ (b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d23 := fun h => mm w2 w3 h (by fperm hb : (b2 ⋆ b3 ⋆ (b1 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d24 := fun h => mm w2 w4 h (by fperm hb : (b2 ⋆ b4 ⋆ (b1 ⋆ b3 ⋆ b5 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d25 := fun h => mm w2 w5 h (by fperm hb : (b2 ⋆ b5 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b6 ⋆ b7 ⋆ Rh)) m)
  have d26 := fun h => mp w2 w6 h (by fperm hb : (b2 ⋆ b6 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d27 := fun h => mp w2 w7 h (by fperm hb : (b2 ⋆ b7 ⋆ (b1 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ b6 ⋆ Rh)) m)
  have d36 := fun h => mp w3 w6 h (by fperm hb : (b3 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b4 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d46 := fun h => mp w4 w6 h (by fperm hb : (b4 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b5 ⋆ b7 ⋆ Rh)) m)
  have d56 := fun h => mp w5 w6 h (by fperm hb : (b5 ⋆ b6 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b7 ⋆ Rh)) m)
  have d67 := fun h => pp w6 w7 h (by fperm hb : (b6 ⋆ b7 ⋆ (b1 ⋆ b2 ⋆ b3 ⋆ b4 ⋆ b5 ⋆ Rh)) m)
  exact ⟨fun h => ⟨d12 h, d13 h, d14 h, d15 h, d16 h, d17 h⟩,
    fun h => ⟨flp d12 h, d23 h, d24 h, d25 h, d26 h, d27 h⟩,
    fun h => ⟨flp d16 h, flp d26 h, flp d36 h, flp d46 h, flp d56 h, d67 h⟩⟩

private theorem kfc_bufLive_get_map {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (slot : SfCacheSlot) (hSlot : slot = .infer ∨ slot = .inferOnly)
    (hcsWf : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : (sfGetMap cs slot).entries ≠ 0#64) :
    cs.bufLive (sfGetMap cs slot).entries = some (sfGetMap cs slot).allocCap := by
  obtain ⟨d1, d2, _⟩ := kfc_bufs_disj hcsWf hm
  rw [kfc_bufLive_eq_list]
  rcases hSlot with rfl | rfl
  · obtain ⟨h12, h13, h14, h15, h16, h17⟩ := d1 hne
    exact kfcBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hne
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)
  · obtain ⟨_, h23, h24, h25, h26, h27⟩ := d2 hne
    exact kfcBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hne
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›)

public section

theorem kfc_bufLive_get_defEq {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (hcsWf : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne : cs.pDefEq.entries ≠ 0#64) :
    cs.bufLive cs.pDefEq.entries = some cs.pDefEq.allocCap := by
  obtain ⟨_, _, d6⟩ := kfc_bufs_disj hcsWf hm
  obtain ⟨_, _, _, _, _, h67⟩ := d6 hne
  rw [kfc_bufLive_eq_list]
  exact kfcBufList_get (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
    (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap), (cs.mInfer.entries, cs.mInfer.allocCap)])
    hne (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Ne.symm h67)

end

private theorem kfc_bufLive_swap_map {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (slot : SfCacheSlot) (hSlot : slot = .infer ∨ slot = .inferOnly) (ms1 : SfMapState)
    (hcsWf : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne1 : ms1.entries ≠ 0#64) (hNotIn : cs.bufLive ms1.entries = none) :
    (sfSetMap cs slot ms1).bufLive =
      if (sfGetMap cs slot).entries = 0#64 then cs.bufLive.insert ms1.entries ms1.allocCap
      else (cs.bufLive.insert ms1.entries ms1.allocCap).erase (sfGetMap cs slot).entries := by
  obtain ⟨d1, d2, _⟩ := kfc_bufs_disj hcsWf hm
  rw [kfc_bufLive_eq_list] at hNotIn
  rw [kfc_bufLive_eq_list, kfc_bufLive_eq_list]
  rcases hSlot with rfl | rfl
  · exact kfcBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap)]) (post := []) hne1 hNotIn fun h0 => by
        obtain ⟨h12, h13, h14, h15, h16, h17⟩ := d1 h0
        refine ⟨fun x hx => ?_, fun _ hx => by cases hx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›
  · exact kfcBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap),
      (cs.pDefEq.entries, cs.pDefEq.allocCap), (cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap)])
      (post := [(cs.mInfer.entries, cs.mInfer.allocCap)]) hne1 hNotIn fun h0 => by
        obtain ⟨h21, h23, h24, h25, h26, h27⟩ := d2 h0
        refine ⟨fun x hx => ?_, fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact Ne.symm h21⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›

public section

theorem kfc_bufLive_swap_defEq {H R_pin st} {cs : SfTcCaches} {R : Mem 64 → Prop} {m : Mem 64}
    (ps1 : SfPsetState) (hcsWf : SfMemSafeCachesWf H R_pin cs) (hm : (cs.mem st ⋆ R) m)
    (hne1 : ps1.entries ≠ 0#64) (hNotIn : cs.bufLive ps1.entries = none) :
    (sfSetPset cs .defEq ps1).bufLive =
      if cs.pDefEq.entries = 0#64 then cs.bufLive.insert ps1.entries ps1.allocCap
      else (cs.bufLive.insert ps1.entries ps1.allocCap).erase cs.pDefEq.entries := by
  obtain ⟨_, _, d6⟩ := kfc_bufs_disj hcsWf hm
  rw [kfc_bufLive_eq_list] at hNotIn
  rw [kfc_bufLive_eq_list, kfc_bufLive_eq_list]
  exact kfcBufList_swap (pre := [(cs.pFail.entries, cs.pFail.allocCap)])
    (post := [(cs.mUnfold.entries, cs.mUnfold.allocCap),
      (cs.mWhnfCore.entries, cs.mWhnfCore.allocCap), (cs.mWhnf.entries, cs.mWhnf.allocCap),
      (cs.mInferOnly.entries, cs.mInferOnly.allocCap), (cs.mInfer.entries, cs.mInfer.allocCap)])
    hne1 hNotIn fun h0 => by
      obtain ⟨h61, h62, h63, h64, h65, h67⟩ := d6 h0
      refine ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Ne.symm h67,
        fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Ne.symm ‹_›

end

private theorem kfc_wf_setMap {H R_pin} (slot : SfCacheSlot) (ms : SfMapState)
    {cs : SfTcCaches} (hcs : SfMemSafeCachesWf H R_pin cs)
    (hW : ms.Wf) (hZ : SfMapState01 ms.es) (hS : SfMapSemOk (SfMemSafePairOk H) ms.es)
    (hSl : SfMapSlabWf ms) :
    SfMemSafeCachesWf H R_pin (sfSetMap cs slot ms) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, hrcP⟩
  cases slot <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
    w6, z6, s6, c6, w7, z7, s7, c7, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl6, sl7, hrcP⟩

public section

theorem kfc_wf_setPset {H R_pin} (slot : SfPsetSlot) (ps : SfPsetState)
    {cs : SfTcCaches} (hcs : SfMemSafeCachesWf H R_pin cs)
    (hW : ps.Wf) (hZ : SfPsetState01 ps.es) (hS : SfPsetSemOk (SfMemSafePairOk H) ps.es)
    (hR : ∀ e ∈ ps.es, e.state ≠ 0#64 →
      HeapReach H (rcSupp R_pin) e.a ∧ HeapReach H (rcSupp R_pin) e.b)
    (hSl : SfPsetSlabWf ps)
    (hRc : ∀ p, sfPsetSlotRc (sfSetPset cs slot ps).pDefEq.es p +
      sfPsetSlotRc (sfSetPset cs slot ps).pFail.es p ≤ R_pin p) :
    SfMemSafeCachesWf H R_pin (sfSetPset cs slot ps) := by
  rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, sl1, sl2, sl3, sl4, sl5, sl6, sl7, _⟩
  cases slot <;> exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, sl1, sl2, sl3, sl4, sl5, ‹_›, ‹_›, hRc⟩

theorem kfc_caches_pin_mono {H : LkHeapMap} {R1 R2 : BitVec 64 → Nat} {cs : SfTcCaches}
    (hle : ∀ q, R1 q ≤ R2 q) (h : SfMemSafeCachesWf H R1 cs) : SfMemSafeCachesWf H R2 cs := by
  have hr : ∀ {p}, HeapReach H (rcSupp R1) p → HeapReach H (rcSupp R2) p := fun {p} hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; have := hle q; omega) p hp
  rcases h with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, c6, w7, z7, s7, c7, hSlab⟩
  exact ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5,
    w6, z6, s6, fun e he hs => ⟨hr (c6 e he hs).1, hr (c6 e he hs).2⟩,
    w7, z7, s7, fun e he hs => ⟨hr (c7 e he hs).1, hr (c7 e he hs).2⟩,
    sfCachesSlabRcWf_pin_mono hle hSlab⟩

theorem kfc_psetSlotRc_set_empty {es : List LkExprPairEntryVal} {dst : Nat}
    (hdst : dst < es.length) (hst0 : (es[dst]'hdst).state = 0#64)
    (a b : BitVec 64) (ha hb : BitVec 32) (q : BitVec 64) :
    sfPsetSlotRc (es.set dst ⟨a, b, ha, hb, 1#64⟩) q =
      sfPsetSlotRc es q + rcUnit a q + rcUnit b q := by
  induction es generalizing dst with
  | nil => simp at hdst
  | cons x xs ih =>
    cases dst with
    | zero =>
      simp only [List.getElem_cons_zero] at hst0
      simp only [List.set_cons_zero, sfPsetSlotRc, hst0,
        show ((0#64 : BitVec 64) = 1#64) = False by decide, ↓reduceIte]
      omega
    | succ d =>
      simp only [List.getElem_cons_succ] at hst0
      simp only [List.set_cons_succ, sfPsetSlotRc]
      rw [ih (Nat.lt_of_succ_lt_succ hdst) hst0]; omega

@[expose] def kfc_zoneCore_cast_ext {rt : BitVec 64} {H : LkHeapMap} {ext1 ext2 : AllocMap}
    (heq : ext1 = ext2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0) :
    LkZoneCoreData rt H [] LkHeapMap.empty 0 ext2 0 := heq ▸ w

theorem kfc_zoneCore_cast_ext_fields {rt : BitVec 64} {H : LkHeapMap} {ext1 ext2 : AllocMap}
    (heq : ext1 = ext2) (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext1 0) :
    let w' := kfc_zoneCore_cast_ext heq w
    w'.regs = w.regs ∧ w'.live = w.live ∧ w'.rm = w.rm ∧ w'.addrs = w.addrs ∧
    w'.dsRest = w.dsRest ∧ w'.dsCapBytes = w.dsCapBytes := by
  subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kfc_mpzOnReach_mono_roots {H : LkHeapMap} {r1 r2 : BitVec 64 → Prop}
    (h : LkHeapMpzBoundWfOnReach H r1) (hsub : ∀ q, r2 q → r1 q) :
    LkHeapMpzBoundWfOnReach H r2 :=
  ⟨h.1, fun p o a s d ls c hp ho hpay => h.2 p o a s d ls c (heapReach_mono_root hsub p hp) ho hpay⟩

theorem kfc_mpzOnReach_incAtN_pair_real {H_sub H : LkHeapMap} {roots : BitVec 64 → Prop}
    {x y : BitVec 64} (hSub : LkHeapStrictSub H_sub H roots) (hwf : LkHeapWf H)
    (hpayWf : ∀ p o, H p = some o → o.pay.Wf o.hdr o.cap)
    (hLe : LkHeapMpzBoundLe H) (hx : LkLiveObjAtH H_sub x) (hy : LkLiveObjAtH H_sub y) :
    LkHeapMpzBoundWfOnReach ((H.incAtN x 1).incAtN y 1)
      (fun q => roots q ∨ q = x ∨ q = y) := by
  have hIncBack : ∀ (H0 : LkHeapMap) (z p : BitVec 64) (o' : LkHeapObj),
      H0.incAtN z 1 p = some o' → ∃ o0, H0 p = some o0 ∧ o'.pay = o0.pay := fun H0 z p o' hp' => by
    unfold LkHeapMap.incAtN at hp'
    cases hz : H0 z with
    | none => rw [hz] at hp'; exact ⟨o', hp', rfl⟩
    | some oz =>
      rw [hz] at hp'; by_cases hpz : p = z
      · subst hpz; simp only [LkHeapMap.insert, ↓reduceIte] at hp'
        injection hp' with hEq; subst hEq; exact ⟨oz, hz, rfl⟩
      · simp only [LkHeapMap.insert, hpz, ↓reduceIte] at hp'; exact ⟨o', hp', rfl⟩
  have hBack2 : ∀ p o', (H.incAtN x 1).incAtN y 1 p = some o' →
      ∃ o0, H p = some o0 ∧ o'.pay = o0.pay := fun p o' hp' => by
    obtain ⟨o1, ho1, hp1⟩ := hIncBack (H.incAtN x 1) y p o' hp'
    obtain ⟨o0, ho0, hp0⟩ := hIncBack H x p o1 ho1
    exact ⟨o0, ho0, hp1.trans hp0⟩
  have hLe2 : LkHeapMpzBoundLe ((H.incAtN x 1).incAtN y 1) := fun p o' a s d ls c hp' hpay =>
    let ⟨o0, ho0, hpe⟩ := hBack2 p o' hp'; hLe p o0 a s d ls c ho0 (hpe ▸ hpay)
  have hB1 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hLe hx
  have hB2 := lkHeapMpzBoundWfOnReach_of_incAtN hSub hwf hpayWf hLe hy
  have hSubReach : ∀ (z : BitVec 64), LkLiveObjAtH H_sub z →
      ∀ p o, HeapReach H (Eq z) p → H p = some o → H_sub p = some o := fun z hz p o hr hp => by
    induction hr generalizing o with
    | root hEq =>
      subst hEq; rcases hz with rfl | hsc | ⟨oz, hoz⟩
      · exact absurd rfl (hwf _ _ hp).1
      · rw [(hwf _ _ hp).2] at hsc; cases hsc
      · have h1 := hSub.1 _ oz hoz; rw [hp] at h1; injection h1 with hE; subst hE; exact hoz
    | @step a b _ hedge ih =>
      have haObj : ∃ oa, H a = some oa := by
        rcases hedge with ⟨_, _, _, ⟨_, _, ⟨oa, hoa, _⟩ | ⟨_, hpe, _⟩⟩, _⟩ |
          ⟨_, ⟨_, _, ⟨oa, _, hoa, _⟩ | ⟨_, _, _, hpe, _⟩⟩, _⟩
        · exact ⟨oa, hoa⟩
        · cases hpe
        · exact ⟨oa, hoa⟩
        · cases hpe
      exact hSub.2.2.1 a haObj.choose (ih haObj.choose haObj.choose_spec) b hedge o hp
  have hSplitAll : ∀ q, HeapReach H (fun q => roots q ∨ q = x ∨ q = y) q →
      HeapReach H roots q ∨ HeapReach H (Eq x) q ∨ HeapReach H (Eq y) q := fun q hr => by
    induction hr with
    | root h0 =>
      rcases h0 with h1 | rfl | rfl
      · exact Or.inl (TwoZoneReach.root h1)
      · exact Or.inr (Or.inl (TwoZoneReach.root rfl))
      · exact Or.inr (Or.inr (TwoZoneReach.root rfl))
    | step _ hedge ih =>
      rcases ih with h1 | h2 | h3
      · exact Or.inl (TwoZoneReach.step h1 hedge)
      · exact Or.inr (Or.inl (TwoZoneReach.step h2 hedge))
      · exact Or.inr (Or.inr (TwoZoneReach.step h3 hedge))
  have hB0 : LkHeapMpzBoundWfOnReach H (fun q => roots q ∨ q = x ∨ q = y) := by
    refine ⟨hLe, fun p o a s d ls c hr hp hpay => ?_⟩
    have hpSub : H_sub p = some o := by
      rcases hSplitAll p hr with h1 | h2 | h3
      · exact hSub.2.2.2 p o h1 hp
      · exact hSubReach x hx p o h2 hp
      · exact hSubReach y hy p o h3 hp
    exact hSub.2.1 p o a s d ls c hpSub hpay
  exact lkHeapMpzBoundWfOnReach_of_subPay hwf hpayWf hB0 hLe2 hBack2 (fun _ h => h)

theorem kfc_inc_objs_step {addrs : List (BitVec 64)} {H : LkHeapMap} {p : BitVec 64}
    {F' : Mem 64 → Prop} {m' : Mem 64} {Q' : Post []}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hwf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.rc ≠ 0#32)
    (hp : LkLiveObjAtH H p) (hm' : (lkHeapObjsMem H addrs ⋆ F') m')
    (hQ' : ∀ m'', (lkHeapObjsMem (H.incAtN p 1) addrs ⋆ F') m'' → Q' () m'') :
    lkIncSpec (p, ()) m' Q' (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]
    have hEq : H.incAtN p 1 = H := by
      unfold LkHeapMap.incAtN; cases h : H p with
      | none => rfl
      | some o =>
        rcases hskip with rfl | hsc
        · exact absurd rfl (hwf 0#64 o h).1
        · rw [(hwf p o h).2.1] at hsc; cases hsc
    rw [hEq] at hQ'; exact hQ' m' hm'
  · rw [ite_eq_right hskip]
    rcases hp with h0 | hsc | ⟨op, hop⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · have hmemA : p ∈ addrs := (hdom p).mp ⟨op, hop⟩
      have hExt : ∀ (xs : List (BitVec 64)) (F0 : Mem 64 → Prop) (m0 : Mem 64),
          xs.Nodup → p ∈ xs → (lkHeapObjsMem H xs ⋆ F0) m0 →
          ∃ R0, (LeanObjHdr.bytesRep.atPtr p op.hdr ⋆ R0) m0 ∧
            ∀ m1, (LeanObjHdr.bytesRep.atPtr p (lkIncRcN op.hdr 1) ⋆ R0) m1 →
              (lkHeapObjsMem (H.incAtN p 1) xs ⋆ F0) m1 := by
        intro xs; induction xs with
        | nil => intro _ _ _ h; cases h
        | cons x tl ih =>
          intro F0 m0 hnd' hmem hm0; rcases List.nodup_cons.mp hnd' with ⟨hxtl, hndtl⟩
          unfold lkHeapObjsMem at hm0 ⊢
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · rw [hop] at hm0; unfold LkHeapObj.atPtr at hm0
            refine ⟨op.pay.atPtr p op.cap ⋆ lkHeapObjsMem H tl ⋆ F0, by fperm hm0,
              fun m1 hm1 => ?_⟩
            have hcongr := lkHeapObjsMem_congr (H1 := H) (H2 := H.incAtN p 1) tl fun q hq => by
              have hqp : q ≠ p := fun h => hxtl (h ▸ hq)
              unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hqp]
            have hself : H.incAtN p 1 p = some { op with hdr := lkIncRcN op.hdr 1 } := by
              unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert]
            rw [hself, ← hcongr]; unfold LkHeapObj.atPtr; fperm hm1
          · have hxp : x ≠ p := fun h => hxtl (h ▸ hmem')
            cases hx : H x with
            | none =>
              rw [hx] at hm0; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm0
              obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
            | some ox =>
              rw [hx] at hm0
              obtain ⟨R0, hR0, hBack⟩ := ih (ox.atPtr x ⋆ F0) m0 hndtl hmem' (by fperm hm0 :
                (lkHeapObjsMem H tl ⋆ (ox.atPtr x ⋆ F0)) m0)
              refine ⟨R0, hR0, fun m1 hm1 => ?_⟩
              have h1 := hBack m1 hm1
              have hxh : H.incAtN p 1 x = some ox := by
                unfold LkHeapMap.incAtN; rw [hop]; simp [LkHeapMap.insert, hxp, hx]
              rw [hxh]; dsimp only; fperm h1
      obtain ⟨R0, hR0, hBack⟩ := hExt addrs F' m' hnd hmemA hm'
      exact ⟨op.hdr, R0, hR0, fun m'' hm'' => hQ' m'' (hBack m'' hm'')⟩

theorem kfc_incAtN_state {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat} (x : BitVec 64)
    (hSt : LkAlgHeapInvLe M H R) (hrc : ∀ q o, H q = some o → o.hdr.rc ≠ 0#32)
    (hx : LkLiveObjAtH H x) :
    H ⊆_heap H.incAtN x 1 ∧
    (∀ q, (∃ o, H.incAtN x 1 q = some o) ↔ (∃ o, H q = some o)) ∧
    (∀ q o, H.incAtN x 1 q = some o → ∃ o0, H q = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.rc ≠ 0#32) ∧
    LkAlgHeapInvLe M (H.incAtN x 1) (rcAdd1 R x) := by
  have hIncF : ∀ (hdr : LeanObjHdr), hdr.rc ≠ 0#32 →
      (lkIncRcN hdr 1).tag = hdr.tag ∧ (lkIncRcN hdr 1).other = hdr.other ∧
      (lkIncRcN hdr 1).csSz = hdr.csSz ∧ (lkIncRcN hdr 1).rc ≠ 0#32 := by
    intro hdr hne; unfold lkIncRcN; split
    · exact ⟨rfl, rfl, rfl, hne⟩
    · split
      · split
        · rename_i hlt; refine ⟨rfl, rfl, rfl, fun h0 => ?_⟩
          dsimp only at h0
          have h1 : (BitVec.ofNat 32 (hdr.rc.toNat + 1)).toNat = 0 := by rw [h0]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
        · exact ⟨rfl, rfl, rfl, by dsimp only; decide⟩
      · split
        · exact ⟨rfl, rfl, rfl, hne⟩
        · split
          · rename_i hge hgt hgt1; refine ⟨rfl, rfl, rfl, fun h0 => ?_⟩
            dsimp only at h0
            have h1 : (BitVec.ofNat 32 (hdr.rc.toNat - 1)).toNat = 0 := by rw [h0]; rfl
            have h2 : hdr.rc.toNat < 2 ^ 32 := hdr.rc.isLt
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
          · exact ⟨rfl, rfl, rfl, by dsimp only; decide⟩
  have hsub : ∀ q o, H.incAtN x 1 q = some o → ∃ o0, H q = some o0 ∧ o.cap = o0.cap ∧
      o.pay = o0.pay ∧ o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧
      o.hdr.csSz = o0.hdr.csSz ∧ o.hdr.rc ≠ 0#32 := fun q o hq => by
    unfold LkHeapMap.incAtN at hq
    cases hx0 : H x with
    | none => rw [hx0] at hq; exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc q o hq⟩
    | some ox =>
      rw [hx0] at hq; by_cases hqx : q = x
      · subst hqx; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        obtain ⟨ht, ho, hc, hr⟩ := hIncF ox.hdr (hrc _ _ hx0)
        exact ⟨ox, hx0, rfl, rfl, ht, ho, hc, hr⟩
      · simp only [LkHeapMap.insert, hqx, ↓reduceIte] at hq
        exact ⟨o, hq, rfl, rfl, rfl, rfl, rfl, hrc q o hq⟩
  have hdom : ∀ q, (∃ o, H.incAtN x 1 q = some o) ↔ (∃ o, H q = some o) := fun q => by
    unfold LkHeapMap.incAtN
    cases hx0 : H x with
    | none => rfl
    | some ox =>
      by_cases hqx : q = x
      · subst hqx; simp [LkHeapMap.insert, hx0]
      · simp [LkHeapMap.insert, hqx]
  have hleF : H ⊆_heap H.incAtN x 1 := fun q o _ hq => by
    obtain ⟨o', ho'⟩ := (hdom q).mpr ⟨o, hq⟩
    obtain ⟨o0, h0, _, hpay, htag, hoth, hcsz, _⟩ := hsub q o' ho'
    rw [hq] at h0; injection h0 with hE; subst hE
    exact ⟨o', ho', hpay, htag, hoth, hcsz⟩
  have hleB : H.incAtN x 1 ⊆_heap H := fun q o' _ hq =>
    let ⟨o0, h0, _, hpay, htag, hoth, hcsz, _⟩ := hsub q o' hq
    ⟨o0, h0, hpay.symm, htag.symm, hoth.symm, hcsz.symm⟩
  have hrc' : LkRcInv (H.incAtN x 1) (rcAdd1 R x) :=
    let ⟨addrs, hacc⟩ := hSt.2.2.2.2.2.2.1; ⟨addrs, lkRcAcc_inc hacc x⟩
  have hLive' : ∀ p, rcSupp (rcAdd1 R x) p → LkLiveObjAtH (H.incAtN x 1) p := fun p hp => by
    by_cases hpx : p = x
    · subst hpx; exact lkLiveObjAtH_mono_on (S := fun _ => True) hleF.to_on trivial hx
    · exact lkLiveObjAtH_mono_on (S := fun _ => True) hleF.to_on trivial
        (hSt.2.2.2.2.2.2.2 p (by
          unfold rcSupp at hp ⊢; unfold rcAdd1 at hp; simp only [hpx, ↓reduceIte] at hp; exact hp))
  refine ⟨hleF, hdom, hsub,
    fun q o hq => let ⟨o0, h0, _⟩ := hsub q o hq; hSt.1 q o0 h0,
    fun q o hq c hc => by
      obtain ⟨o0, h0, _, hpay, _⟩ := hsub q o hq
      rcases hSt.2.1 q o0 h0 c (hpay ▸ hc) with h1 | h2 | ⟨oc, hoc⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · obtain ⟨oc', hoc', _⟩ := hleF c oc trivial hoc; exact Or.inr (Or.inr ⟨oc', hoc'⟩),
    fun q e he => hSt.2.2.1 q e (liveExprIn_mono hleB he),
    fun q o a s d ls c hq hp => let ⟨o0, h0, _, hpay, _⟩ := hsub q o hq
      hSt.2.2.2.1 q o0 a s d ls c h0 (hpay ▸ hp),
    fun q o a s d ls c hq hp => let ⟨o0, h0, _, hpay, _⟩ := hsub q o hq
      hSt.2.2.2.2.1 q o0 a s d ls c h0 (hpay ▸ hp),
    fun q o hq objs sc hp => let ⟨o0, h0, hcap, hpay, _, _, hcsz, _⟩ := hsub q o hq
      hcsz ▸ hcap ▸ hSt.2.2.2.2.2.1 q o0 h0 objs sc (hpay ▸ hp),
    hrc', hLive'⟩

theorem kfc_zoneCore_pack_same {rt : BitVec 64} {H H' : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {mB : Mem 64} (w1 : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hdomEq : ∀ p, (∃ o, H' p = some o) ↔ (∃ o, H p = some o))
    (hSame : ∀ p o, H' p = some o → ∃ o0, H p = some o0 ∧ o.cap = o0.cap ∧ o.pay = o0.pay ∧
      o.hdr.tag = o0.hdr.tag ∧ o.hdr.other = o0.hdr.other ∧ o.hdr.csSz = o0.hdr.csSz ∧
      o.hdr.rc ≠ 0#32)
    (hmB : (MultiHeapInv rt w1.regs w1.live ⋆ lkRtMetaMem rt w1.rm ⋆
      lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆ lkHeapObjsMem H' w1.addrs ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) mB) :
    (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) mB := by
  let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 ext 0 :=
    { w1 with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => (hdomEq q).trans (w1.domH q),
      objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · obtain ⟨o0, h0, hcap, hpay, htag, hoth, hcsz, hrc0⟩ := hSame q o h1
          have hw := w1.objWf q o0 (Or.inl h0)
          have hwfP' : o.pay.Wf o.hdr o.cap := by
            have hwf0 := hw.2.2.2.2.2.1; rw [hpay, hcap]
            cases hp0 : o0.pay <;>
              (rw [hp0] at hwf0; dsimp only [LkObjPayload.Wf] at hwf0 ⊢
               try rw [htag]
               try rw [hoth]
               exact hwf0)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hrc0, hcap ▸ hw.2.2.2.2.1, hwfP',
            fun d l hdl => hw.2.2.2.2.2.2 d l (hpay ▸ hdl)⟩
        · unfold LkHeapMap.empty at h2; cases h2
      liveDom := fun q => by
        rw [w1.liveDom q]; constructor
        · rintro (h1 | h2 | h3 | h4 | ⟨r, o0, lc, hr0, hmp⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · rcases hr0 with h1 | h2
            · obtain ⟨o1, h1'⟩ := (hdomEq r).mpr ⟨o0, h1⟩
              obtain ⟨o0', h0', _, hpay, _, _, _, _⟩ := hSame r o1 h1'
              rw [h1] at h0'; injection h0' with hEq; subst hEq
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o1, lc, Or.inl h1', hpay ▸ hmp⟩)))
            · unfold LkHeapMap.empty at h2; cases h2
        · rintro (h1 | h2 | h3 | h4 | ⟨r, o1, lc, hr1, hmp⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · rcases hr1 with h1 | h2
            · obtain ⟨o0, h0, _, hpay, _, _, _, _⟩ := hSame r o1 h1
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o0, lc, Or.inl h0, hpay ▸ hmp⟩)))
            · unfold LkHeapMap.empty at h2; cases h2 }
  have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F)
    (by dsimp only [LkZoneCoreData.mem, w']; fperm hmB)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩

theorem kfc_strictSub_msStep {R_env R R' : BitVec 64 → Nat}
    {H0 H_real H_real' : LkHeapMap} {S' : BitVec 64 → Prop}
    (hSub0 : LkHeapStrictSub H0 H_real (rcSupp R'))
    (hle : LkHeapLeOn (HeapReach H_real (rcSupp R')) H_real H_real')
    (hRsub : ∀ q, rcSupp (rcFull R_env R) q → rcSupp R' q)
    (hSsub : ∀ q, rcSupp (rcFull R_env R) q → S' q) :
    MsStep R_env R H0 (lkHeapReachPart H_real' S') := by
  have hReachLift : ∀ q, HeapReach H0 (rcSupp (rcFull R_env R)) q → HeapReach H_real' S' q := by
    intro q hq
    induction hq with
    | root hr0 => exact TwoZoneReach.root (hSsub _ hr0)
    | @step a b ha hedge ih =>
      have haR : HeapReach H_real (rcSupp R') a :=
        heapReach_mono_root hRsub a (heapReach_mono_le_sub (lkHeapStrictSub_le hSub0) a ha)
      have hedge' : TwoZoneEdge H_real' LkPersistMap.empty a b := by
        rcases hedge with ⟨t, objs, sc, ⟨h0a, hsca, ⟨oa, hoa, ht, hcs, hpay⟩ | ⟨_, hpe, _⟩⟩, hm⟩ |
          ⟨elems, ⟨h0a, hsca, ⟨oa, ac, hoa, hcs, hpay⟩ | ⟨_, _, _, hpe, _⟩⟩, hm⟩
        · obtain ⟨oa', hoa', hpEq, htEq, hoEq, _⟩ := hle a oa haR (hSub0.1 a oa hoa)
          exact Or.inl ⟨t, objs, sc,
            ⟨h0a, hsca, Or.inl ⟨oa', hoa', htEq ▸ ht, hoEq ▸ hcs, hpEq ▸ hpay⟩⟩, hm⟩
        · cases hpe
        · obtain ⟨oa', hoa', hpEq, htEq, _, _⟩ := hle a oa haR (hSub0.1 a oa hoa)
          exact Or.inr ⟨elems, ⟨h0a, hsca, Or.inl ⟨oa', ac, hoa', htEq ▸ hcs, hpEq ▸ hpay⟩⟩, hm⟩
        · cases hpe
      exact TwoZoneReach.step ih hedge'
  intro p o hp hHo
  have hpR : HeapReach H_real (rcSupp R') p :=
    heapReach_mono_root hRsub p (heapReach_mono_le_sub (lkHeapStrictSub_le hSub0) p hp)
  obtain ⟨o', ho', h1, h2, h3, h4⟩ := hle p o hpR (hSub0.1 p o hHo)
  exact ⟨o', by unfold lkHeapReachPart; rw [ite_eq_left (hReachLift p hp)]; exact ho',
    h1, h2, h3, h4⟩

/-- Direct same-`cs` repacking of `KfTcInv` across any `H_real → H_real'` extension. -/
theorem kf_repack_sameCs_direct {bud env oc lkenv cfg rawBase extInv H_sub H_real H_real' R R' A F
    d k mF mExt mEnv dyn cs R_pin R_ext A_ext ngPfx ngIdx pfxNm lctxNodes m'}
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hC : KfCacheInv bud env oc lkenv H_real cs)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFrF : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hdisjRC : ∀ p, rawBase p = none ∨ cs.bufLive p = none)
    (hdisjEC : ∀ p, A_ext p = none ∨ cs.bufLive p = none)
    (hdisjBA : ∀ p, allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive) p = none ∨ A p = none)
    (hnd : LkHeapNoDanglingH H_real)
    (hLive : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p)
    (hcsWf : SfMemSafeCachesWf H_real R_pin cs) (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hlen : lctxNodes.length = d) (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q))) H_real H_real')
    (hRc' : LkAlgHeapInvLe cfg.M H_real'
      (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q))
    (hSub' : LkHeapStrictSub H_sub H_real'
      (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R' q)))
    (hm' : (LkTwoZoneExtInv cfg.rt H_real' LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) A) ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m') :
    KfTcInv bud env oc lkenv cfg rawBase extInv H_sub R' A F d k m' := by
  let R_tot0 : BitVec 64 → Nat := fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
    rcFull cfg.R_env R q
  have hcl0 : HeapClosed H_real (HeapReach H_real (rcSupp R_tot0)) :=
    fun _ _ hSp hedge => TwoZoneReach.step hSp hedge
  have hC' : KfCacheInv bud env oc lkenv H_real' cs :=
    kfc_cacheInv_mono_on
      (fun q hq => by dsimp only [R_tot0, msLocRc]; omega)
      (fun q hq => by dsimp only [R_tot0, msLocRc]; omega) hcsWf hle hC
  have hcsWf' : SfMemSafeCachesWf H_real' R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
      dsimp only [rcSupp, msLocRc, R_tot0] at hq ⊢; omega))
      (hle.anti fun p => heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, msLocRc, R_tot0] at hq ⊢; omega) p) hcsWf
  have hExt' : extInv H_real' R_ext A_ext mExt :=
    extMono (hle.anti fun p => heapReach_mono_root (fun q hq => by
      dsimp only [rcSupp, R_tot0] at hq ⊢; omega) p) hmExt
  have hLiveEnv0 : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
    hLive q (by dsimp only [rcSupp, rcFull, R_tot0] at hq ⊢; omega)
  have hEnv' : SfEnvCovPinned cfg H_real' mEnv :=
    sfEnvCovPinned_mono_on hnd hLiveEnv0
      (hle.anti fun p => heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, rcFull, R_tot0] at hq ⊢; omega) p) hmEnv
  have hUpDiag : ∀ x, (x ≠ 0#64 → 0 < R_tot0 x) → LkLiveObjAtH H_real' x := fun x hx => by
    by_cases h0 : x = 0#64
    · exact Or.inl h0
    · exact lkLiveObjAtH_mono_on hle (TwoZoneReach.root (hx h0)) (hLive x (hx h0))
  have hd1' : LkLiveObjAtH H_real' dyn.d1 :=
    hUpDiag dyn.d1 fun h0 => by
      dsimp only [R_tot0, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
        rcUnit]
      simp only [h0, ↓reduceIte]; omega
  have hd2' : LkLiveObjAtH H_real' dyn.d2 :=
    hUpDiag dyn.d2 fun h0 => by
      dsimp only [R_tot0, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
        rcUnit]
      simp only [h0, ↓reduceIte]; omega
  have hdn' : LkLiveObjAtH H_real' dyn.dn :=
    hUpDiag dyn.dn fun h0 => by
      dsimp only [R_tot0, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
        rcUnit]
      simp only [h0, ↓reduceIte]; omega
  have hch' : LiveLctxChainMemSafe H_real' lctxNodes dyn.head :=
    liveLctxChainMemSafe_mono_on hle hcl0 (TwoZoneReach.root (by
      dsimp only [rcSupp, R_tot0, msLocRc, rcUnit]; simp only [↓reduceIte]; omega)) hch
  have hfpEnv : LiveFootprint H_real (HeapReach H_real (rcSupp cfg.R_env)) :=
    liveFootprint_reach hnd hLiveEnv0
  have hlp' : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real' dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real' (rcSupp cfg.R_env) dyn.lpP)) := by
    rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      rw [h1] at hlps ⊢; cases lps with
      | nil => exact rfl
      | cons _ _ => rcases hlps with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    · have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H_real' :=
        hle.anti fun p => heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, rcFull, R_tot0] at hq ⊢; omega) p
      exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv (heapClosed_reach _ _) hR hlps,
        Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hng' : LiveNameIn H_real' ngPfx pfxNm := by
    have hne : ngPfx ≠ 0#64 := fun h0 => by
      subst h0; cases pfxNm <;> simp only [LiveNameIn, LkName.Realizes] at hng
      · cases hng
      · rcases hng with ⟨_, _, hc, _⟩; exact hc.1 rfl
      · rcases hng with ⟨_, _, hc, _⟩; exact hc.1 rfl
    exact liveNameIn_mono_on hle hcl0 (TwoZoneReach.root (by
      dsimp only [rcSupp, R_tot0, msLocRc, rcUnit]; simp only [↓reduceIte]; omega)) hng
  exact ⟨mF, mExt, mEnv, H_real', dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
    hC', hmF, hAF, hFrF, hExt', hEnv', hRaw, hSub', hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hRc'.1, hRc'.2.1, hRc'.2.2.1, hRc'.2.2.2.1, hRc'.2.2.2.2.1, hRc'.2.2.2.2.2.1,
    hRc'.2.2.2.2.2.2.1, hRc'.2.2.2.2.2.2.2, hcsWf', hfl, herr0, hd1', hd2', hdn',
    hlen, hch', hlp', hng', hngIdx, hm'⟩

/-- Generic `LkAlgHeapInvLe` single-step wrapper on `KfTcInv` adding 1 optional root. -/
theorem kf_algLe_add1 {bud env oc lkenv cfg rawBase extInv H R A F d k m} {P : Prop}
    (hm : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hK : ∀ (H_real : LkHeapMap) (ext : AllocMap) (R_loc : BitVec 64 → Nat)
      (F_rest : Mem 64 → Prop),
      let R_tot0 := fun q => R_loc q + rcFull cfg.R_env R q
      LkHeapStrictSub H H_real (rcSupp R_tot0) →
      LkExtFramed ext F_rest →
      LkAlgHeapInvLe cfg.M H_real R_tot0 →
      (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty ext ⋆ F_rest) m →
      (∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H_real (rcSupp R_tot0)) H_real H' →
        LkAlgHeapInvLe cfg.M H' (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r) →
        LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) →
        (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty ext ⋆ F_rest) m' →
        ∃ H'_sub, MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H'_sub) ∧
          LkHeapStrictSub H'_sub H' (rcSupp (if r = 0#64 then R_tot0 else rcAdd1 R_tot0 r)) ∧
          KfTcInv bud env oc lkenv cfg rawBase extInv H'_sub
            (if r = 0#64 then R else rcAdd1 R r) A F d k m') → P) : P := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFrF, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
    hlp, hng, hngIdx, hmem⟩
  let R_loc := fun q => msLocRc dyn cs R_pin ngPfx q + R_ext q
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ext := allocMapUnion A_base A
  let F_rest := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hFr : LkExtFramed ext F_rest := msReachEx_extFramed hRaw (extFramed hmExt) hcsWf hFrF
  refine hK H_real ext R_loc F_rest hSub hFr ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    hmem fun r H' m' hle hSt' hB' hm' => ?_
  have hEqR : (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R q
      else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r) =
      fun q => R_loc q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q := by
    by_cases hr0 : r = 0#64
    · simp only [hr0, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]; exact khd_rcAdd1_eq R_loc cfg.R_env R r
  let H'_sub := lkHeapReachPart H'
    (rcSupp (if r = 0#64 then fun q => R_loc q + rcFull cfg.R_env R q
      else rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) r))
  have hSub' := lkHeapReachPart_strictSub hB'
  have hMs : MsStep cfg.R_env R H H'_sub :=
    kfc_strictSub_msStep hSub hle
      (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
      (fun q hq => by
        by_cases hr0 : r = 0#64
        · simp only [hr0, ↓reduceIte, rcSupp]; dsimp only [rcSupp] at hq; omega
        · simp only [hr0, ↓reduceIte, rcSupp, rcAdd1]; dsimp only [rcSupp] at hq
          split <;> omega)
  exact ⟨H'_sub, msStep_mask hMs, hSub',
    kf_repack_sameCs_direct extMono hC hmF hAF hFrF hmExt hmEnv hRaw hdisjRE hdisjRC hdisjEC
      hdisjBA hnd hLive hcsWf hfl herr0 hlen hch hlp hng hngIdx hle
      (hEqR ▸ hSt') (hEqR ▸ hSub') hm'⟩

end

/-! ## 3. Exact Binder-Free Key Equality for `kfExpectedTy` -/

private def kfcNoBinders : LkExpr → Prop
  | .sort _ | .const _ _ | .lit _ => True
  | .app f a => kfcNoBinders f ∧ kfcNoBinders a
  | _ => False

private theorem kfc_eqv_eq_of_noBinders :
    ∀ {e1 e2 : LkExpr}, kfcNoBinders e2 → e1.eqv e2 = true → e1 = e2 := by
  intro e1 e2; induction e2 generalizing e1 with
  | sort u =>
    intro _ h; cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; rfl
  | const nm us =>
    intro _ h; cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; rw [h.1, h.2]
  | lit l =>
    intro _ h; cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; rfl
  | app f a ihf iha =>
    rintro ⟨hf, ha⟩ h
    cases e1 <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
    rw [ihf hf h.1, iha ha h.2]
  | _ => intro h; exact False.elim h

private theorem kfc_expectedTy_noBinders :
    ∀ {e ty : LkExpr}, kfExpectedTy e = some ty → kfcNoBinders e := by
  intro e ty h
  have hLit : ∀ {a x : LkExpr}, (match a with | .lit (.natVal _) => some x | _ => none) = some ty →
      kfcNoBinders a := fun {a _} hm => by
    cases a with | lit l => cases l <;> simp at hm; trivial | _ => simp at hm
  have hLit2 : ∀ {a : LkExpr},
      (match a with | .lit (.natVal n) => some (kfUnsatValTy n) | _ => none) = some ty →
      kfcNoBinders a := fun {a} hm => by
    cases a with | lit l => cases l <;> simp at hm; trivial | _ => simp at hm
  cases e with
  | sort _ | const _ _ | lit _ => trivial
  | app f a =>
    unfold kfExpectedTy at h; dsimp only at h
    split at h
    · rename_i hf; simp only [beq_iff_eq] at hf; subst hf; exact ⟨trivial, hLit h⟩
    · split at h
      · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]; exact ⟨trivial, trivial⟩
      · split at h
        · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]
          exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
        · split at h
          · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]
            exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩
          · split at h
            · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]
              exact ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩, trivial⟩
            · split at h
              · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]
                exact ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, trivial⟩⟩,
                  trivial⟩, trivial⟩
              · split at h
                · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc.1, hc.2]
                  exact ⟨trivial, trivial⟩
                · split at h
                  · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc]
                    split at h
                    · rename_i ha; simp only [beq_iff_eq] at ha; rw [ha]
                      exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
                        ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩⟩
                    · exact ⟨⟨trivial, trivial⟩, hLit h⟩
                  · split at h
                    · rename_i hc; simp only [beq_iff_eq] at hc; rw [hc]
                      exact ⟨⟨⟨trivial, trivial⟩, ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
                        ⟨trivial, trivial⟩⟩, trivial⟩, trivial⟩⟩, hLit h⟩
                    · rcases f with _ | _ | _ | _ | ⟨nm, us⟩ | ⟨f1, f2⟩ | _ | _ | _ | _ | _ | _ <;>
                        try (simp at h)
                      · rcases us with _ | ⟨u1, us1⟩ <;> try (simp at h)
                        rcases u1 with _ | u0 | _ | _ | _ <;> try (simp at h)
                        rcases u0 with _ | _ | _ | _ | _ <;> try (simp at h)
                        rcases us1 with _ | _ <;> try (simp at h)
                        rw [h.1.2]; exact ⟨trivial, trivial⟩
                      · rcases f1 with _ | _ | _ | _ | ⟨nm, us⟩ | ⟨f11, f12⟩ |
                          _ | _ | _ | _ | _ | _ <;> try (simp at h)
                        · rcases us with _ | ⟨u1, us1⟩ <;> try (simp at h)
                          rcases u1 with _ | u0 | _ | _ | _ <;> try (simp at h)
                          rcases u0 with _ | _ | _ | _ | _ <;> try (simp at h)
                          rcases us1 with _ | _ <;> try (simp at h)
                          rw [h.1.2]; exact ⟨⟨trivial, trivial⟩, hLit2 h.2⟩
                        · rcases f11 with _ | _ | _ | _ | ⟨nm, us⟩ | _ | _ | _ | _ | _ | _ | _ <;>
                            try (simp at h)
                          rcases us with _ | ⟨u1, us1⟩ <;> try (simp at h)
                          rcases u1 with _ | u0 | _ | _ | _ <;> try (simp at h)
                          rcases u0 with _ | _ | _ | _ | _ <;> try (simp at h)
                          rcases us1 with _ | _ <;> try (simp at h)
                          rcases f2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | l | _ | _ <;>
                            try (simp at h)
                          rcases l with _ | _ <;> try (simp at h)
                          rw [h.1.2]; exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hLit h.2⟩
  | _ => simp [kfExpectedTy] at h

public section

/-- Any expression `.eqv` to a key in `kfExpectedTy` is syntactically identical to it! -/
theorem kf_eqv_eq_of_expectedTy {kE eE tyE : LkExpr}
    (hTy : kfExpectedTy eE = some tyE) (hEqv : kE.eqv eE = true) : kE = eE :=
  kfc_eqv_eq_of_noBinders (kfc_expectedTy_noBinders hTy) hEqv

/-! ## 4. Sound Cache Lookup (`kf_mapFind_infer_ok`, `kf_mapFind_whnfEmpty_ok`,
`kf_psetContains_defEq_ok`) -/

/-- Sound `lk_expr_map_find` on `.infer` or `.inferOnly` preserving `KfTcInv`:
if `hit ≠ 0#64 ∧ hit ≠ 2#64`, then `LiveExprIn H hit vE ∧ kfExpectedTy eE = some vE`! -/
theorem kf_mapFind_infer_ok {bud env oc lkenv cfg rawBase extInv H R A F d k}
    {slot : SfCacheSlot} (hSlot : slot = .infer ∨ slot = .inferOnly)
    {e eE m} {Q : Post [i64]}
    (hm : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' →
      (hit ≠ 0#64 → hit ≠ 2#64 → ∃ vE, LiveExprIn H hit vE ∧ kfExpectedTy eE = some vE) →
      Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (cfg.rt, cfg.pool, slot.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ms := sfGetMap cs slot
  have hmsW : ms.Wf := by
    rcases hSlot with rfl | rfl
    · exact hcsWf.1
    · exact hcsWf.2.2.2.1
  have hmsC : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ kE vE, LiveExprIn H_real ent.key kE ∧ LiveExprIn H_real ent.val vE ∧
        kfExpectedTy kE = some vE := by
    rcases hSlot with rfl | rfl
    · exact hC.1
    · exact hC.2.1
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
      ∃ kE vE, LiveExprIn H ent.key kE ∧ LiveExprIn H ent.val vE ∧
        kfExpectedTy kE = some vE := fun ent hmE hsE => by
    obtain ⟨kE, vE, hk, hv, hty⟩ := hmsC ent hmE hsE
    obtain ⟨hkPos, hvPos⟩ := kfc_mapSlotRc_pos_of_mem hmE hsE
    have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.key :=
      TwoZoneReach.root (by
        have h2 := kfc_mapRc_ge_slot cs slot ent.key
        unfold rcSupp msLocRc; dsimp only [ms] at hkPos h2 ⊢; omega)
    have hvR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) ent.val :=
      TwoZoneReach.root (by
        have h2 := kfc_mapRc_ge_slot cs slot ent.val
        unfold rcSupp msLocRc; dsimp only [ms] at hvPos h2 ⊢; omega)
    exact ⟨kE, vE, liveExprIn_of_strictSub hSub hkR hk, liveExprIn_of_strictSub hSub hvR hv, hty⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn (lkExprSubHeap H) p ke then Classical.choose h else .bvar 0
  refine ⟨cfg.M, lkExprSubHeap H, H_real, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs,
    ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      obtain ⟨kE, _, hk, _, _⟩ := hEntInH ent hmE hsE
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) ent.key ke := ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    have hcore' := lkZoneCore_pack { w0 with regs := regs' }
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
    rw [hsetEq] at h3
    exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3⟩
  refine hQ ret m' hmInv' fun h0 h2 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h2
  · obtain ⟨kE, vE, hk, hv, hty⟩ := hEntInH ent hmE hsE
    have hkeyEq : keyOf ent.key = kE := by
      have hex : ∃ ke, LiveExprIn (lkExprSubHeap H) ent.key ke := ⟨kE, lkExprSubHeap_liveExpr hk⟩
      dsimp only [keyOf]; rw [dite_eq_left hex]
      exact lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf)
        (liveExprIn_mono (lkHeapStrictSub_le hSub)
          (lkExprSubHeap_liveExpr_rev (Classical.choose_spec hex)))
        (liveExprIn_mono (lkHeapStrictSub_le hSub) hk)
    rw [hkeyEq] at heqv
    have hEqE : eE = kE :=
      kf_eqv_eq_of_expectedTy hty (lkExpr_eqv_symm _ _ heqv)
    exact ⟨vE, hv, hEqE ▸ hty⟩

/-- Empty-`mWhnf` `lk_expr_map_find` on `KfTcInv`: returns ONLY `0#64` (miss) or `2#64` (OOM)! -/
theorem kf_mapFind_whnfEmpty_ok {bud env oc lkenv cfg rawBase extInv H R A F d k e eE m}
    {Q : Post [i64]}
    (hm : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ hit m', (hit = 0#64 ∨ hit = 2#64) →
      KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' → Q (hit, ()) m') :
    lkExprMapFindRcLeSpec (cfg.rt, cfg.pool, SfCacheSlot.whnf.addr cfg.st, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ms := sfGetMap cs .whnf
  have hmsEmp : ms.cap = 0#64 ∧ ms.es = [] := hC.2.2.1
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestMapMem cs .whnf cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ms.mem (SfCacheSlot.whnf.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus .whnf (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (SfCacheSlot.whnf.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprMapHdrMem (SfCacheSlot.whnf.addr cfg.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  refine ⟨cfg.M, lkExprSubHeap H, H_real, (fun _ => .bvar 0), eE, w0.regs, w0.live, w0.rm,
    w0.addrs, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR, lkExprSubHeap_liveExpr he,
    fun hc0 _ => absurd hmsEmp.1 hc0,
    fun ret regs' m' _ hm' hret => ?_⟩
  have hmInv' : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    have hcore' := lkZoneCore_pack { w0 with regs := regs' }
      (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (SfCacheSlot.whnf.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ms.mem (SfCacheSlot.whnf.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_map_unfocus .whnf (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3⟩
  rcases hret with rfl | rfl | ⟨ent, hmE, _⟩
  · exact hQ 0#64 m' (Or.inl rfl) hmInv'
  · exact hQ 2#64 m' (Or.inr rfl) hmInv'
  · rw [hmsEmp.2] at hmE; cases hmE

/-- Sound `lk_expr_pset_contains` on `.defEq` preserving `KfTcInv`:
if `r = 1#32`, then `∃ a' b' T, TrExprS ... ∧ IsDefEqCastB ... a' b' T`! -/
theorem kf_psetContains_defEq_ok {bud env oc lkenv cfg rawBase extInv H R A F d k a aE b bE m}
    {Q : Post [i32]}
    (hm : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r m', KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' →
      (r ≠ 0#32 → r ≠ 2#32 → ∃ a' b' T,
        TrExprS env lkenv [] .empty aE a' ∧ TrExprS env lkenv [] .empty bE b' ∧
        IsDefEqCastB (fun k => k ≤ 8) bud env oc 0 (fun _ => 0) [] a' b' T) →
      Q (r, ()) m') :
    lkExprPsetContainsRcLeSpec (cfg.rt, cfg.pool, SfPsetSlot.defEq.addr cfg.st, a, b, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let ps := sfGetPset cs .defEq
  have hpsW : ps.Wf := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w6, _⟩; exact w6
  have hpsS : SfPsetSemOk (SfMemSafePairOk H_real) ps.es := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s6, _⟩; exact s6
  have hpsR : ∀ e ∈ ps.es, e.state ≠ 0#64 →
      HeapReach H_real (rcSupp R_pin) e.a ∧ HeapReach H_real (rcSupp R_pin) e.b := by
    rcases hcsWf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r6, _⟩; exact r6
  let TcTail : Mem 64 → Prop :=
    msTcFixedMem cfg dyn ngPfx ngIdx ⋆ sfRestPsetMem cs .defEq cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  have hmFocus : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
      (ps.mem (SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_pset_focus .defEq (by fperm hmem : (cs.mem cfg.st ⋆ _) m)
    dsimp only [TcTail, ps]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.rt H_real [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ps.mem (SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.rt w0.rm ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkExprPsetHdrMem (SfPsetSlot.defEq.addr cfg.st) ps.entries ps.cap ps.len ⋆
      lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
  have hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap :=
    fun p o hp => (w0.objWf p o (Or.inl hp)).2.2.2.2.2.1
  have hwf0 : LkMapHeapRcWfLe cfg.M w0.live (lkExprSubHeap H) H_real w0.addrs :=
    ⟨w0.nd, w0.domH, fun p o hp => hSub.1 p o (lkExprSubHeap_sub p o hp),
     lkExprSubHeap_tcWf hSub hwf hnd hpayWf hmd, fun p o hp =>
      let hw := w0.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsSz p o hp,
       hw.2.2.2.2.2.2⟩⟩
  let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ e, LiveExprIn (lkExprSubHeap H) p e then Classical.choose h else .bvar 0
  have hPinToTot : ∀ p, HeapReach H_real (rcSupp R_pin) p →
      HeapReach H_real (rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) p := fun p hp =>
    heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; unfold msLocRc; dsimp only; omega)
      p hp
  refine ⟨cfg.M, lkExprSubHeap H, H_real, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs,
    ps.entries, ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0,
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩, hmR,
    lkExprSubHeap_liveExpr ha, lkExprSubHeap_liveExpr hb,
    fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
      obtain ⟨ea', eb', ha'R, hb'R⟩ := hpsS ent hmE hsE
      obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
      have ha' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) ha'R)
      have hb' := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) hb'R)
      have h1 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.a e := ⟨ea', ha'⟩
      have h2 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.b e := ⟨eb', hb'⟩
      dsimp only [exprOf]; rw [dite_eq_left h1, dite_eq_left h2]
      exact ⟨Classical.choose_spec h1, Classical.choose_spec h2⟩⟩,
    fun r regs' m' _ hm' hret => ?_⟩
  have hmInv' : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m' := by
    have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
    have hcore' := lkZoneCore_pack { w0 with regs := regs' }
      (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)
      (by dsimp only [LkZoneCoreData.mem, Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
    have hmExt' : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (ps.mem (SfPsetSlot.defEq.addr cfg.st) ⋆ TcTail)) m' :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩
    have h3 := sfTcCaches_pset_unfocus .defEq (by dsimp only [TcTail] at hmExt'; fperm hmExt')
    exact ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
      hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
      hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      hlp, hng, hngIdx, by fperm h3⟩
  refine hQ r m' hmInv' fun hr0 hr2 => ?_
  rcases hret with rfl | rfl | ⟨_, ent, hmE, hsE, hpair⟩
  · exact absurd rfl hr0
  · exact absurd rfl hr2
  · obtain ⟨ea0, eb0, a', b', T, hea0, heb0, hta, htb, hdef⟩ := hC.2.2.2.2 ent hmE hsE
    obtain ⟨hra, hrb⟩ := hpsR ent hmE hsE
    have hEa : exprOf ent.a = ea0 := by
      have haH := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hra) hea0)
      have h1 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.a e := ⟨ea0, haH⟩
      dsimp only [exprOf]; rw [dite_eq_left h1]
      exact lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf)
        (liveExprIn_mono (lkHeapStrictSub_le hSub)
          (lkExprSubHeap_liveExpr_rev (Classical.choose_spec h1))) hea0
    have hEb : exprOf ent.b = eb0 := by
      have hbH := lkExprSubHeap_liveExpr (liveExprIn_of_strictSub hSub (hPinToTot _ hrb) heb0)
      have h2 : ∃ e, LiveExprIn (lkExprSubHeap H) ent.b e := ⟨eb0, hbH⟩
      dsimp only [exprOf]; rw [dite_eq_left h2]
      exact lkExpr_realizes_det (lkHeapWf_twoZoneWf hwf)
        (liveExprIn_mono (lkHeapStrictSub_le hSub)
          (lkExprSubHeap_liveExpr_rev (Classical.choose_spec h2))) heb0
    rw [hEa, hEb] at hpair
    rcases hpair with ⟨haE, hbE⟩ | ⟨haE, hbE⟩
    · exact ⟨a', b', T, trExprS_of_eqv haE hta, trExprS_of_eqv hbE htb, hdef⟩
    · exact ⟨b', a', T, trExprS_of_eqv hbE htb, trExprS_of_eqv haE hta, .symm hdef⟩

/-! ## 5. Arbitrary-Capacity Sound `.infer`/`.inferOnly` Map Insertion (`kf_mapInsert_infer_ok`) -/

end

private theorem kfc_mapInsert_after_ok {bud env oc lkenv cfg rawBase extInv H R A F d k}
    {slot : SfCacheSlot} (hSlot : slot = .infer ∨ slot = .inferOnly)
    {kE kEE vVal vEE : _} {Q : Post [i32]}
    {mF mExt mEnv : Mem 64} {H_real : LkHeapMap} {dyn : SfTcDyn} {cs : SfTcCaches}
    {R_pin R_ext : BitVec 64 → Nat} {A_ext : AllocMap}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {lctxNodes : List (BitVec 64)}
    (hC : KfCacheInv bud env oc lkenv H_real cs)
    (hmF : F mF) (hAF : AllocFramedIn A mF) (hFr : LkExtFramed A (Eq mF))
    (hmExt : extInv H_real R_ext A_ext mExt) (hmEnv : SfEnvCovPinned cfg H_real mEnv)
    (hRaw : RawBaseFramedIn cfg rawBase mEnv)
    (hSub : LkHeapStrictSub H H_real
      (rcSupp (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p)))
    (hdisjRE : ∀ p, rawBase p = none ∨ A_ext p = none)
    (hwf : LkHeapWf H_real) (hnd : LkHeapNoDanglingH H_real)
    (hmd : ∀ p ex, LiveExprIn H_real p ex → lkMDataDepth ex ≤ cfg.M ∧ LkExprEmptyMData ex)
    (hmpz : LkHeapMpzWf H_real) (hmpzLe : LkHeapMpzBoundLe H_real)
    (hcsSz : ∀ p o, H_real p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H_real
      (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p))
    (hLive : ∀ p, rcSupp (fun q => (msLocRc dyn cs R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q) p → LkLiveObjAtH H_real p)
    (hfl : dyn.fl.toNat ≤ k)
    (herr0 : dyn.err = 0#32 → dyn.d1 = 0#64 ∧ dyn.d2 = 0#64 ∧ dyn.dn = 0#64)
    (hd1 : LkLiveObjAtH H_real dyn.d1) (hd2 : LkLiveObjAtH H_real dyn.d2)
    (hd3 : LkLiveObjAtH H_real dyn.dn) (hlen : lctxNodes.length = d)
    (hch : LiveLctxChainMemSafe H_real lctxNodes dyn.head)
    (hlp : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H_real dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H_real (rcSupp cfg.R_env) dyn.lpP)))
    (hng : LiveNameIn H_real ngPfx pfxNm) (hngIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hpayWf : ∀ p o, H_real p = some o → o.pay.Wf o.hdr o.cap)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hkLive : LiveExprIn H kE kEE) (hvLive : LiveExprIn H vVal vEE)
    (hExp : kfExpectedTy kEE = some vEE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      KfTcInv bud env oc lkenv cfg rawBase extInv H' R A F d k m' → Q (r, ()) m')
    (msA : SfMapState) (mA : Mem 64)
    (wA : LkZoneCoreData cfg.rt H_real [] LkHeapMap.empty 0
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext
        (sfSetMap cs slot msA).bufLive)) A) 0)
    (hdisjRCA : ∀ p, rawBase p = none ∨ (sfSetMap cs slot msA).bufLive p = none)
    (hdisjECA : ∀ p, A_ext p = none ∨ (sfSetMap cs slot msA).bufLive p = none)
    (hdisjBAA : ∀ p, allocMapUnion rawBase
      (allocMapUnion A_ext (sfSetMap cs slot msA).bufLive) p = none ∨ A p = none)
    (hrcEqA : sfTcCachesMapRc (sfSetMap cs slot msA) = sfTcCachesMapRc cs)
    (hcsA : SfMemSafeCachesWf H_real R_pin (sfSetMap cs slot msA))
    (hCA : ∀ ent ∈ msA.es, ent.state ≠ 0#32 →
      ∃ ke ve, LiveExprIn H_real ent.key ke ∧ LiveExprIn H_real ent.val ve ∧
        kfExpectedTy ke = some ve)
    (hneA : msA.entries ≠ 0#64) (hcapA : msA.cap ≠ 0#64) (hlenLt : msA.len.toNat < msA.cap.toNat)
    (hmA : (MultiHeapInv cfg.rt wA.regs wA.live ⋆ lkHeapObjsMem H_real wA.addrs ⋆
      lkRtMetaMem cfg.rt wA.rm ⋆ lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      msA.mem (slot.addr cfg.st) ⋆ (sfRestMapMem cs slot cfg.st ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) mA) :
    lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool (slot.addr cfg.st)
      kE vVal mA Q := by
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  have hkLiveR : LiveExprIn H_real kE kEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hkLive
  have hvLiveR : LiveExprIn H_real vVal vEE := liveExprIn_mono (lkHeapStrictSub_le hSub) hvLive
  have hSetC : ∀ {msX : SfMapState},
      (∀ ent ∈ msX.es, ent.state ≠ 0#32 →
        ∃ ke ve, LiveExprIn H_real ent.key ke ∧ LiveExprIn H_real ent.val ve ∧
          kfExpectedTy ke = some ve) →
      KfCacheInv bud env oc lkenv H_real (sfSetMap cs slot msX) := fun hX => by
    rcases hSlot with rfl | rfl
    · exact ⟨hX, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩
    · exact ⟨hC.1, hX, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩
  let Ftc : Mem 64 → Prop := msTcFixedMem cfg dyn ngPfx ngIdx ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF
  let TcTail : Mem 64 → Prop := sfRestMapMem cs slot cfg.st ⋆ Ftc
  let csA := sfSetMap cs slot msA
  have hmsEq : sfGetMap csA slot = msA := by cases slot <;> rfl
  have hmsAW : msA.Wf := by rcases hSlot with rfl | rfl; exact hcsA.1; exact hcsA.2.2.2.1
  have hmsAZ : SfMapState01 msA.es := by
    rcases hSlot with rfl | rfl; exact hcsA.2.1; exact hcsA.2.2.2.2.1
  have hmsAS : SfMapSemOk (SfMemSafePairOk H_real) msA.es := by
    rcases hSlot with rfl | rfl; exact hcsA.2.2.1; exact hcsA.2.2.2.2.2.1
  have hmsASl : SfMapSlabWf msA := by
    rcases hcsA with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      sl1, sl2, _⟩
    rcases hSlot with rfl | rfl; exact sl1; exact sl2
  have hcsSetId : ∀ msB, sfSetMap csA slot msB = sfSetMap cs slot msB := fun _ => by
    cases slot <;> rfl
  let FtailA : Mem 64 → Prop :=
    lkDelStackMem wA.rm [] wA.dsRest wA.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, huA, hdA, hmMH, hmR⟩ := sep_iff.mp (by
    unfold SfMapState.mem at hmA; dsimp only [FtailA, TcTail, Ftc]; fperm hmA :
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
    obtain ⟨hkPos, _⟩ := kfc_mapSlotRc_pos_of_mem he hs
    have hkR : HeapReach H_real (rcSupp (fun q => (msLocRc dyn csA R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env R q)) e.key :=
      TwoZoneReach.root (by
        have h2 := kfc_mapRc_ge_slot csA slot e.key
        rw [hmsEq] at h2; unfold rcSupp msLocRc; dsimp only; omega)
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
    msA.entries, msA.cap, msA.len, msA.es, msA.allocCap, FtailA, mR, hwfA, hcapA, hneA,
    (hmsAW.2.2.2 hneA).1, (hmsAW.2.2.2 hneA).2.1, sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩,
    hmR, lkExprSubHeap_liveExpr hkLive, hSlotKeys,
    fun regs' m' _ hm' => by
      have hExt' := mkExt regs' m' hm'
      have hmCs := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hExt'; fperm hExt')
      exact hQ 2#32 H m' (msStep_refl _ _ _)
        ⟨mF, mExt, mEnv, H_real, dyn, csA, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hSetC hCA, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubA, hdisjRE, hdisjRCA, hdisjECA,
         hdisjBAA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hStA.2.2.2.2.2.2.1, hLiveA, hcsA, hfl,
         herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
         by dsimp only [Ftc, csA, extOf] at hmCs ⊢; fperm hmCs⟩,
    fun dst hdst regs' m2 hst0 _ hm2 => ?_,
    fun dst hdst regs' m2 hstNe hkh heqv _ hm2 => ?_⟩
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
      refine ⟨by dsimp only [msNew]; omega, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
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
    have hCNew0 : ∀ ent ∈ msNew.es, ent.state ≠ 0#32 →
        ∃ ke ve, LiveExprIn H_real ent.key ke ∧ LiveExprIn H_real ent.val ve ∧
          kfExpectedTy ke = some ve := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msNew, List.getElem_set_self]
        exact ⟨kEE, vEE, hkLiveR, hvLiveR, hExp⟩
      · simp only [msNew, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact hCA (msA.es[j]'(by simp [msNew] at hj; omega)) (List.getElem_mem _) hst
    have hcsNew0 : SfMemSafeCachesWf H_real R_pin csNew := by
      dsimp only [csNew]; rw [← hcsSetId msNew]
      exact kfc_wf_setMap slot msNew hcsA hWNew hZNew hSNew0 hmsASl
    have hblNew : csNew.bufLive = csA.bufLive := by
      dsimp only [csNew]; rw [← hcsSetId msNew]
      exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
    have hrcNewEq : sfTcCachesMapRc csNew = rcAdd1 (rcAdd1 (sfTcCachesMapRc csA) kE) vVal := by
      have hlenIgn : sfTcCachesMapRc csNew = sfTcCachesMapRc (sfSetMap csA slot
          { msA with es := msA.es.set dst ⟨kE, vVal, lkDataHash kEE.data, 1#32⟩ }) := by
        cases slot <;> rfl
      rw [hlenIgn]
      exact sfTcCaches_mapRc_update_empty csA slot hdst hst0 kE vVal _ (fun _ => by rw [hmsEq])
    have hSt2Eq : rcAdd1 (rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env R p) kE) vVal =
        fun p => (msLocRc dyn csNew R_pin ngPfx p + R_ext p) + rcFull cfg.R_env R p := by
      funext p; simp only [msLocRc]; rw [hrcNewEq]; simp only [rcAdd1]; omega
    have hB2Raw := kfc_mpzOnReach_incAtN_pair_real hSubA hwf hpayWf hmpzLe
      (liveExprIn_liveObjAtH hkLive) (liveExprIn_liveObjAtH hvLive)
    have hB2 : LkHeapMpzBoundWfOnReach H2
        (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env R q)) :=
      kfc_mpzOnReach_mono_roots hB2Raw fun q hq => by
        rw [← hSt2Eq] at hq
        by_cases hqv : q = vVal
        · exact Or.inr (Or.inr hqv)
        · by_cases hqk : q = kE
          · exact Or.inr (Or.inl hqk)
          · left; unfold rcSupp rcAdd1 at hq; simp only [hqv, hqk, ↓reduceIte] at hq; exact hq
    let H2_sub := lkHeapReachPart H2
      (rcSupp (fun q => (msLocRc dyn csNew R_pin ngPfx q + R_ext q) + rcFull cfg.R_env R q))
    have hSub2 := lkHeapReachPart_strictSub hB2
    have hst2 : MsStep cfg.R_env R H H2_sub :=
      kfc_strictSub_msStep hSubA hle2.to_on
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
        (fun q hq => by
          rw [← hSt2Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only
          split <;> split <;> omega)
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
    exact hQ 1#32 H2_sub m5 (msStep_mask hst2)
      (kf_repack_sameCs_direct extMono (hSetC hCNew0) hmF hAF hFr hmExt hmEnv hRaw hdisjRE
        (hblNew.symm ▸ hdisjRCA) (hblNew.symm ▸ hdisjECA) (hblNew.symm ▸ hdisjBAA)
        hnd hLiveNew0 hcsNew0 hfl herr0 hlen hch hlp hng hngIdx hle2.to_on
        (hSt2Eq ▸ hSt2) hSub2 hm5Cs)
  · have hm2Ext := mkExt regs' m2 hm2
    refine lkAlgLe_inc hStA (liveExprIn_liveObjAtH hvLiveR) hm2Ext fun m3 hle1 hSt1 hm3 => ?_
    let H1 := H_real.incAtN vVal 1
    refine ⟨LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ TcTail,
      by unfold SfMapState.mem at hm3; fperm hm3, fun m4 hm4 => ?_⟩
    let ent := msA.es[dst]'hdst
    let msUpd : SfMapState := { msA with es := msA.es.set dst { ent with val := vVal } }
    let csUpd := sfSetMap cs slot msUpd
    have hWUpd : msUpd.Wf := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmsAW.2.2.2 hneA
      refine ⟨hmsAW.1, hmsAW.2.1, fun h0 => absurd h0 hneA, fun _ =>
        ⟨by simp [msUpd, h1], h2, by
          dsimp only [msUpd, ent]; rw [mapCountUsed_set_used]; exact h3, h4, h5, h6⟩⟩
    have hZUpd : SfMapState01 msUpd.es := fun e he => by
      rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msUpd, List.getElem_set_self]
        exact hmsAZ ent (List.getElem_mem hdst)
      · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)]
        exact hmsAZ (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _)
    have hEntKeyLiveR : LiveExprIn H_real ent.key (keyOf ent.key) :=
      liveExprIn_mono (lkHeapStrictSub_le hSub)
        (lkExprSubHeap_liveExpr_rev (hSlotKeys ent (List.getElem_mem hdst) hstNe hkh))
    have hKeyEq : keyOf ent.key = kEE := kf_eqv_eq_of_expectedTy hExp heqv
    have hSUpd0 : SfMapSemOk (SfMemSafePairOk H_real) msUpd.es := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msUpd, List.getElem_set_self]
        exact ⟨keyOf ent.key, vEE, hEntKeyLiveR, hvLiveR⟩
      · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact hmsAS (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst
    have hCUpd0 : ∀ e ∈ msUpd.es, e.state ≠ 0#32 →
        ∃ ke ve, LiveExprIn H_real e.key ke ∧ LiveExprIn H_real e.val ve ∧
          kfExpectedTy ke = some ve := by
      intro e he hst; rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hjd : j = dst
      · subst hjd; simp only [msUpd, List.getElem_set_self]
        exact ⟨kEE, vEE, hKeyEq ▸ hEntKeyLiveR, hvLiveR, hExp⟩
      · simp only [msUpd, List.getElem_set_ne (Ne.symm hjd)] at hst ⊢
        exact hCA (msA.es[j]'(by simp [msUpd] at hj; omega)) (List.getElem_mem _) hst
    have hcsUpd0 : SfMemSafeCachesWf H_real R_pin csUpd := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact kfc_wf_setMap slot msUpd hcsA hWUpd hZUpd hSUpd0 hmsASl
    have hblUpd : csUpd.bufLive = csA.bufLive := by
      dsimp only [csUpd]; rw [← hcsSetId msUpd]
      exact sfTcCaches_bufLive_same_map (by rw [hmsEq]) (by rw [hmsEq])
    have hrcUpdEq : rcAdd1 (sfTcCachesMapRc csA) vVal =
        rcAdd1 (sfTcCachesMapRc csUpd) ent.val := by
      have heq1 : sfTcCachesMapRc csUpd = sfTcCachesMapRc (sfSetMap csA slot msUpd) := by
        dsimp only [csUpd]; rw [← hcsSetId msUpd]
      rw [heq1]
      exact (sfTcCaches_mapRc_update_overwrite csA slot hdst hstNe vVal
        (fun _ => by rw [hmsEq])).symm
    have hSt1Eq : rcAdd1 (fun p => (msLocRc dyn csA R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env R p) vVal =
        fun p => (msLocRc dyn csUpd R_pin ngPfx p + R_ext p) +
          rcFull cfg.R_env (rcAdd1 R ent.val) p := by
      funext p; have h1p := congrFun hrcUpdEq p
      by_cases hpv : p = vVal <;> by_cases hpe : p = ent.val <;>
        simp only [msLocRc, rcFull, rcAdd1, hpv, hpe, ↓reduceIte] at h1p ⊢ <;> omega
    have hB1Raw := lkHeapMpzBoundWfOnReach_of_incAtN hSubA hwf hpayWf hmpzLe
      (liveExprIn_liveObjAtH hvLive)
    have hB1 : LkHeapMpzBoundWfOnReach H1
        (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
          rcFull cfg.R_env (rcAdd1 R ent.val) q)) :=
      kfc_mpzOnReach_mono_roots hB1Raw fun q hq => by
        rw [← hSt1Eq] at hq
        by_cases hqv : q = vVal
        · exact Or.inr hqv
        · left; unfold rcSupp rcAdd1 at hq; simp only [hqv, ↓reduceIte] at hq; exact hq
    let H1_sub := lkHeapReachPart H1
      (rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env (rcAdd1 R ent.val) q))
    have hSub1 := lkHeapReachPart_strictSub hB1
    have hst1 : MsStep cfg.R_env R H H1_sub :=
      kfc_strictSub_msStep hSubA hle1.to_on
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
        (fun q hq => by
          rw [← hSt1Eq]; unfold rcSupp at hq ⊢; unfold rcAdd1; dsimp only; split <;> omega)
    have hm4Cs : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csUpd.bufLive) ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ csUpd.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))
        m4 := by
      rw [hblUpd]
      have h1 := sfTcCaches_map_unfocus slot (by
        unfold SfMapState.mem; dsimp only [msUpd, ent]; dsimp only [TcTail] at hm4; fperm hm4 :
        (msUpd.mem (slot.addr cfg.st) ⋆ sfRestMapMem cs slot cfg.st ⋆
          (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (extOf csA.bufLive) ⋆ Ftc)) m4)
      dsimp only [csUpd, Ftc, extOf] at h1 ⊢; fperm h1
    have hLiveUpd0 : ∀ p, rcSupp (fun q => (msLocRc dyn csUpd R_pin ngPfx q + R_ext q) +
        rcFull cfg.R_env (rcAdd1 R ent.val) q) p → LkLiveObjAtH H_real p := fun p hp => by
      rw [← hSt1Eq] at hp; by_cases hpv : p = vVal
      · subst hpv; exact liveExprIn_liveObjAtH hvLiveR
      · exact hLiveA p (by simp only [rcSupp, rcAdd1, hpv, ↓reduceIte] at hp ⊢; omega)
    have hInv4 : KfTcInv bud env oc lkenv cfg rawBase extInv H1_sub (rcAdd1 R ent.val)
        A F d k m4 :=
      kf_repack_sameCs_direct extMono (hSetC hCUpd0) hmF hAF hFr hmExt hmEnv hRaw hdisjRE
        (hblUpd.symm ▸ hdisjRCA) (hblUpd.symm ▸ hdisjECA) (hblUpd.symm ▸ hdisjBAA)
        hnd hLiveUpd0 hcsUpd0 hfl herr0 hlen hch hlp hng hngIdx hle1.to_on
        (hSt1Eq ▸ hSt1) hSub1 hm4Cs
    rcases hInv4 with ⟨mF4, mE4, mEnv4, Hr4, dy4, cs4, Rp4, Re4, Ae4, np4, ni4, pn4, nd4, hC4,
      hmF4, hAF4, hFr4, hmExt4, hmEnv4, hRaw4, hSub4, hRE4, hRC4, hEC4, hBA4,
      hwf4, hnd4, hmd4, hmpz4, hmpzLe4, hcsSz4, hrc4, hLive4, hcsWf4, hfl4, herr4,
      hd14, hd24, hd34, hlen4, hch4, hlp4, hng4, hngIdx4, hm4'⟩
    let R_loc4 := fun q => msLocRc dy4 cs4 Rp4 np4 q + Re4 q
    have hFrRest4 := msReachEx_extFramed (dyn := dy4) (ngPfx := np4) (ngIdx := ni4)
      hRaw4 (extFramed hmExt4) hcsWf4 hFr4
    have hEq4 := khd_rcAdd1_eq R_loc4 cfg.R_env R ent.val
    have hpayWf4 := khd_twoZoneExt_payWf hm4'
    have hB40 := lkHeapStrictSub_to_mpzOnReach hSub4 hmpzLe4
    have hRc4' : LkAlgHeapInvLe cfg.M Hr4
        (rcAdd1 (fun q => R_loc4 q + rcFull cfg.R_env R q) ent.val) := by
      rw [hEq4]; exact ⟨hwf4, hnd4, hmd4, hmpz4, hmpzLe4, hcsSz4, hrc4, hLive4⟩
    refine lkAlgLe_dec hFrRest4 hRc4' hm4' fun _ Hr5 m5 hle45 hsub45 hRc5 hm5 => ?_
    have hB5 : LkHeapMpzBoundWfOnReach Hr5
        (rcSupp (fun q => R_loc4 q + rcFull cfg.R_env R q)) :=
      lkHeapMpzBoundWfOnReach_of_subPay hwf4 hpayWf4 hB40 hRc5.2.2.2.2.1 hsub45 fun q hq => by
        dsimp only [rcSupp, rcFull, rcAdd1] at hq ⊢; split <;> omega
    let H2_sub := lkHeapReachPart Hr5 (rcSupp (fun q => R_loc4 q + rcFull cfg.R_env R q))
    have hSub5 := lkHeapReachPart_strictSub hB5
    have hSub4R : LkHeapStrictSub H1_sub Hr4
        (rcSupp (fun q => R_loc4 q + rcFull cfg.R_env R q)) :=
      ⟨hSub4.1, hSub4.2.1, hSub4.2.2.1, fun p o hr ho =>
        hSub4.2.2.2 p o (heapReach_mono_root (fun q hq => by
          dsimp only [rcSupp, R_loc4, rcFull, rcAdd1] at hq ⊢; split <;> omega) p hr) ho⟩
    have hst2 : MsStep cfg.R_env R H1_sub H2_sub :=
      kfc_strictSub_msStep hSub4R hle45
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
        (fun q hq => by dsimp only [rcSupp] at hq ⊢; omega)
    have hLive4R : ∀ p, rcSupp (fun q => R_loc4 q + rcFull cfg.R_env R q) p →
        LkLiveObjAtH Hr4 p := fun p hp =>
      hLive4 p (by dsimp only [rcSupp, rcFull, rcAdd1] at hp ⊢; split <;> omega)
    have hInv0Ms : SfTcMemSafeInvAtMemReachEx cfg rawBase extInv H R A F d k mA := by
      have hExtA := mkExt wA.regs mA (sep_iff.mpr ⟨mMH, mR, huA, hdA, hmMH, rfl⟩)
      have hmCsA := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hExtA; fperm hExtA)
      exact ⟨mF, mExt, mEnv, H_real, dyn, csA, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
        hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSubA, hdisjRE, hdisjRCA, hdisjECA, hdisjBAA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hStA.2.2.2.2.2.2.1, hLiveA, hcsA, hfl, herr0,
        hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx,
        by dsimp only [Ftc, csA, extOf] at hmCsA ⊢; fperm hmCsA⟩
    exact hQ 0#32 H2_sub m5
      (khd_msStep_mask_trans hInv0Ms (msStep_mask hst1) (msStep_mask hst2))
      (kf_repack_sameCs_direct extMono hC4 hmF4 hAF4 hFr4 hmExt4 hmEnv4 hRaw4 hRE4 hRC4 hEC4 hBA4
        hnd4 hLive4R hcsWf4 hfl4 herr4 hlen4 hch4 hlp4 hng4 hngIdx4 hle45 hRc5 hSub5 hm5)

public section

/-- General arbitrary-capacity (rehash + insert + overwrite) sound `lk_expr_map_insert` on `.infer`
or `.inferOnly`, preserving `KfTcInv` whenever `kfExpectedTy kEE = some vEE`! -/
theorem kf_mapInsert_infer_ok {bud env oc lkenv cfg rawBase extInv H R A F d k}
    {slot : SfCacheSlot} (hSlot : slot = .infer ∨ slot = .inferOnly)
    {kE kEE vVal vEE m} {Q : Post [i32]}
    (hm : KfTcInv bud env oc lkenv cfg rawBase extInv H R A F d k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hkLive : LiveExprIn H kE kEE) (hvLive : LiveExprIn H vVal vEE)
    (hExp : kfExpectedTy kEE = some vEE)
    (hQ : ∀ r H' m', MsStep cfg.R_env R (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      KfTcInv bud env oc lkenv cfg rawBase extInv H' R A F d k m' → Q (r, ()) m') :
    lkExprMapInsertRcLeSpec lkDecExtCoreSpec
      (cfg.rt, cfg.pool, slot.addr cfg.st, kE, vVal, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    lctxNodes, hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem⟩
  let extOf (b : AllocMap) : AllocMap :=
    allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext b)) A
  let ms := sfGetMap cs slot
  have hmsW : ms.Wf := by rcases hSlot with rfl | rfl; exact hcsWf.1; exact hcsWf.2.2.2.1
  have hmsZ : SfMapState01 ms.es := by
    rcases hSlot with rfl | rfl; exact hcsWf.2.1; exact hcsWf.2.2.2.2.1
  have hmsS : SfMapSemOk (SfMemSafePairOk H_real) ms.es := by
    rcases hSlot with rfl | rfl; exact hcsWf.2.2.1; exact hcsWf.2.2.2.2.2.1
  have hmsC : ∀ ent ∈ ms.es, ent.state ≠ 0#32 →
      ∃ ke ve, LiveExprIn H_real ent.key ke ∧ LiveExprIn H_real ent.val ve ∧
        kfExpectedTy ke = some ve := by
    rcases hSlot with rfl | rfl; exact hC.1; exact hC.2.1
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
  have hAfter := kfc_mapInsert_after_ok hSlot hC hmF hAF hFr hmExt hmEnv hRaw hSub hdisjRE hwf
    hnd hmd hmpz hmpzLe hcsSz hrc hLive hfl herr0 hd1 hd2 hd3 hlen hch hlp hng hngIdx hpayWf
    extMono extFramed hkLive hvLive hExp hQ
  let RReh : Mem 64 → Prop :=
    lkHeapObjsMem H_real w0.addrs ⋆ lkRtMetaMem cfg.rt w0.rm ⋆
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
  have hmUnp0 : (MultiHeapInv cfg.rt w0.regs w0.live ⋆ lkHeapObjsMem H_real w0.addrs ⋆
      lkRtMetaMem cfg.rt w0.rm ⋆ lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆
      ms.mem (slot.addr cfg.st) ⋆ TcTail) m := by
    dsimp only [LkZoneCoreData.mem] at hmW0; fperm hmW0
  have hOldDisj : ms.entries ≠ 0#64 →
      ms.entries ∉ w0.addrs ∧ (0 < w0.rm.delCap → ms.entries ≠ w0.rm.delStack) ∧
      (∀ q o lc, H_real q = some o → o.pay.mpzBuf? = some (ms.entries, lc) → False) ∧
      extOf cs.bufLive ms.entries = some ms.allocCap := fun hne => by
    have hbl := kfc_bufLive_get_map slot hSlot hcsWf hcsMem hne
    have hrb0 : rawBase ms.entries = none := by
      rcases hdisjRC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hae0 : A_ext ms.entries = none := by
      rcases hdisjEC ms.entries with h1 | h1; exact h1; rw [hbl] at h1; cases h1
    have hblU : extOf cs.bufLive ms.entries = some ms.allocCap := by
      dsimp only [extOf]; unfold allocMapUnion; rw [hrb0, hae0, hbl]
    have hreg : (region ms.entries ms.allocCap ⋆ w0.mem ⋆
        (lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
         LkPersistMem LkPersistMap.empty ⋆ TcTail)) m := by
      have h0 := sep_mono (P' := region ms.entries ms.allocCap)
        (fun _ hx => mapBufFoot_to_region hmsW hne hx)
        (by unfold SfMapState.mem at hmW0; fperm hmW0 :
          (lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆
            (w0.mem ⋆ lkExprMapHdrMem (slot.addr cfg.st) ms.entries ms.cap ms.len ⋆
             LkPersistMem LkPersistMap.empty ⋆ TcTail)) m)
      fperm h0
    obtain ⟨h1, _, h2, h3⟩ := lkZoneCore_disjoint_of_region w0 (hmsW.2.2.2 hne).2.2.2.2.2 hreg
    exact ⟨h1, h2, fun q o lc hq hm => h3 q o lc (Or.inl hq) hm, hblU⟩
  have doRehash : ∀ (newCap : BitVec 64),
      lkCps lkExprMapRehashRcSpec (cfg.rt, slot.addr cfg.st, newCap, ())
        (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterRcLeSpec lkDecExtCoreSpec cfg.rt cfg.pool
            (slot.addr cfg.st) kE vVal m1 Q) m := fun newCap => by
    refine ⟨w0.regs, w0.live, ms.entries, ms.cap, ms.len, ms.es, ms.allocCap, RReh,
      fun hne => let x := hmsW.2.2.2 hne
        ⟨hmsZ, x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, w0.extra _ _ (hOldDisj hne).2.2.2⟩,
      by unfold SfMapState.mem at hmUnp0; dsimp only [RReh]; fperm hmUnp0, fun ok m1 hbr => ?_⟩
    rcases hbr with ⟨rfl, _, hm1⟩ |
        ⟨rfl, hnc0, hpow0, hncMax, hlenLt, regs1, ne, newEs, newAllocCap, _, hne0, _, hnone,
         hfit, hle64, hnelen, hcntEq, hstNew, hmemNew, hrcNew, hacNew, hm1⟩
    · simp only [↓reduceIte]
      have hm1Full := lkZoneCore_pack w0
        (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.st) ⋆ TcTail)
        (by dsimp only [LkZoneCoreData.mem, RReh] at hm1 ⊢; unfold SfMapState.mem; fperm hm1)
      have hmExt1 : (LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (extOf cs.bufLive) ⋆
          (ms.mem (slot.addr cfg.st) ⋆ TcTail)) m1 :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hm1Full)⟩
      have hmCs1 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt1; fperm hmExt1)
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      rw [hsetEq] at hmCs1
      exact hQ 2#32 H m1 (msStep_refl _ _ _)
        ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, lctxNodes,
         hC, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
         hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
         hch, hlp, hng, hngIdx, by dsimp only [Ftc, extOf] at hmCs1 ⊢; fperm hmCs1⟩
    · simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
      let ms1 : SfMapState := ⟨ne, newCap, ms.len, newEs, newAllocCap⟩
      have hncPos : 0 < newCap.toNat := Nat.pos_of_ne_zero fun h => hnc0 (BitVec.eq_of_toNat_eq h)
      have hW1 : ms1.Wf :=
        ⟨Nat.le_of_lt hlenLt, ⟨fun h => absurd h hne0, fun h => absurd h hnc0⟩,
         fun h => absurd h hne0, fun _ =>
          ⟨hnelen, by dsimp only [ms1]; omega, by
            rw [hcntEq]; by_cases h0 : ms.entries = 0#64
            · rw [ite_eq_left h0]; exact Nat.zero_le _
            · rw [ite_eq_right h0]; exact (hmsW.2.2.2 h0).2.2.1, hfit, hle64,
            by dsimp only [ms1]; omega⟩⟩
      have hS1 : SfMapSemOk (SfMemSafePairOk H_real) newEs := fun e he hs => by
        have hs1 : e.state = 1#32 := (hstNew e he).elim (fun h => absurd h hs) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        rw [← hk0, ← hv0]; exact hmsS e0 he0 (by rw [hs0]; decide)
      have hC1 : ∀ e ∈ newEs, e.state ≠ 0#32 →
          ∃ ke ve, LiveExprIn H_real e.key ke ∧ LiveExprIn H_real e.val ve ∧
            kfExpectedTy ke = some ve := fun e he hs => by
        have hs1 : e.state = 1#32 := (hstNew e he).elim (fun h => absurd h hs) id
        obtain ⟨_, e0, he0, hs0, hk0, hv0, _⟩ := (hmemNew e.key e.val e.keyHash).mp
          ⟨e, he, hs1, rfl, rfl, rfl⟩
        rw [← hk0, ← hv0]; exact hmsC e0 he0 (by rw [hs0]; decide)
      have hNotInU : extOf cs.bufLive ne = none := by
        cases h : extOf cs.bufLive ne with
        | none => rfl | some c => rw [w0.extra ne c h] at hnone; cases hnone
      have hNotInCs : cs.bufLive ne = none := by
        dsimp only [extOf] at hNotInU
        rw [kfc_allocMapUnion_none_iff, kfc_allocMapUnion_none_iff,
          kfc_allocMapUnion_none_iff] at hNotInU
        exact hNotInU.1.2.2
      have hbl1 := kfc_bufLive_swap_map slot hSlot ms1 hcsWf hcsMem hne0 hNotInCs
      obtain ⟨hdisjRC1, hdisjEC1, hdisjBA1, hblU1⟩ := kfc_allocMapUnion_swap_cs hdisjRC hdisjEC
        hdisjBA hNotInU (fun h => ⟨_, kfc_bufLive_get_map slot hSlot hcsWf hcsMem h⟩) hbl1
      have hrc1 : sfTcCachesMapRc (sfSetMap cs slot ms1) = sfTcCachesMapRc cs := by
        have hEqEs : ∀ q, sfMapSlotRc newEs q = sfMapSlotRc ms.es q := fun q => by
          rw [hrcNew q]; by_cases h0 : ms.entries = 0#64
          · rw [ite_eq_left h0, hmsW.2.2.1 h0]; rfl
          · rw [ite_eq_right h0]
        funext p; have h1 := sfTcCaches_mapRc_set cs slot ms1 p; have h2 := hEqEs p
        dsimp only [ms1, ms] at h1 h2 ⊢; omega
      let w1Raw := lkZoneCore_swap_ext w0 regs1 ms.entries ne ms.allocCap newAllocCap hnone hOldDisj
        (F' := ms1.mem (slot.addr cfg.st) ⋆ TcTail)
        (by unfold SfMapState.mem; dsimp only [ms1, RReh] at hm1 ⊢; fperm hm1)
      let w1 := kfc_zoneCore_cast_ext hblU1.symm w1Raw
      obtain ⟨hR1, hL1, hRm1, hA1, hDs1, hDc1⟩ := kfc_zoneCore_cast_ext_fields hblU1.symm w1Raw
      refine hAfter ms1 m1 w1 hdisjRC1 hdisjEC1 hdisjBA1 hrc1
        (kfc_wf_setMap slot ms1 hcsWf hW1 hstNew hS1 (fun _ => ⟨hpow0, hacNew⟩)) hC1
        hne0 hnc0 hlenLt ?_
      rw [hR1, hL1, hRm1, hA1, hDs1, hDc1]
      dsimp only [w1Raw, lkZoneCore_swap_ext, RReh] at hm1 ⊢
      unfold SfMapState.mem; dsimp only [ms1, TcTail, Ftc]; fperm hm1
  refine ⟨ms.entries, ms.cap, ms.len, _,
    by unfold SfMapState.mem at hmUnp0; fperm hmUnp0, ?_⟩
  by_cases hc0 : ms.cap = 0#64
  · rw [ite_eq_left hc0]; exact doRehash 16#64
  · rw [ite_eq_right hc0]
    by_cases hgr : ms.cap.ult ((ms.len + 1#64) * 2#64) = true
    · rw [ite_eq_left hgr]; exact doRehash (ms.cap <<< (1#64 : BitVec 64))
    · rw [ite_eq_right hgr]
      have hne0 : ms.entries ≠ 0#64 := fun h => hc0 (hmsW.2.1.mp h)
      have hlenLt : ms.len.toNat < ms.cap.toNat := by
        have hle := hmsW.1; have hlt := (hmsW.2.2.2 hne0).2.1
        dsimp only [ms] at hle hlt ⊢
        unfold BitVec.ult at hgr; simp only [decide_eq_true_eq, Nat.not_lt] at hgr
        dsimp only [ms] at hgr
        have ha1 : ((sfGetMap cs slot).len + 1#64).toNat = (sfGetMap cs slot).len.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have h1' : (((sfGetMap cs slot).len + 1#64) * 2#64).toNat =
            ((sfGetMap cs slot).len.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, ha1, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have hsetEq : sfSetMap cs slot ms = cs := by cases slot <;> rfl
      have hbl0 : extOf cs.bufLive = extOf (sfSetMap cs slot ms).bufLive := by rw [hsetEq]
      let w0' := kfc_zoneCore_cast_ext hbl0 w0
      obtain ⟨hR0, hL0, hRm0, hA0, hDs0, hDc0⟩ := kfc_zoneCore_cast_ext_fields hbl0 w0
      refine hAfter ms m w0' (hsetEq.symm ▸ hdisjRC) (hsetEq.symm ▸ hdisjEC)
        (hsetEq.symm ▸ hdisjBA) (by rw [hsetEq]) (hsetEq.symm ▸ hcsWf) hmsC hne0 hc0 hlenLt ?_
      rw [hR0, hL0, hRm0, hA0, hDs0, hDc0]; exact hmUnp0

end

#assert_std3 KfTcInv
#assert_std3 kf_inv_to_ms
#assert_std3 kf_inv_fuel_le
#assert_std3 kfc_allocMapUnion_none_iff
#assert_std3 kfc_cacheInv_mono_on
#assert_std3 kfc_allocMapUnion_swap_cs
#assert_std3 kfc_bufLive_get_defEq
#assert_std3 kfc_bufLive_swap_defEq
#assert_std3 kfc_wf_setPset
#assert_std3 kfc_caches_pin_mono
#assert_std3 kfc_psetSlotRc_set_empty
#assert_std3 kfc_zoneCore_cast_ext
#assert_std3 kfc_zoneCore_cast_ext_fields
#assert_std3 kfc_mpzOnReach_mono_roots
#assert_std3 kfc_mpzOnReach_incAtN_pair_real
#assert_std3 kfc_inc_objs_step
#assert_std3 kfc_incAtN_state
#assert_std3 kfc_zoneCore_pack_same
#assert_std3 kfc_strictSub_msStep
#assert_std3 kf_repack_sameCs_direct
#assert_std3 kf_algLe_add1
#assert_std3 kf_eqv_eq_of_expectedTy
#assert_std3 kf_mapFind_infer_ok
#assert_std3 kf_mapFind_whnfEmpty_ok
#assert_std3 kf_psetContains_defEq_ok
#assert_std3 kf_mapInsert_infer_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LiveKissatFileCache
