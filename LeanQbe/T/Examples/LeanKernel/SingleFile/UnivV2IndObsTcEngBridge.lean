/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs TC Engine Closure — Shard 1b: Plain Exact-RC + Open-`Δ` Semantic Enter/Exit Bridges
  (`SingleFile/UnivV2IndObsTcEngBridge`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2IndTcEng_tcSem_enter`:** exact-RC + open-`Δ` 19-rule semantic entry bridge from
   `v2IndTcPre` (post-`lk_sf_v2_alloc_tc`, arbitrary `pool` and arbitrary open `Δ : VLCtx`!) into
   `v2TcSemInvB RoState.empty`.
2. **`v2IndTcEng_tcSem_exit`:** exact-RC + open-`Δ` 19-rule semantic exit bridge unpacking
   `v2TcSemInvB RoState.empty` back into `v2Obs_fb_freeTc_post_step_gen`-ready state plus exact
   `td2.envVer = lkTcEnvVerTag envRaw ed.ver`, `v2TcSemCachesValidB`, `v2TcFVarStoreWf`,
   `LiveNameIn H2 td2.ngPfx pfxNm'`, and `∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh
   pfxNm' td2.ngIdx.toNat id`!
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
    throwError "SingleFile.UnivV2IndObsTcEngBridge leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngBridge

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal LkExprPairEntryVal)
open Env.Spec Env.ProofsEnv Env.ProofsUpstreamBase
open TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag LkExprMapSlot LkExprPsetSlot)
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open Spec Spec.Model
open FullWpL1Env2 (sfLocalCtxMem)
open FullWpL2Plain (sfTcMem sfKernelDiagMem)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData bagOfEnvSlots)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeEnvInv_preserve
  lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (LkDecodePreservesReach heapReach_mono_roots)
open UnivTcCicEnvWpBase (SfFVarStore VLCtx.FVarsNodup)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov
  LiveVLCtxChainWfCastB SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root heapReach_of_heapLeOn)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcTotalTermBase (SfMemSafeCachesWf LiveLctxChainMemSafe)
open UnivTcTotalTermEnv (msLocRc allocFramedIn_empty allocFramedIn_to_extFramed)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le RawBaseFramedIn
  msTcFixedMem)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff
  heapReach_mask_iff lkTwoZoneCtor_mask_iff liveNatIn_mask_iff liveNameIn_mask_iff)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_strictSub v2HeapInv_weaken v2BagOfOptPtr
  v2BagOfTcTmp v2EnvRecArityOk)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2TcCacheBufs)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcOuterMem v2_cacheBufs_mem_td)
open UnivV2SimpleIndSafePos (v2_pos_env_mem_mono v2_pos_envRecArityOk_mono)
open UnivV2IndObsBase (V2IndObsEnvTableAligned)
open UnivV2IndObsHeader (v2Obs_upNameAt_of_twoZone)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeInv
open UnivV2Tc4Part2Meta
open UnivV2IndObsTcEngCore
open scoped LeanQbe.T.FC

/-! ## 1. Private Memory, Slot, & Cache Transfer Helpers -/

private theorem br_inter_empty (m : Mem 64) : m.inter ∅ = ∅ := by
  apply ExtHashMap.ext_getElem?; intro k; simp [ExtHashMap.inter_eq]

private theorem br_union_empty (m : Mem 64) : m.union ∅ = m := by
  apply ExtHashMap.ext_getElem?; intro k; simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union]

private theorem br_disj_mem_not_in {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) {q : BitVec 64}
    (h1 : q ∈ m1) : q ∉ m2 := fun h2 => by
  have hin : q ∈ m1.inter m2 := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
  rw [hd] at hin; simp at hin

private theorem br_cell64_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) : a ∈ m := by
  obtain ⟨bs, hlen, hm⟩ := cell_to_region (b := 8) h
  rw [hm, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; decide)]
  exact Option.isSome_iff_exists.mpr ⟨bs[0]'(by omega), by simp [hlen]⟩

private theorem br_findSlot_spec {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h : BitVec 64} {qnm : LkName} {mask : BitVec 64} :
    ∀ {fuel : Nat} {idx : BitVec 64} {j : Nat},
      lkEnvFindSlot slots kns h qnm mask idx fuel = some j →
      ∃ hj : j < slots.length,
        ((slots[j]'hj).state &&& 3#64) = 1#64 ∧ (slots[j]'hj).hash = h ∧ kns j = some qnm
  | 0, _, _, hEq => by simp [lkEnvFindSlot] at hEq
  | fuel + 1, idx, j, hEq => by
    unfold lkEnvFindSlot at hEq
    cases hs : slots[idx.toNat]? with
    | none => rw [hs] at hEq; cases hEq
    | some s =>
      rw [hs] at hEq; dsimp only at hEq
      by_cases h0 : (s.state &&& 3#64) = 0#64
      · rw [ite_eq_left h0] at hEq; cases hEq
      · rw [ite_eq_right h0] at hEq
        by_cases h1 : (s.state &&& 3#64) = 1#64 ∧ s.hash = h ∧ kns idx.toNat = some qnm
        · rw [ite_eq_left h1] at hEq; injection hEq with hji; subst hji
          have hj : idx.toNat < slots.length := (List.getElem?_eq_some_iff.mp hs).1
          have hse : slots[idx.toNat]'hj = s := by
            rw [List.getElem?_eq_getElem hj] at hs; exact Option.some.inj hs
          exact ⟨hj, hse ▸ h1.1, hse ▸ h1.2.1, h1.2.2⟩
        · rw [ite_eq_right h1] at hEq; exact br_findSlot_spec hEq

private theorem br_envAligned_to_sndCmp {rt envRaw : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {lkenv : LkEnv} {R : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hInv : v2HeapInv H (bagAdd ed.bag R))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hAl : V2IndObsEnvTableAligned m ed lkenv) (hSlot : v2ObsEnvSlotsMatch H ed lkenv) :
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) := by
  have hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci := by
    intro ent hent hu
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).2.2.2.1] at hent; cases hent
    · obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 ent hent hu
      exact ⟨nm, ci, hnm, hh, hci, hcn, hSlot ent hent hu nm ci hnm hci⟩
  refine ⟨hSnd, fun nm ci hfind => ?_⟩
  unfold V2IndObsEnvTableAligned at hAl
  by_cases hne : ed.cap ≠ 0#64 ∧ ed.es ≠ 0#64
  · rw [ite_eq_left hne] at hAl
    obtain ⟨kns, _, _, _, _, _, hMeta, hIff⟩ := hAl
    have hIs : (lkenv.find? nm).isSome = true := by simp [hfind]
    have hLook := (hIff nm).mpr hIs
    cases hfs : lkEnvFindSlot ed.slots kns nm.hash nm (ed.cap - 1#64)
        (nm.hash &&& (ed.cap - 1#64)) ed.cap.toNat with
    | none => rw [hfs] at hLook; exact False.elim hLook
    | some j =>
      obtain ⟨hj, hu, hh, hkn⟩ := br_findSlot_spec hfs
      obtain ⟨nm1, hkn1, _, hUp1⟩ := hMeta j hj hu
      have hEqNm1 : nm1 = nm := Option.some.inj (hkn1.symm.trans hkn); subst nm1
      obtain ⟨nm0, ci0, hnm0, _, hci0, _, hf0⟩ := hSnd (ed.slots[j]'hj) (List.getElem_mem hj) hu
      have hBagPos : 0 < ed.bag (ed.slots[j]'hj).name := by
        have go : ∀ {ss : List LkEnvSlot} {s : LkEnvSlot}, s ∈ ss → (s.state &&& 3#64) = 1#64 →
            0 < bagOfEnvSlots ss s.name := by
          intro ss s hs hu'; induction ss with
          | nil => cases hs
          | cons x xs ih =>
            dsimp only [bagOfEnvSlots]
            rcases List.mem_cons.mp hs with rfl | htl
            · rw [ite_eq_left hu']; simp only [bagAdd, bagSingle, ↓reduceIte]; omega
            · have := ih htl; by_cases hx : (x.state &&& 3#64) = 1#64
              · rw [ite_eq_left hx]; simp only [bagAdd]; omega
              · rw [ite_eq_right hx]; exact this
        exact go (List.getElem_mem hj) hu
      have hUp0 : UpNameAt m (ed.slots[j]'hj).name nm0 :=
        v2Obs_upNameAt_of_twoZone hInv hm hnm0
          (TwoZoneReach.root (by simp only [rcSupp, bagAdd]; omega))
      have hNmEq : nm0 = nm := upNameAt_det hUp0 hUp1
      rw [hNmEq] at hf0 hnm0
      have hCiEq : ci0 = ci := Option.some.inj (hf0.symm.trans hfind); subst ci0
      exact ⟨ed.slots[j]'hj, List.getElem_mem hj, hu, hnm0, hh, hci0⟩
  · rw [ite_eq_right hne] at hAl; rw [hAl nm] at hfind; cases hfind

private theorem br_ed_slots_eq_entries (base : BitVec 64) (ss : List LkEnvSlot) :
    lkEnvSlots base ss =
      lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkEnvSlots, lkEnvEntriesMem, LkEnvSlot.atPtr, LkEnvEntryVal.atPtr,
      ih (base + 32#64)]

private theorem br_ed_bag_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hs : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hs
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hs with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · obtain ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem br_envData_to_cov {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R_env : Bag} {lkenv : LkEnv} {m : Mem 64}
    (hInv : sfSafeEnvInv (H, ext) envRaw ed) (hSub : ∀ q, ed.bag q ≤ R_env q)
    (hMeta : v2ObsEnvMetaMatch ed lkenv)
    (hSnd : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci)
    (hm : ed.mem (H, ext) envRaw m) :
    (lkEnvLiveMemVerCov H R_env envRaw ed.ver lkenv ⋆
      (if ed.es = 0#64 then emp
       else match ed.tokEs with
            | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
            | none => fun _ => False)) m := by
  rcases hInv with ⟨hne, h0, h1⟩
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢
    obtain ⟨hcap0, hlen0, _, hsl0, _⟩ := h0 hes
    have hm1 : (lkEnvStructMem envRaw 0#64 0#64 0#64 ed.tombs ed.qi ed.tl ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) ed.upGen ⋆ emp) m := by
      unfold lkEnvFullMem at hm; rw [hcap0, hlen0] at hm; rw [sep_emp]; fperm hm.2.2
    rw [sep_emp]
    refine ⟨⟨hne, 0#64, 0#64, 0#64, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, [],
      hMeta.1, hMeta.2, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
      (fun nm ci hf => by obtain ⟨ent, hent, _⟩ := hCmp nm ci hf; rw [hsl0] at hent; cases hent),
      (by simp only [↓reduceIte]; exact hm1)⟩,
      ⟨_, by unfold lkEnvStructMem at hm1; fperm hm1⟩, fun cap' Rc hRc hcapNe' => by
        have hEq := Option.some.inj
          ((loadVal_cell64 (by unfold lkEnvStructMem at hm1; fperm hm1)).symm.trans
            (loadVal_cell64 hRc))
        exact absurd hEq.symm hcapNe'⟩
  · rw [ite_eq_right hes] at hm ⊢
    obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hsl, _⟩ := h1 hes
    rw [htok] at hm ⊢; rcases hm with ⟨_, _, hsp⟩
    have hcapNe : ed.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    let sls := ed.slots.map fun s => (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal)
    have hsp' : ((lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvEntriesMem ed.es sls) ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) (allocCap (ed.cap.toNat * 32))) m := by
      unfold lkEnvFullMem at hsp; rw [← br_ed_slots_eq_entries]; fperm hsp
    refine sep_mono (P' := lkEnvLiveMemVerCov H R_env envRaw ed.ver lkenv) (fun mE hmE => ?_) hsp'
    refine ⟨⟨hne, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, sls,
      hMeta.1, hMeta.2, by simp [sls, hsl], fun _ => hes, ?_, ?_,
      by rw [ite_eq_right hcapNe]; exact hmE⟩,
      ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩, fun cap' Rc hRc _ => ?_⟩
    · intro ent hent hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
      obtain ⟨hnPos, hcPos⟩ := br_ed_bag_pos hs hst
      exact ⟨TwoZoneReach.root (Nat.lt_of_lt_of_le hnPos (hSub _)),
        TwoZoneReach.root (Nat.lt_of_lt_of_le hcPos (hSub _)), hSnd s hs hst⟩
    · intro nm ci hf
      obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hCmp nm ci hf
      exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · have hCapCell : (cell64 (envRaw + 8#64) ed.cap ⋆
          (cell64 envRaw ed.es ⋆ cell64 (envRaw + 16#64) ed.len ⋆
           cell64 (envRaw + 24#64) ed.tombs ⋆ cell (t := i32) (envRaw + 32#64) ed.qi ⋆
           cell (t := i32) (envRaw + 36#64) ed.tl ⋆ cell64 (envRaw + 40#64) ed.ver ⋆
           cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) ed.upGen ⋆
           lkEnvEntriesMem ed.es sls)) mE := by unfold lkEnvStructMem at hmE; fperm hmE
      have hEq := Option.some.inj ((loadVal_cell64 hCapCell).symm.trans (loadVal_cell64 hRc))
      subst hEq; exact ⟨hpow, hcapLt⟩

private theorem br_ed_es_mem {envRaw es cap len tom ver up : BitVec 64}
    {qi tl : BitVec 32} {ss : List LkEnvSlot} {mE : Mem 64} (hpos : 0 < ss.length)
    (hm : (lkEnvStructMem envRaw es cap len tom qi tl ⋆ cell64 (envRaw + 40#64) ver ⋆
      cell64 (envRaw + 48#64) 0#64 ⋆ cell64 (envRaw + 56#64) up ⋆ lkEnvSlots es ss) mE) :
    es ∈ mE := by
  cases ss with
  | nil => simp at hpos
  | cons s _ =>
    exact sep_mem_of_left (by unfold lkEnvSlots LkEnvSlot.atPtr at hm; fperm hm :
      (cell64 es s.name ⋆ _) mE) fun _ hc => br_cell64_base hc

private theorem br_tcCacheBufs_sub {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) {q : BitVec 64} {c : Nat}
    (hq : v2TcCacheBufs td q = some c) : ext q = some c := by
  have hIns : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (∀ q' c', A q' = some c' → ext q' = some c') →
      (es ≠ 0#64 → ∀ aSz, tok = some aSz → ext es = some aSz) →
      ∀ q' c', (if es = 0#64 then A else (match tok with
        | some k => AllocMap.insert A es k | none => A)) q' = some c' → ext q' = some c' := by
    intro A es tok hA hE q' c' h1
    by_cases h0 : es = 0#64
    · rw [ite_eq_left h0] at h1; exact hA q' c' h1
    · rw [ite_eq_right h0] at h1
      cases htk : tok with
      | none => rw [htk] at h1; exact hA q' c' h1
      | some aSz =>
        rw [htk] at h1; dsimp only at h1
        by_cases hqe : q' = es
        · subst hqe; rw [AllocMap.insert_self] at h1; injection h1 with hc; subst hc
          exact hE h0 aSz htk
        · rw [AllocMap.insert_ne _ hqe] at h1; exact hA q' c' h1
  have hM : ∀ {d : LkDecodeExprMapData} {off : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) off ⋆ R) m →
      d.es ≠ 0#64 → ∀ aSz, d.tokEs = some aSz → ext d.es = some aSz := by
    intro d off R hx hes aSz htk; obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprMapData.mem at hm1; rw [ite_eq_right hes, htk] at hm1; exact hm1.2.2.1.1
  have hP : ∀ {d : LkDecodeExprPsetData} {off : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) off ⋆ R) m →
      d.es ≠ 0#64 → ∀ aSz, d.tokEs = some aSz → ext d.es = some aSz := by
    intro d off R hx hes aSz htk; obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprPsetData.mem at hm1; rw [ite_eq_right hes, htk] at hm1; exact hm1.2.2.1.1
  unfold LkDecodeTcStateData.mem at hm
  exact hIns (hIns (hIns (hIns (hIns (hIns (hIns (fun _ _ h => by cases h)
    (hM (by fperm hm))) (hM (by fperm hm))) (hM (by fperm hm)))
    (hM (by fperm hm))) (hM (by fperm hm))) (hP (by fperm hm))) (hP (by fperm hm)) q c hq

private theorem br_caches_mask_iff {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfx0 pfx : LkName} {ng0 ng : Nat}
    {fvSt : SfFVarStore} {H_sub H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (hSub : LkHeapStrictSub H_sub H_real roots) (hCsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q) :
    (v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx ng0 ng fvSt H_real cs →
     v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx ng0 ng fvSt (lkHeapMaskTwoZone H_sub) cs) ∧
    (v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx ng0 ng fvSt (lkHeapMaskTwoZone H_sub) cs →
     v2TcSemCachesValidB bud env lkenv lps v pfx0 pfx ng0 ng fvSt H_real cs) := by
  have hLeR : H_sub ⊆_heap H_real := lkHeapStrictSub_le hSub
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hMaskToReal : ∀ p e, LiveExprIn (lkHeapMaskTwoZone H_sub) p e → LiveExprIn H_real p e :=
    fun p e h => liveExprIn_mono hLeR (liveExprIn_mask_iff.mp h)
  have hRealToMask : ∀ p e, HeapReach H_real roots p → LiveExprIn H_real p e →
      LiveExprIn (lkHeapMaskTwoZone H_sub) p e := fun p e hr h =>
    liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _) hr h)
  have hMapReach : ∀ e ∈ cs.mInfer.es ++ cs.mInferOnly.es ++ cs.mWhnf.es ++ cs.mWhnfCore.es ++
      cs.mUnfold.es, e.state ≠ 0#32 →
      HeapReach H_real roots e.key ∧ HeapReach H_real roots e.val := by
    have aux : ∀ (xs : List LkExprMapEntryVal) (e : LkExprMapEntryVal), e ∈ xs → e.state ≠ 0#32 →
        0 < UnivTcCicUnifiedWpBase.sfMapSlotRc xs e.key ∧
        0 < UnivTcCicUnifiedWpBase.sfMapSlotRc xs e.val := by
      intro xs e; induction xs with
      | nil => intro h; cases h
      | cons x tl ih =>
        intro hm hs; rcases List.mem_cons.mp hm with rfl | htl
        · unfold UnivTcCicUnifiedWpBase.sfMapSlotRc
          rw [ite_eq_left hs, ite_eq_left hs]; dsimp only [rcUnit]; simp only [↓reduceIte]; omega
        · obtain ⟨h1, h2⟩ := ih htl hs
          unfold UnivTcCicUnifiedWpBase.sfMapSlotRc
          by_cases hx : x.state ≠ 0#32
          · rw [ite_eq_left hx]; omega
          · rw [ite_eq_right hx]; omega
    intro e hm hs
    have hSlot : 0 < sfTcCachesMapRc cs e.key ∧ 0 < sfTcCachesMapRc cs e.val := by
      simp only [List.mem_append] at hm
      rcases hm with (((h0 | h1) | h2) | h3) | h4
      · obtain ⟨a, b⟩ := aux _ e h0 hs; exact ⟨by unfold sfTcCachesMapRc; omega,
        by unfold sfTcCachesMapRc; omega⟩
      · obtain ⟨a, b⟩ := aux _ e h1 hs; exact ⟨by unfold sfTcCachesMapRc; omega,
        by unfold sfTcCachesMapRc; omega⟩
      · obtain ⟨a, b⟩ := aux _ e h2 hs; exact ⟨by unfold sfTcCachesMapRc; omega,
        by unfold sfTcCachesMapRc; omega⟩
      · obtain ⟨a, b⟩ := aux _ e h3 hs; exact ⟨by unfold sfTcCachesMapRc; omega,
        by unfold sfTcCachesMapRc; omega⟩
      · obtain ⟨a, b⟩ := aux _ e h4 hs; exact ⟨by unfold sfTcCachesMapRc; omega,
        by unfold sfTcCachesMapRc; omega⟩
    exact ⟨TwoZoneReach.root (hRoots _ (by omega)), TwoZoneReach.root (hRoots _ (by omega))⟩
  have hPsetReach : ∀ e ∈ cs.pDefEq.es ++ cs.pFail.es, e.state ≠ 0#64 →
      HeapReach H_real roots e.a ∧ HeapReach H_real roots e.b := by
    intro e hm hs
    rcases List.mem_append.mp hm with h0 | h1
    · obtain ⟨ha, hb⟩ := hCsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e h0 hs
      exact ⟨heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ ha,
             heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ hb⟩
    · obtain ⟨ha, hb⟩ := hCsWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e h1 hs
      exact ⟨heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ ha,
             heapReach_mono_root (fun q hq => hRoots q (by dsimp only [rcSupp] at hq; omega)) _ hb⟩
  refine ⟨?_, ?_⟩
  · refine v2TcSemCachesValidB_transfer
      (fun e he hs => let ⟨_, hRv⟩ := hMapReach e he hs
        ⟨fun _ h => hMaskToReal _ _ h, fun _ h => hMaskToReal _ _ h, fun _ h =>
          hRealToMask _ _ hRv h⟩)
      (fun _ _ _ => ⟨fun _ h => hMaskToReal _ _ h, fun _ h => hMaskToReal _ _ h⟩)
  · refine v2TcSemCachesValidB_transfer
      (fun e he hs => let ⟨hRk, hRv⟩ := hMapReach e he hs
        ⟨fun _ h => hRealToMask _ _ hRk h, fun _ h => hRealToMask _ _ hRv h, fun _ h =>
          hMaskToReal _ _ h⟩)
      (fun e he hs => let ⟨hRa, hRb⟩ := hPsetReach e he hs
        ⟨fun _ h => hRealToMask _ _ hRa h, fun _ h => hRealToMask _ _ hRb h⟩)

private theorem br_decode_sf_roundtrip_es (cs : SfTcCaches) (ngPfx ngIdx envVer : BitVec 64) :
    let td := sfCachesToLkDecodeTc cs ngPfx ngIdx envVer
    (lkDecodeTcToSfCaches td).mInfer.es = cs.mInfer.es ∧
    (lkDecodeTcToSfCaches td).mInferOnly.es = cs.mInferOnly.es ∧
    (lkDecodeTcToSfCaches td).mWhnf.es = cs.mWhnf.es ∧
    (lkDecodeTcToSfCaches td).mWhnfCore.es = cs.mWhnfCore.es ∧
    (lkDecodeTcToSfCaches td).mUnfold.es = cs.mUnfold.es ∧
    (lkDecodeTcToSfCaches td).pDefEq.es = cs.pDefEq.es ∧
    (lkDecodeTcToSfCaches td).pFail.es = cs.pFail.es := by
  have hMap : ∀ (es : List LkExprMapEntryVal),
      (es.map fun e => (⟨e.key, e.val, e.keyHash, e.state⟩ : LkExprMapSlot)).map
        (fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) = es :=
    fun es => by induction es with | nil => rfl | cons e tl ih => simp [ih]
  have hPset : ∀ (es : List LkExprPairEntryVal),
      (es.map fun e => (⟨e.a, e.b, e.ha, e.hb, e.state⟩ : LkExprPsetSlot)).map
        (fun s => (⟨s.a, s.b, s.ha, s.hb, s.st⟩ : LkExprPairEntryVal)) = es :=
    fun es => by induction es with | nil => rfl | cons e tl ih => simp [ih]
  exact ⟨hMap _, hMap _, hMap _, hMap _, hMap _, hPset _, hPset _⟩

private theorem br_ed_mem_heap_indep {HA HB : LkHeapMap} {extA extB : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {m : Mem 64}
    (hEsKeep : ed.es ≠ 0#64 → ∀ c, extA ed.es = some c → extB ed.es = some c)
    (hm : ed.mem (HA, extA) envRaw m) : ed.mem (HB, extB) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases htk : ed.tokEs with
    | none => simp [htk] at hm
    | some aSz =>
      simp only [htk] at hm ⊢
      rcases hm with ⟨h1, ⟨hExt, h2, h3, h4, h5⟩, hsp⟩
      exact ⟨h1, ⟨hEsKeep hes aSz hExt, h2, h3, h4, h5⟩, hsp⟩

private theorem br_env_base_in_mem {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hm : ed.mem (H, ext) envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    have hsp := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hsp
    exact sep_mem_of_left (by fperm hsp : (cell64 envRaw 0#64 ⋆ _) m) fun _ hc => br_cell64_base hc
  · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hm
    have hsp := hm.2.2; unfold lkEnvFullMem lkEnvStructMem at hsp
    exact sep_mem_of_left (by fperm hsp : (cell64 envRaw ed.es ⋆ _) m) fun _ hc => br_cell64_base hc

private theorem br_env_es_in_mem {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hEnv : sfSafeEnvInv (H, ext) envRaw ed)
    (hne : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw m) : ed.es ∈ m := by
  obtain ⟨hcapPos, _, _, _, _, htok, hsl, _⟩ := hEnv.2.2 hne
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne, htok] at hm
  have hsp := hm.2.2; unfold lkEnvFullMem at hsp
  have hpos : 0 < ed.slots.length := by omega
  cases hsls : ed.slots with
  | nil => rw [hsls] at hpos; simp at hpos
  | cons s _ =>
    rw [hsls] at hsp; unfold lkEnvSlots LkEnvSlot.atPtr at hsp
    exact sep_mem_of_left (by fperm hsp : (cell64 ed.es s.name ⋆ _) m) fun _ hc => br_cell64_base hc

private theorem br_lctxChainWf_mask_of_real {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {H_sub H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {head : BitVec 64} {es : List (Option LkName × VLocalDecl)}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hHead : head ≠ 1#64 → HeapReach H_real roots head)
    (h : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v H_real head es) :
    LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v (lkHeapMaskTwoZone H_sub) head es := by
  have hLeToSub : LkHeapLeOn (HeapReach H_real roots) H_real H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have h1 : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v H_sub head es := by
    cases es with
    | nil => exact h
    | cons hd tl =>
      rcases hd with ⟨_, ld⟩
      have hne : head ≠ 1#64 := by
        cases ld with
        | vlam _ =>
          rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
          exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
        | vlet _ _ =>
          rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩
          exact fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
      exact UnivTcCicUnifiedWpBase.liveVLCtxChainWfCastB_mono_on hLeToSub
        (heapClosed_reach H_real roots) (hHead hne) h
  have goMask : ∀ {p : BitVec 64} {xs : List (Option LkName × VLocalDecl)},
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lkenv lps v H_sub p xs →
      LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
        lkenv lps v (lkHeapMaskTwoZone H_sub) p xs := by
    intro p xs; induction xs generalizing p with
    | nil => exact id
    | cons hd tl ih =>
      rcases hd with ⟨fv?, ld⟩
      cases ld with
      | vlam ty' =>
        rintro ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
          hc1, hc2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, htl⟩
        exact ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
          lkTwoZoneCtor_mask_iff.mpr hc1, lkTwoZoneCtor_mask_iff.mpr hc2,
          liveNatIn_mask_iff.mpr h1, liveNameIn_mask_iff.mpr h2, liveNameIn_mask_iff.mpr h3,
          liveExprIn_mask_iff.mpr h4, h5, h6, h7, h8, h9, h10, ih htl⟩
      | vlet ty' val' =>
        rintro ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
          hc1, hc2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, htl⟩
        exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
          lkTwoZoneCtor_mask_iff.mpr hc1, lkTwoZoneCtor_mask_iff.mpr hc2,
          liveNatIn_mask_iff.mpr h1, liveNameIn_mask_iff.mpr h2, liveNameIn_mask_iff.mpr h3,
          liveExprIn_mask_iff.mpr h4, liveExprIn_mask_iff.mpr h5, h6, h7, h8, h9, h10, h11,
          h12, h13, h14, h15, ih htl⟩
  exact goMask h1

private theorem br_enter_packMem {rt pool envRaw stRaw tcRaw lh ln : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lkenv : LkEnv} {R_keep : Bag}
    {H1 : LkHeapMap} {mEnv0 mSlack mRest0 m1a mTc mStFix mCs m1b m1c mTd mEnvFull : Mem 64}
    {htc8 : tcRaw + 8#64 ≠ 0#64} {hrtNe : rt ≠ 0#64} {henvNe : envRaw ≠ 0#64}
    {hNonInd : v2TcLkEnvNonIndBound8 lkenv}
    (huTc : mTc.union m1b = m1a) (hdTc : mTc.inter m1b = ∅)
    (huTd : mTd.union m1c = m1b) (hdTd : mTd.inter m1c = ∅)
    (huEF : mEnvFull.union mRest0 = m1c) (hdEF : mEnvFull.inter mRest0 = ∅)
    (huES : mEnv0.union mSlack = mEnvFull) (hdES : mEnv0.inter mSlack = ∅)
    (huTd2 : mStFix.union mCs = mTd) (hdTd2 : mStFix.inter mCs = ∅)
    (hVer1 : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hmTc : sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
      0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) mTc)
    (hmStFix : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) mStFix)
    (hmCs : (lkDecodeTcToSfCaches td).mem stRaw mCs) :
    let cfg := v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
      htc8 hrtNe henvNe hNonInd
    let dyn0 : SfTcDyn :=
      { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64
      , fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    (msTcFixedMem cfg dyn0 td.ngPfx td.ngIdx ⋆ (lkDecodeTcToSfCaches td).mem stRaw ⋆
      Eq mEnv0 ⋆ Eq (mSlack.union mRest0) ⋆ Eq ∅) m1a := by
  let mExt0 := mSlack.union mRest0
  have hExtIn1c : ∀ q, q ∈ mExt0 → q ∈ m1c := fun q hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hs | hr
    · rw [← huEF, ← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl (ExtHashMap.mem_union_iff.mpr
        (Or.inr hs)))
    · rw [← huEF]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr)
  have hNotExtOfTc : ∀ q, q ∈ mTc → q ∉ mExt0 := fun q hq hqe =>
    br_disj_mem_not_in hdTc hq
      (by rw [← huTd]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hExtIn1c q hqe)))
  have hNotExtOfTd : ∀ q, q ∈ mTd → q ∉ mExt0 := fun q hq hqe =>
    br_disj_mem_not_in hdTd hq (hExtIn1c q hqe)
  have hNotExtOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mExt0 := fun q hq hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hs | hr
    · exact br_disj_mem_not_in hdES hq hs
    · exact br_disj_mem_not_in hdEF (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
        hr
  have hNotCsOfTc : ∀ q, q ∈ mTc → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTc hq (by
      rw [← huTd, ← huTd2]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (Or.inr hqc))
  have hNotCsOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTd (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hqc))
      (by rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (Or.inl hq))
  have hdis : mTc.inter mStFix = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mStFix
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkt =>
        br_disj_mem_not_in hdTc hkt
          (by rw [← huTd, ← huTd2]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
              exact Or.inl (Or.inl hk))
    · rw [ite_eq_right hk]
  have hmFix : msTcFixedMem (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1
        mEnv0 htc8 hrtNe henvNe hNonInd)
      { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64
      , fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      td.ngPfx td.ngIdx (mTc.union mStFix) := by
    have hsp : (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer))
      (mTc.union mStFix) := sep_iff.mpr ⟨mTc, mStFix, rfl, hdis, hmTc, hmStFix⟩
    unfold sfTcMem sfLocalCtxMem sfKernelDiagMem at hsp
    unfold msTcFixedMem lkTypeCheckerMem
      lkKernelDiagMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
      v2IndTcEngMkCfg
    dsimp only; rw [← hVer1]; fperm hsp
  have hU : (mTc.union mStFix).union (mCs.union (mEnv0.union mExt0)) = m1a := by
    apply ExtHashMap.ext_getElem?; intro k
    have h1 := congrArg (·[k]?) huTc; have h2 := congrArg (·[k]?) huTd
    have h3 := congrArg (·[k]?) huTd2; have h4 := congrArg (·[k]?) huEF
    have h5 := congrArg (·[k]?) huES
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, mExt0] at h1 h2 h3 h4 h5 ⊢
    rw [← h1, ← h2, ← h3, ← h4, ← h5]
    cases mTc[k]? <;> cases mStFix[k]? <;> cases mCs[k]? <;> cases mEnv0[k]? <;>
      cases mSlack[k]? <;> cases mRest0[k]? <;> rfl
  have hD1 : mEnv0.inter mExt0 = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mExt0
    · rw [ite_eq_left hk]; exact ExtHashMap.getElem?_eq_none fun h => hNotExtOfEnv0 k h hk
    · rw [ite_eq_right hk]
  have hD2 : mCs.inter (mEnv0.union mExt0) = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mEnv0.union mExt0
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkc => ?_
      rcases ExtHashMap.mem_union_iff.mp hk with he | hx
      · exact hNotCsOfEnv0 k he hkc
      · exact hNotExtOfTd k (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hkc)) hx
    · rw [ite_eq_right hk]
  have hD3 : (mTc.union mStFix).inter (mCs.union (mEnv0.union mExt0)) = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mCs.union (mEnv0.union mExt0)
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkl => ?_
      rcases ExtHashMap.mem_union_iff.mp hkl with hkt | hks
      · rcases ExtHashMap.mem_union_iff.mp hk with hkc | hkx
        · exact hNotCsOfTc k hkt hkc
        · rcases ExtHashMap.mem_union_iff.mp hkx with hke | hke
          · exact br_disj_mem_not_in hdTc hkt (by
              rw [← huTd, ← huEF, ← huES]
              simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
              exact Or.inr (Or.inl (Or.inl hke)))
          · exact hNotExtOfTc k hkt hke
      · rcases ExtHashMap.mem_union_iff.mp hk with hkc | hkx
        · exact br_disj_mem_not_in hdTd2 hks hkc
        · rcases ExtHashMap.mem_union_iff.mp hkx with hke | hke
          · exact br_disj_mem_not_in hdTd
              (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hks))
              (by rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                  exact Or.inl (Or.inl hke))
          · exact hNotExtOfTd k (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hks))
              hke
    · rw [ite_eq_right hk]
  have h0 := sep_iff.mpr ⟨mTc.union mStFix, mCs.union (mEnv0.union mExt0), hU, hD3, hmFix,
    sep_iff.mpr ⟨mCs, mEnv0.union mExt0, rfl, hD2, hmCs,
      sep_iff.mpr ⟨mEnv0, mExt0, rfl, hD1, rfl, rfl⟩⟩⟩
  have h1 : ((msTcFixedMem _ _ td.ngPfx td.ngIdx ⋆ (lkDecodeTcToSfCaches td).mem stRaw ⋆
      Eq mEnv0 ⋆ Eq mExt0) ⋆ Eq ∅) m1a :=
    sep_iff.mpr ⟨m1a, ∅, br_union_empty m1a, br_inter_empty m1a, by fperm h0, rfl⟩
  dsimp only; fperm h1

private theorem br_exit_packMem {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64} {tcCap : Nat}
    {H2 : LkHeapMap} {ext2 : AllocMap} {ed : LkDecodeEnvData} {lkenv : LkEnv} {R_keep : Bag}
    {H1 : LkHeapMap} {F : Mem 64 → Prop} {mEnv0 mSlack mRest0 m2 : Mem 64}
    {dyn' : SfTcDyn} {cs' : SfTcCaches} {ngPfx' ngIdx' : BitVec 64}
    {htc8 : tcRaw + 8#64 ≠ 0#64} {hrtNe : rt ≠ 0#64} {henvNe : envRaw ≠ 0#64}
    {hNonInd : v2TcLkEnvNonIndBound8 lkenv}
    (hTd2Mem : ∀ mStPart mCs, mStPart.inter mCs = ∅ →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver)) mStPart →
      cs'.mem stRaw mCs →
      (sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)).mem
        (H2, ext2) stRaw rt pool envRaw (mStPart.union mCs))
    (hdSlRest : mSlack.inter mRest0 = ∅)
    (hmEd2 : ed.mem (H2, ext2) envRaw (mEnv0.union mSlack))
    (hmRest0 : (region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) mRest0)
    (hm' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      (msTcFixedMem (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
          htc8 hrtNe henvNe hNonInd) dyn' ngPfx' ngIdx' ⋆
       cs'.mem stRaw ⋆ Eq mEnv0 ⋆ Eq (mSlack.union mRest0) ⋆ Eq ∅)) m2) :
    let td2 := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
    (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
        dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
      td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 := by
  have hm'G : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      (msTcFixedMem (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
          htc8 hrtNe henvNe hNonInd) dyn' ngPfx' ngIdx' ⋆
       (cs'.mem stRaw ⋆ (Eq mEnv0 ⋆ (Eq (mSlack.union mRest0) ⋆ Eq ∅))))) m2 := by fperm hm'
  obtain ⟨mZ, mRest, huZ, hdZ, hmZ, hmRest⟩ := sep_iff.mp hm'G
  obtain ⟨mFix, mRest1, hu1, hd1, hmFix, hmRest1⟩ := sep_iff.mp hmRest
  obtain ⟨mCs, mRest2, hu2, hd2, hmCs, hmRest2⟩ := sep_iff.mp hmRest1
  obtain ⟨mE0, mRest3, hu3, hd3, hmE0, hmRest3⟩ := sep_iff.mp hmRest2
  obtain ⟨mEx, mF0, hu4, _, hmEx, hmF0⟩ := sep_iff.mp hmRest3
  subst hmE0; subst hmEx; subst hmF0
  rw [br_union_empty] at hu4; subst hu4
  unfold msTcFixedMem lkTypeCheckerMem
    lkKernelDiagMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
    v2IndTcEngMkCfg at hmFix
  dsimp only at hmFix
  obtain ⟨mTcPart, mStPart, huFix, hdFix, hmTcPart, hmStPart⟩ := sep_iff.mp (by
    unfold sfTcMem sfLocalCtxMem sfKernelDiagMem; fperm hmFix :
    (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
        dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver))) mFix)
  have hdStCs : mStPart.inter mCs = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mCs
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hks =>
        br_disj_mem_not_in hd1
          (by rw [← huFix]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hks))
          (by rw [← hu2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hk))
    · rw [ite_eq_right hk]
  have hmTd2 := hTd2Mem mStPart mCs hdStCs hmStPart hmCs
  have hD_ed_r : (mEnv0.union mSlack).inter mRest0 = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mRest0
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkl => ?_
      rcases ExtHashMap.mem_union_iff.mp hkl with he | hs
      · exact br_disj_mem_not_in hd3 he (ExtHashMap.mem_union_iff.mpr (Or.inr hk))
      · exact br_disj_mem_not_in hdSlRest hs hk
    · rw [ite_eq_right hk]
  have hD_td_edr : (mStPart.union mCs).inter ((mEnv0.union mSlack).union mRest0) = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ (mEnv0.union mSlack).union mRest0
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkl => ?_
      have hInR2 : k ∈ mRest2 := by
        rw [← hu3]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hk ⊢
        rcases hk with (he | hs) | hr
        · exact Or.inl he
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hr)
      rcases ExtHashMap.mem_union_iff.mp hkl with hs | hc
      · exact br_disj_mem_not_in hd1
          (by rw [← huFix]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hs))
          (by rw [← hu2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hInR2))
      · exact br_disj_mem_not_in hd2 hc hInR2
    · rw [ite_eq_right hk]
  have hD_tc_all : mTcPart.inter ((mStPart.union mCs).union ((mEnv0.union mSlack).union mRest0)) =
      ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ (mStPart.union mCs).union ((mEnv0.union mSlack).union mRest0)
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkt => ?_
      rcases ExtHashMap.mem_union_iff.mp hk with hsc | her
      · rcases ExtHashMap.mem_union_iff.mp hsc with hs | hc
        · exact br_disj_mem_not_in hdFix hkt hs
        · exact br_disj_mem_not_in hd1
            (by rw [← huFix]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hkt))
            (by rw [← hu2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hc))
      · have hInR2 : k ∈ mRest2 := by
          rw [← hu3]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at her ⊢
          rcases her with (he | hs) | hr
          · exact Or.inl he
          · exact Or.inr (Or.inl hs)
          · exact Or.inr (Or.inr hr)
        exact br_disj_mem_not_in hd1
          (by rw [← huFix]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hkt))
          (by rw [← hu2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hInR2))
    · rw [ite_eq_right hk]
  have hUAll : mTcPart.union ((mStPart.union mCs).union ((mEnv0.union mSlack).union mRest0)) =
      mRest := by
    apply ExtHashMap.ext_getElem?; intro k
    have h1 := congrArg (·[k]?) hu1; have h2 := congrArg (·[k]?) hu2
    have h3 := congrArg (·[k]?) hu3; have h4 := congrArg (·[k]?) huFix
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at h1 h2 h3 h4 ⊢
    rw [← h1, ← h2, ← h3, ← h4]
    cases mTcPart[k]? <;> cases mStPart[k]? <;> cases mCs[k]? <;> cases mEnv0[k]? <;>
      cases mSlack[k]? <;> cases mRest0[k]? <;> rfl
  have hFinal := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ,
    sep_iff.mpr ⟨mTcPart, (mStPart.union mCs).union ((mEnv0.union mSlack).union mRest0), hUAll,
      hD_tc_all, hmTcPart,
      sep_iff.mpr ⟨mStPart.union mCs, (mEnv0.union mSlack).union mRest0, rfl, hD_td_edr, hmTd2,
        sep_iff.mpr ⟨mEnv0.union mSlack, mRest0, rfl, hD_ed_r, hmEd2, hmRest0⟩⟩⟩⟩
  dsimp only; fperm hFinal

/-! ## 2. Public Plain Exact-RC + Open-`Δ` 19-Rule Semantic Enter & Exit Bridges -/

public section

/-- **Plain Exact-RC + Open-`Δ` 19-Rule Semantic Entry Bridge (`v2IndTcEng_tcSem_enter`):**
bridges `v2IndTcPre` (post-`lk_sf_v2_alloc_tc`, arbitrary `pool` and arbitrary open `Δ : VLCtx`!)
straight into `v2TcSemInvB RoState.empty`! -/
theorem v2IndTcEng_tcSem_enter
    {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64} {tcCap : Nat}
    {H1 : LkHeapMap} {ext0 : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m1 : Mem 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 pfxNm : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {Δ : VLCtx}
    (hrtNe : rt ≠ 0#64) (htc8 : tcRaw + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hEnv1 : sfSafeEnvInv (H1, AllocMap.insert ext0 tcRaw tcCap) envRaw ed)
    (hTc1 : sfSafeTcInv (H1, AllocMap.insert ext0 tcRaw tcCap) stRaw envRaw td)
    (hVer1 : td.envVer = lkTcEnvVerTag envRaw ed.ver)
    (hNg1 : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLctx1 : LiveLctxChainMemSafe H1 lctxN lh)
    (hInv1 : v2HeapInv H1 (bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag
      (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)))))
    (hSplit1 : v2ExtFramedSplit (AllocMap.insert ext0 tcRaw tcCap) tcRaw stRaw envRaw ed td
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))
    (hAl1 : V2IndObsEnvTableAligned m1 ed lkenv)
    (hSlot1 : v2ObsEnvSlotsMatch H1 ed lkenv) (hMeta1 : v2ObsEnvMetaMatch ed lkenv)
    (hPfx1 : LiveNameIn H1 td.ngPfx pfxNm)
    (hLenEq : lctxN.length = Δ.entries.length)
    (hImpNg : ∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm td.ngIdx.toNat id)
    (hFvWf : v2TcFVarStoreWf pfx0 pfxNm ng0 td.ngIdx.toNat fvSt)
    (hNdΔ : VLCtx.FVarsNodup Δ.entries)
    (hCtxWf : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx)
    (hChainWf : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v H1 lh Δ.entries)
    (hCompat : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
      lkenv lps v fvSt Δ)
    (hCaches : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm ng0 td.ngIdx.toNat fvSt H1
      (lkDecodeTcToSfCaches td))
    (hMatches : v2LiveVLCtxMatchesStore fvSt H1 lh Δ.entries.length)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (AllocMap.insert ext0 tcRaw tcCap) ⋆
      sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
      td.mem (H1, AllocMap.insert ext0 tcRaw tcCap) stRaw rt pool envRaw ⋆
      ed.mem (H1, AllocMap.insert ext0 tcRaw tcCap) envRaw ⋆
      region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m1) :
    let R_keep := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    ∃ (henvNe : envRaw ≠ 0#64) (mEnv0 mSlack mRest0 : Mem 64) (rawBase A_ext0 : AllocMap)
      (H_sub : LkHeapMap),
      let cfg := v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
        htc8 hrtNe henvNe hNonInd
      let mExt0 := mSlack.union mRest0
      let extInv := v2IndTcEngExtInv A_ext0 mExt0
      let dyn0 : SfTcDyn :=
        { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64
        , fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
      stRaw ≠ 0#64 ∧
      rawBase tcRaw = some tcCap ∧
      (∀ q c, q ≠ tcRaw → rawBase q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) ∧
      (∀ q c, ext0 q = some c →
        (q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) → rawBase q = some c) ∧
      (∀ q c, A_ext0 q = some c →
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) ∧
      (∀ q c, ext0 q = some c →
        (∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
        A_ext0 q = some c) ∧
      mEnv0.inter mSlack = ∅ ∧ mSlack.inter mRest0 = ∅ ∧
      ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack) ∧
      (region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) mRest0 ∧
      (∀ p e, LiveExprIn H1 p e → HeapReach H1 (rcSupp R_keep) p →
        LiveExprIn (lkHeapMaskTwoZone H_sub) p e) ∧
      (∀ p lp, LiveLpsIn H1 p lp → HeapReach H1 (rcSupp R_keep) p →
        LiveLpsIn (lkHeapMaskTwoZone H_sub) p lp) ∧
      (∀ p, HeapReach H1 (rcSupp R_keep) p →
        HeapReach (lkHeapMaskTwoZone H_sub) (rcSupp R_keep) p) ∧
      v2TcSemInvB RoState.empty cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn0
        (lkHeapMaskTwoZone H_sub) bagEmpty AllocMap.empty emp Δ 128 m1 := by
  let ext1 := AllocMap.insert ext0 tcRaw tcCap
  let R_keep := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
  have henvNe : envRaw ≠ 0#64 := hEnv1.1
  have hstNe : stRaw ≠ 0#64 := hTc1.1
  have hInvEd : v2HeapInv H1 (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh)
      (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) rest)))) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hInv1
  obtain ⟨hSnd, hCmp⟩ := br_envAligned_to_sndCmp hEnv1 hInvEd (by fperm hm1) hAl1 hSlot1
  obtain ⟨mZ, m1a, huZ, hdZ, hmZ, hm1a⟩ := sep_iff.mp (by fperm hm1 :
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext1 ⋆
      (sfTcMem tcRaw stRaw lh ln pool 1#32 0#32 0#64 0#64 64#64 128#64
         0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       (td.mem (H1, ext1) stRaw rt pool envRaw ⋆
        (ed.mem (H1, ext1) envRaw ⋆
         (region (tcRaw + 120#64) (tcCap - 120) ⋆
          v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F))))) m1)
  obtain ⟨mTc, m1b, huTc, hdTc, hmTc, hm1b⟩ := sep_iff.mp hm1a
  obtain ⟨mTd, m1c, huTd, hdTd, hmTd, hm1c⟩ := sep_iff.mp hm1b
  obtain ⟨mEnvFull, mRest0, huEF, hdEF, hmEF, hmRest0⟩ := sep_iff.mp hm1c
  have hmEnvSp := br_envData_to_cov (R_env := R_keep) hEnv1
    (fun q => by simp only [R_keep, bagAdd]; omega) hMeta1 hSnd hCmp hmEF
  obtain ⟨mEnv0, mSlack, huES, hdES, hmEnv0, hmSlack⟩ := sep_iff.mp hmEnvSp
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc1 hmTd
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  obtain ⟨mStFix, mCs, huTd2, hdTd2, hmStFix, hmCs⟩ := sep_iff.mp (by fperm hmTdCs :
    ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
     cs.mem stRaw) mTd)
  have hdSlRest : mSlack.inter mRest0 = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mRest0
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hks =>
        br_disj_mem_not_in hdEF
          (by rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hks) hk
    · rw [ite_eq_right hk]
  let mExt0 := mSlack.union mRest0
  let rawBase : AllocMap := fun q =>
    if q = tcRaw then some tcCap
    else if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext0 q
    else none
  let A_ext0 : AllocMap := fun q => if q ∈ mExt0 then ext0 q else none
  have hTcInMTc : tcRaw ∈ mTc :=
    sep_mem_of_left (by unfold sfTcMem at hmTc; fperm hmTc : (cell64 tcRaw stRaw ⋆ _) mTc)
      fun _ hc => br_cell64_base hc
  have hStInMSt : stRaw ∈ mStFix :=
    sep_mem_of_left (by fperm hmStFix : (cell64 stRaw rt ⋆ _) mStFix)
      fun _ hc => br_cell64_base hc
  have hEnvInMEnv0 : envRaw ∈ mEnv0 := by
    rcases hmEnv0.1 with ⟨_, es, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    exact sep_mem_of_left
      (by unfold lkEnvStructMem at hmE; fperm hmE : (cell64 envRaw es ⋆ _) mEnv0)
      fun _ hc => br_cell64_base hc
  have hEsInMEnv0 : ed.es ≠ 0#64 → ed.es ∈ mEnv0 := fun hes => by
    obtain ⟨hcapPos, _, _, hleAc, hnwAc, htok, hsl, _⟩ := hEnv1.2.2 hes
    unfold LkDecodeEnvData.mem at hmEF; rw [ite_eq_right hes, htok] at hmEF
    rcases hmEF with ⟨_, _, hsp⟩
    have hInFull : ed.es ∈ mEnvFull := by
      have hsp' : (lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
          cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
          cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvSlots ed.es ed.slots ⋆
          lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) (allocCap (ed.cap.toNat * 32)))
          mEnvFull := by unfold lkEnvFullMem at hsp; fperm hsp
      obtain ⟨ma, _, rfl, _, hma, _⟩ := sep_iff.mp (by fperm hsp' :
        ((lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
          cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
          cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvSlots ed.es ed.slots) ⋆ _) mEnvFull)
      exact ExtHashMap.mem_union_iff.mpr (Or.inl (br_ed_es_mem (by omega) hma))
    have hNotSl : ed.es ∉ mSlack := by
      rw [ite_eq_right hes, htok] at hmSlack
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmSlack
      rcases hmSlack with ⟨bs, hbsLen, hAt⟩
      intro hmem; rw [hAt, mem_At_iff, hbsLen] at hmem; rcases hmem with ⟨i, hi, hEq⟩
      have h0 : BitVec.ofNat 64 (ed.cap.toNat * 32 + i) = 0#64 := by
        have h1 : ed.es + BitVec.ofNat 64 (ed.cap.toNat * 32 + i) = ed.es := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact hEq.symm
        bv_omega
      have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
    rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hInFull
    exact hInFull.resolve_right hNotSl
  have hBufInMCs : ∀ q c, cs.bufLive q = some c → q ∈ mCs := fun q c hq =>
    UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed hCsWf q c hq mCs hmCs
  have hBufSubExt1 : ∀ q c, cs.bufLive q = some c → ext1 q = some c := fun q c hq =>
    br_tcCacheBufs_sub hmTd (by
      change UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td q = some c; rw [← hBufEq]; exact hq)
  have hExtIn1c : ∀ q, q ∈ mExt0 → q ∈ m1c := fun q hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hs | hr
    · rw [← huEF, ← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl (ExtHashMap.mem_union_iff.mpr
        (Or.inr hs)))
    · rw [← huEF]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr)
  have hNotExtOfTc : ∀ q, q ∈ mTc → q ∉ mExt0 := fun q hq hqe =>
    br_disj_mem_not_in hdTc hq
      (by rw [← huTd]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hExtIn1c q hqe)))
  have hNotExtOfTd : ∀ q, q ∈ mTd → q ∉ mExt0 := fun q hq hqe =>
    br_disj_mem_not_in hdTd hq (hExtIn1c q hqe)
  have hNotExtOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mExt0 := fun q hq hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hs | hr
    · exact br_disj_mem_not_in hdES hq hs
    · exact br_disj_mem_not_in hdEF (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
        hr
  have hNotCsOfTc : ∀ q, q ∈ mTc → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTc hq (by
      rw [← huTd, ← huTd2]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inl (Or.inr hqc))
  have hNotCsOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mCs := fun q hq hqc =>
    br_disj_mem_not_in hdTd (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hqc))
      (by rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (Or.inl hq))
  have hDisjRE : ∀ q, rawBase q = none ∨ A_ext0 q = none := fun q => by
    by_cases h1 : q = tcRaw
    · right; dsimp only [A_ext0]; rw [h1, ite_eq_right (hNotExtOfTc tcRaw hTcInMTc)]
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; dsimp only [A_ext0]
        rcases h2 with hq | hq | ⟨hes, hq⟩
        · rw [hq, ite_eq_right (hNotExtOfTd stRaw
            (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hStInMSt)))]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 envRaw hEnvInMEnv0)]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 ed.es (hEsInMEnv0 hes))]
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjRC : ∀ q, rawBase q = none ∨ cs.bufLive q = none := fun q => by
    by_cases h1 : q = tcRaw
    · right; cases hc : cs.bufLive q with
      | none => rfl
      | some c => exact False.elim (hNotCsOfTc tcRaw hTcInMTc (h1 ▸ hBufInMCs q c hc))
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; cases hc : cs.bufLive q with
        | none => rfl
        | some c =>
          exfalso; have hqCs := hBufInMCs q c hc
          rcases h2 with hq | hq | ⟨hes, hq⟩
          · exact br_disj_mem_not_in hdTd2 hStInMSt (hq ▸ hqCs)
          · exact hNotCsOfEnv0 envRaw hEnvInMEnv0 (hq ▸ hqCs)
          · exact hNotCsOfEnv0 ed.es (hEsInMEnv0 hes) (hq ▸ hqCs)
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjEC : ∀ q, A_ext0 q = none ∨ cs.bufLive q = none := fun q => by
    cases hc : cs.bufLive q with
    | none => exact Or.inr rfl
    | some c =>
      left; dsimp only [A_ext0]
      rw [ite_eq_right (hNotExtOfTd q
        (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hc))))]
  have hExtUnionEq :
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext0 cs.bufLive)) AllocMap.empty =
        ext1 := by
    funext q; simp only [allocMapUnion, AllocMap.empty]
    by_cases hqt : q = tcRaw
    · subst hqt; simp [rawBase, ext1]
    · simp only [ext1, AllocMap.insert, hqt, ↓reduceIte]
      by_cases hR : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_left hR]
        cases h0 : ext0 q with
        | some c => rfl
        | none =>
          have hA : A_ext0 q = none := by dsimp only [A_ext0]; split <;> simp [h0]
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl
            | some c =>
              have h1 := hBufSubExt1 q c hc; simp [ext1, hqt, h0] at h1
          rw [hA, hC]
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_right hR]
        cases h0 : ext0 q with
        | none =>
          have hA : A_ext0 q = none := by dsimp only [A_ext0]; split <;> simp [h0]
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl
            | some c =>
              have h1 := hBufSubExt1 q c hc; simp [ext1, hqt, h0] at h1
          rw [hA, hC]
        | some c =>
          have h1 : ext1 q = some c := by simp [ext1, hqt, h0]
          rcases hSplit1 q c h1 with ⟨_, hEq⟩ | hEq | hEq | ⟨hes, hEq⟩ | hbuf | hF
          · exact absurd hEq hqt
          · exact absurd (Or.inl hEq) hR
          · exact absurd (Or.inr (Or.inl hEq)) hR
          · exact absurd (Or.inr (Or.inr ⟨hes, hEq⟩)) hR
          · have hC : cs.bufLive q = some c := by
              have hb : UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td q = some c := hbuf
              rwa [← hBufEq] at hb
            have hA : A_ext0 q = none := (hDisjEC q).resolve_right (by rw [hC]; simp)
            rw [hA, hC]
          · have hInRest : q ∈ mRest0 := sep_mem_of_left (by fperm hmRest0 :
              (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest0) hF
            have hInExt : q ∈ mExt0 := ExtHashMap.mem_union_iff.mpr (Or.inr hInRest)
            dsimp only [A_ext0]; rw [ite_eq_left hInExt, h0]
  let dyn0 : SfTcDyn :=
    { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64
    , fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let R_loc : BitVec 64 → Nat := fun p => msLocRc dyn0 cs R_pin td.ngPfx p + bagEmpty p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull R_keep bagEmpty p
  have hLhNe0 : lh ≠ 0#64 := by
    cases hLctx1 with
    | nil => decide
    | cons _ hc _ _ => exact hc.1
  have hRtotEq : R_tot = bagAdd (v2BagOfOptPtr lh) (bagAdd td.bag R_keep) := by
    funext p
    have hL : rcUnit lh p = v2BagOfOptPtr lh p := by
      simp [rcUnit, v2BagOfOptPtr, hLhNe0, bagSingle]
    have hD : UnivTcTotalTermBase.diagRc dyn0 p = 0 :=
      congrFun (UnivTcTotalTermBase.diagRc_zero dyn0 rfl rfl rfl) p
    have hNg : rcUnit td.ngPfx p = bagSingle td.ngPfx p := rfl
    have hCsP : sfTcCachesMapRc cs p + R_pin p + bagSingle td.ngPfx p = td.bag p := by
      have h1 := hRcCs p
      dsimp only [cs, R_pin, LkDecodeTcStateData.bag, bagAdd, rcUnit, bagSingle] at h1 ⊢
      omega
    dsimp only [R_tot, R_loc, msLocRc, rcFull, bagEmpty, R_keep, bagAdd, dyn0]
    rw [show UnivTcTotalTermBase.diagRc
      { head := lh, numIdx := ln, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64
      , fl := 128#64, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 } p = 0 from hD,
      hL, hNg]
    omega
  have hV2Tot : v2HeapInv H1 R_tot := hRtotEq.symm ▸ hInv1
  let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
  have hSub : LkHeapStrictSub H_sub H1 (rcSupp R_tot) := v2HeapInv_strictSub hV2Tot
  have hLeToSub : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hRkeepLeTot : ∀ q, R_keep q ≤ R_tot q := fun q => by
    dsimp only [R_tot, R_loc, rcFull, bagEmpty]; omega
  have hRawFr : RawBaseFramedIn
      (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
        htc8 hrtNe henvNe hNonInd) rawBase mEnv0 := by
    intro q c hq; dsimp only [rawBase] at hq
    by_cases hqt : q = tcRaw
    · subst hqt; left; intro dyn ngP ngI m0 hm0
      unfold msTcFixedMem lkTypeCheckerMem v2IndTcEngMkCfg at hm0
      exact sep_mem_of_left (by fperm hm0 : (cell64 q stRaw ⋆ _) m0)
        fun _ hc => br_cell64_base hc
    · rw [ite_eq_right hqt] at hq
      by_cases hR : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · rcases hR with rfl | rfl | ⟨hes, rfl⟩
        · left; intro dyn ngP ngI m0 hm0
          unfold msTcFixedMem v2IndTcEngMkCfg at hm0
          exact sep_mem_of_left (by fperm hm0 : (cell64 q rt ⋆ _) m0)
            fun _ hc => br_cell64_base hc
        · exact Or.inr hEnvInMEnv0
        · exact Or.inr (hEsInMEnv0 hes)
      · rw [ite_eq_right hR] at hq; cases hq
  have hCachesSub : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm ng0 td.ngIdx.toNat
      fvSt (lkHeapMaskTwoZone H_sub) cs :=
    (br_caches_mask_iff hSub hCsWf fun q hq => by
      dsimp only [rcSupp, R_tot, R_loc, msLocRc, cs, R_pin] at hq ⊢; omega).1 hCaches
  have hLhReach : lh ≠ 1#64 → HeapReach H1 (rcSupp R_tot) lh := fun _ =>
    TwoZoneReach.root (by
      dsimp only [rcSupp, R_tot, R_loc, msLocRc, rcUnit, dyn0]; simp only [↓reduceIte]; omega)
  have hChainSub := br_lctxChainWf_mask_of_real hSub hLhReach hChainWf
  have hMatchesSub : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H_sub) lh Δ.entries.length :=
    v2LiveVLCtxMatchesStore_mask_iff.mpr (by
      cases hLctx1 with
      | nil =>
        have h0 : Δ.entries.length = 0 := by simpa using hLenEq.symm
        rw [h0]; rfl
      | cons _ hc _ _ =>
        have hne : lh ≠ 1#64 := fun h1 => by rw [h1] at hc; exact absurd hc.2.1 (by decide)
        exact v2LiveVLCtxMatchesStore_mono_on (heapClosed_reach H1 (rcSupp R_tot)) hLeToSub
          (hLhReach hne) hMatches)
  have hmPack : (LkTwoZoneExtInv rt H1 LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext0 cs.bufLive)) AllocMap.empty) ⋆
      (msTcFixedMem (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
          htc8 hrtNe henvNe hNonInd) dyn0 td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
        Eq mEnv0 ⋆ Eq mExt0 ⋆ Eq ∅)) m1 := by
    rw [hExtUnionEq]
    exact sep_iff.mpr ⟨mZ, m1a, huZ, hdZ, hmZ,
      br_enter_packMem huTc hdTc huTd hdTd huEF hdEF huES hdES huTd2 hdTd2 hVer1 hmTc hmStFix hmCs⟩
  have hEsRaw : ed.es ≠ 0#64 → ∀ c, ext1 ed.es = some c → rawBase ed.es = some c :=
    fun hes c hc => by
    have hNe : ed.es ≠ tcRaw := fun hEq => by
      subst hEq
      exact br_disj_mem_not_in hdTc hTcInMTc (by
        rw [← huTd, ← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inl (Or.inl (hEsInMEnv0 hes))))
    have h0 : ext0 ed.es = some c := by simpa [ext1, AllocMap.insert, hNe] using hc
    dsimp only [rawBase]; rw [ite_eq_right hNe, ite_eq_left (Or.inr (Or.inr ⟨hes, rfl⟩))]; exact h0
  have hNeStTc : stRaw ≠ tcRaw := fun hEq =>
    br_disj_mem_not_in hdTc (hEq ▸ hTcInMTc)
      (by rw [← huTd, ← huTd2]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (Or.inl hStInMSt))
  have hNeEnvTc : envRaw ≠ tcRaw := fun hEq =>
    br_disj_mem_not_in hdTc (hEq ▸ hTcInMTc)
      (by rw [← huTd, ← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inr (Or.inl (Or.inl hEnvInMEnv0)))
  have hNeEsTc : ed.es ≠ 0#64 → ed.es ≠ tcRaw := fun hes hEq =>
    br_disj_mem_not_in hdTc (hEq ▸ hTcInMTc)
      (by rw [← huTd, ← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inr (Or.inl (Or.inl (hEsInMEnv0 hes))))
  refine ⟨henvNe, mEnv0, mSlack, mRest0, rawBase, A_ext0, H_sub, hstNe,
    (by dsimp only [rawBase]; simp),
    (fun q c hne hq => by
      dsimp only [rawBase] at hq; rw [ite_eq_right hne] at hq
      by_cases hR : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · exact hR
      · rw [ite_eq_right hR] at hq; cases hq),
    (fun q c hq hR => by
      have hne : q ≠ tcRaw := by
        rcases hR with rfl | rfl | ⟨hes, rfl⟩
        · exact hNeStTc
        · exact hNeEnvTc
        · exact hNeEsTc hes
      dsimp only [rawBase]; rw [ite_eq_right hne, ite_eq_left hR]; exact hq),
    (fun q c hq => by
      dsimp only [A_ext0] at hq
      by_cases hqm : q ∈ mExt0
      · rw [ite_eq_left hqm] at hq
        have hqt : q ≠ tcRaw := fun hEq => hNotExtOfTc q (hEq ▸ hTcInMTc) hqm
        have h1 : ext1 q = some c := by simpa [ext1, AllocMap.insert, hqt] using hq
        rcases hSplit1 q c h1 with ⟨_, hEq⟩ | hEq | hEq | ⟨hes, hEq⟩ | hbuf | hF
        · exact absurd hEq hqt
        · exact False.elim (hNotExtOfTd q (by
            rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl (hEq ▸ hStInMSt))) hqm)
        · exact False.elim (hNotExtOfEnv0 q (hEq ▸ hEnvInMEnv0) hqm)
        · exact False.elim (hNotExtOfEnv0 q (hEq ▸ hEsInMEnv0 hes) hqm)
        · have hC : cs.bufLive q = some c := by
            have hb : UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td q = some c := hbuf
            rwa [← hBufEq] at hb
          exact False.elim (hNotExtOfTd q (by
            rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hC))) hqm)
        · exact hF
      · rw [ite_eq_right hqm] at hq; cases hq),
    (fun q c hq hF => by
      have hInRest : q ∈ mRest0 := sep_mem_of_left (by fperm hmRest0 :
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mRest0) hF
      dsimp only [A_ext0]
      rw [ite_eq_left (by dsimp only [mExt0]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hInRest))]
      exact hq),
    hdES, hdSlRest, br_ed_mem_heap_indep hEsRaw (by rw [huES]; exact hmEF), hmRest0,
    (fun p e he hRp => liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; have := hRkeepLeTot q
        change 0 < R_keep q at hq; omega) p hRp) he)),
    (fun p lp hlp hRp => liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; have := hRkeepLeTot q
        change 0 < R_keep q at hq; omega) p hRp) hlp)),
    (fun p hRp => heapReach_mask_iff.mpr (heapReach_of_heapLeOn
      (UnivTcWhnfDeepWpBase.liveFootprint_reach hV2Tot.1.2.1 fun q hq =>
        hV2Tot.1.2.2.2.2.2.2.2 q (by
          dsimp only [rcSupp] at hq ⊢; have := hRkeepLeTot q
          change 0 < R_keep q at hq; omega))
      (hLeToSub.anti fun q hq => heapReach_mono_root (fun x hx => by
        dsimp only [rcSupp] at hx ⊢; have := hRkeepLeTot x
        change 0 < R_keep x at hx; omega) q hq)
      (fun _ h => TwoZoneReach.root h) p hRp)),
    ⟨H_sub, ∅, mExt0, mEnv0, H1, cs, R_pin, bagEmpty, A_ext0, td.ngPfx, td.ngIdx, pfxNm, lctxN,
      rfl, br_inter_empty m1, (congrFun eq_empty_eq_emp ∅).mp rfl, allocFramedIn_empty ∅,
      allocFramedIn_to_extFramed (allocFramedIn_empty ∅),
      ⟨rfl, rfl, rfl, fun q c hq mx hmx => by
        cases hmx; dsimp only [A_ext0] at hq
        by_cases hqm : q ∈ mExt0
        · exact hqm
        · rw [ite_eq_right hqm] at hq; cases hq⟩,
      ⟨hmEnv0, rfl, LkHeapLeOn.refl _ _⟩, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
      (fun _ => Or.inr rfl), hV2Tot.1.1, hV2Tot.1.2.1, hV2Tot.1.2.2.1, hV2Tot.1.2.2.2.1,
      hV2Tot.1.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.2.2,
      hCsWf, Nat.le_refl 128, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      hLenEq, hLctx1, Or.inl rfl, hPfx1, hNg1, hmPack, hImpNg, hFvWf, hNdΔ, hCtxWf, hChainSub,
      hCompat, Or.inl rfl, hCachesSub, hMatchesSub⟩⟩

/-- **Plain Exact-RC + Open-`Δ` 19-Rule Semantic Exit Bridge (`v2IndTcEng_tcSem_exit`):**
unpacks `v2TcSemInvB RoState.empty` back into `v2Obs_fb_freeTc_post_step_gen`-ready state plus
exact `td2.envVer = lkTcEnvVerTag envRaw ed.ver`, `v2TcSemCachesValidB`, `v2TcFVarStoreWf`,
`LiveNameIn H2 td2.ngPfx pfxNm'`, and `∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm'
td2.ngIdx.toNat id`! -/
theorem v2IndTcEng_tcSem_exit
    {st rt pool envRaw stRaw tcRaw lh ln : BitVec 64} {tcCap : Nat}
    {H1 H' : LkHeapMap} {ext0 : AllocMap} {ed : LkDecodeEnvData}
    {rest : Bag} {F : Mem 64 → Prop} {mEnv0 mSlack mRest0 m2 : Mem 64}
    {rawBase A_ext0 : AllocMap}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {pfx0 : LkName} {ng0 : Nat} {fvSt : SfFVarStore} {dyn' : SfTcDyn} {Δ : VLCtx}
    {r_out : BitVec 64} {k' : Nat}
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (htcNe : tcRaw ≠ 0#64) (htc8 : tcRaw + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hEnv1 : sfSafeEnvInv (H1, AllocMap.insert ext0 tcRaw tcCap) envRaw ed)
    (hAr1 : v2EnvRecArityOk (H1, AllocMap.insert ext0 tcRaw tcCap) ed)
    (hRawTc : rawBase tcRaw = some tcCap)
    (hRawRest : ∀ q c, q ≠ tcRaw → rawBase q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hExtToRaw : ∀ q c, ext0 q = some c →
      (q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) → rawBase q = some c)
    (hAextSub : ∀ q c, A_ext0 q = some c →
      ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF)
    (hFToAext : ∀ q c, ext0 q = some c →
      (∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
      A_ext0 q = some c)
    (hdSlRest : mSlack.inter mRest0 = ∅)
    (hmEF0 : ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack))
    (hmRest0 : (region (tcRaw + 120#64) (tcCap - 120) ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) mRest0)
    (hExit :
      v2TcSemInvB RoState.empty
        (v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv
          (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)) H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase (v2IndTcEngExtInv A_ext0 (mSlack.union mRest0))
        bud env lps v pfx0 ng0 fvSt dyn' H'
        (if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out)
        AllocMap.empty emp Δ k' m2) :
    let R_keep := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
    let ext1 := AllocMap.insert ext0 tcRaw tcCap
    ∃ (H2 : LkHeapMap) (ext2 : AllocMap) (td2 : LkDecodeTcStateData) (pfxNm' : LkName),
      LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H2 ∧
      LkDecodePreservesReach (H1, ext1) (H2, ext2) R_keep
        (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
          ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) ∧
      v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
      sfSafeEnvInv (H2, ext2) envRaw ed ∧ sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
      td2.envVer = lkTcEnvVerTag envRaw ed.ver ∧
      v2EnvRecArityOk (H2, ext2) ed ∧ td2.ngIdx.toNat ≤ 0xFFFFFFFF ∧
      LiveNameIn H2 td2.ngPfx pfxNm' ∧
      (∀ id, lkNameGenFresh pfx0 ng0 id → lkNameGenFresh pfxNm' td2.ngIdx.toNat id) ∧
      v2TcFVarStoreWf pfx0 pfxNm' ng0 td2.ngIdx.toNat fvSt ∧
      v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm' ng0 td2.ngIdx.toNat fvSt H2
        (lkDecodeTcToSfCaches td2) ∧
      (∀ p e, LiveExprIn H' p e → LiveExprIn H2 p e) ∧
      v2HeapInv H2 (bagAdd (v2BagOfOptPtr r_out) (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1 dyn'.d2
        dyn'.dn) (bagAdd td2.bag R_keep))) ∧
      LkExtFramed ext2
        (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
           dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
         td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
         region (tcRaw + 120#64) (tcCap - 120) ⋆
         v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) ∧
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
        sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
          dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
        td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
        region (tcRaw + 120#64) (tcCap - 120) ⋆
        v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) m2 := by
  let R_keep := bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest)
  let ext1 := AllocMap.insert ext0 tcRaw tcCap
  let cfg := v2IndTcEngMkCfg rt pool envRaw ed.ver stRaw tcRaw lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let R_out : Bag := if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out
  rcases hExit with ⟨H_sub', mF', mExt', mEnv', H2, cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', lctxNodes', hH', _, hmF', _, _, ⟨hRext', hAext', hmExt', _⟩,
    ⟨_, hMEnvEq, hleKeep⟩, _, hSub', hDisjRE', hDisjRC', hDisjEC', _, hwf', hnd', hmd',
    hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf', _, _, _, _, _, _, hch', _, hng', hngIdx', hm',
    hImpNg', hFvWf', _, _, _, _, _, hCaches', _⟩
  cases hRext'; cases hAext'; cases hmExt'
  have hmFEq : mF' = ∅ := ((congrFun eq_empty_eq_emp mF').mpr hmF').symm; subst hmFEq
  have hMEnvEq' : mEnv' = mEnv0 := by
    dsimp only [cfg, v2IndTcEngMkCfg] at hMEnvEq; exact hMEnvEq.symm
  subst mEnv'
  let ext2 : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext0 cs'.bufLive)
  have hExt2Eq : allocMapUnion ext2 AllocMap.empty = ext2 := by
    funext q; simp only [allocMapUnion, AllocMap.empty]; cases ext2 q <;> rfl
  have hm'' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
      (msTcFixedMem cfg dyn' ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆ Eq mEnv0 ⋆
        Eq (mSlack.union mRest0) ⋆ Eq ∅)) m2 := by
    have h1 := hm'; dsimp only [cfg, v2IndTcEngMkCfg] at h1 ⊢
    change (LkTwoZoneExtInv rt H2 LkPersistMap.empty
      (allocMapUnion ext2 AllocMap.empty) ⋆ _) m2 at h1
    rw [hExt2Eq] at h1; exact h1
  let td2 := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
  have hRtot2 : v2HeapInv H2 (fun p => (msLocRc dyn' cs' R_pin' ngPfx' p + bagEmpty p) +
      rcFull R_keep R_out p) :=
    ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
      UnivMpzBoundLeBase.lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
  have hCsBufSub2 : ∀ q c, cs'.bufLive q = some c → ext2 q = some c := fun q c hq => by
    have h1 := (hDisjRC' q).resolve_right (by rw [hq]; simp)
    have h2 := (hDisjEC' q).resolve_right (by rw [hq]; simp)
    simp [ext2, allocMapUnion, h1, h2, hq]
  have hRawSub2 : ∀ q c, rawBase q = some c → ext2 q = some c := fun q c hq => by
    simp [ext2, allocMapUnion, hq]
  have hAextSub2 : ∀ q c, A_ext0 q = some c → ext2 q = some c := fun q c hq => by
    have h1 := (hDisjRE' q).resolve_right (by rw [hq]; simp)
    simp [ext2, allocMapUnion, h1, hq]
  have hRawExt2 : ∀ q c, ext2 q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64 := fun q c hq => by
    obtain ⟨mZ0, _, _, _, hmZ0, _⟩ := sep_iff.mp hm''
    exact ce_ext_some_bounds hmZ0 hq
  have hTd2Pack : ∀ mStPart mCs, mStPart.inter mCs = ∅ →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
        lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆
        cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver)) mStPart →
      cs'.mem stRaw mCs → td2.mem (H2, ext2) stRaw rt pool envRaw (mStPart.union mCs) :=
    fun mStPart mCs hdStCs hmStPart hmCs =>
      (sfMemSafeCachesWf_to_lkDecodeTc hstNe hng' hcsWf' hCsBufSub2 hRawExt2
        (by have hsp := sep_iff.mpr ⟨mStPart, mCs, rfl, hdStCs, hmStPart, hmCs⟩; fperm hsp)).2.2.2
  have hTd2Meta : sfSafeTcInv (H2, ext2) stRaw envRaw td2 ∧
      v2TcCacheBufs td2 = cs'.bufLive ∧
      (∀ p, td2.bag p ≤ sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p) := by
    have hm''G : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆
        (msTcFixedMem cfg dyn' ngPfx' ngIdx' ⋆
          (cs'.mem stRaw ⋆ (Eq mEnv0 ⋆ Eq (mSlack.union mRest0) ⋆ Eq ∅)))) m2 := by fperm hm''
    obtain ⟨_, mRest, _, _, _, hmRest⟩ := sep_iff.mp hm''G
    obtain ⟨mFix, mRest1, _, hd1, hmFix, hmRest1⟩ := sep_iff.mp hmRest
    obtain ⟨mCs, _, hu2, _, hmCs, _⟩ := sep_iff.mp hmRest1
    unfold msTcFixedMem lkTypeCheckerMem
      lkKernelDiagMem TypeChecker.LocalCtxProofs.lkLocalCtxMem
      cfg v2IndTcEngMkCfg at hmFix
    obtain ⟨mTcPart, mStPart, huFix, _, _, hmStPart⟩ := sep_iff.mp (by
      unfold sfTcMem sfLocalCtxMem sfKernelDiagMem; fperm hmFix :
      (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
          dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆
         cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver))) mFix)
    have hdStCs : mStPart.inter mCs = ∅ := by
      apply ExtHashMap.ext_getElem?; intro k
      simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
      by_cases hk : k ∈ mCs
      · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hks =>
          br_disj_mem_not_in hd1
            (by rw [← huFix]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hks))
            (by rw [← hu2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hk))
      · rw [ite_eq_right hk]
    obtain ⟨h1, h2, h3, _⟩ := sfMemSafeCachesWf_to_lkDecodeTc hstNe hng' hcsWf' hCsBufSub2
      hRawExt2 (by have hsp := sep_iff.mpr ⟨mStPart, mCs, rfl, hdStCs, hmStPart, hmCs⟩; fperm hsp)
    exact ⟨h1, h2, h3⟩
  obtain ⟨hTc2, hTd2Buf, hTd2Bag⟩ := hTd2Meta
  have hKeepEd : ∀ q c, ext1 q = some c →
      (q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) →
      ext2 q = some c := by
    intro q c hq hK
    by_cases hqt : q = tcRaw
    · subst hqt
      have hcEq : c = tcCap := Option.some.inj (by simpa [ext1, AllocMap.insert] using hq.symm)
      subst hcEq; exact hRawSub2 q c hRawTc
    · have h0 : ext0 q = some c := by simpa [ext1, AllocMap.insert, hqt] using hq
      rcases hK with h1 | h1 | h1 | h1 | hF
      · exact absurd h1 hqt
      · exact hRawSub2 q c (hExtToRaw q c h0 (Or.inl h1))
      · exact hRawSub2 q c (hExtToRaw q c h0 (Or.inr (Or.inl h1)))
      · exact hRawSub2 q c (hExtToRaw q c h0 (Or.inr (Or.inr h1)))
      · exact hAextSub2 q c (hFToAext q c h0 hF)
  have hPres12 : LkDecodePreservesReach (H1, ext1) (H2, ext2) R_keep
      (fun q => q = tcRaw ∨ q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
        ∀ mF, v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F mF → q ∈ mF) :=
    ⟨lkDecodePreservesOn_of_heapLeOn hleKeep fun q c hK hq => hKeepEd q c hq hK, hleKeep⟩
  have hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed :=
    sfSafeEnvInv_preserve (KeepRaw := fun q => ed.es ≠ 0#64 ∧ q = ed.es) hEnv1
      (lkDecodePreservesOn_of_heapLeOn
        (hleKeep.anti fun _ => heapReach_mono_roots fun q hq => by
          simp only [rcSupp, bagAdd] at hq ⊢; omega)
        (fun q c hK hq => hKeepEd q c hq (Or.inr (Or.inr (Or.inr (Or.inl hK)))))) hwf'
  have hAr2 : v2EnvRecArityOk (H2, ext2) ed :=
    v2_pos_envRecArityOk_mono (R := bagAdd (v2BagOfOptPtr lh) rest) hEnv1 hAr1 hwf' hleKeep
  have hmEd2 : ed.mem (H2, ext2) envRaw (mEnv0.union mSlack) :=
    v2_pos_env_mem_mono (HA := H1) (HB := H2)
      (br_ed_mem_heap_indep (fun _ c hc => hRawSub2 _ c hc) hmEF0)
  have hmOut2 := br_exit_packMem hTd2Pack hdSlRest hmEd2 hmRest0 hm''
  have hSplit2 : v2ExtFramedSplit ext2 tcRaw stRaw envRaw ed td2
      (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
    intro q c hq; simp only [ext2, allocMapUnion] at hq
    cases hR : rawBase q with
    | some c0 =>
      rw [hR] at hq; injection hq with hc; subst hc
      by_cases hqt : q = tcRaw
      · subst hqt; exact Or.inl ⟨htcNe, rfl⟩
      · rcases hRawRest q c0 hqt hR with rfl | rfl | ⟨hes, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩)))
    | none =>
      rw [hR] at hq
      cases hA : A_ext0 q with
      | some c0 =>
        rw [hA] at hq; injection hq with hc; subst hc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hAextSub q c0 hA)))))
      | none =>
        rw [hA] at hq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hTd2Buf ▸ hq)))))
  have hHeadNe0 : dyn'.head ≠ 0#64 := by
    have hgo : ∀ {ns : List (BitVec 64)} {hd : BitVec 64},
        LiveLctxChainMemSafe H2 ns hd → hd ≠ 0#64 := fun h => by
      cases h with
      | nil => decide
      | cons _ hc _ _ => exact hc.1
    exact hgo hch'
  have hInv2 : v2HeapInv H2 (bagAdd (v2BagOfOptPtr r_out) (bagAdd (v2BagOfTcTmp dyn'.head dyn'.d1
      dyn'.d2 dyn'.dn) (bagAdd td2.bag R_keep))) := by
    refine v2HeapInv_weaken (fun q => ?_) hRtot2
    have hTdLe : td2.bag q ≤ sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx' q := hTd2Bag q
    have hRoutEq : v2BagOfOptPtr r_out q = R_out q := by
      unfold v2BagOfOptPtr bagSingle bagEmpty; dsimp only [R_out]
      unfold rcAdd1 bagEmpty
      by_cases h0 : r_out = 0#64
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hq : q = r_out
        · subst hq; simp
        · simp [hq]
    have hOptEq : ∀ x : BitVec 64, v2BagOfOptPtr x q = UnivTcTotalTermBase.rcUnitOpt x q :=
      fun x => by
        unfold v2BagOfOptPtr UnivTcTotalTermBase.rcUnitOpt rcUnit bagSingle bagEmpty
        by_cases h0 : x = 0#64 <;> simp [h0]
    have hHdEq : v2BagOfOptPtr dyn'.head q = rcUnit dyn'.head q := by
      unfold v2BagOfOptPtr rcUnit bagSingle
      simp [hHeadNe0]
    dsimp only [v2BagOfTcTmp, msLocRc, UnivTcTotalTermBase.diagRc, rcFull, bagEmpty, bagAdd]
    rw [hRoutEq, hHdEq, hOptEq dyn'.d1, hOptEq dyn'.d2, hOptEq dyn'.dn]; omega
  have hFr2 : LkExtFramed ext2
      (sfTcMem tcRaw stRaw dyn'.head dyn'.numIdx pool 1#32 dyn'.er dyn'.lpP dyn'.recD
         dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn 0#64 134217728#64 ⋆
       td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ ed.mem (H2, ext2) envRaw ⋆
       region (tcRaw + 120#64) (tcCap - 120) ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F) := by
    intro q c hq mx hmx
    rcases hSplit2 q c hq with ⟨_, rfl⟩ | rfl | rfl | ⟨hne, rfl⟩ | hbuf | hF
    · exact sep_mem_of_left (by unfold sfTcMem at hmx; fperm hmx) fun _ hc => br_cell64_base hc
    · exact sep_mem_of_left (by unfold LkDecodeTcStateData.mem at hmx; fperm hmx)
        fun _ hc => br_cell64_base hc
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H2, ext2) q ⋆ _) mx)
        fun _ => br_env_base_in_mem hEnv2
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H2, ext2) envRaw ⋆ _) mx)
        fun _ => br_env_es_in_mem hEnv2 hne
    · exact sep_mem_of_left (by fperm hmx : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ _) mx)
        fun _ => v2_cacheBufs_mem_td hbuf
    · exact sep_mem_of_left (by fperm hmx :
        (v2IndTcOuterMem st rt pool envRaw stRaw lh ln 0#32 F ⋆ _) mx) hF
  have hCachesReal : v2TcSemCachesValidB bud env lkenv lps v pfx0 pfxNm' ng0 td2.ngIdx.toNat
      fvSt H2 (lkDecodeTcToSfCaches td2) := by
    have hRealCs := (br_caches_mask_iff hSub' hcsWf' fun q hq => by
      dsimp only [rcSupp, msLocRc]; omega).2 hCaches'
    obtain ⟨e0, e1, e2, e3, e4, es0, es1⟩ :=
      br_decode_sf_roundtrip_es cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
    unfold v2TcSemCachesValidB v2TcSemWhnfMapValidB at hRealCs ⊢
    rw [e0, e1, e2, e3, e4, es0, es1]; exact hRealCs
  exact ⟨H2, ext2, td2, pfxNm', hleKeep, hPres12, hSplit2, hEnv2, hTc2, rfl, hAr2, hngIdx',
    hng', hImpNg', hFvWf', hCachesReal,
    fun p e he => liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp (hH' ▸ he)),
    hInv2, hFr2, hmOut2⟩

end

#assert_std3 v2IndTcEng_tcSem_enter
#assert_std3 v2IndTcEng_tcSem_exit

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsTcEngBridge
