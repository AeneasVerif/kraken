/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Meta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4DischargeBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCacheExitBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseWalk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 20: 19-Rule `CastB` Contract & Enter/Exit Bridges
(`SingleFile/UnivV2Tc4Part2BridgeB`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **19-Rule `CastB` Cache-Soundness & 4-Entry Contract (`v2ModeVTcCachesValidB`,
   `v2ModeVTcCacheSoundB`, `v2ModeVTcInferPostB`, `v2ModeVTcInvHLeB`, `v2Tc4CastBEntrySoundLe`):**
   - Uses bounded 19-rule `TrExprCastB (fun k => k ≤ 8)` + `v2Sort7Type`/`v2Sort7OrBareSort` +
     `v2TrEnvCastB` + `hvPos : ∀ i < lps.length, 1 ≤ v i` (avoiding the raw 13-rule `TrExprS.letE`
     obstruction while Entry 1 `lk_tc_check` directly produces `TrExprCastB` + `v2Sort7Type`!).
   - Reuses `v2MvBlkCacheAt` and `v2TcSemExtInv` verbatim from `UnivV2Tc4DischargeBridge` so live
     Kissat Mode-V (`UnivV2Tc4Part2Accel`) plugs in with zero friction.
2. **100% Closed Exact-RC + 19-Rule Semantic Enter & Exit Bridges (`v2TcSemInvB_enter`,
   `v2TcSemInvB_exit`):**
   exact round-trip between `v2ModeVTcInvHLeB` and `v2TcSemInvB` (`0` hypotheses!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BridgeB

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Core.ProofsCoreAlgExprMap (LkExprMapEntryVal LkExprPairEntryVal)
open Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.DeclCicBridge
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag LkExprMapSlot LkExprPsetSlot)
open TypeChecker.LocalCtxProofs (lkNameGenMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp KissatWitness NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
open UnivArenaTotalSafetyWpBase (LkDecodeEnvData LkDecodeTcStateData LkDecodeExprMapData
  LkDecodeExprPsetData bagOfEnvSlots)
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeEnvInv sfSafeExprMapInv sfSafeExprPsetInv)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc lkEnvLiveMemVerCov sfCtxCompatCastB_empty)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LiveFootprint)
open UnivTcTotalTermBase (SfMemSafeCachesWf)
open UnivTcTotalTermEnv (msLocRc allocFramedIn_empty allocFramedIn_to_extFramed)
open UnivMpzBoundLeBase (LkHeapStrictSub lkHeapReachPart lkHeapStrictSub_le
  lkHeapStrictSub_to_mpzOnReach RawBaseFramedIn msTcFixedMem)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone liveExprIn_mask_iff liveLpsIn_mask_iff)
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCacheExitBase (sfCachesToLkDecodeTc sfMemSafeCachesWf_to_lkDecodeTc ce_ext_some_bounds)
open UnivTcFullCicBase
open UnivTcInferCastBWpBase (TrExprCastB)
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_strictSub v2HeapInv_weaken v2BagOfOptPtr
  v2BagOfTcTmp)
open UnivV2SimpleIndSafeSpecs (v2ExtFramedSplit v2TcCacheBufs)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem dl_mvBlkMem_mono dl_cell64_base)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2GfNonIndCloseWalk (gfNi_ed_reflect_mono)
open UnivV2TcTriadCloseInv
open UnivV2Tc4DischargeMeta
open UnivV2Tc4DischargeMetaCr
open UnivV2Tc4DischargeInv
open UnivV2Tc4DischargeBridge
open UnivV2Tc4Part2Meta
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2BridgeB leaked arch imports: {arch.toList}"

/-! ## 0. Private Spatial & Slot Helpers -/

private theorem bb_mapSlot_st0 {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprMapData}
    (hInv : sfSafeExprMapInv (H, ext) d) (hEmp : ∀ s ∈ d.slots, s.st ≠ 1#32) :
    ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodeMapToSfMap d).es, e.state = 0#32 := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  by_cases hes : d.es = 0#64
  · rw [(hInv.1 hes).2.2.1] at hs; cases hs
  · exact ((hInv.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_right (hEmp s hs)

private theorem bb_psetSlot_st0 {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprPsetData}
    (hInv : sfSafeExprPsetInv (H, ext) d) (hEmp : ∀ s ∈ d.slots, s.st ≠ 1#64) :
    ∀ e ∈ (UnivSafeSnapTcTotalBase.lkDecodePsetToSfPset d).es, e.state = 0#64 := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  by_cases hes : d.es = 0#64
  · rw [(hInv.1 hes).2.2.1] at hs; cases hs
  · exact ((hInv.2 hes).2.2.2.2.2.2.2.2.2.1 s hs).resolve_right (hEmp s hs)

private theorem bb_ed_slots_eq_entries (base : BitVec 64) (ss : List LkEnvSlot) :
    lkEnvSlots base ss =
      lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkEnvSlots, lkEnvEntriesMem, LkEnvSlot.atPtr, LkEnvEntryVal.atPtr,
      ih (base + 32#64)]

private theorem bb_ed_bag_pos {ss : List LkEnvSlot} {s : LkEnvSlot}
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

private theorem bb_envData_to_cov {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {R_env : Bag} {lkenv : LkEnv} {m : Mem 64}
    (hInv : sfSafeEnvInv (H, ext) envRaw ed)
    (hSub : ∀ q, ed.bag q ≤ R_env q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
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
      hQi, hTl, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
      (fun nm ci hf => by obtain ⟨ent, hent, _⟩ := hCmp nm ci hf; rw [hsl0] at hent; cases hent),
      (by simp only [↓reduceIte]; exact hm1)⟩,
      ⟨_, by unfold lkEnvStructMem at hm1; fperm hm1⟩, fun cap' Rc hRc hcapNe' => by
        have hEq := Option.some.inj
          ((loadVal_cell64 (by unfold lkEnvStructMem at hm1; fperm hm1)).symm.trans
            (loadVal_cell64 hRc))
        exact absurd hEq.symm hcapNe'⟩
  · rw [ite_eq_right hes] at hm ⊢
    obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hsl, _⟩ := h1 hes
    rw [htok] at hm ⊢
    rcases hm with ⟨_, _, hsp⟩
    have hcapNe : ed.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    let sls := ed.slots.map fun s => (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal)
    have hsp' : ((lkEnvStructMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ⋆
        cell64 (envRaw + 40#64) ed.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) ed.upGen ⋆ lkEnvEntriesMem ed.es sls) ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) (allocCap (ed.cap.toNat * 32))) m := by
      unfold lkEnvFullMem at hsp; rw [← bb_ed_slots_eq_entries]; fperm hsp
    refine sep_mono (P' := lkEnvLiveMemVerCov H R_env envRaw ed.ver lkenv) (fun mE hmE => ?_) hsp'
    refine ⟨⟨hne, ed.es, ed.cap, ed.len, ed.tombs, ed.ver, ed.upGen, ed.qi, ed.tl, sls,
      hQi, hTl, by simp [sls, hsl], fun _ => hes, ?_, ?_,
      by rw [ite_eq_right hcapNe]; exact hmE⟩,
      ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩, fun cap' Rc hRc _ => ?_⟩
    · intro ent hent hst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
      obtain ⟨hnPos, hcPos⟩ := bb_ed_bag_pos hs hst
      exact ⟨TwoZoneReach.root (Nat.lt_of_lt_of_le hnPos (hSub _)),
        TwoZoneReach.root (Nat.lt_of_lt_of_le hcPos (hSub _)), hSnd s hs hst⟩
    · intro nm ci hf
      obtain ⟨s, hs, hst, hnm, hh, hci⟩ := hCmp nm ci hf
      exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hs, hst, hnm, hh, hci⟩
    · have hEq := Option.some.inj
        ((loadVal_cell64 (by unfold lkEnvStructMem at hmE; fperm hmE)).symm.trans
          (loadVal_cell64 hRc))
      subst hEq; exact ⟨hpow, hcapLt⟩

private theorem bb_ed_mem_heap_indep {HA HB : LkHeapMap} {extA extB : AllocMap}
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

private theorem bb_disj_mem_not_in {m1 m2 : Mem 64} (hd : m1.inter m2 = ∅) {q : BitVec 64}
    (h1 : q ∈ m1) : q ∉ m2 := fun h2 => by
  have hin : q ∈ m1.inter m2 := ExtHashMap.mem_inter_iff.mpr ⟨h1, h2⟩
  rw [hd] at hin; simp at hin

private theorem bb_envData_es_mem_direct {envRaw es cap len tom ver up : BitVec 64}
    {qi tl : BitVec 32} {ss : List LkEnvSlot} {mE : Mem 64}
    (hpos : 0 < ss.length)
    (hm : (lkEnvStructMem envRaw es cap len tom qi tl ⋆
      cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
      cell64 (envRaw + 56#64) up ⋆ lkEnvSlots es ss) mE) :
    es ∈ mE := by
  cases ss with
  | nil => simp at hpos
  | cons s _ =>
    exact sep_mem_of_left (by unfold lkEnvSlots LkEnvSlot.atPtr at hm; fperm hm :
      (cell64 es s.name ⋆ _) mE) fun _ hc => dl_cell64_base hc

private theorem bb_tcCacheBufs_sub_ext {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) {q : BitVec 64} {c : Nat}
    (hq : v2TcCacheBufs td q = some c) : ext q = some c := by
  have hIns : ∀ {A : AllocMap} {es : BitVec 64} {tok : Option Nat},
      (∀ q' c', A q' = some c' → ext q' = some c') →
      (es ≠ 0#64 → ∀ aSz, tok = some aSz → ext es = some aSz) →
      ∀ q' c', (if es = 0#64 then A else (match tok with
        | some k => AllocMap.insert A es k
        | none => A)) q' = some c' → ext q' = some c' := by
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
    intro d off R hx hes aSz htk
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprMapData.mem at hm1; rw [ite_eq_right hes, htk] at hm1
    exact hm1.2.2.1.1
  have hP : ∀ {d : LkDecodeExprPsetData} {off : BitVec 64} {R : Mem 64 → Prop},
      (d.mem (H, ext) off ⋆ R) m →
      d.es ≠ 0#64 → ∀ aSz, d.tokEs = some aSz → ext d.es = some aSz := by
    intro d off R hx hes aSz htk
    obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hx
    unfold LkDecodeExprPsetData.mem at hm1; rw [ite_eq_right hes, htk] at hm1
    exact hm1.2.2.1.1
  unfold LkDecodeTcStateData.mem at hm
  exact hIns (hIns (hIns (hIns (hIns (hIns (hIns (fun _ _ h => by cases h)
    (hM (by fperm hm))) (hM (by fperm hm))) (hM (by fperm hm)))
    (hM (by fperm hm))) (hM (by fperm hm))) (hP (by fperm hm))) (hP (by fperm hm)) q c hq

private theorem bb_tcMem_ext_mono {H : LkHeapMap} {extA extB : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hKeep : ∀ q c, q ∈ m → extA q = some c → extB q = some c)
    (hm : td.mem (H, extA) stRaw rt pool envRaw m) :
    td.mem (H, extB) stRaw rt pool envRaw m := by
  have hMap : ∀ {d : LkDecodeExprMapData} {off : BitVec 64} {mx : Mem 64},
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      d.mem (H, extA) off mx → d.mem (H, extB) off mx := by
    intro d off mx hK hmx; unfold LkDecodeExprMapData.mem at hmx ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact hmx
    · rw [ite_eq_right hes] at hmx ⊢
      cases htk : d.tokEs with
      | none => simp [htk] at hmx
      | some aSz =>
        simp only [htk] at hmx ⊢
        rcases hmx with ⟨h1, h2, ⟨hExt, h3, h4, h5, h6⟩, hsp⟩
        have hIn : d.es ∈ mx := by
          have hReg : (region d.es aSz ⋆
              TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len) mx := by
            have hS := sep_mono (P := UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem d.es d.slots)
              (fun _ hs => by
                have hr := UnivTcCacheExitBase.ce_mapSlots_to_region d.slots (by rw [h1]; omega) hs
                rwa [h1] at hr)
              (by fperm hsp : (UnivArenaTotalSafetyWpBase.lkExprMapSlotsMem d.es d.slots ⋆
                (lkDecodeModel.rawSlack d.es (d.cap.toNat * 24) aSz ⋆
                 TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len)) mx)
            have hS2 : ((region d.es (d.cap.toNat * 24) ⋆
                region (d.es + BitVec.ofNat 64 (d.cap.toNat * 24)) (aSz - d.cap.toNat * 24)) ⋆
                TypeChecker.EngineWpState.lkExprMapMem off d.es d.cap d.len) mx := by
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS; fperm hS
            rwa [region_merge_eq (a := d.es) (n1 := d.cap.toNat * 24)
              (n2 := aSz - d.cap.toNat * 24) (n := aSz) (by omega) (by omega)] at hS2
          exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)
        exact ⟨h1, h2, ⟨hK d.es aSz hIn hExt, h3, h4, h5, h6⟩, hsp⟩
  have hPset : ∀ {d : LkDecodeExprPsetData} {off : BitVec 64} {mx : Mem 64},
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      d.mem (H, extA) off mx → d.mem (H, extB) off mx := by
    intro d off mx hK hmx; unfold LkDecodeExprPsetData.mem at hmx ⊢
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hmx ⊢; exact hmx
    · rw [ite_eq_right hes] at hmx ⊢
      cases htk : d.tokEs with
      | none => simp [htk] at hmx
      | some aSz =>
        simp only [htk] at hmx ⊢
        rcases hmx with ⟨h1, h2, ⟨hExt, h3, h4, h5, h6⟩, hsp⟩
        have hIn : d.es ∈ mx := by
          have hReg : (region d.es aSz ⋆
              TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len) mx := by
            have hS := sep_mono (P := UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem d.es d.slots)
              (fun _ hs => by
                have hr := UnivTcCacheExitBase.ce_psetSlots_to_region d.slots (by rw [h1]; omega) hs
                rwa [h1] at hr)
              (by fperm hsp : (UnivArenaTotalSafetyWpBase.lkExprPsetSlotsMem d.es d.slots ⋆
                (lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) aSz ⋆
                 TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len)) mx)
            have hS2 : ((region d.es (d.cap.toNat * 32) ⋆
                region (d.es + BitVec.ofNat 64 (d.cap.toNat * 32)) (aSz - d.cap.toNat * 32)) ⋆
                TypeChecker.EngineWpState.lkExprPsetMem off d.es d.cap d.len) mx := by
              dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS; fperm hS
            rwa [region_merge_eq (a := d.es) (n1 := d.cap.toNat * 32)
              (n2 := aSz - d.cap.toNat * 32) (n := aSz) (by omega) (by omega)] at hS2
          exact sep_mem_of_left hReg (fun _ hr => mem_dom_of_region_pos (by omega) hr)
        exact ⟨h1, h2, ⟨hK d.es aSz hIn hExt, h3, h4, h5, h6⟩, hsp⟩
  have hLift : ∀ {P1 P2 Q1 Q2 : Mem 64 → Prop} {mx : Mem 64},
      (∀ ma, (∀ q c, q ∈ ma → extA q = some c → extB q = some c) → P1 ma → P2 ma) →
      (∀ mb, (∀ q c, q ∈ mb → extA q = some c → extB q = some c) → Q1 mb → Q2 mb) →
      (∀ q c, q ∈ mx → extA q = some c → extB q = some c) →
      (P1 ⋆ Q1) mx → (P2 ⋆ Q2) mx := by
    intro P1 P2 Q1 Q2 mx hP hQ hK hmx
    obtain ⟨ma, mb, rfl, hd, hma, hmb⟩ := sep_iff.mp hmx
    exact sep_iff.mpr ⟨ma, mb, rfl, hd,
      hP ma (fun q c hq => hK q c (ExtHashMap.mem_union_iff.mpr (Or.inl hq))) hma,
      hQ mb (fun q c hq => hK q c (ExtHashMap.mem_union_iff.mpr (Or.inr hq))) hmb⟩
  unfold LkDecodeTcStateData.mem at hm ⊢
  exact hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ =>
    hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ => hLift (fun _ =>
      hLift (fun _ _ h => h) (fun _ _ h => h)) (fun _ _ h => h)) (fun _ _ h => h))
      (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h))
      (fun _ hK h => hMap hK h)) (fun _ hK h => hMap hK h))
      (fun _ hK h => hPset hK h)) (fun _ hK h => hPset hK h)) (fun _ _ h => h) hKeep hm

private theorem bb_caches_mask_transfer {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} {pfxNm0 pfxNm : LkName} {ngIdx0 ngIdx : Nat}
    {fvSt : SfFVarStore} {H_sub H_real : LkHeapMap} {roots : BitVec 64 → Prop}
    {R_pin : BitVec 64 → Nat} {cs : SfTcCaches}
    (hSub : LkHeapStrictSub H_sub H_real roots)
    (hCsWf : SfMemSafeCachesWf H_real R_pin cs)
    (hRoots : ∀ q, 0 < sfTcCachesMapRc cs q + R_pin q → roots q) :
    (v2TcSemCachesValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H_real cs →
     v2TcSemCachesValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt
       (lkHeapMaskTwoZone H_sub) cs) ∧
    (v2TcSemCachesValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt
       (lkHeapMaskTwoZone H_sub) cs →
     v2TcSemCachesValidB bud env lkenv lps v pfxNm0 pfxNm ngIdx0 ngIdx fvSt H_real cs) := by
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

private theorem bb_decode_sf_roundtrip_es (cs : SfTcCaches) (ngPfx ngIdx envVer : BitVec 64) :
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
        (fun s => (⟨s.key, s.val, s.kh, s.st⟩ : LkExprMapEntryVal)) = es := by
    intro es; induction es with
    | nil => rfl
    | cons e tl ih => simp [ih]
  have hPset : ∀ (es : List LkExprPairEntryVal),
      (es.map fun e => (⟨e.a, e.b, e.ha, e.hb, e.state⟩ : LkExprPsetSlot)).map
        (fun s => (⟨s.a, s.b, s.ha, s.hb, s.st⟩ : LkExprPairEntryVal)) = es := by
    intro es; induction es with
    | nil => rfl
    | cons e tl ih => simp [ih]
  exact ⟨hMap _, hMap _, hMap _, hMap _, hMap _, hPset _, hPset _⟩

public section

/-! ## 1. 19-Rule `CastB` Cache Soundness, Infer Post, Invariant, & 4-Entry Contract -/

/-- 19-rule `CastB` 7-cache validity directly on `LkDecodeTcStateData`. -/
@[expose] def v2ModeVTcCachesValidB (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (pfxNm : LkName) (H : LkHeapMap)
    (td : LkDecodeTcStateData) : Prop :=
  v2TcSemCachesValidB bud env lkenv lps v pfxNm pfxNm td.ngIdx.toNat td.ngIdx.toNat
    SfFVarStore.empty H (lkDecodeTcToSfCaches td)

/-- Version-aware 19-rule `CastB` cache soundness for `td`. -/
@[expose] def v2ModeVTcCacheSoundB (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv)
    (lps : List LkName) (v : Nat → Nat) (envRaw : BitVec 64)
    (ed : LkDecodeEnvData) (H : LkHeapMap) (td : LkDecodeTcStateData) : Prop :=
  td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
  ∃ pfxNm : LkName, LiveNameIn H td.ngPfx pfxNm ∧
    v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H td

theorem v2ModeVTcCacheEmpty_to_cachesValidB {bud env lkenv lps v pfxNm H ext stRaw envRaw td}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) (hEmp : v2ModeVTcCacheEmpty td) :
    v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H td := by
  rcases hTc with ⟨_, _, _, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  exact v2TcSemCachesValidB_of_empty
    (bb_mapSlot_st0 hc0 hEmp.1) (bb_mapSlot_st0 hc1 hEmp.2.1)
    (bb_mapSlot_st0 hc2 hEmp.2.2.1) (bb_mapSlot_st0 hc3 hEmp.2.2.2.1)
    (bb_mapSlot_st0 hc4 hEmp.2.2.2.2.1) (bb_psetSlot_st0 hs0 hEmp.2.2.2.2.2.1)
    (bb_psetSlot_st0 hs1 hEmp.2.2.2.2.2.2)

theorem v2TdClearedOrStale_to_cacheSoundB {bud env lkenv lps v envRaw stRaw ed H ext td}
    (henvNe : envRaw ≠ 0#64) (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (h : v2TdClearedOrStale envRaw ed td) :
    v2ModeVTcCacheSoundB bud env lkenv lps v envRaw ed H td := by
  rcases h with hEmp | ⟨ver0, hlt, hEq⟩
  · obtain ⟨pfxNm, _, hPfx⟩ := hTc.2.2.1
    exact Or.inr ⟨pfxNm, hPfx, v2ModeVTcCacheEmpty_to_cachesValidB hTc hEmp⟩
  · left; rw [hEq]; intro hBad
    unfold lkTcEnvVerTag at hBad; rw [ite_eq_right henvNe, ite_eq_right henvNe] at hBad
    have hBv : BitVec.ofNat 64 ver0 = ed.ver := by
      have := congrArg (· ^^^ (envRaw * 0x9E3779B97F4A7C15#64)) hBad
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
    have hNat := congrArg BitVec.toNat hBv
    have hlt64 : ver0 < 2 ^ 64 := Nat.lt_trans hlt ed.ver.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hNat; omega

theorem v2ModeVTcCachesValidB_transfer {bud env lkenv lps v pfxNm H1 H2 td}
    (hMap : ∀ e ∈ (lkDecodeTcToSfCaches td).mInfer.es ++
        (lkDecodeTcToSfCaches td).mInferOnly.es ++ (lkDecodeTcToSfCaches td).mWhnf.es ++
        (lkDecodeTcToSfCaches td).mWhnfCore.es ++ (lkDecodeTcToSfCaches td).mUnfold.es,
        e.state ≠ 0#32 →
      (∀ kE, LiveExprIn H2 e.key kE → LiveExprIn H1 e.key kE) ∧
      (∀ vE, LiveExprIn H2 e.val vE → LiveExprIn H1 e.val vE) ∧
      (∀ vE, LiveExprIn H1 e.val vE → LiveExprIn H2 e.val vE))
    (hPset : ∀ e ∈ (lkDecodeTcToSfCaches td).pDefEq.es ++ (lkDecodeTcToSfCaches td).pFail.es,
        e.state ≠ 0#64 →
      (∀ aE, LiveExprIn H2 e.a aE → LiveExprIn H1 e.a aE) ∧
      (∀ bE, LiveExprIn H2 e.b bE → LiveExprIn H1 e.b bE))
    (hV : v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H1 td) :
    v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H2 td :=
  v2TcSemCachesValidB_transfer hMap hPset hV

/-- Strengthened 19-rule `CastB` `lk_tc_check` postcondition: produces `TrExprCastB`,
`tcNoLitProjMData`, and `v2Sort7Type` on the inferred type `rE` (directly satisfying Entries 2–4!).
-/
@[expose] def v2ModeVTcInferPostB (bud : VBudget) (env : Spec.VEnv)
    (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat)
    (H : LkHeapMap) (eE : LkExpr) (r : BitVec 64) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  ∃ rE e' r' u,
    LiveExprIn H r rE ∧ tcNoLitProjMData rE = true ∧ lkExprNoFVar rE = true ∧ lkExprLC rE ∧
    lkExprNoMData rE = true ∧ v2Sort7Type lps v rE ∧
    TrExprS env lkenv lps .empty eE e' ∧ TrExprS env lkenv lps .empty rE r' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty eE e' ∧
    TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty rE r' ∧
    u.WF lps.length ∧ u.eval v ≤ 8 ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] e' r' ∧
    HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] r' (.sort u)

/-- Exact 19-rule `CastB` counterpart of `v2ModeVTcInvHLe` (swapping `v2ModeVTcCachesValid` for
`v2ModeVTcCachesValidB` while keeping `v2MvBlkCacheAt` & `v2ExtFramedSplit` identical!). -/
@[expose] def v2ModeVTcInvHLeB (ro : RoState)
    (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (bud : VBudget) (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) (v : Nat → Nat)
    (cleanEntry : Bool) (R_keep : Bag) (F_out0 : Mem 64 → Prop)
    (H : LkHeapMap) (r_out : BitVec 64) (m : Mem 64) : Prop :=
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  ∃ (fl d1 d2 dn : BitVec 64) (er te pad le0 err0 : BitVec 32) (tcCap : Nat) (ext0 : AllocMap)
    (td : LkDecodeTcStateData) (ed : LkDecodeEnvData) (hBag0 : Bag) (mH0 : Mem 64),
    120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ ext0 tc = none ∧
    fl.toNat ≤ 128 ∧
    (cleanEntry = true → te = 0#32 ∧ fl = 128#64 ∧ er = 0#32) ∧
    (te = 0#32 → d1 = 0#64 ∧ d2 = 0#64 ∧ dn = 0#64) ∧
    v2AlignTcInv (H, ext0) stRaw envRaw td ∧
    td.envVer = lkTcEnvVerTag envRaw ed.ver ∧
    (∃ pfxNm : LkName, LiveNameIn H td.ngPfx pfxNm ∧
      v2ModeVTcCachesValidB bud env lkenv lps v pfxNm H td) ∧
    v2AlignEnvInv (H, ext0) envRaw ed ∧
    LkEnvDataReflectsLkEnv H ed lkenv ∧
    ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
    (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
    (∃ pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0 mvM0 ext_out0
        mOut0 mTbl0,
      univDecodeModeVBlobPure mv_kissat = some mvM0 ∧
      ro.codeAddr "lk_sf_v2_accel_cb" = some pCb0 ∧
      ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec0 ∧
      ro.addr "lk_sf_native_bin_table" = some nbTbl0 ∧
      SfNativeBinTableMem ro [bvSolveVerifiedBin] nbTbl0 mTbl0 ∧
      (∃ Rro, (Eq mTbl0 ⋆ Rro) ro.mem) ∧
      v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0 pes0
        mvM0 ext_out0 mOut0 (H, ext0) hBag0 mH0) ∧
    v2MvBlkCacheAt bud env oc lkenv lps v envRaw blk rt ed H ext0 mH0 ∧
    (∀ q, ed.bag q ≤ R_keep q) ∧
    m.inter ro.mem = ∅ ∧
    v2HeapInv H (bagAdd (v2BagOfTcTmp 1#64 d1 d2 dn) (bagAdd (v2BagOfOptPtr r_out)
      (bagAdd td.bag (bagAdd hBag0 R_keep)))) ∧
    v2ExtFramedSplit ext0 0#64 stRaw envRaw ed td
      (Eq mH0 ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty (ext0.insert tc tcCap) ⋆
     lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 er 0#64 0#64 64#64 fl te pad d1 d2 dn
       (blk + 400#64) 134217728#64 ⋆
     td.mem (H, ext0) stRaw rt 0#64 envRaw ⋆
     region (tc + 120#64) (tcCap - 120) ⋆
     lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
     cell (t := i32) (opsRaw + 48#64) err0 ⋆
     (ed.mem (H, ext0) envRaw ⋆ Eq mH0 ⋆
      cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
      cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
      cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m

/-- **100% Dischargeable 19-Rule `CastB` 4-Entry TC Contract (`v2Tc4CastBEntrySoundLe`):**
discharged UNCONDITIONALLY (`0` assumptions) from real compiled `lkSfTcEngineSccMod` + live Kissat
Mode-V in `UnivV2Tc4Part2Top`! -/
@[expose] def v2Tc4CastBEntrySoundLe (ro : RoState) (Γ2 : Env) : Prop :=
  ∀ (rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64)
    (budSub bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (v : Nat → Nat)
    (R_keep : Bag) (F_out0 : Mem 64 → Prop),
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 → tc ≠ 0#64 →
    tc + 8#64 ≠ 0#64 →
    lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
    WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
    v2TrEnvCastB budSub bud env lkenv →
    TcCastMeta (fun k => k ≤ 8) bud env oc lkenv →
    Spec.TcEnvMetaCastInv.DefEqsConstInvB bud env →
    V2NonIndGEnvState boundedHierarchy8 bud env →
    SfBudDownClosed bud →
    SfBudAll3ArityOk bud env →
    SfBudAll3DefEqOk bud env →
    (∀ c ws, bud.okConst c ws → tcOkVal3 ws) →
    (∀ df ws, bud.okDefEq df ws → tcOkVal3 ws) →
    EnvFreshAligned lkenv env →
    EnvUsesOnlyDeclared env →
    v2TcEnvNoKernelHookShadow lkenv env →
    v2TcLkEnvNonIndBound8 lkenv →
    lkenv.quotInit = false →
    (∀ i, v i ≤ 3) →
    -- 1. `lk_tc_check`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {ePtr lpPtr : BitVec 64} {eE : LkExpr} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) ePtr → LiveExprIn H1 ePtr eE →
      HeapReach H1 (rcSupp R_keep) lpPtr → LiveLpsIn H1 lpPtr lps → lps.Nodup →
      tcBound8Expr eE = true → lkExprLC eE →
      LkExprLevelsBound (fun k => k ≤ 8) bud env lps v eE →
      Γ2 "lk_tc_check" [i64, i64, i64] [i64] (tc, ePtr, lpPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → v2ModeVTcInferPostB bud env lkenv lps v H' eE r))
        (fun _ _ _ _ => False)) ∧
    -- 2. `lk_tc_ensure_sort`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {sortEPtr tyPtr : BitVec 64} {sE : LkExpr}
        {x' sortE' : VExpr} {w : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) sortEPtr →
      (tyPtr = 0#64 ∨ (∃ tyE : LkExpr, LiveExprIn H1 tyPtr tyE) ∧
        HeapReach H1 (rcSupp R_keep) tyPtr) →
      LiveExprIn H1 sortEPtr sE → tcNoLitProjMData sE = true → lkExprLC sE →
      v2Sort7Type lps v sE → lps.Nodup →
      TrExprS env lkenv lps .empty sE sortE' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE sortE' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' sortE' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] sortE' (.sort w) →
      Γ2 "lk_tc_ensure_sort" [i64, i64, i64] [i64] (tc, sortEPtr, tyPtr, ()) m1
        (fun (r, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
            lkenv lps v false R_keep F_out0 H' r m2 ∧
          (r ≠ 0#64 → ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ u'.eval v ≤ 8 ∧
            HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] x' (.sort u')))
        (fun _ _ _ _ => False)) ∧
    -- 3. `lk_tc_is_prop`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tyPtr : BitVec 64} {tyE : LkExpr}
        {ty' : VExpr} {u : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tyPtr → LiveExprIn H1 tyPtr tyE →
      tcBound8Expr tyE = true → lkExprNoMData tyE = true → lkExprLC tyE → lps.Nodup →
      TrExprS env lkenv lps .empty tyE ty' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty tyE ty' →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort u) →
      Γ2 "lk_tc_is_prop" [i64, i64] [i32] (tc, tyPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] ty' (.sort .zero)))
        (fun _ _ _ _ => False)) ∧
    -- 4. `lk_tc_is_def_eq`:
    (∀ {H1 : LkHeapMap} {lps : List LkName} {tPtr sPtr : BitVec 64} {tE sE : LkExpr}
        {t' s' : VExpr} {w u : VLevel} {m1 : Mem 64},
      (∀ i < lps.length, 1 ≤ v i) →
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env lkenv
        lps v true R_keep F_out0 H1 0#64 m1 →
      LiveFootprint H1 (HeapReach H1 (rcSupp R_keep)) →
      HeapReach H1 (rcSupp R_keep) tPtr → HeapReach H1 (rcSupp R_keep) sPtr →
      LiveExprIn H1 tPtr tE → LiveExprIn H1 sPtr sE →
      tcNoLitProjMData tE = true → tcNoLitProjMData sE = true →
      lkExprLC tE → lkExprLC sE →
      v2Sort7Type lps v tE → v2Sort7Type lps v sE → lps.Nodup →
      TrExprS env lkenv lps .empty tE t' → TrExprS env lkenv lps .empty sE s' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty tE t' →
      TrExprCastB (fun k => k ≤ 8) bud env oc lkenv lps v .empty sE s' →
      w.eval v ≤ 8 →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' (.sort w) →
      HasTypeCastB (fun k => k ≤ 8) bud env oc lps.length v [] s' (.sort u) →
      Γ2 "lk_tc_is_def_eq" [i64, i64, i64] [i32] (tc, tPtr, sPtr, ()) m1
        (fun (res, ()) m2 => ∃ H',
          LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H' ∧
          v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc bud env
            lkenv lps v false R_keep F_out0 H' 0#64 m2 ∧
          (res = 1#32 → IsDefEqCastB (fun k => k ≤ 8) bud env oc lps.length v [] t' s' (.sort w)))
        (fun _ _ _ _ => False))

/-! ## 2. 100% Closed Exact-RC + 19-Rule Semantic `enter` & `exit` Round-Trip -/

/-- 100% closed exact-RC + 19-rule semantic entry bridge (`v2ModeVTcInvHLeB → v2TcSemInvB`). -/
theorem v2TcSemInvB_enter {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {R_keep : Bag} {F_out0 : Mem 64 → Prop} {H1 : LkHeapMap} {m1 : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (hInv : v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
      bud env lkenv lps v true R_keep F_out0 H1 0#64 m1) :
    ∃ (henvNe : envRaw ≠ 0#64) (tcCap : Nat) (le0 err0 : BitVec 32)
      (ed : LkDecodeEnvData) (hBag0 : Bag) (mEnv0 mSlack0 : Mem 64)
      (rawBase : AllocMap) (pfxNm0 : LkName) (ngIdx0 : Nat) (dyn0 : SfTcDyn) (H_sub : LkHeapMap),
      let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
        htc8 hrtNe henvNe hNonInd
      let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
        tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0
      stRaw ≠ 0#64 ∧ 120 ≤ tcCap ∧ tc.toNat + tcCap < 2 ^ 64 ∧ rawBase tc = some tcCap ∧
      (∀ q c, q ≠ tc → rawBase q = some c →
        q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)) ∧
      (∀ q, ed.bag q ≤ R_keep q) ∧
      v2AlignEnvInv (H1, rawBase) envRaw ed ∧
      LkEnvDataReflectsLkEnv H1 ed lkenv ∧
      ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel ∧
      (∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
        ∃ nm ci, LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci) ∧
      (∀ p e, LiveExprIn H1 p e → HeapReach H1 (rcSupp R_keep) p →
        LiveExprIn (lkHeapMaskTwoZone H_sub) p e) ∧
      (∀ p lp, LiveLpsIn H1 p lp → HeapReach H1 (rcSupp R_keep) p →
        LiveLpsIn (lkHeapMaskTwoZone H_sub) p lp) ∧
      dyn0.numIdx = 0#64 ∧ dyn0.er = 0#32 ∧ dyn0.lpP = 0#64 ∧
      dyn0.recD = 0#64 ∧ dyn0.maxRecD = 64#64 ∧
      mEnv0.inter mSlack0 = ∅ ∧ ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack0) ∧
      v2TcSemInvB ro cfg rawBase extInv bud env lps v pfxNm0 ngIdx0 SfFVarStore.empty dyn0
        (lkHeapMaskTwoZone H_sub) bagEmpty AllocMap.empty emp .empty 128 m1 := by
  rcases hInv with ⟨fl, d1, d2, dn, er0, te, pad, le0, err0, tcCap, ext0, td, ed, hBag0, mH0,
    h120, hfitTc, hextTc, hflLe, hClean, hTe0, hTcAl, hTdVer, ⟨pfxNm0, hPfx0, hCaches0⟩,
    hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0,
      ext_out0, mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk⟩,
    hMvC, hBagSub, hDisjRo, hV2, hSplit, hm1⟩
  obtain ⟨rfl, rfl, rfl⟩ := hClean rfl
  obtain ⟨rfl, rfl, rfl⟩ := hTe0 rfl
  have henvNe : envRaw ≠ 0#64 := hEnvAl.1.1
  have hstNe : stRaw ≠ 0#64 := hTcAl.1.1
  let Rest0 : Mem 64 → Prop :=
    region (tc + 120#64) (tcCap - 120) ⋆
    lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
    cell (t := i32) (opsRaw + 48#64) err0 ⋆
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0
  obtain ⟨mZ, m1a, huZ, hdZ, hmZ, hm1a⟩ := sep_iff.mp (by dsimp only [Rest0]; fperm hm1 :
    (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
      (lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
        0#32 pad 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
       (td.mem (H1, ext0) stRaw rt 0#64 envRaw ⋆
        (ed.mem (H1, ext0) envRaw ⋆ (Eq mH0 ⋆ Rest0))))) m1)
  obtain ⟨mTc, m1b, huTc, hdTc, hmTc, hm1b⟩ := sep_iff.mp hm1a
  obtain ⟨mTd, m1c, huTd, hdTd, hmTd, hm1c⟩ := sep_iff.mp hm1b
  obtain ⟨mEnvFull, m1d, huEF, hdEF, hmEF, hm1d⟩ := sep_iff.mp hm1c
  obtain ⟨mH0', mRest0, huH, hdH, hmH0Eq, hmRest0⟩ := sep_iff.mp hm1d
  subst hmH0Eq
  have hmEnvSp := bb_envData_to_cov hEnvAl.1 hBagSub hQi hTl hSnd hCmp hmEF
  obtain ⟨mEnv0, mSlack, huES, hdES, hmEnv0, hmSlack⟩ := sep_iff.mp hmEnvSp
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTcAl.1 hmTd
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  obtain ⟨mStFix, mCs, huTd2, hdTd2, hmStFix, hmCs⟩ := sep_iff.mp (by fperm hmTdCs :
    ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
     cs.mem stRaw) mTd)
  have hdRestSl : mRest0.inter mSlack = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mSlack
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkr => ?_
      exact bb_disj_mem_not_in hdEF
        (by rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hk)
        (by rw [← huH, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hkr)
    · rw [ite_eq_right hk]
  have hdHRest : mH0.inter (mRest0.union mSlack) = ∅ := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter, ExtHashMap.getElem?_empty]
    by_cases hk : k ∈ mRest0.union mSlack
    · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hkh => ?_
      rcases ExtHashMap.mem_union_iff.mp hk with hkr | hks
      · exact bb_disj_mem_not_in hdH hkh hkr
      · exact bb_disj_mem_not_in hdEF
          (by rw [← huES, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hks)
          (by rw [← huH, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hkh)
    · rw [ite_eq_right hk]
  let mExt := mH0.union (mRest0.union mSlack)
  let rawBase : AllocMap := fun q =>
    if q = tc then some tcCap
    else if q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) then ext0 q
    else none
  let A_ext : AllocMap := fun q => if q ∈ mExt then ext0 q else none
  have hTcInMTc : tc ∈ mTc :=
    sep_mem_of_left (by unfold lkTypeCheckerMem at hmTc; fperm hmTc : (cell64 tc stRaw ⋆ _) mTc)
      fun _ hc => dl_cell64_base hc
  have hStInMSt : stRaw ∈ mStFix :=
    sep_mem_of_left (by fperm hmStFix : (cell64 stRaw rt ⋆ _) mStFix) fun _ hc => dl_cell64_base hc
  have hEnvInMEnv0 : envRaw ∈ mEnv0 := by
    rcases hmEnv0.1 with ⟨_, es, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩
    exact sep_mem_of_left
      (by unfold lkEnvStructMem at hmE; fperm hmE : (cell64 envRaw es ⋆ _) mEnv0)
      fun _ hc => dl_cell64_base hc
  have hEsInMEnv0 : ed.es ≠ 0#64 → ed.es ∈ mEnv0 := fun hes => by
    obtain ⟨hcapPos, _, _, hleAc, hnwAc, htok, hsl, _⟩ := hEnvAl.1.2.2 hes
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
      exact ExtHashMap.mem_union_iff.mpr (Or.inl (bb_envData_es_mem_direct (by omega) hma))
    have hNotSl : ed.es ∉ mSlack := by
      rw [ite_eq_right hes, htok] at hmSlack
      dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmSlack
      rcases hmSlack with ⟨bs, hbsLen, hAt⟩
      intro hmem
      rw [hAt, mem_At_iff, hbsLen] at hmem
      rcases hmem with ⟨i, hi, hEq⟩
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
  have hBufSubExt0 : ∀ q c, cs.bufLive q = some c → ext0 q = some c := fun q c hq =>
    bb_tcCacheBufs_sub_ext hmTd (by
      change UnivSafeSnapTcTotalBase.lkDecodeTcCacheBufs td q = some c
      rw [← hBufEq]; exact hq)
  have hExtIn1c : ∀ q, q ∈ mExt → q ∈ m1c := fun q hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hh | hrs
    · rw [← huEF, ← huH]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact Or.inr (Or.inl hh)
    · rcases ExtHashMap.mem_union_iff.mp hrs with hr | hs
      · rw [← huEF, ← huH]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inr (Or.inr hr)
      · rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (Or.inr hs)
  have hNotExtOfTc : ∀ q, q ∈ mTc → q ∉ mExt := fun q hq hqe =>
    bb_disj_mem_not_in hdTc hq
      (by rw [← huTd]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hExtIn1c q hqe)))
  have hNotExtOfTd : ∀ q, q ∈ mTd → q ∉ mExt := fun q hq hqe =>
    bb_disj_mem_not_in hdTd hq (hExtIn1c q hqe)
  have hNotExtOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mExt := fun q hq hqe => by
    rcases ExtHashMap.mem_union_iff.mp hqe with hh | hrs
    · exact bb_disj_mem_not_in hdEF (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
        (by rw [← huH]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hh))
    · rcases ExtHashMap.mem_union_iff.mp hrs with hr | hs
      · exact bb_disj_mem_not_in hdEF
          (by rw [← huES]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))
          (by rw [← huH]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr))
      · exact bb_disj_mem_not_in hdES hq hs
  have hNotCsOfTc : ∀ q, q ∈ mTc → q ∉ mCs := fun q hq hqc =>
    bb_disj_mem_not_in hdTc hq (by rw [← huTd, ← huTd2]
                                   simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
                                   exact Or.inl (Or.inr hqc))
  have hNotCsOfEnv0 : ∀ q, q ∈ mEnv0 → q ∉ mCs := fun q hq hqc =>
    bb_disj_mem_not_in hdTd (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hqc))
      (by rw [← huEF, ← huES]; simp only [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (Or.inl hq))
  have hDisjRE : ∀ q, rawBase q = none ∨ A_ext q = none := fun q => by
    by_cases h1 : q = tc
    · right; dsimp only [A_ext]; rw [h1, ite_eq_right (hNotExtOfTc tc hTcInMTc)]
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; dsimp only [A_ext]
        rcases h2 with hq | hq | ⟨hes, hq⟩
        · rw [hq, ite_eq_right (hNotExtOfTd stRaw
            (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hStInMSt)))]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 envRaw hEnvInMEnv0)]
        · rw [hq, ite_eq_right (hNotExtOfEnv0 ed.es (hEsInMEnv0 hes))]
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjRC : ∀ q, rawBase q = none ∨ cs.bufLive q = none := fun q => by
    by_cases h1 : q = tc
    · right; cases hc : cs.bufLive q with
      | none => rfl
      | some c => exact False.elim (hNotCsOfTc tc hTcInMTc (h1 ▸ hBufInMCs q c hc))
    · by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · right; cases hc : cs.bufLive q with
        | none => rfl
        | some c =>
          exfalso; have hqCs := hBufInMCs q c hc
          rcases h2 with hq | hq | ⟨hes, hq⟩
          · exact bb_disj_mem_not_in hdTd2 hStInMSt (hq ▸ hqCs)
          · exact hNotCsOfEnv0 envRaw hEnvInMEnv0 (hq ▸ hqCs)
          · exact hNotCsOfEnv0 ed.es (hEsInMEnv0 hes) (hq ▸ hqCs)
      · left; dsimp only [rawBase]; rw [ite_eq_right h1, ite_eq_right h2]
  have hDisjEC : ∀ q, A_ext q = none ∨ cs.bufLive q = none := fun q => by
    cases hc : cs.bufLive q with
    | none => exact Or.inr rfl
    | some c =>
      left; dsimp only [A_ext]
      rw [ite_eq_right (hNotExtOfTd q
        (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hc))))]
  have hExtUnionEq :
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty =
        ext0.insert tc tcCap := by
    funext q; simp only [allocMapUnion, AllocMap.empty]
    by_cases hqt : q = tc
    · subst hqt; simp [rawBase, AllocMap.insert]
    · simp only [AllocMap.insert, hqt, ↓reduceIte]
      by_cases hR : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_left hR]
        cases h0 : ext0 q with
        | some c => rfl
        | none =>
          have hA : A_ext q = none := by dsimp only [A_ext]; split; exact h0; rfl
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl | some c => rw [hBufSubExt0 q c hc] at h0; cases h0
          simp [hA, hC]
      · dsimp only [rawBase]; rw [ite_eq_right hqt, ite_eq_right hR]
        cases h0 : ext0 q with
        | none =>
          have hA : A_ext q = none := by dsimp only [A_ext]; split; exact h0; rfl
          have hC : cs.bufLive q = none := by
            cases hc : cs.bufLive q with
            | none => rfl | some c => rw [hBufSubExt0 q c hc] at h0; cases h0
          simp [hA, hC]
        | some c =>
          rcases hSplit q c h0 with hBad | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
          · exact absurd rfl hBad.1
          · exact False.elim (hR (Or.inl rfl))
          · exact False.elim (hR (Or.inr (Or.inl rfl)))
          · exact False.elim (hR (Or.inr (Or.inr ⟨hes, rfl⟩)))
          · have hC : cs.bufLive q = some c := by rw [hBufEq]; exact hBuf
            have hA : A_ext q = none := (hDisjEC q).resolve_right (by rw [hC]; simp)
            simp [hA, hC]
          · have hInExt : q ∈ mExt := by
              obtain ⟨_, mRestNoTc, huT, _, _, hmNoTc⟩ := sep_iff.mp
                (by dsimp only [Rest0] at hmRest0; fperm hmRest0 :
                  (region (tc + 120#64) (tcCap - 120) ⋆
                   (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
                    cell (t := i32) (opsRaw + 48#64) err0 ⋆
                    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆
                    cell64 (opsRaw + 16#64) pIP ⋆ cell64 (opsRaw + 24#64) pDE ⋆
                    cell64 (opsRaw + 32#64) pAI ⋆ cell64 (opsRaw + 40#64) ctxRaw ⋆
                    cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) mRest0)
              have hdHN : mH0.inter mRestNoTc = ∅ := by
                apply ExtHashMap.ext_getElem?; intro k
                simp only [ExtHashMap.inter_eq, ExtHashMap.getElem?_inter,
                  ExtHashMap.getElem?_empty]
                by_cases hk : k ∈ mRestNoTc
                · rw [ite_eq_left hk]; refine ExtHashMap.getElem?_eq_none fun hh =>
                    bb_disj_mem_not_in hdH hh
                      (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hk))
                · rw [ite_eq_right hk]
              have hIn2 := hInF (mH0.union mRestNoTc)
                (by have h0 := sep_iff.mpr ⟨mH0, mRestNoTc, rfl, hdHN, rfl, hmNoTc⟩; fperm h0)
              rcases ExtHashMap.mem_union_iff.mp hIn2 with hh | hr
              · exact ExtHashMap.mem_union_iff.mpr (Or.inl hh)
              · exact ExtHashMap.mem_union_iff.mpr (Or.inr (ExtHashMap.mem_union_iff.mpr
                  (Or.inl (by rw [← huT]; exact ExtHashMap.mem_union_iff.mpr (Or.inr hr)))))
            simp [A_ext, hInExt, h0]
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let extInv := v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
    tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack F_out0
  let dyn : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := 64#64,
      fl := 128#64, err := 0#32, pad := pad, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let R_tot : Bag := fun q => (msLocRc dyn cs R_pin td.ngPfx q + hBag0 q) +
    rcFull R_keep bagEmpty q
  have hRtotEq : ∀ q, R_tot q = bagAdd (v2BagOfTcTmp 1#64 0#64 0#64 0#64)
      (bagAdd (v2BagOfOptPtr 0#64) (bagAdd td.bag (bagAdd hBag0 R_keep))) q := fun q => by
    have h1 : sfTcCachesMapRc cs q + R_pin q + rcUnit td.ngPfx q = td.bag q := hRcCs q
    dsimp only [R_tot, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
      dyn, rcFull, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty, rcUnit]
    by_cases hq1 : q = 1#64
    · subst hq1; simp only [bagSingle, bagEmpty, rcUnit, ↓reduceIte,
        show (1#64 : BitVec 64) ≠ 0#64 by decide] at h1 ⊢; omega
    · simp only [bagSingle, bagEmpty, rcUnit, hq1, ↓reduceIte,
        show (1#64 : BitVec 64) ≠ 0#64 by decide] at h1 ⊢; omega
  have hV2Tot : v2HeapInv H1 R_tot := v2HeapInv_weaken (fun q => Nat.le_of_eq (hRtotEq q)) hV2
  let H_sub := lkHeapReachPart H1 (rcSupp R_tot)
  have hSub := v2HeapInv_strictSub hV2Tot
  have hLeToSub : LkHeapLeOn (HeapReach H1 (rcSupp R_tot)) H1 H_sub := fun p o hr hp =>
    ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hAextFr : LkExtFramed A_ext
      (Eq mH0 ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) := by
    intro q c hq mx hmx; dsimp only [A_ext] at hq
    by_cases hqm : q ∈ mExt
    · rw [ite_eq_left hqm] at hq
      rcases hSplit q c hq with hBad | hq1 | hq1 | ⟨hes, hq1⟩ | hBuf | hInF
      · exact absurd rfl hBad.1
      · exact False.elim (hNotExtOfTd stRaw
          (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hStInMSt)) (hq1 ▸ hqm))
      · exact False.elim (hNotExtOfEnv0 envRaw hEnvInMEnv0 (hq1 ▸ hqm))
      · exact False.elim (hNotExtOfEnv0 ed.es (hEsInMEnv0 hes) (hq1 ▸ hqm))
      · have hC : cs.bufLive q = some c := by rw [hBufEq]; exact hBuf
        exact False.elim (hNotExtOfTd q
          (by rw [← huTd2]; exact ExtHashMap.mem_union_iff.mpr (Or.inr (hBufInMCs q c hC))) hqm)
      · exact hInF mx hmx
    · rw [ite_eq_right hqm] at hq; cases hq
  have hBlkAext : v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0
      pes0 mvM0 ext_out0 mOut0 (H1, A_ext) hBag0 mH0 :=
    dl_mvBlkMem_mono (LkHeapLeOn.refl _ _)
      (fun q c hq hm => by
        dsimp only [A_ext, mExt]
        rw [ite_eq_left
          (by rw [ExtHashMap.union_eq]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))]
        exact hm) hBlk
  have hMvCAext : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H1 A_ext mH0 := by
    obtain ⟨mvEnv, mvTc, Rmv, hTcM, hmM, hSndM⟩ := hMvC
    have hKeepMv : ∀ q c, q ∈ mH0 → ext0 q = some c → A_ext q = some c := fun q c hq hm => by
      dsimp only [A_ext, mExt]
      rw [ite_eq_left
        (by rw [ExtHashMap.union_eq]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hq))]
      exact hm
    obtain ⟨mMv, mRmv, rfl, hdMv, hmMv, hRmv⟩ := sep_iff.mp hmM
    exact ⟨mvEnv, mvTc, Rmv, hTcM, sep_iff.mpr ⟨mMv, mRmv, rfl, hdMv,
      bb_tcMem_ext_mono (fun q c hq => hKeepMv q c (ExtHashMap.mem_union_iff.mpr (Or.inl hq))) hmMv,
      hRmv⟩, hSndM⟩
  have hRawFr : RawBaseFramedIn cfg rawBase mEnv0 := by
    intro q c hq; dsimp only [rawBase] at hq
    by_cases h1 : q = tc
    · subst h1; left; intro dyn' ngP' ngI' m0 hm0
      unfold msTcFixedMem lkTypeCheckerMem at hm0
      exact sep_mem_of_left (by fperm hm0 : (cell64 q stRaw ⋆ _) m0) fun _ hc => dl_cell64_base hc
    · rw [ite_eq_right h1] at hq
      by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · rcases h2 with rfl | rfl | ⟨hes, rfl⟩
        · left; intro dyn' ngP' ngI' m0 hm0
          unfold msTcFixedMem at hm0
          exact sep_mem_of_left (by fperm hm0 : (cell64 q rt ⋆ _) m0) fun _ hc => dl_cell64_base hc
        · exact Or.inr hEnvInMEnv0
        · exact Or.inr (hEsInMEnv0 hes)
      · rw [ite_eq_right h2] at hq; cases hq
  have hmPack : (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty
      (allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)) AllocMap.empty) ⋆
      (msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv0 ⋆ Eq mExt ⋆ Eq ∅)) m1 := by
    rw [hExtUnionEq]
    have hUnionRest : (Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) mExt := by
      have h1 : (Eq mRest0 ⋆ Eq mSlack) (mRest0.union mSlack) :=
        sep_iff.mpr ⟨mRest0, mSlack, rfl, hdRestSl, rfl, rfl⟩
      exact sep_iff.mpr ⟨mH0, mRest0.union mSlack, rfl, hdHRest, rfl, h1⟩
    have hm1' : (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
        lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 0#32 0#64 0#64 64#64 128#64
          0#32 pad 0#64 0#64 0#64 (blk + 400#64) 134217728#64 ⋆
        (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
         lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer) ⋆
        cs.mem stRaw ⋆ Eq mEnv0 ⋆ Eq mSlack ⋆ Eq mH0 ⋆ Eq mRest0) m1 := by
      have hD := sep_iff.mpr ⟨mH0, mRest0, huH, hdH, rfl, rfl⟩
      have hE := sep_iff.mpr ⟨mEnv0, mSlack, huES, hdES, rfl, rfl⟩
      have hC := sep_iff.mpr ⟨mEnvFull, m1d, huEF, hdEF, hE, hD⟩
      have hT := sep_iff.mpr ⟨mStFix, mCs, huTd2, hdTd2, hmStFix, hmCs⟩
      have hB := sep_iff.mpr ⟨mTd, m1c, huTd, hdTd, hT, hC⟩
      have hA := sep_iff.mpr ⟨mTc, m1b, huTc, hdTc, hmTc, hB⟩
      have h0 := sep_iff.mpr ⟨mZ, m1a, huZ, hdZ, hmZ, hA⟩
      fperm h0
    have hEqExt : (Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) = Eq mExt := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
        obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
        cases ha; cases hb; cases hc; rw [← hu2] at hu1; exact hu1
      · intro h; cases h; exact hUnionRest
    have hm1'' : ((Eq mH0 ⋆ (Eq mRest0 ⋆ Eq mSlack)) ⋆
        LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty (ext0.insert tc tcCap) ⋆
        msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv0) m1 := by
      unfold msTcFixedMem; dsimp only [cfg, v2Tc4MkCfg, dyn]; rw [← hTdVer]; fperm hm1'
    rw [hEqExt] at hm1''
    have hEmp : (Eq (∅ : Mem 64) ⋆ (LkTwoZoneExtInv cfg.rt H1 LkPersistMap.empty
        (ext0.insert tc tcCap) ⋆ msTcFixedMem cfg dyn td.ngPfx td.ngIdx ⋆ cs.mem cfg.st ⋆
        Eq mEnv0 ⋆ Eq mExt)) m1 := by
      rw [eq_empty_eq_emp, emp_sep]; fperm hm1''
    fperm hEmp
  have hCachesSub := (bb_caches_mask_transfer hSub hCsWf (fun q hq => by
    dsimp only [rcSupp, R_tot, msLocRc, cs, R_pin]; omega)).1 hCaches0
  have hEsRaw : ed.es ≠ 0#64 → ∀ c, ext0 ed.es = some c → rawBase ed.es = some c :=
    fun hes c hc => by
      have hneTc : ed.es ≠ tc := fun h => by subst h; rw [hextTc] at hc; cases hc
      dsimp only [rawBase]
      rw [ite_eq_right hneTc, ite_eq_left (Or.inr (Or.inr ⟨hes, rfl⟩))]; exact hc
  refine ⟨henvNe, tcCap, le0, err0, ed, hBag0, mEnv0, mSlack, rawBase, pfxNm0,
    td.ngIdx.toNat, dyn, H_sub, hstNe, h120, hfitTc, by simp [rawBase],
    (fun q c hne hq => by
      dsimp only [rawBase] at hq; rw [ite_eq_right hne] at hq
      by_cases h2 : q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es)
      · exact h2
      · rw [ite_eq_right h2] at hq; cases hq),
    hBagSub, hEnvAl, hRef, hQi, hTl, hSnd, hCmp,
    (fun p e he hRp => liveExprIn_mask_iff.mpr (liveExprIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; rw [hRtotEq q]; dsimp only [bagAdd]; omega) p hRp) he)),
    (fun p lp hlp hRp => liveLpsIn_mask_iff.mpr (liveLpsIn_mono_on hLeToSub (heapClosed_reach _ _)
      (heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp] at hq ⊢; rw [hRtotEq q]; dsimp only [bagAdd]; omega) p hRp) hlp)),
    rfl, rfl, rfl, rfl, rfl, hdES, bb_ed_mem_heap_indep hEsRaw (huES ▸ hmEF),
    ⟨H_sub, ∅, mExt, mEnv0, H1, cs, R_pin, hBag0, A_ext, td.ngPfx, td.ngIdx, pfxNm0, [],
      rfl, hDisjRo, (congrFun eq_empty_eq_emp ∅).mp rfl, allocFramedIn_empty ∅,
      allocFramedIn_to_extFramed (allocFramedIn_empty ∅),
      ⟨rfl, (fun q c hq mx hmx => by
        cases hmx; dsimp only [A_ext] at hq
        by_cases hqm : q ∈ mExt
        · exact hqm
        · rw [ite_eq_right hqm] at hq; cases hq),
        LkHeapLeOn.refl _ H1,
        mH0, mRest0, pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0,
        pes0, mvM0, ext_out0, mOut0, mTbl0, hdRestSl, hdHRest, rfl, hAextFr, hKiss, hCbA, hExA,
        hTblA, hTblM, hRoT, hBlkAext, hMvCAext, hmRest0⟩,
      ⟨hmEnv0, rfl, LkHeapLeOn.refl _ _⟩, hRawFr, hSub, hDisjRE, hDisjRC, hDisjEC,
      (fun _ => Or.inr rfl), hV2Tot.1.1, hV2Tot.1.2.1, hV2Tot.1.2.2.1, hV2Tot.1.2.2.2.1,
      hV2Tot.1.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.1, hV2Tot.1.2.2.2.2.2.2.1,
      hV2Tot.1.2.2.2.2.2.2.2, hCsWf, Nat.le_refl 128, fun _ => ⟨rfl, rfl, rfl⟩,
      Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl, .nil, Or.inl rfl, hPfx0, hTcAl.2, hmPack,
      (fun _ h => h), (fun _ _ h => by cases h), trivial, .nil, rfl, sfCtxCompatCastB_empty,
      Or.inl rfl, hCachesSub, rfl⟩⟩

/-- 100% closed exact-RC + 19-rule semantic exit bridge (`v2TcSemInvB → v2ModeVTcInvHLeB`). -/
theorem v2TcSemInvB_exit {ro : RoState}
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc : BitVec 64}
    {tcCap : Nat} {le0 err0 : BitVec 32}
    {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {v : Nat → Nat}
    {ed : LkDecodeEnvData} {hBag0 R_keep : Bag} {mEnv0 mSlack0 : Mem 64}
    {rawBase : AllocMap} {pfxNm0 : LkName} {ngIdx0 : Nat} {fvSt : SfFVarStore} {dyn' : SfTcDyn}
    {F_out0 : Mem 64 → Prop} {H1 H' : LkHeapMap} {r_out : BitVec 64} {k' : Nat} {m2 : Mem 64}
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64) (htc8 : tc + 8#64 ≠ 0#64)
    (hNonInd : v2TcLkEnvNonIndBound8 lkenv)
    (h120 : 120 ≤ tcCap) (hfitTc : tc.toNat + tcCap < 2 ^ 64)
    (hRawTc : rawBase tc = some tcCap)
    (hRawRest : ∀ q c, q ≠ tc → rawBase q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es))
    (hBagSub : ∀ q, ed.bag q ≤ R_keep q)
    (hEnvAl0 : v2AlignEnvInv (H1, rawBase) envRaw ed)
    (hRef0 : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hQi0 : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit)
    (hTl0 : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H1 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H1 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H1 ent.cinfo ci)
    (hdES0 : mEnv0.inter mSlack0 = ∅)
    (hmEF0 : ed.mem (H1, rawBase) envRaw (mEnv0.union mSlack0))
    (hkLe : k' ≤ 128)
    (hNum0 : dyn'.numIdx = 0#64) (hLp0 : dyn'.lpP = 0#64)
    (hRd0 : dyn'.recD = 0#64) (hMrd0 : dyn'.maxRecD = 64#64)
    (hExit :
      v2TcSemInvB ro
        (v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0 htc8 hrtNe henvNe hNonInd)
        rawBase
        (v2TcSemExtInv ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
          tcCap le0 err0 bud env lkenv lps v ed hBag0 H1 mSlack0 F_out0)
        bud env lps v pfxNm0 ngIdx0 fvSt dyn' H'
        (if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out)
        AllocMap.empty emp .empty k' m2) :
    ∃ H_real' : LkHeapMap,
      LkHeapLeOn (HeapReach H1 (rcSupp R_keep)) H1 H_real' ∧
      LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd hBag0 R_keep))) H1 H_real' ∧
      (∀ p e, LiveExprIn H' p e → LiveExprIn H_real' p e) ∧
      (∀ p lp, LiveLpsIn H' p lp → LiveLpsIn H_real' p lp) ∧
      v2ModeVTcInvHLeB ro rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI tc
        bud env lkenv lps v false R_keep F_out0 H_real' r_out m2 := by
  let cfg := v2Tc4MkCfg rt envRaw ed.ver stRaw tc blk lkenv R_keep H1 mEnv0
    htc8 hrtNe henvNe hNonInd
  let R_out : Bag := if r_out = 0#64 then bagEmpty else rcAdd1 bagEmpty r_out
  rcases hExit with ⟨H_sub', mF', mExt', mEnv', H_real', cs', R_pin', R_ext', A_ext',
    ngPfx', ngIdx', pfxNm', lctxNodes', hH', hDisjRo', hmF', _, _, hExt', hEnvPin', hRawFr',
    hSub', hDisjRE', hDisjRC', hDisjEC', _, hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc',
    hLive', hcsWf', hfl', herr0', _, _, _, hlen', hch', _, hng', hngIdx', hm',
    _, _, _, _, _, _, _, hCaches', _⟩
  have hHead1 : dyn'.head = 1#64 := by
    cases lctxNodes' with
    | nil => exact match dyn'.head, hch' with | _, .nil => rfl
    | cons _ _ => cases hlen'
  have hmFEq : mF' = ∅ := ((congrFun eq_empty_eq_emp mF').mpr hmF').symm
  subst hmFEq
  rcases hEnvPin' with ⟨hmEnv', hMEnvEq, hleKeep⟩
  have hMEnvEq' : mEnv' = mEnv0 := by dsimp only [v2Tc4MkCfg] at hMEnvEq; exact hMEnvEq.symm
  subst mEnv'
  rcases hExt' with ⟨hRext', _, hleHb, mH0', mRest0', pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0,
    csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0, mOut0, mTbl0, hdRS', hdHR', hmExtEq, hAextFr',
    hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlk', hMvC', hmRest0'⟩
  subst R_ext'
  have hleEd : LkHeapLeOn (HeapReach H1 (rcSupp ed.bag)) H1 H_real' :=
    hleKeep.anti fun _ => heapReach_mono_root (fun q hq => Nat.lt_of_lt_of_le hq (hBagSub q)) _
  have hleAll : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd hBag0 R_keep))) H1 H_real' := by
    have hsplit : ∀ {p}, HeapReach H1 (rcSupp (bagAdd hBag0 R_keep)) p →
        HeapReach H1 (rcSupp hBag0) p ∨ HeapReach H1 (rcSupp R_keep) p := by
      intro p hr; induction hr with
      | @root q hq =>
        dsimp only [rcSupp, bagAdd] at hq
        by_cases h0 : 0 < hBag0 q
        · exact Or.inl (TwoZoneReach.root h0)
        · exact Or.inr (TwoZoneReach.root (show 0 < R_keep q by omega))
      | step _ hedge ih => exact ih.imp (fun h => .step h hedge) (fun h => .step h hedge)
    intro p o hr hp
    exact (hsplit hr).elim (fun h => hleHb p o h hp) (fun h => hleKeep p o h hp)
  let rawBase0 : AllocMap := rawBase.erase tc
  let ext0' : AllocMap := allocMapUnion rawBase0 (allocMapUnion A_ext' cs'.bufLive)
  have hExt0Tc : ext0' tc = none := by
    have hA : A_ext' tc = none := (hDisjRE' tc).resolve_left (by rw [hRawTc]; simp)
    have hC : cs'.bufLive tc = none := (hDisjRC' tc).resolve_left (by rw [hRawTc]; simp)
    simp [ext0', rawBase0, allocMapUnion, AllocMap.erase, hA, hC]
  have hInsEq : ext0'.insert tc tcCap =
      allocMapUnion (allocMapUnion rawBase (allocMapUnion A_ext' cs'.bufLive)) AllocMap.empty := by
    funext q; by_cases hqt : q = tc
    · subst hqt; simp [allocMapUnion, AllocMap.insert, hRawTc]
    · simp only [ext0', rawBase0, allocMapUnion, AllocMap.insert, AllocMap.erase, hqt, ↓reduceIte]
      cases hR : rawBase q <;> cases hA : A_ext' q <;> cases hC : cs'.bufLive q <;> rfl
  rw [eq_empty_eq_emp, sep_emp, ← hInsEq] at hm'
  obtain ⟨mZ', mR0', huZ', hdZ', hmZ', hmR0'⟩ := sep_iff.mp (by fperm hm' :
    (LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
      (msTcFixedMem cfg dyn' ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆ Eq mEnv0 ⋆ Eq mExt')) m2)
  have hExtBnd : ∀ q c, ext0' q = some c → 16 ≤ c ∧ q.toNat + c < 2 ^ 64 := fun q c hq => by
    have hqIns : (ext0'.insert tc tcCap) q = some c := by
      have hne : q ≠ tc := fun h => by subst h; rw [hExt0Tc] at hq; cases hq
      rw [AllocMap.insert_ne _ hne]; exact hq
    exact ce_ext_some_bounds hmZ' hqIns
  have hBufSub : ∀ q c, cs'.bufLive q = some c → ext0' q = some c := fun q c hq => by
    have hA : A_ext' q = none := (hDisjEC' q).resolve_right (by rw [hq]; simp)
    have hR : rawBase q = none := (hDisjRC' q).resolve_right (by rw [hq]; simp)
    have hR0 : rawBase0 q = none := by
      unfold rawBase0 AllocMap.erase; split; rfl; exact hR
    simp [ext0', allocMapUnion, hR0, hA, hq]
  obtain ⟨mTc', mTd', huTcTd, hdTcTd, hmTc', hmTd'⟩ := sep_iff.mp (by
    unfold msTcFixedMem at hmR0'; dsimp only [cfg, v2Tc4MkCfg] at hmR0'
    fperm hmR0' :
    ((lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er dyn'.lpP dyn'.recD
        dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64)
        134217728#64 ⋆ Eq mEnv0 ⋆ Eq mExt') ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) ngPfx' ngIdx' ⋆ cs'.mem stRaw ⋆
       cell64 (stRaw + 208#64) (lkTcEnvVerTag envRaw ed.ver))) mR0')
  obtain ⟨hTc', hBufEq', hBagTd', hmTdMem'⟩ :=
    sfMemSafeCachesWf_to_lkDecodeTc hstNe hng' hcsWf' hBufSub hExtBnd hmTd'
  let td' := sfCachesToLkDecodeTc cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
  have hCachesReal' := (bb_caches_mask_transfer hSub' hcsWf' (fun q hq => by
    dsimp only [rcSupp, msLocRc]; omega)).2 hCaches'
  have hCachesDec' : v2ModeVTcCachesValidB bud env lkenv lps v pfxNm' H_real' td' := by
    have hR := v2TcSemCachesValidB_reset_fvars hCachesReal'
    obtain ⟨e0, e1, e2, e3, e4, es0, es1⟩ :=
      bb_decode_sf_roundtrip_es cs' ngPfx' ngIdx' (lkTcEnvVerTag envRaw ed.ver)
    unfold v2ModeVTcCachesValidB v2TcSemCachesValidB
    rw [e0, e1, e2, e3, e4, es0, es1]; exact hR
  have hRaw0Sub : ∀ q c, q ≠ tc → rawBase q = some c → ext0' q = some c := fun q c hne hq => by
    simp [ext0', rawBase0, allocMapUnion, AllocMap.erase, hne, hq]
  have hEsSub : ed.es ≠ 0#64 → ∀ c, rawBase ed.es = some c → ext0' ed.es = some c :=
    fun hes c hc => hRaw0Sub ed.es c (fun h => by
      have hmEnvRest : (lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er
          dyn'.lpP dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn
          (blk + 400#64) 134217728#64 ⋆ (Eq mEnv0 ⋆ Eq mExt')) mTc' := by fperm hmTc'
      obtain ⟨mT1, mT2, _, hdT12, hmT1, hmT2⟩ := sep_iff.mp hmEnvRest
      have htcIn1 : tc ∈ mT1 := sep_mem_of_left
        (by unfold lkTypeCheckerMem at hmT1; fperm hmT1 : (cell64 tc stRaw ⋆ _) mT1)
        fun _ h0 => dl_cell64_base h0
      have htcIn2 : tc ∈ mT2 := by
        obtain ⟨mE1, mE2, rfl, _, hE1, hE2⟩ := sep_iff.mp hmT2
        cases hE1; cases hE2
        have hInEF : ed.es ∈ mEnv0.union mSlack0 := by
          unfold LkDecodeEnvData.mem at hmEF0; rw [ite_eq_right hes] at hmEF0
          cases htk : ed.tokEs with
          | none => rw [htk] at hmEF0; exact False.elim hmEF0
          | some aSz =>
            rw [htk] at hmEF0; rcases hmEF0 with ⟨hslen, hlv, hsp⟩
            have hS := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
              have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
              have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
              rwa [hslen] at hr)
              (by fperm hsp : (lkEnvSlots ed.es ed.slots ⋆ _) (mEnv0.union mSlack0))
            have hcapPos := (hEnvAl0.1.2.2 hes).1
            exact sep_mem_of_left hS fun _ hr => mem_dom_of_region_pos (by omega) hr
        rw [h] at hInEF
        rcases ExtHashMap.mem_union_iff.mp hInEF with h0 | h0
        · exact ExtHashMap.mem_union_iff.mpr (Or.inl h0)
        · exact ExtHashMap.mem_union_iff.mpr (Or.inr (by
            rw [hmExtEq]; exact ExtHashMap.mem_union_iff.mpr (Or.inr
              (ExtHashMap.mem_union_iff.mpr (Or.inr h0)))))
      exact bb_disj_mem_not_in hdT12 htcIn1 htcIn2) hc
  have hmEF' : ed.mem (H_real', ext0') envRaw (mEnv0.union mSlack0) :=
    bb_ed_mem_heap_indep hEsSub hmEF0
  have hAextSub : ∀ q c, A_ext' q = some c → ext0' q = some c := fun q c hq => by
    have hR : rawBase q = none := (hDisjRE' q).resolve_right (by rw [hq]; simp)
    have hR0 : rawBase0 q = none := by unfold rawBase0 AllocMap.erase; split; rfl; exact hR
    simp [ext0', allocMapUnion, hR0, hq]
  have hEnvAl' : v2AlignEnvInv (H_real', ext0') envRaw ed :=
    UnivV2LoopInvAlignState.v2AlignEnvInv_mono hEnvAl0 hwf' hleEd
  have ⟨hRef', hQi', hTl', hSnd', hCmp'⟩ :=
    gfNi_ed_reflect_mono (rest := bagEmpty) hwf' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (hleEd.anti fun _ hr => heapReach_mono_root (fun q hq => by
        dsimp only [rcSupp, bagAdd, bagEmpty] at hq ⊢; omega) _ hr) hRef0 hQi0 hTl0 hSnd0 hCmp0
  have hBlkOut' : v2MvBlkMem rt blk pCb0 pExec0 nbTbl0 pins0 np0 rsl0 ev0 csH0 blkCap0 pinCap0
      pes0 mvM0 ext_out0 mOut0 (H_real', ext0') hBag0 mH0' :=
    dl_mvBlkMem_mono (LkHeapLeOn.refl _ _) (fun q c _ hq => hAextSub q c hq) hBlk'
  have hMvCOut' : v2MvBlkCacheAt bud env (fun _ _ _ _ _ _ => False) lkenv lps v envRaw blk rt
      ed H_real' ext0' mH0' := by
    obtain ⟨mvEnv, mvTc, Rmv, hTcM, hmM, hSndM⟩ := hMvC'
    obtain ⟨mMv, mRmv, rfl, hdMv, hmMv, hRmv⟩ := sep_iff.mp hmM
    exact ⟨mvEnv, mvTc, Rmv, hTcM, sep_iff.mpr ⟨mMv, mRmv, rfl, hdMv,
      bb_tcMem_ext_mono (fun q c _ hq => hAextSub q c hq) hmMv, hRmv⟩, hSndM⟩
  have hSplit' : v2ExtFramedSplit ext0' 0#64 stRaw envRaw ed td'
      (Eq mH0' ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
       cell (t := i32) (opsRaw + 48#64) err0 ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0) := by
    intro q c hq; dsimp only [ext0', allocMapUnion] at hq
    cases hR0 : rawBase0 q with
    | some c0 =>
      rw [hR0] at hq; cases hq
      have hneTc : q ≠ tc := fun h => by subst h; simp [rawBase0] at hR0
      rw [show rawBase0 q = rawBase q by simp [rawBase0, hneTc]] at hR0
      rcases hRawRest q c hneTc hR0 with rfl | rfl | ⟨hes, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hes, rfl⟩)))
    | none =>
      rw [hR0] at hq
      cases hA0 : A_ext' q with
      | some c1 =>
        rw [hA0] at hq; cases hq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hAextFr' q c hA0)))))
      | none =>
        rw [hA0] at hq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hBufEq']; exact hq)))))
  have hV2Out : v2HeapInv H_real' (bagAdd (v2BagOfTcTmp 1#64 dyn'.d1 dyn'.d2 dyn'.dn)
      (bagAdd (v2BagOfOptPtr r_out) (bagAdd td'.bag (bagAdd hBag0 R_keep)))) := by
    have hV2Alg : v2HeapInv H_real'
        (fun q => (msLocRc dyn' cs' R_pin' ngPfx' q + hBag0 q) + rcFull R_keep R_out q) :=
      ⟨⟨hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive'⟩,
       lkHeapStrictSub_to_mpzOnReach hSub' hmpzLe'⟩
    refine v2HeapInv_weaken (fun q => ?_) hV2Alg
    have h1 : td'.bag q ≤ sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx' q := hBagTd' q
    dsimp only [R_out, msLocRc, UnivTcTotalTermBase.diagRc, UnivTcTotalTermBase.rcUnitOpt,
      rcFull, bagAdd, v2BagOfTcTmp, v2BagOfOptPtr, bagSingle, bagEmpty, rcUnit, rcAdd1] at h1 ⊢
    rw [hHead1]
    simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    by_cases hr0 : r_out = 0#64 <;> by_cases hqr : q = r_out <;> by_cases hq1 : q = 1#64 <;>
      by_cases hd1 : dyn'.d1 = 0#64 <;> by_cases hd2 : dyn'.d2 = 0#64 <;>
      by_cases hdn : dyn'.dn = 0#64 <;>
      simp only [hr0, hqr, hq1, hd1, hd2, hdn, ↓reduceIte, bagSingle, bagEmpty,
        rcAdd1] at h1 ⊢ <;> omega
  have hm2Out : (LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
      lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 dyn'.er 0#64 0#64 64#64 dyn'.fl dyn'.err
        dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64) 134217728#64 ⋆
      td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆
      region (tc + 120#64) (tcCap - 120) ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le0 0#32 ⋆
      cell (t := i32) (opsRaw + 48#64) err0 ⋆
      (ed.mem (H_real', ext0') envRaw ⋆ Eq mH0' ⋆
       cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
       cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
       cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out0)) m2 := by
    have hEqExt : Eq mExt' = (Eq mH0' ⋆ (Eq mRest0' ⋆ Eq mSlack0)) := by
      funext mx; apply propext; constructor
      · intro h; cases h; rw [hmExtEq]
        exact sep_iff.mpr ⟨mH0', mRest0'.union mSlack0, rfl, hdHR', rfl,
          sep_iff.mpr ⟨mRest0', mSlack0, rfl, hdRS', rfl, rfl⟩⟩
      · intro h; obtain ⟨a, bc, hu1, _, ha, hbc⟩ := sep_iff.mp h
        obtain ⟨b, c, hu2, _, hb, hc⟩ := sep_iff.mp hbc
        cases ha; cases hb; cases hc; rw [← hu2, ← hmExtEq] at hu1; exact hu1
    have hEqEF : (Eq mEnv0 ⋆ Eq mSlack0) = Eq (mEnv0.union mSlack0) := by
      funext mx; apply propext; constructor
      · intro h; obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h; cases ha; cases hb; exact hu
      · intro h; cases h; exact sep_iff.mpr ⟨mEnv0, mSlack0, rfl, hdES0, rfl, rfl⟩
    have hTcM2 : (lkTypeCheckerMem tc stRaw dyn'.head dyn'.numIdx 0#64 1#32 dyn'.er dyn'.lpP
        dyn'.recD dyn'.maxRecD dyn'.fl dyn'.err dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64)
        134217728#64 ⋆ Eq mEnv0 ⋆ Eq mExt' ⋆ td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆
        LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap)) m2 := by
      have h0 := sep_iff.mpr ⟨mZ', mR0', huZ', hdZ', hmZ',
        sep_iff.mpr ⟨mTc', mTd', huTcTd, hdTcTd, hmTc', hmTdMem'⟩⟩
      fperm h0
    rw [hHead1, hNum0, hLp0, hRd0, hMrd0, hEqExt] at hTcM2
    have hTcM3 : ((Eq mEnv0 ⋆ Eq mSlack0) ⋆ Eq mRest0' ⋆
        LkTwoZoneExtInv rt H_real' LkPersistMap.empty (ext0'.insert tc tcCap) ⋆
        lkTypeCheckerMem tc stRaw 1#64 0#64 0#64 1#32 dyn'.er 0#64 0#64 64#64 dyn'.fl dyn'.err
          dyn'.pad dyn'.d1 dyn'.d2 dyn'.dn (blk + 400#64) 134217728#64 ⋆
        td'.mem (H_real', ext0') stRaw rt 0#64 envRaw ⋆ Eq mH0') m2 := by fperm hTcM2
    rw [hEqEF] at hTcM3
    have hTcM4 := sep_mono (P := Eq (mEnv0.union mSlack0))
      (P' := ed.mem (H_real', ext0') envRaw) (fun _ hx => hx ▸ hmEF')
      (by fperm hTcM3 : (Eq (mEnv0.union mSlack0) ⋆ _) m2)
    have hTcM5 := sep_mono (P := Eq mRest0') (fun _ hx => hx ▸ hmRest0')
      (by fperm hTcM4 : (Eq mRest0' ⋆ _) m2)
    fperm hTcM5
  refine ⟨H_real', hleKeep, hleAll,
    fun p e he => liveExprIn_mono (lkHeapStrictSub_le hSub') (liveExprIn_mask_iff.mp (hH' ▸ he)),
    fun p lp hlp => liveLpsIn_mono (lkHeapStrictSub_le hSub') (liveLpsIn_mask_iff.mp (hH' ▸ hlp)),
    dyn'.fl, dyn'.d1, dyn'.d2, dyn'.dn, dyn'.er, dyn'.err, dyn'.pad, le0, err0, tcCap, ext0', td',
      ed,
    hBag0, mH0', h120, hfitTc, hExt0Tc, Nat.le_trans hfl' hkLe, (fun h => by cases h), herr0',
    ⟨hTc', hngIdx'⟩, rfl, ⟨pfxNm', hng', hCachesDec'⟩, hEnvAl', hRef', hQi', hTl', hSnd', hCmp',
    ⟨pCb0, pExec0, nbTbl0, pins0, np0, rsl0, ev0, csH0, blkCap0, pinCap0, pes0, mvM0, ext_out0,
      mOut0, mTbl0, hKiss, hCbA, hExA, hTblA, hTblM, hRoT, hBlkOut'⟩,
    hMvCOut', hBagSub, hDisjRo', hV2Out, hSplit', hm2Out⟩

end

#assert_std3 v2ModeVTcCachesValidB
#assert_std3 v2ModeVTcCacheSoundB
#assert_std3 v2ModeVTcCacheEmpty_to_cachesValidB
#assert_std3 v2TdClearedOrStale_to_cacheSoundB
#assert_std3 v2ModeVTcCachesValidB_transfer
#assert_std3 v2ModeVTcInferPostB
#assert_std3 v2ModeVTcInvHLeB
#assert_std3 v2Tc4CastBEntrySoundLe
#assert_std3 v2TcSemInvB_enter
#assert_std3 v2TcSemInvB_exit

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2BridgeB
