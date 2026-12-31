/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndSpec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsHeader
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopInvAlignState
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 All-5 Zero-Hyp Inductive Fusion — Shard 2b: Compiled Header Walk (`0` `LkHeapMpzBoundWf`)
  (`SingleFile/UnivV2All5ZeroHypIndHdr`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2All5ZeroHypEntryInv` & `v2All5ZeroHypSt0`**:
   honest entry & post-header state invariants for `lk_sf_v2_ad_add_inductive` requiring **ZERO**
   global `LkHeapMpzBoundWf H0` (uses `v2HeapInv_strictSub` on `lkHeapReachPart` at Step 7
   `lk_v2_ind_check_dup_lparams`!) and **ZERO** `tdPfxNm ≠ lkKernelFreshName` (since real
   `lk_tc_state_init` initializes `td.ngPfx` to `lkKernelFreshName`!).
2. **`v2All5ZeroHyp_align_to_entryInv`**:
   lifts concrete aligned LIVE Kissat Mode-V two-zone state (`hooks = blk + 400#64 ≠ 0#64`) into
   `v2All5ZeroHypEntryInv` directly from `v2HeapInv` + `LkEnvDataReflectsLkEnv` + `lkEnvLiveMem`
   (NO `LkHeapMpzBoundWf`!).
3. **`v2All5ZeroHyp_header_walk`**:
   walks ALL 19 header/init steps of `v2AdAddInductiveSpec` (closing all 13 early-exit error
   paths), delivering `lps.Nodup` and `v2All5ZeroHypSt0` (including `v2ObsEnvSlotsMatch`,
   `v2ObsEnvMetaMatch`, `loadVal (st + 16#64) = some envRaw`, and `loadVal (st + 48#64) = some np`)
   at entry to `v2AdPipeline`!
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
    throwError "SingleFile.UnivV2All5ZeroHypIndHdr leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndHdr

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsData Core.ProofsTwoZone Core.ProofsCoreAlgName Core.ProofsCoreAlgLevel
open Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.AddDeclProofs
open Kernel SimpleInductV2 Wp FullWpCanon FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivArenaDriverWpBase (lkEnvFullMem_to_region64_d2)
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivSafeSnapTcTotalBase (lkDecodeTcToSfCaches sfSafeTcInv_to_sfTcCaches)
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivMpzBoundLeBase (lkHeapReachPart heapReach_mono_le_sub
  lkNatPairCompat_of_liveHeapInv_sub)
open UnivMpzBoundLeCache (lkLiveHeapInv_of_sub)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcTotalTermBase (LiveLctxChainMemSafe)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs
open UnivV2SimpleIndSafeStOps UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecksBase
open UnivV2SimpleIndSafeTcAdapters UnivV2SimpleIndSafeChecks1
open UnivV2SimpleIndSafeAddIndBase UnivV2SimpleIndSafeTop
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2IndObsBase UnivV2IndObsHeader
open UnivV2IndObsCalleesCloseEnv (v2Obs_envTableAligned_iff_mem)
open UnivV2IndObsFieldBridgeBase (v2ObsEnvSlotsMatch v2Obs_envSlotsMatch_mono)
open UnivV2IndObsWireBase (v2ObsEnvMetaMatch v2ObsWire_envSlotsMatch_of_reflects)
open UnivV2All5ZeroHypDom UnivV2All5ZeroHypIndSpec

/-! ## 1. Private Memory & Heap Helpers -/

private theorem zh_cell64_mem_base {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) : p ∈ m := by
  change (scalarToBytes i64 v).At p = m at h; subst h
  rw [mem_At_iff, scalarToBytes_length]
  exact ⟨0, by decide, by simp⟩

private theorem zh_region24_to_lctx {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ (h0 n0 p0 : BitVec 64), (sfLocalCtxMem p h0 n0 p0 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hr1, hR⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hr1
  rcases xs with _ | ⟨h0, _ | ⟨n0, _ | ⟨p0, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨h0, n0, p0, sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hR⟩⟩
  unfold sfLocalCtxMem
  simp only [array64, sep_emp] at hxs
  rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc p 8#64 8#64,
    show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hxs
  fperm hxs

private theorem zh_twoZoneCtor_le {H H' : LkHeapMap} {p : BitVec 64} {tg : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} (hLe : H ⊆_heap H')
    (h : LkTwoZoneCtor H LkPersistMap.empty p tg objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tg objs sc := by
  rcases h with ⟨h0, hns, ⟨o, ho, htg, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hpay', htg', hoth', _⟩ := hLe p o trivial ho
    exact ⟨h0, hns, Or.inl ⟨o', ho', (congrArg BitVec.toNat htg').trans htg,
      (congrArg BitVec.toNat hoth').trans hoth, hpay'.trans hpay⟩⟩
  · cases hp

private theorem zh_listRealizes_le {α : Type} {H H' : LkHeapMap}
    {P : LkHeapMap → α → BitVec 64 → Prop} (hLe : H ⊆_heap H')
    (hP : ∀ x p, P H x p → P H' x p) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (P H) xs p →
      LkListRealizes H' LkPersistMap.empty (P H') xs p
  | [], _, h => h
  | _ :: _, _, ⟨hp, tp, hc, hx, hrest⟩ =>
    ⟨hp, tp, zh_twoZoneCtor_le hLe hc, hP _ _ hx, zh_listRealizes_le hLe hP hrest⟩

private theorem zh_ctor_realizes_le {H H' : LkHeapMap} {c : LkConstructor} {p : BitVec 64}
    (hLe : H ⊆_heap H') (h : LkConstructor.Realizes H LkPersistMap.empty c p) :
    LkConstructor.Realizes H' LkPersistMap.empty c p := by
  rcases h with ⟨np, tp, hc, hnm, hty⟩
  exact ⟨np, tp, zh_twoZoneCtor_le hLe hc, liveNameIn_mono hLe hnm, liveExprIn_mono hLe hty⟩

private theorem zh_indType_realizes_le {H H' : LkHeapMap} {it : LkInductiveType} {p : BitVec 64}
    (hLe : H ⊆_heap H') (h : LkInductiveType.Realizes H LkPersistMap.empty it p) :
    LkInductiveType.Realizes H' LkPersistMap.empty it p := by
  rcases h with ⟨np, tp, cp, hc, hnm, hty, hcs⟩
  exact ⟨np, tp, cp, zh_twoZoneCtor_le hLe hc, liveNameIn_mono hLe hnm,
    liveExprIn_mono hLe hty,
    zh_listRealizes_le (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
      hLe (fun _ _ => zh_ctor_realizes_le hLe) hcs⟩

private theorem zh_liveNameIn_ne_zero {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem zh_decodePres_of_le {H H' : LkHeapMap} {ext : AllocMap}
    (hLe : H ⊆_heap H') (R : Bag) (KeepRaw : BitVec 64 → Prop) :
    LkDecodePreservesOn (H, ext) (H', ext) R KeepRaw :=
  lkDecodePreservesOn_of_heapLeOn (fun p o _ hp => hLe p o trivial hp) (fun _ _ _ h => h)

private theorem zh_envRecArityOk_mono {H H' : LkHeapMap} {ext : AllocMap}
    {envRaw : BitVec 64} {d : LkDecodeEnvData} (hLe : H ⊆_heap H')
    (hEnv : sfSafeEnvInv (H, ext) envRaw d) (hWf' : LkHeapWf H')
    (h : v2EnvRecArityOk (H, ext) d) : v2EnvRecArityOk (H', ext) d := by
  intro s rv hs hu hrv
  by_cases hes : d.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hOcc, _, _⟩ := hEnv.2.2 hes
    obtain ⟨_, ci0, _, _, hci0, _⟩ := hOcc s hs hu
    have hci0' : LiveCInfoIn H' s.cinfo ci0 := liveCInfoIn_mono hLe hci0
    rcases hrv with ⟨vp', hciC', hrv'⟩
    cases ci0 with
    | axInfo _ | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ =>
      rcases hci0' with ⟨_, hciC0, _⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, ht1, _, _⟩ | ⟨_, hp1, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, ht2, _, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq; omega
        · cases hp2
      · cases hp1
    | recInfo rv0 =>
      have hAr0 := h s rv0 hs hu hci0
      rcases hci0' with ⟨vp0, hciC0, hrv0⟩
      rcases hciC' with ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hpe, _⟩⟩
      · rcases hciC0 with ⟨_, _, ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hpe, _⟩⟩
        · dsimp only at ho1 ho2; rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
          rw [hp1] at hp2; injection hp2 with hobs _; injection hobs with hvp _; subst hvp
          rcases hrv' with ⟨_, _, np1, ni1, nm1, nmin1, _, hrc1, _, _, hnp1, hni1, hnm1, hnmin1, _⟩
          rcases hrv0 with ⟨_, _, np0, ni0, nm0, nmin0, _, hrc0, _, _, hnp0, hni0, hnm0, hnmin0, _⟩
          rcases hrc1 with ⟨_, _, ⟨ov1, hov1, _, _, hpo1⟩ | ⟨_, hpe, _⟩⟩
          · rcases hrc0 with ⟨_, _, ⟨ov0, hov0, _, _, hpo0⟩ | ⟨_, hpe, _⟩⟩
            · dsimp only at hov1 hov0; rw [hov1] at hov0; injection hov0 with hovEq; subst hovEq
              rw [hpo1] at hpo0; injection hpo0 with hobs' _
              injection hobs' with _ h1; injection h1 with _ h2
              injection h2 with hnpEq h3; injection h3 with hniEq h4
              injection h4 with hnmEq h5; injection h5 with hnminEq _
              subst hnpEq; subst hniEq; subst hnmEq; subst hnminEq
              rw [liveNatIn_func hWf' hnp1 hnp0, liveNatIn_func hWf' hni1 hni0,
                liveNatIn_func hWf' hnm1 hnm0, liveNatIn_func hWf' hnmin1 hnmin0]
              exact hAr0
            · cases hpe
          · cases hpe
        · cases hpe
      · cases hpe

private theorem zh_envSlotsMatch_mono {H H' : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf' : LkHeapWf H')
    (hLe : H ⊆_heap H') (h : v2ObsEnvSlotsMatch H ed lkenv) :
    v2ObsEnvSlotsMatch H' ed lkenv :=
  v2Obs_envSlotsMatch_mono (R := bagEmpty) hEnv hWf' (fun p o _ hp => hLe p o trivial hp) h

private theorem zh_listRealizes_to_memAt {α : Type} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs p →
      lkListMemAt (fun _ _ => True) m xs p
  | [], _, h => h
  | _ :: _, p, h => by
    rcases h with ⟨hp, tp, hc, _, hrest⟩
    obtain ⟨hdr, R, htag, _, _, hm⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hc.2.1, hdr, hp, tp, bytes (p + 24#64) [] ⋆ R, htag1, ?_, trivial,
      zh_listRealizes_to_memAt hinv hrest⟩
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
        cell64 (p + 8#64 + 8#64) tp ⋆ (bytes (p + 24#64) [] ⋆ R)) m := by
      simp only [array64, List.length_cons, List.length_nil] at hm
      have h24 : BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = 24#64 := by decide
      rw [h24, show (8 : BitVec 64) = 8#64 from rfl] at hm; fperm hm
    rw [BitVec.add_assoc] at hm1
    exact hm1

private theorem zh_tcCacheBufs_framed {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) :
    LkExtFramed (v2TcCacheBufs td) (td.mem (H, ext) stRaw rt 0#64 envRaw) := by
  intro q c hq mT hmT
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (lkDecodeTcToSfCaches td).bufLive q = some c := by rw [hBufEq]; exact hq
  exact sep_mem_of_left (by fperm hmCs : ((lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

private theorem zh_envData_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hm : ed.mem (H, ext) envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm
    exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hm.2.2)
  · rw [ite_eq_right hes] at hm
    cases htk : ed.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm
      exact sep_mem_of_left (by fperm hm.2.2 :
        (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆ _)
        mE) fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)

private theorem zh_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem zh_extFramed_of_split {H : LkHeapMap} {ext : AllocMap}
    {rt stRaw envRaw : BitVec 64} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {F : Mem 64 → Prop} (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envRaw ed td F) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ F) := by
  intro q c hqc mAll hmAll
  rcases hSp q c hqc with ⟨h0, _⟩ | rfl | rfl | ⟨hes, rfl⟩ | hBuf | hInF
  · exact absurd rfl h0
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) q rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => td.mem_base hT
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) q ⋆ (td.mem (H, ext) stRaw rt 0#64 q ⋆ F)) mAll)
      fun _ hE => zh_envData_mem_base hE
  · exact sep_mem_of_left (by fperm hmAll :
      (ed.mem (H, ext) envRaw ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ F)) mAll)
      fun _ hE => zh_envData_mem_es hes hE
  · exact sep_mem_of_left (by fperm hmAll :
      (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ (ed.mem (H, ext) envRaw ⋆ F)) mAll)
      fun _ hT => zh_tcCacheBufs_framed hTc q c hBuf _ hT
  · exact sep_mem_of_left (by fperm hmAll :
      (F ⋆ (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw)) mAll) hInF

private theorem zh_zone_slots_cmp_and_meta {rt envPtr : BitVec 64} {lkenv : LkEnv}
    {H2 : LkHeapMap} {ext0 : AllocMap} {ed : LkDecodeEnvData} {m3 : Mem 64}
    (hEnv : sfSafeEnvInv (H2, ext0) envPtr ed)
    (hEdM : ∃ R_ed, (ed.mem (H2, ext0) envPtr ⋆ R_ed) m3)
    (hCore : ∃ F_l, (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3) :
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ s ∈ ed.slots, (s.state &&& 3#64) = 1#64 ∧ LiveNameIn H2 s.name nm) ∧
    v2ObsEnvMetaMatch ed lkenv := by
  obtain ⟨R_ed, hmEd⟩ := hEdM
  obtain ⟨F_l, hmL⟩ := hCore
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl', slots',
    hQi', hTl', hsl', _, _, hcmp', hmEL⟩, _⟩ := sep_iff.mp (by fperm hmL :
      (lkEnvLiveMem H2 envPtr lkenv ⋆ (LkLiveHeapInvCore rt H2 ⋆ F_l)) m3)
  have hZAt : (lkEnvFullMem envPtr es' cap' len' tomb' qi' tl' ver' 0#64 upGen' ⋆
      (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆ Eq mPL) m3 := by
    have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩; unfold lkEnvFullMem; fperm t
  obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp hmEd
  have hFullD : ∃ RF, (lkEnvFullMem envPtr ed.es ed.cap ed.len ed.tombs ed.qi ed.tl
      ed.ver 0#64 ed.upGen ⋆
      (if ed.cap = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m3 := by
    unfold LkDecodeEnvData.mem at hED; by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hED
      have hc0 : ed.cap = 0#64 := (hEnv.2.1 hes).1
      rw [ite_eq_left hc0, sep_emp, hes]
      exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hED
      have hcne : ed.cap ≠ 0#64 := fun hc0 => by
        have := (hEnv.2.2 hes).1; rw [hc0] at this; simp at this
      rw [ite_eq_right hcne]
      have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
      exact ⟨_, by fperm t⟩
  obtain ⟨RF, hRF⟩ := hFullD
  have eq64 : ∀ {a v1 v2} {P1 P2 : Mem 64 → Prop},
      (cell64 a v1 ⋆ P1) m3 → (cell64 a v2 ⋆ P2) m3 → v1 = v2 := fun ha hb =>
    Option.some.inj ((loadVal_cell64 ha).symm.trans (loadVal_cell64 hb))
  have eq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {P1 P2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ P1) m3 → (cell (t := i32) a v2 ⋆ P2) m3 → v1 = v2 := fun ha hb =>
    v2Obs_cell_eq_of_sep (t := i32) ha hb (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  have hesEq : ed.es = es' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq64 (by fperm hRF) (by fperm hZAt)
  have hcapEq : ed.cap = cap' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq64 (by fperm hRF) (by fperm hZAt)
  have hqiEq : ed.qi = qi' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq32 (by fperm hRF) (by fperm hZAt)
  have htlEq : ed.tl = tl' := by
    unfold lkEnvFullMem lkEnvStructMem at hRF hZAt
    exact eq32 (by fperm hRF) (by fperm hZAt)
  subst hesEq; subst hcapEq
  have hSlLen : ed.slots.length = ed.cap.toNat := by
    by_cases hes : ed.es = 0#64
    · rw [(hEnv.2.1 hes).1, (hEnv.2.1 hes).2.2.2.1]; rfl
    · exact (hEnv.2.2 hes).2.2.2.2.2.2.1
  have hSlEq : slots' = ed.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    by_cases hc0 : ed.cap = 0#64
    · have hes0 : ed.es = 0#64 := Classical.byContradiction fun hne => by
        have := (hEnv.2.2 hne).1; rw [hc0] at this; simp at this
      rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hc0]; rfl),
        (hEnv.2.1 hes0).2.2.2.1]; rfl
    · rw [ite_eq_right hc0] at hRF hZAt
      have go : ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
          {R1 R2 : Mem 64 → Prop}, s1.length = s2.length →
          (lkEnvSlots base s1 ⋆ R1) m3 → (lkEnvEntriesMem base s2 ⋆ R2) m3 →
          s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
        intro base s1; induction s1 generalizing base with
        | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
        | cons a as ih =>
          intro s2 R1 R2 hl h1 h2; cases s2 with
          | nil => simp at hl
          | cons b bs =>
            simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
            rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
            unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2
            have e0 : b0 = a0 := eq64 (by fperm h2) (by fperm h1)
            have e1 : b1 = a1 := eq64 (by fperm h2) (by fperm h1)
            have e2 : b2 = a2 := eq64 (by fperm h2) (by fperm h1)
            have e3 : b3 = a3 := eq64 (by fperm h2) (by fperm h1)
            subst e0 e1 e2 e3
            exact congrArg _ (ih (Nat.succ.inj hl) (by fperm h1) (by fperm h2))
      exact go (by rw [hSlLen, hsl']) (by fperm hRF) (by fperm hZAt)
  refine ⟨fun nm ci hf => ?_, hqiEq ▸ hQi', htlEq ▸ hTl'⟩
  obtain ⟨ent, hent, hu, hnm, _, _⟩ := hcmp' nm ci hf
  rw [hSlEq] at hent; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hent
  exact ⟨s, hs, hu, hnm⟩

/-! ## 2. Public Zero-`LkHeapMpzBoundWf` Entry & Stage-0 Invariants -/

public section

/-- Entry invariant for `lk_sf_v2_ad_add_inductive` requiring **ZERO** global
`LkHeapMpzBoundWf H0`, **ZERO** `tdPfxNm ≠ lkKernelFreshName`, and **ZERO** pre-Stage-1
`V2IndObsHookGuard`, carrying `v2ObsEnvSlotsMatch` and `v2ObsEnvMetaMatch`. -/
@[expose] def v2All5ZeroHypEntryInv (lkenv : LkEnv)
    (tcCtx rt pool envRaw decl outErr : BitVec 64) (declV : LkDecl) (m : Mem 64) : Prop :=
  ∃ (stRaw hooks mrdP fuelP : BitVec 64) (errP padP oe0 : BitVec 32)
    (H0 : LkHeapMap) (ext0 : AllocMap) (ed0 : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
    (R0 : Bag) (F : Mem 64 → Prop),
    let outMem : BitVec 32 → Mem 64 → Prop :=
      fun oe => if outErr = 0#64 then emp else cell (t := i32) outErr oe
    let F_call : BitVec 32 → Mem 64 → Prop :=
      fun oe => sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆ outMem oe ⋆ F
    rt ≠ 0#64 ∧ tcCtx ≠ 0#64 ∧ envRaw ≠ 0#64 ∧ stRaw ≠ 0#64 ∧ decl ≠ 0#64 ∧
    sfSafeEnvInv (H0, ext0) envRaw ed0 ∧ sfSafeTcInv (H0, ext0) stRaw envRaw td0 ∧
    v2EnvRecArityOk (H0, ext0) ed0 ∧ td0.ngIdx.toNat ≤ 0xFFFFFFFF ∧
    LkLiveHeapInv rt H0 m ∧
    LiveDeclIn H0 decl declV ∧ HeapReach H0 (rcSupp R0) decl ∧
    v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)) ∧
    v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (F_call oe0) ∧
    LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) ∧
    (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
     td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ F_call oe0) m ∧
    V2IndObsEnvTableAligned m ed0 lkenv ∧
    v2ObsEnvSlotsMatch H0 ed0 lkenv ∧ v2ObsEnvMetaMatch ed0 lkenv

/-- Post-header Stage-0 state invariant immediately after `lk_ngen_init_kernel_fresh` succeeds:
matches `V2IndObsSt0` without pre-Stage-1 `V2IndObsHookGuard`, plus `v2ObsEnvSlotsMatch`,
`v2ObsEnvMetaMatch`, and exact `envRaw`/`nparams` cell reads. -/
@[expose] def v2All5ZeroHypSt0 (lkenv : LkEnv) (rt pool envRaw st : BitVec 64)
    (lps : List LkName) (np : Nat) (lkIt : LkInductiveType) (m0 : Mem 64) : Prop :=
  lps.Nodup ∧
  v2ObsIsPiSort lkIt.type = true ∧
  loadVal m0 i64 (st + 16#64) = some envRaw ∧
  loadVal m0 i64 (st + 48#64) = some (BitVec.ofNat 64 np) ∧
  ∃ (stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx0 : BitVec 64)
    (isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32)
    (params0 ta seen0 added0 idx0 min0 : List (BitVec 64))
    (H0 : LkHeapMap) (ext0 : AllocMap) (envData : LkDecodeEnvData) (td0 : LkDecodeTcStateData)
    (pfxNm : LkName) (rest : Bag) (F : Mem 64 → Prop),
    let Rkeep := bagAdd (v2BagOfOptPtr ngPfx) rest
    let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
    st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
    nparams.toNat = np ∧ nparams.toNat ≤ 16 ∧ nctors.toNat = lkIt.ctors.length ∧
    lkIt.ctors.length ≤ 64 ∧ params0.length = 16 ∧ ta.length = 32 ∧
    seen0.length = 64 ∧ added0.length = 68 ∧ idx0.length = 16 ∧ min0.length = 64 ∧
    ngIdx0.toNat + 5000032 ≤ 0xFFFFFFFF ∧
    LiveLpsIn H0 lparams lps ∧ HeapReach H0 (rcSupp Rkeep) lparams ∧
    LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType ∧
    HeapReach H0 (rcSupp Rkeep) indType ∧
    LiveNameIn H0 indName lkIt.name ∧ HeapReach H0 (rcSupp rest) indName ∧
    UpNameAt m0 indName lkIt.name ∧
    LiveExprIn H0 origTy lkIt.type ∧ HeapReach H0 (rcSupp Rkeep) origTy ∧
    LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors ∧ HeapReach H0 (rcSupp Rkeep) ctors ∧
    LiveNameIn H0 ngPfx pfxNm ∧
    v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H0 ext0 envData td0 []
      (bagAdd (v2BagOfOptPtr ngPfx) rest)
      (v2IndPosExtraMem st pool nparams indName 0#64 ngPfx ngIdx0 0#64 params0 ta
        (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) m0 ∧
    V2IndObsEnvTableAligned m0 envData lkenv ∧
    v2ObsEnvSlotsMatch H0 envData lkenv ∧ v2ObsEnvMetaMatch envData lkenv

/-- Lift concrete aligned LIVE Kissat Mode-V two-zone state (`hooks = blk + 400#64 ≠ 0#64`) into
`v2All5ZeroHypEntryInv` with **ZERO** `LkHeapMpzBoundWf` and **ZERO** `V2IndObsHookGuard`! -/
theorem v2All5ZeroHyp_align_to_entryInv
    {rt blk envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {lkenv : LkEnv} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {rest : Bag} {F_mv F_l : Mem 64 → Prop} {H2 : LkHeapMap} {ext : AllocMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hrtNe : rt ≠ 0#64) (hctxNe : ctxRaw ≠ 0#64) (herrNe : opsRaw + 48#64 ≠ 0#64)
    (hEnvEd : v2AlignEnvInv (H2, ext) envPtr ed)
    (hTcTd : v2AlignTcInv (H2, ext) stRaw envPtr td)
    (hRef : LkEnvDataReflectsLkEnv H2 ed lkenv)
    (hDecl : LiveDeclIn H2 declPtr (.inductDecl lps np tys isU))
    (hDeclR : HeapReach H2 (rcSupp rest) declPtr)
    (hV2 : v2HeapInv H2 (bagAdd td.bag (bagAdd ed.bag rest)))
    (hSp : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv))
    (hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆
      lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) m3)
    (hCore : (LkLiveHeapInvCore rt H2 ⋆ lkEnvLiveMem H2 envPtr lkenv ⋆ F_l) m3) :
    v2All5ZeroHypEntryInv lkenv ctxRaw rt 0#64 envPtr declPtr (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 := by
  obtain ⟨hCmp, hMeta⟩ := zh_zone_slots_cmp_and_meta hEnvEd.1 ⟨_, by fperm hm⟩ ⟨F_l, hCore⟩
  have hInvEd : v2HeapInv H2 (bagAdd ed.bag (bagAdd td.bag rest)) :=
    v2HeapInv_weaken (fun q => by simp only [bagAdd]; omega) hV2
  have hLh : LkLiveHeapInv rt H2 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hV2.1.2.2.2.2.2.1
  have hAl : V2IndObsEnvTableAligned m3 ed lkenv := by
    refine (v2Obs_envTableAligned_iff_mem hEnvEd.1 hInvEd (by fperm hm)).mpr fun nm => ⟨?_, ?_⟩
    · rintro ⟨s, hs, hu, hnm⟩
      have hes : ed.es ≠ 0#64 := fun h0 => by rw [(hEnvEd.1.2.1 h0).2.2.2.1] at hs; cases hs
      obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0⟩ :=
        (hEnvEd.1.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
      have hEq := liveNameIn_func hInvEd.1.1 hnm0 hnm
      subst hEq
      have hf := hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩
      rw [hf]; rfl
    · intro hSome
      obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hSome
      exact hCmp nm ci hf
  have hSlots : v2ObsEnvSlotsMatch H2 ed lkenv :=
    v2ObsWire_envSlotsMatch_of_reflects hEnvEd.1 hV2.1.1 hRef
  have hDeclNe : declPtr ≠ 0#64 := by rcases hDecl with ⟨_, _, _, hc, _, _, _⟩; exact hc.1
  let F_rem : Mem 64 → Prop :=
    cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
    cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
    cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_mv
  let F_call : Mem 64 → Prop :=
    sfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
    (if opsRaw + 48#64 = 0#64 then emp else cell (t := i32) (opsRaw + 48#64) 0#32) ⋆ F_rem
  have hFcallEq : F_call =
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_mv) := by
    funext mx; apply propext
    dsimp only [F_call, F_rem]; rw [ite_eq_right herrNe]
    unfold sfCtxMem lkSfCtxMem lkAddDeclTcOpsMem
    constructor <;> intro hx <;> fperm hx
  have hSp' : v2ExtFramedSplit ext 0#64 stRaw envPtr ed td F_call := by rw [hFcallEq]; exact hSp
  have hFr' : LkExtFramed ext (td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆
      ed.mem (H2, ext) envPtr ⋆ F_call) := by
    rw [hFcallEq]; exact zh_extFramed_of_split hTcTd.1 hSp
  have hm' : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
      td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ F_call) m3 := by
    rw [hFcallEq]; fperm hm
  exact ⟨stRaw, blk + 400#64, 64#64, 128#64, 0#32, 0#32, 0#32, H2, ext, ed, td, rest, F_rem,
    hrtNe, hctxNe, hEnvEd.1.1, hTcTd.1.1, hDeclNe, hEnvEd.1, hTcTd.1, hEnvEd.2, hTcTd.2, hLh,
    hDecl, hDeclR, hV2, hSp', hFr', hm', hAl, hSlots, hMeta⟩

end

/-! ## 3. Compiled 19-Step Header Walk (`0` `LkHeapMpzBoundWf`) -/

private theorem zh_ngen_init_refine {Γc : Env}
    (hConj : v2ObsEnvConj Γc)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    {lkenv : LkEnv}
    {st rt pool envRaw stRaw lparams nparams indType indName origTy ctors nctors : BitVec 64}
    {isNz0 isImp0 isK0 hasPrj0 hasEta0 hasLE0 isRec0 tmpErr0 : BitVec 32}
    {params0 ta seen0 added0 idx0 min0 : List (BitVec 64)}
    {H0 : LkHeapMap} {ext0 : AllocMap} {envData : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {lps : List LkName} {np : Nat} {lkIt : LkInductiveType} {rest : Bag}
    {F : Mem 64 → Prop} {m42 : Mem 64} {Q0 : Post [i32]}
    (hLpsNd : lps.Nodup) (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hst192 : st + 192#64 ≠ 0#64) (hst2352 : st + 2352#64 ≠ 0#64)
    (hst2480 : st + 2480#64 ≠ 0#64) (hnpEq : nparams.toNat = np) (hnpLe : nparams.toNat ≤ 16)
    (hncEq : nctors.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hparL : params0.length = 16) (htaL : ta.length = 32)
    (hseenL : seen0.length = 64) (haddL : added0.length = 68)
    (hidxL : idx0.length = 16) (hminL : min0.length = 64)
    (hrtNe : rt ≠ 0#64) (hCtxNe : st + 4912#64 ≠ 0#64) (hLctxNe : st + 168#64 ≠ 0#64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw envData)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) envData)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hLps0 : LiveLpsIn H0 lparams lps) (hLpsR : HeapReach H0 (rcSupp rest) lparams)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt indType)
    (hIndTR : HeapReach H0 (rcSupp rest) indType)
    (hIndNm0 : LiveNameIn H0 indName lkIt.name) (hIndNmR : HeapReach H0 (rcSupp rest) indName)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type) (hOrigR : HeapReach H0 (rcSupp rest) origTy)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctors)
    (hCtorsR : HeapReach H0 (rcSupp rest) ctors)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd envData.bag rest)))
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
    (hFr0 : LkExtFramed ext0
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))))
    (hm42 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆
           v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F))) m42)
    (hAl42 : V2IndObsEnvTableAligned m42 envData lkenv)
    (hSl42 : v2ObsEnvSlotsMatch H0 envData lkenv) (hMt42 : v2ObsEnvMetaMatch envData lkenv)
    (hQ0 : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42 Q0
      (fun _ _ _ _ => False)) :
    Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => Q0 r m43 ∧ (r.1 ≠ 0#32 →
        v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m43))
      (fun _ _ _ _ => False) := by
  let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 added0 seen0 F
  let Rtot := bagAdd td0.bag (bagAdd envData.bag rest)
  let Frest := td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ envData.mem (H0, ext0) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) params0 ⋆
         array64 (st + 2096#64) ta ⋆
         v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
          (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
           cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
           cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
           cell (t := i32) (st + 160#64) isRec0 ⋆ F36))
  have hFrPerm : LkExtFramed ext0 (region (st + 192#64) 16 ⋆ Frest) := fun q c hq mx hmx =>
    hFr0 q c hq mx (by dsimp only [Frest, v2IndTcOuterMem] at hmx ⊢; fperm hmx)
  have hmPerm : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      region (st + 192#64) 16 ⋆ Frest) m42 := by
    dsimp only [Frest, v2IndTcOuterMem] at hm42 ⊢; fperm hm42
  have hSpec : Γc "lk_ngen_init_kernel_fresh" [i64, i64] [i32] (rt, st + 192#64, ()) m42
      (fun r m43 => r.1 ≠ 0#32 → v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m43)
      (fun _ _ _ _ => False) := by
    refine hNgen (rt, st + 192#64, ()) m42 _ _
      ⟨H0, ext0, Rtot, Frest, hInv0, hFrPerm, hmPerm,
       fun _ _ _ _ _ hne => absurd rfl hne,
       fun pfx pfxNm H' m43 hLe hInv' hPfx hm43 _ => ?_⟩
    have hBagEq : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest)) =
        rcAdd1 Rtot pfx := by
      funext q; dsimp only [Rtot, bagAdd, v2BagOfOptPtr, rcAdd1]
      rw [ite_eq_right (zh_liveNameIn_ne_zero hPfx)]; dsimp only [bagSingle]
      by_cases hqp : q = pfx
      · subst hqp; simp only [ite_true]; omega
      · simp only [hqp, ite_false]; omega
    have hInvSt : v2HeapInv H'
        (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) := hBagEq ▸ hInv'
    have hWfH' : LkHeapWf H' := hInvSt.1.1
    have hEnv' : sfSafeEnvInv (H', ext0) envRaw envData :=
      sfSafeEnvInv_preserve hEnv0 (zh_decodePres_of_le hLe _ (fun _ => True)) hWfH'
    have hTc' : sfSafeTcInv (H', ext0) stRaw envRaw td0 :=
      sfSafeTcInv_preserve hTc0 (zh_decodePres_of_le hLe _ (fun _ => True))
    have hAr' : v2EnvRecArityOk (H', ext0) envData := zh_envRecArityOk_mono hLe hEnv0 hWfH' hAr0
    have hRkeepSub : ∀ q, rcSupp rest q → rcSupp (bagAdd (v2BagOfOptPtr pfx) rest) q := by
      intro q hq; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hRestSub : ∀ q, rcSupp rest q →
        rcSupp (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) q := by
      intro q hq; dsimp only [rcSupp, bagAdd] at hq ⊢; omega
    have hIndNm' : LiveNameIn H' indName lkIt.name := liveNameIn_mono hLe hIndNm0
    have hIndNmR' : HeapReach H' (rcSupp rest) indName := heapReach_mono_le_sub hLe indName hIndNmR
    have hUpInd' : UpNameAt m43 indName lkIt.name :=
      v2Obs_upNameAt_of_twoZone hInvSt (by fperm hm43) hIndNm'
        (heapReach_mono_roots hRestSub hIndNmR')
    have hEdMem' : ∀ mx, envData.mem (H0, ext0) envRaw mx → envData.mem (H', ext0) envRaw mx :=
      fun _ h => h
    have hTdMem' : ∀ mx, td0.mem (H0, ext0) stRaw rt pool envRaw mx →
        td0.mem (H', ext0) stRaw rt pool envRaw mx := fun _ h => h
    have hmAl0 : ∃ F0, (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
        envData.mem (H0, ext0) envRaw ⋆ F0) m42 := ⟨_, by fperm hm42⟩
    obtain ⟨F0Al, hF0Al⟩ := hmAl0
    have hmAl' : ∃ F', (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆
        envData.mem (H', ext0) envRaw ⋆ F') m43 := by
      have h1 := sep_mono hEdMem' (by dsimp only [Frest] at hm43; fperm hm43 :
        (envData.mem (H0, ext0) envRaw ⋆ _) m43)
      exact ⟨_, by fperm h1⟩
    obtain ⟨F'Al, hF'Al⟩ := hmAl'
    have hInv0Swap : v2HeapInv H0 (bagAdd envData.bag (bagAdd td0.bag rest)) :=
      v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv0
    have hInv'Swap : v2HeapInv H'
        (bagAdd envData.bag (bagAdd td0.bag (bagAdd (v2BagOfOptPtr pfx) rest))) :=
      v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInvSt
    have hAl43 : V2IndObsEnvTableAligned m43 envData lkenv :=
      v2Obs_envTableAligned_of_subHeap hEnv0 hLe hInv0Swap hInv'Swap hF0Al hF'Al hAl42
    have hDomNg : ∀ (P : Mem 64 → Prop) (mx : Mem 64),
        (sfNameGenMem (st + 192#64) pfx 0#64 ⋆ P) mx →
        ∃ mx', (region (st + 192#64) 16 ⋆ P) mx' ∧ ∀ q, q ∈ mx ↔ q ∈ mx' := by
      intro P mx hmx
      obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hmx
      refine ⟨mx, ?_, fun _ => Iff.rfl⟩
      have hreg : region (st + 192#64) 16 m1 := by
        unfold sfNameGenMem at hm1
        rw [region_split_at (a := 8) (b := 16) (by decide) (by decide)]
        obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hm1
        exact sep_iff.mpr ⟨ma, mb, hua, hda,
          ⟨scalarToBytes i64 pfx, by rw [scalarToBytes_length]; rfl, hma.symm⟩,
          ⟨scalarToBytes i64 0#64, by rw [scalarToBytes_length]; rfl, hmb.symm⟩⟩
      exact sep_iff.mpr ⟨m1, m2, hu, hd, hreg, hm2⟩
    have hSp' : v2ExtFramedSplit ext0 0#64 stRaw envRaw envData td0
        (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0
          (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36)))) := by
      intro q c hq
      rcases hSp0 q c hq with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
        have hmx1 : (sfNameGenMem (st + 192#64) pfx 0#64 ⋆
            (cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) tmpErr0 ⋆
             sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
             sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
             cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) nparams ⋆ cell64 (st + 64#64) indName ⋆
             cell64 (st + 104#64) 0#64 ⋆ cell64 (st + 216#64) 0#64 ⋆
             array64 (st + 272#64) params0 ⋆ array64 (st + 2096#64) ta ⋆
             v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) mx := by
          unfold v2IndTcOuterMem v2IndPosExtraMem at hmx; fperm hmx
        obtain ⟨mx', hmx', hiff⟩ := hDomNg _ mx hmx1
        exact (hiff q).mpr (hF mx'
          (by unfold v2IndTcOuterMem; dsimp only [F36] at hmx'; fperm hmx'))
    have hFrSlice : LkExtFramed ext0
        (v2IndTcSliceMem st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H' ext0 envData td0
          (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
            (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
              (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆
               cell64 (st + 88#64) nctors ⋆
               cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
               cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
               cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
               cell (t := i32) (st + 160#64) isRec0 ⋆ F36)))) := fun q c hq mx hmx =>
      v2ExtFramed_of_split (H := H') (rt := rt) (pool := pool) hSp' q c hq mx
        (by unfold v2IndTcSliceMem at hmx; fperm hmx)
    have hInvSt1 : v2HeapInv H'
        (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
          (bagAdd (v2BagOfOptPtr pfx) rest)))) := by
      have hsc := v2HeapInv_add_scalar hInvSt (Or.inr (by decide : isTaggedScalar 1#64 = true))
      have hEq1 : bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr 1#64)
            (bagAdd (v2BagOfOptPtr pfx) rest))) =
          rcAdd1 (bagAdd td0.bag (bagAdd envData.bag (bagAdd (v2BagOfOptPtr pfx) rest))) 1#64 := by
        funext q; dsimp only [bagAdd, v2BagOfOptPtr, rcAdd1]
        rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
        dsimp only [bagSingle]
        by_cases hq1 : q = 1#64
        · subst hq1; simp only [ite_true]; omega
        · simp only [hq1, ite_false]; omega
      rwa [hEq1]
    have hmPre : v2IndTcPre st rt pool envRaw stRaw 1#64 0#64 tmpErr0 H' ext0 envData td0 []
        (bagAdd (v2BagOfOptPtr pfx) rest)
        (v2IndPosExtraMem st pool nparams indName 0#64 pfx 0#64 0#64 params0 ta
          (v2CtExtraMem st lparams origTy 0#64 0#64 0#64 isNz0 0#64
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) isImp0 ⋆
             cell (t := i32) (st + 144#64) isK0 ⋆ cell (t := i32) (st + 148#64) hasPrj0 ⋆
             cell (t := i32) (st + 152#64) hasEta0 ⋆ cell (t := i32) (st + 156#64) hasLE0 ⋆
             cell (t := i32) (st + 160#64) isRec0 ⋆ F36))) m43 := by
      refine ⟨hrtNe, hCtxNe, hLctxNe, hEnv', hTc', hAr', hNg0, LiveLctxChainMemSafe.nil,
        hInvSt1, hSp', hFrSlice, ?_⟩
      have h1 := sep_mono hTdMem' (by dsimp only [Frest] at hm43; fperm hm43 :
        (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m43)
      have h2 := sep_mono hEdMem' (by fperm h1 : (envData.mem (H0, ext0) envRaw ⋆ _) m43)
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem
      unfold v2IndTcOuterMem at h2
      fperm h2
    have hEnvLd : loadVal m43 i64 (st + 16#64) = some envRaw :=
      loadVal_cell64 (by
        have h := hmPre.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem at h; fperm h)
    have hNpBv : nparams = BitVec.ofNat 64 np := by
      apply BitVec.eq_of_toNat_eq
      rw [hnpEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNpLd : loadVal m43 i64 (st + 48#64) = some (BitVec.ofNat 64 np) := by
      rw [← hNpBv]
      exact loadVal_cell64 (by
        have h := hmPre.2.2.2.2.2.2.2.2.2.2.2
        unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at h; fperm h)
    refine ⟨hLpsNd, hPiSort, hEnvLd, hNpLd,
      stRaw, lparams, nparams, indType, indName, origTy, ctors,
      nctors, pfx, 0#64, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
      params0, ta, seen0, added0, idx0, min0, H', ext0, envData, td0, pfxNm, rest, F,
      hst192, hst2352, hst2480, hnpEq, hnpLe, hncEq, hncLe, hparL, htaL, hseenL, haddL, hidxL,
      hminL, by decide,
      liveLpsIn_mono hLe hLps0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe lparams hLpsR),
      zh_indType_realizes_le hLe hIndT0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe indType hIndTR),
      hIndNm', hIndNmR', hUpInd',
      liveExprIn_mono hLe hOrig0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe origTy hOrigR),
      zh_listRealizes_le (P := fun H => LkConstructor.Realizes H LkPersistMap.empty)
        hLe (fun _ _ => zh_ctor_realizes_le hLe) hCtors0,
      heapReach_mono_roots hRkeepSub (heapReach_mono_le_sub hLe ctors hCtorsR),
      hPfx, hmPre, hAl43, zh_envSlotsMatch_mono hEnv0 hWfH' hLe hSl42, hMt42⟩
  exact hConj hQ0 hSpec

private theorem zh_header_init_walk {Γc : Env} {lkenv : LkEnv}
    {tcCtx rt pool envRaw outErr st stRaw hooks mrdP fuelP lpsPtr np itPtr ctPtr nc : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap npNat : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {lps : List LkName} {lkIt : LkInductiveType}
    {indName origTy : BitVec 64} {F : Mem 64 → Prop} {mF_actual m16 : Mem 64}
    {Q : Post [i32]} {PRes : Prop}
    (hConj : v2ObsEnvConj Γc)
    (hInm : Γc.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIty : Γc.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hrtNe : rt ≠ 0#64) (hstNe : st ≠ 0#64) (hcap4952 : 4952 ≤ stCap)
    (hstFit : st.toNat + stCap < 2 ^ 64) (hstNone : ext0 st = none)
    (hnpEq : np.toNat = npNat) (hnpLe : np.toNat ≤ 16) (hLpsNd : lps.Nodup)
    (hncEq : nc.toNat = lkIt.ctors.length) (hncLe : lkIt.ctors.length ≤ 64)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hTc0 : sfSafeTcInv (H0, ext0) stRaw envRaw td0)
    (hAr0 : v2EnvRecArityOk (H0, ext0) ed0)
    (hNg0 : td0.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hLps0 : LiveLpsIn H0 lpsPtr lps) (hLpsR0 : HeapReach H0 (rcSupp R0) lpsPtr)
    (hIndT0 : LkInductiveType.Realizes H0 LkPersistMap.empty lkIt itPtr)
    (hIndTR0 : HeapReach H0 (rcSupp R0) itPtr)
    (hcInd : LkTwoZoneCtor H0 LkPersistMap.empty itPtr 0 [indName, origTy, ctPtr]
      [if lkIt.isImpredicative then 1 else 0, if lkIt.isK then 1 else 0,
       if lkIt.hasProjections then 1 else 0, if lkIt.hasEta then 1 else 0,
       if lkIt.hasLargeElim then 1 else 0])
    (hIndNm0 : LiveNameIn H0 indName lkIt.name)
    (hOrig0 : LiveExprIn H0 origTy lkIt.type)
    (hCtors0 : LkListRealizes H0 LkPersistMap.empty (LkConstructor.Realizes H0 LkPersistMap.empty)
      lkIt.ctors ctPtr)
    (hmFCall : (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mF_actual)
    (hSp0 : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual))
    (hAl16 : V2IndObsEnvTableAligned m16 ed0 lkenv)
    (hSl16 : v2ObsEnvSlotsMatch H0 ed0 lkenv) (hMt16 : v2ObsEnvMetaMatch ed0 lkenv)
    (hPiSort : v2ObsIsPiSort lkIt.type = true)
    (hm16 : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region st stCap ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m16)
    (hPipeExt : ∀ (m43 : Mem 64),
      v2All5ZeroHypSt0 lkenv rt pool envRaw st lps npNat lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hInit : v2AdInitFields Γc st tcCtx rt pool envRaw lpsPtr np itPtr ctPtr nc outErr Q m16) :
    v2AdInitFields Γc st tcCtx rt pool envRaw lpsPtr np itPtr ctPtr nc outErr
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m16 := by
  let ext1 := ext0.insert st stCap
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  have ⟨eNm, _, hInmCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 0) (by simp) (by simp)
  have ⟨eTy, _, hItyCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 1) (by simp) (by simp)
  have ⟨eCt, _, _, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by simp) (by simp)
  have hIndNmR0 : HeapReach H0 (rcSupp R0) indName := TwoZoneReach.step hIndTR0 eNm
  have hOrigR0 : HeapReach H0 (rcSupp R0) origTy := TwoZoneReach.step hIndTR0 eTy
  have hCtorsR0 : HeapReach H0 (rcSupp R0) ctPtr := TwoZoneReach.step hIndTR0 eCt
  have hKeep01 : ∀ q c, ext0 q = some c → ext1 q = some c := fun q c hq => by
    have hne : q ≠ st := fun he => by subst he; rw [hstNone] at hq; cases hq
    simp only [ext1, AllocMap.insert, hne, ↓reduceIte]; exact hq
  have hmRegSp : ((region st 4952 ⋆ region (st + 4952#64) (stCap - 4952)) ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
       td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual)) m16 := by
    have h0 : (region st stCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
        td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          Eq mF_actual)) m16 := by fperm hm16
    rw [region_split_at (a := 4952) (b := stCap) hcap4952 (by omega)] at h0; exact h0
  obtain ⟨rt0, pl0, ev0, ts0, hk0, lp0, np0, it0, in0, ot0, ct0, nc0, lv0, ic0, rl0, el0, rn0,
    nz0, im0, ik0, hp0, he0, hl0, ir0, te0, npi0, ni0, nii0, mm0, mc0, nm0, na0, tf0,
    par0, idx0, min0, add0, seen0, ta0, ti0, ui0, bu0, uv0, vv0, xs0, ra0,
    cs0, ch0, cm0, cf0, ce0, cp0,
    hparL, hidxL, hminL, haddL, hseenL, htaL, htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL, hmUnp⟩ :=
    v2_region4952_to_indSt (by fperm hmRegSp)
  obtain ⟨lh0, ln0, lpL0, hmLc0⟩ :=
    zh_region24_to_lctx (by fperm hmUnp : (region (st + 168#64) 24 ⋆ _) m16)
  have hParCells : ∀ (R : Mem 64 → Prop) (mx : Mem 64), (Eq mF_actual ⋆ R) mx →
      ∃ R', (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆ R') mx := fun R mx hmx => by
    obtain ⟨mA, mB, hu, hd, hmA, hmB⟩ := sep_iff.mp hmx; subst hmA
    have h1 : (cell64 tcCtx stRaw ⋆ cell64 (tcCtx + 8#64) hooks ⋆
        (cell64 (tcCtx + 16#64) mrdP ⋆ cell64 (tcCtx + 24#64) fuelP ⋆
         cell (t := i32) (tcCtx + 32#64) errP ⋆ cell (t := i32) (tcCtx + 36#64) padP ⋆
         (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) mF_actual := by
      unfold sfCtxMem at hmFCall; fperm hmFCall
    exact ⟨_, by have h2 := sep_iff.mpr ⟨mF_actual, mB, hu, hd, h1, hmB⟩; fperm h2⟩
  let RestArrs := array64 (st + 272#64) par0 ⋆ array64 (st + 400#64) idx0 ⋆
    array64 (st + 528#64) min0 ⋆ array64 (st + 1040#64) add0 ⋆
    array64 (st + 1584#64) seen0 ⋆ array64 (st + 2096#64) ta0 ⋆
    array64 (st + 2352#64) ti0 ⋆ array64 (st + 2480#64) ui0 ⋆
    array64 (st + 2608#64) bu0 ⋆ array64 (st + 3120#64) uv0 ⋆
    array64 (st + 3632#64) vv0 ⋆ array64 (st + 4144#64) xs0 ⋆
    array64 (st + 4400#64) ra0 ⋆ region (st + 4952#64) (stCap - 4952) ⋆
    LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
    td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
  have hmS0 : (cell64 st rt0 ⋆ cell64 (st + 8#64) pl0 ⋆ cell64 (st + 16#64) ev0 ⋆
      cell64 (st + 24#64) ts0 ⋆ cell64 (st + 32#64) hk0 ⋆ cell64 (st + 40#64) lp0 ⋆
      cell64 (st + 48#64) np0 ⋆ cell64 (st + 56#64) it0 ⋆ cell64 (st + 64#64) in0 ⋆
      cell64 (st + 72#64) ot0 ⋆ cell64 (st + 80#64) ct0 ⋆ cell64 (st + 88#64) nc0 ⋆
      cell64 (st + 96#64) lv0 ⋆ cell64 (st + 104#64) ic0 ⋆ cell64 (st + 112#64) rl0 ⋆
      cell64 (st + 120#64) el0 ⋆ cell64 (st + 128#64) rn0 ⋆
      cell (t := i32) (st + 136#64) nz0 ⋆ cell (t := i32) (st + 140#64) im0 ⋆
      cell (t := i32) (st + 144#64) ik0 ⋆ cell (t := i32) (st + 148#64) hp0 ⋆
      cell (t := i32) (st + 152#64) he0 ⋆ cell (t := i32) (st + 156#64) hl0 ⋆
      cell (t := i32) (st + 160#64) ir0 ⋆ cell (t := i32) (st + 164#64) te0 ⋆
      sfLocalCtxMem (st + 168#64) lh0 ln0 lpL0 ⋆ region (st + 192#64) 16 ⋆
      cell64 (st + 208#64) npi0 ⋆ cell64 (st + 216#64) ni0 ⋆ cell64 (st + 224#64) nii0 ⋆
      cell64 (st + 232#64) mm0 ⋆ cell64 (st + 240#64) mc0 ⋆ cell64 (st + 248#64) nm0 ⋆
      cell64 (st + 256#64) na0 ⋆ cell64 (st + 264#64) tf0 ⋆
      cell64 (st + 4912#64) cs0 ⋆ cell64 (st + 4920#64) ch0 ⋆
      cell64 (st + 4928#64) cm0 ⋆ cell64 (st + 4936#64) cf0 ⋆
      cell (t := i32) (st + 4944#64) ce0 ⋆ cell (t := i32) (st + 4948#64) cp0 ⋆ RestArrs) m16 := by
    dsimp only [RestArrs]; unfold v2IndStHdrMem sfCtxMem at hmLc0
    rw [BitVec.add_assoc st 4912#64 8#64, BitVec.add_assoc st 4912#64 16#64,
      BitVec.add_assoc st 4912#64 24#64, BitVec.add_assoc st 4912#64 32#64,
      BitVec.add_assoc st 4912#64 36#64,
      show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
      show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
      show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
      show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
      show (4912#64 : BitVec 64) + 36#64 = 4948#64 by decide] at hmLc0
    fperm hmLc0
  unfold v2AdInitFields at hInit ⊢
  refine v2Obs_wr64_step (by fperm hmS0) hInit fun m1 hm1 h1 => ?_
  refine v2Obs_wr64_step (by fperm hm1) h1 fun m2 hm2 h2 => ?_
  refine v2Obs_wr64_step (by fperm hm2) h2 fun m3 hm3 h3 => ?_
  obtain ⟨Rp1, hRp1⟩ := hParCells _ m3 (by dsimp only [RestArrs] at hm3; fperm hm3)
  refine v2Obs_rd64_step (by fperm hRp1) h3 fun h3a => ?_
  refine v2Obs_wr64_step (by fperm hm3) h3a fun m4 hm4 h4 => ?_
  obtain ⟨Rp2, hRp2⟩ := hParCells _ m4 (by dsimp only [RestArrs] at hm4; fperm hm4)
  refine v2Obs_rd64_step (by fperm hRp2) h4 fun h4a => ?_
  refine v2Obs_wr64_step (by fperm hm4) h4a fun m5 hm5 h5 => ?_
  refine v2Obs_wr64_step (by fperm hm5) h5 fun m6 hm6 h6 => ?_
  refine v2Obs_wr64_step (by fperm hm6) h6 fun m7 hm7 h7 => ?_
  refine v2Obs_wr64_step (by fperm hm7) h7 fun m8 hm8 h8 => ?_
  have hLh8 : LkLiveHeapInv rt H0 m8 :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [RestArrs] at hm8; fperm hm8) hInv0.1.2.2.2.2.2.1
  have hInmRun : v2Call1 Γc "lk_indtype_name" [i64] i64 (itPtr, ())
      (fun v mx => v = indName ∧ mx = m8) m8 :=
    v2Obs_call1_of_has hInm (hInmCell m8 hLh8 _ _ ⟨rfl, rfl⟩)
  refine v2Call1_mono (v2Obs_call1_conj hConj h8 hInmRun) fun inm m9 ⟨h9, hinm, hm9eq⟩ => ?_
  cases hinm; cases hm9eq
  refine v2Obs_wr64_step (by fperm hm8) h9 fun m10 hm10 h10 => ?_
  have hLh10 : LkLiveHeapInv rt H0 m10 :=
    lkTwoZoneExt_to_liveHeapInv (by dsimp only [RestArrs] at hm10; fperm hm10) hInv0.1.2.2.2.2.2.1
  have hItyRun : v2Call1 Γc "lk_indtype_type" [i64] i64 (itPtr, ())
      (fun v mx => v = origTy ∧ mx = m10) m10 :=
    v2Obs_call1_of_has hIty (hItyCell m10 hLh10 _ _ ⟨rfl, rfl⟩)
  refine v2Call1_mono (v2Obs_call1_conj hConj h10 hItyRun) fun oty m11 ⟨h11, hoty, hm11eq⟩ => ?_
  cases hoty; cases hm11eq
  refine v2Obs_wr64_step (by fperm hm10) h11 fun m12 hm12 h12 => ?_
  refine v2Obs_wr64_step (by fperm hm12) h12 fun m13 hm13 h13 => ?_
  refine v2Obs_wr64_step (by fperm hm13) h13 fun m14 hm14 h14 => ?_
  refine v2Obs_wr64_step (by fperm hm14) h14 fun m15 hm15 h15w => ?_
  refine v2Obs_wr64_step (by fperm hm15) h15w fun m16w hm16w h16w => ?_
  refine v2Obs_wr64_step (by fperm hm16w) h16w fun m17 hm17 h17 => ?_
  refine v2Obs_wr64_step (by fperm hm17) h17 fun m18 hm18 h18 => ?_
  refine v2Obs_wr64_step (by fperm hm18) h18 fun m19 hm19 h19 => ?_
  refine v2Obs_wr32_step (by fperm hm19) h19 fun m20 hm20 h20 => ?_
  refine v2Obs_wr32_step (by fperm hm20) h20 fun m21 hm21 h21 => ?_
  refine v2Obs_wr32_step (by fperm hm21) h21 fun m22 hm22 h22 => ?_
  refine v2Obs_wr32_step (by fperm hm22) h22 fun m23 hm23 h23 => ?_
  refine v2Obs_wr32_step (by fperm hm23) h23 fun m24 hm24 h24 => ?_
  refine v2Obs_wr32_step (by fperm hm24) h24 fun m25 hm25 h25 => ?_
  refine v2Obs_wr32_step (by fperm hm25) h25 fun m26 hm26 h26 => ?_
  refine v2Obs_wr32_step (by fperm hm26) h26 fun m27 hm27 h27 => ?_
  unfold v2AdInitTail at h27 ⊢
  refine v2Obs_wr64_step (by fperm hm27) h27 fun m28 hm28 h28 => ?_
  refine v2Obs_wr64_step (by fperm hm28) h28 fun m29 hm29 h29 => ?_
  refine v2Obs_wr64_step (by fperm hm29) h29 fun m30 hm30 h30 => ?_
  refine v2Obs_wr64_step (by fperm hm30) h30 fun m31 hm31 h31 => ?_
  refine v2Obs_wr64_step (by fperm hm31) h31 fun m32 hm32 h32 => ?_
  refine v2Obs_wr64_step (by fperm hm32) h32 fun m33 hm33 h33 => ?_
  refine v2Obs_wr64_step (by fperm hm33) h33 fun m34 hm34 h34 => ?_
  refine v2Obs_wr64_step (by fperm hm34) h34 fun m35 hm35 h35 => ?_
  obtain ⟨Rp3, hRp3⟩ := hParCells _ m35 (by dsimp only [RestArrs] at hm35; fperm hm35)
  refine v2Obs_rd64_step (by fperm hRp3) h35 fun h35a => ?_
  refine v2Obs_wr64_step (by fperm hm35) h35a fun m36 hm36 h36 => ?_
  refine v2Obs_wr64_step (by fperm hm36) h36 fun m37 hm37 h37 => ?_
  refine v2Obs_wr64_step (by fperm hm37) h37 fun m38 hm38 h38 => ?_
  refine v2Obs_wr64_step (by fperm hm38) h38 fun m39 hm39 h39 => ?_
  refine v2Obs_wr32_step (by fperm hm39) h39 fun m40 hm40 h40 => ?_
  refine v2Obs_wr32_step (by fperm hm40) h40 fun m41 hm41 h41 => ?_
  have hLctxRun : v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ())
      (fun m42 => (sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ _) m42) m41 :=
    v2Obs_call0_of_has hLctx ⟨lh0, ln0, lpL0, _, by fperm hm41, fun _ hm' => hm'⟩
  refine v2Call_mono (v2Obs_call0_conj hConj h41 hLctxRun) fun _ m42 ⟨h42, hm42⟩ => ?_
  have hst192 : st + 192#64 ≠ 0#64 := fun h0 => by
    have : (st + 192#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst2352 : st + 2352#64 ≠ 0#64 := fun h0 => by
    have : (st + 2352#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst2480 : st + 2480#64 ≠ 0#64 := fun h0 => by
    have : (st + 2480#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst4912 : st + 4912#64 ≠ 0#64 := fun h0 => by
    have : (st + 4912#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hst168 : st + 168#64 ≠ 0#64 := fun h0 => by
    have : (st + 168#64).toNat = 0 := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  have hEd01 : ∀ mx, ed0.mem (H0, ext0) envRaw mx → ed0.mem (H0, ext1) envRaw mx := fun mx h => by
    unfold LkDecodeEnvData.mem at h ⊢
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes] at h ⊢; exact h
    · rw [ite_eq_right hes] at h ⊢
      cases htok : ed0.tokEs with
      | none => simp only [htok] at h ⊢
      | some c => simp only [htok] at h ⊢; exact ⟨h.1, ⟨hKeep01 _ _ h.2.1.1, h.2.1.2⟩, h.2.2⟩
  have hTd01 : ∀ mx, td0.mem (H0, ext0) stRaw rt pool envRaw mx →
      td0.mem (H0, ext1) stRaw rt pool envRaw mx := fun _ h =>
    v2_tc_mem_mono_ext (fun q c _ hq => hKeep01 q c hq) h
  let FtailInner := cell64 (st + 24#64) stRaw ⋆ cell64 (st + 32#64) hooks ⋆
    region (st + 4952#64) (stCap - 4952) ⋆ Eq mF_actual
  let Ftail := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 0#64 0#64 idx0 min0 add0 seen0 FtailInner
  have hm42_full : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
      v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) m42 := by
    have h1 := sep_mono hTd01 (by dsimp only [RestArrs] at hm42; fperm hm42 :
      (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ _) m42)
    have h2 := sep_mono hEd01 (by fperm h1 : (ed0.mem (H0, ext0) envRaw ⋆ _) m42)
    have hScr : (v2ObsRecScratchMem st FtailInner ⋆
        (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
         td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
         cell64 st rt ⋆ cell64 (st + 16#64) envRaw ⋆ cell (t := i32) (st + 164#64) 0#32 ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆
         sfCtxMem (st + 4912#64) stRaw 0#64 64#64 128#64 0#32 0#32 ⋆
         cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆ cell64 (st + 40#64) lpsPtr ⋆
         cell64 (st + 72#64) origTy ⋆ cell64 (st + 96#64) 0#64 ⋆
         cell64 (st + 112#64) 0#64 ⋆ cell64 (st + 128#64) 0#64 ⋆
         cell (t := i32) (st + 136#64) 0#32 ⋆ cell64 (st + 208#64) 0#64 ⋆
         cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
         cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
         cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
         cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
         cell (t := i32) (st + 160#64) 0#32 ⋆
         cell64 (st + 224#64) 0#64 ⋆ cell64 (st + 232#64) 0#64 ⋆
         cell64 (st + 240#64) 0#64 ⋆ cell64 (st + 248#64) 0#64 ⋆
         cell64 (st + 256#64) 0#64 ⋆ cell64 (st + 264#64) 0#64 ⋆
         array64 (st + 400#64) idx0 ⋆ array64 (st + 528#64) min0 ⋆
         array64 (st + 1040#64) add0 ⋆ array64 (st + 1584#64) seen0)) m42 := by
      refine sep_mono (fun _ ha => ⟨ti0, ui0, bu0, uv0, vv0, xs0, ra0,
        htiL, huiL, hbuL, huvL, hvvL, hxsL, hraL, ha⟩) ?_
      dsimp only [FtailInner]; unfold sfCtxMem
      rw [BitVec.add_assoc st 4912#64 8#64, BitVec.add_assoc st 4912#64 16#64,
        BitVec.add_assoc st 4912#64 24#64, BitVec.add_assoc st 4912#64 32#64,
        BitVec.add_assoc st 4912#64 36#64,
        show (4912#64 : BitVec 64) + 8#64 = 4920#64 by decide,
        show (4912#64 : BitVec 64) + 16#64 = 4928#64 by decide,
        show (4912#64 : BitVec 64) + 24#64 = 4936#64 by decide,
        show (4912#64 : BitVec 64) + 32#64 = 4944#64 by decide,
        show (4912#64 : BitVec 64) + 36#64 = 4948#64 by decide]
      fperm h2
    unfold v2IndTcOuterMem v2CtExtraMem; dsimp only [Ftail]; unfold v2ObsStage36TailMem
    fperm hScr
  have hInv0Swap : v2HeapInv H0 (bagAdd ed0.bag (bagAdd td0.bag R0)) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv0
  have hm16_ext1 : ∃ F16, (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext1 ⋆
      ed0.mem (H0, ext1) envRaw ⋆ F16) m16 := by
    have h1 := sep_mono hEd01 (by fperm hm16 : (ed0.mem (H0, ext0) envRaw ⋆ _) m16)
    exact ⟨_, by fperm h1⟩
  obtain ⟨F16Al, hF16Al⟩ := hm16_ext1
  have hEnv1 : sfSafeEnvInv (H0, ext1) envRaw ed0 := hEnv0
  have hAl42 : V2IndObsEnvTableAligned m42 ed0 lkenv :=
    v2Obs_envTableAligned_of_subHeap hEnv1 (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩)
      hInv0Swap hInv0Swap hF16Al (by fperm hm42_full) hAl16
  have hSp1 : v2ExtFramedSplit ext1 0#64 stRaw envRaw ed0 td0
      (v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) := by
    intro q c hq
    by_cases hqs : q = st
    · subst hqs; refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
      have hmx' : ∃ R, (cell64 q rt ⋆ R) mx := ⟨_, by unfold v2IndTcOuterMem at hmx; fperm hmx⟩
      obtain ⟨_, hmx'⟩ := hmx'
      exact sep_mem_of_left hmx' (fun _ => zh_cell64_mem_base)
    · have hq0 : ext0 q = some c := by
        simp only [ext1, AllocMap.insert, hqs, ↓reduceIte] at hq; exact hq
      rcases hSp0 q c hq0 with h | h | h | h | h | hF
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => ?_))))
        have hmx1 : ∃ R, (v2ObsRecScratchMem st FtailInner ⋆ R) mx :=
          ⟨_, by unfold v2IndTcOuterMem v2CtExtraMem at hmx; dsimp only [Ftail] at hmx
                 unfold v2ObsStage36TailMem at hmx; fperm hmx⟩
        obtain ⟨_, hmx1⟩ := hmx1
        obtain ⟨mS, mR, huS, hdS, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmS⟩, hmR⟩ :=
          sep_iff.mp hmx1
        have hmx' : ∃ R, (Eq mF_actual ⋆ R) mx :=
          ⟨_, by have h2 := sep_iff.mpr ⟨mS, mR, huS, hdS, hmS, hmR⟩
                 dsimp only [FtailInner] at h2; fperm h2⟩
        obtain ⟨_, hmx'⟩ := hmx'
        exact sep_mem_of_left hmx' (fun _ h => hF _ h)
  have hFr1 : LkExtFramed ext1
      (td0.mem (H0, ext1) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext1) envRaw ⋆
       v2IndTcOuterMem st rt pool envRaw stRaw 1#64 0#64 0#32
        (cell64 (st + 8#64) pool ⋆ cell64 (st + 48#64) np ⋆ cell64 (st + 64#64) indName ⋆
         cell64 (st + 104#64) 0#64 ⋆ region (st + 192#64) 16 ⋆
         cell64 (st + 216#64) 0#64 ⋆ array64 (st + 272#64) par0 ⋆
         array64 (st + 2096#64) ta0 ⋆
         v2CtExtraMem st lpsPtr origTy 0#64 0#64 0#64 0#32 0#64
          (cell64 (st + 56#64) itPtr ⋆ cell64 (st + 80#64) ctPtr ⋆ cell64 (st + 88#64) nc ⋆
           cell64 (st + 120#64) 0#64 ⋆ cell (t := i32) (st + 140#64) 0#32 ⋆
           cell (t := i32) (st + 144#64) 0#32 ⋆ cell (t := i32) (st + 148#64) 0#32 ⋆
           cell (t := i32) (st + 152#64) 0#32 ⋆ cell (t := i32) (st + 156#64) 0#32 ⋆
           cell (t := i32) (st + 160#64) 0#32 ⋆ Ftail))) :=
    v2ExtFramed_of_split hSp1
  have hTc1 : sfSafeTcInv (H0, ext1) stRaw envRaw td0 := hTc0
  have hAr1 : v2EnvRecArityOk (H0, ext1) ed0 := hAr0
  have hNgenStep := v2Obs_call1_strengthen
    (P := fun r m43 => r ≠ 0#32 → v2All5ZeroHypSt0 lkenv rt pool envRaw st lps npNat lkIt m43)
    h42 (fun Q0 hq =>
    zh_ngen_init_refine hConj hNgen hLpsNd hPiSort hst192 hst2352 hst2480 hnpEq hnpLe hncEq hncLe
      hparL htaL hseenL haddL hidxL hminL hrtNe hst4912 hst168 hEnv1 hTc1 hAr1 hNg0
      hLps0 hLpsR0 hIndT0 hIndTR0 hIndNm0 hIndNmR0 hOrig0 hOrigR0 hCtors0 hCtorsR0
      hInv0 hSp1 hFr1 hm42_full hAl42 hSl16 hMt16 hq)
  refine v2Call1_mono hNgenStep fun ok m43 ⟨h43, hSt0Of⟩ => ?_
  refine v2Obs_if_mono h43
    (fun _ h => v2Call_mono h fun _ _ h' => v2Call_mono h' fun _ _ h'' =>
      v2Obs_retErr_nonzero h15 h'')
    (fun hne h => hPipeExt m43 (hSt0Of hne) h)

public section

/-- **Full 19-Step Compiled Header Walk (`0` `LkHeapMpzBoundWf`!)**:
walks ALL 19 header/init steps of `v2AdAddInductiveSpec` starting from `v2All5ZeroHypEntryInv` +
`v2All5ZeroHypIndDecl declV = true` (using `v2HeapInv_strictSub` on `lkHeapReachPart` at Step 7
`lk_v2_ind_check_dup_lparams`), delivering `declV = .inductDecl lps np [lkIt] false`, `lps.Nodup`,
and `v2All5ZeroHypSt0` at entry to `v2AdPipeline`! -/
theorem v2All5ZeroHyp_header_walk {Γc : Env} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hCal : V2IndObsHeaderCallees Γc)
    (hIndDom : v2All5ZeroHypIndDecl declV = true)
    (hEntry : v2All5ZeroHypEntryInv lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPipeExt : ∀ (st : BitVec 64) (lps : List LkName) (np : Nat) (lkIt : LkInductiveType)
        (m43 : Mem 64),
      declV = .inductDecl lps np [lkIt] false →
      lps.Nodup → v2All5ZeroHypSt0 lkenv rt pool envRaw st lps np lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr
        (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  obtain ⟨hMono, hConj, hScal, hDk, hUn, hNp, hTys, hLps, hGet, hDup, hCt, hLen,
    hInm, hIty, hMal, hLctx, hNgen⟩ := hCal
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    hrtNe, htcNe, henvNe, hstRawNe, hdeclNe, hEnv0, hTc0, hAr0, hNg0, hLh0,
    hDecl0, hDeclR0, hInv0, hSp0, hFr0, hm0, hAl0, hSl0, hMt0⟩ := hEntry
  have h13 : (13#32 : BitVec 32) ≠ 0#32 := by decide
  have h15 : (15#32 : BitVec 32) ≠ 0#32 := by decide
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  refine v2Obs_if_mono hPre (fun _ h => v2Obs_retErr_nonzero h13 h) (fun _ h0 => ?_)
  obtain ⟨mZ0, mF_actual, hu0, hd0, hmZ0, hmFCall⟩ := sep_iff.mp (by fperm hm0 :
    ((LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw) ⋆
     (sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F)) m)
  have hm0' : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
      td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual) m := by
    have h1 := sep_iff.mpr ⟨mZ0, mF_actual, hu0, hd0, hmZ0, rfl⟩; fperm h1
  have hSp0' : v2ExtFramedSplit ext0 0#64 stRaw envRaw ed0 td0 (Eq mF_actual) := fun q c hq => by
    rcases hSp0 q c hq with h | h | h | h | h | hF
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun mx hmx => hF mx (hmx ▸ hmFCall)))))
  have hScalD : v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ())
      (fun scD m1 => scD = (if isTaggedScalar decl then 1#32 else 0#32) ∧ m1 = m) m :=
    v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
  refine v2Call1_mono (v2Obs_call1_conj hConj h0 hScalD) fun scD m1 ⟨h1, hscD, hm1⟩ => ?_
  cases hm1
  refine v2Obs_if_mono h1 (fun _ h => v2Obs_retErr_nonzero h13 h) (fun hsc0 h1 => ?_)
  cases declV with
  | quotDecl | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
    simp [v2All5ZeroHypIndDecl, v2All5ZeroHypZeroParamInd, v2All5ZeroHypParam6Ind,
      v2All5ZeroHypIndDeclEq] at hIndDom
  | inductDecl lps np tys isUnsafe =>
    rcases hDecl0 with ⟨lpPtr, npPtr, tpPtr, hcD, hLps0, hNp0, hTys0⟩
    have ⟨eLp, _, hLpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 0) (by simp) (by simp)
    have ⟨_, _, hNpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 1) (by simp) (by simp)
    have ⟨eTp, _, hTpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 2) (by simp) (by simp)
    have hLpsR0 : HeapReach H0 (rcSupp R0) lpPtr := TwoZoneReach.step hDeclR0 eLp
    have hTpR0 : HeapReach H0 (rcSupp R0) tpPtr := TwoZoneReach.step hDeclR0 eTp
    obtain ⟨hdrD, _, htgD, _, _, hmhD⟩ := liveCtor_sep hLh0 hcD
    have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
        (fun dk m2 => dk = 6#32 ∧ m2 = m) m :=
      v2Obs_call1_of_has hDk (by
        dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
        exact ⟨hdrD, _, by fperm hmhD, BitVec.eq_of_toNat_eq (by simp [htgD]), rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h1 hDkRun) fun dk m2 ⟨h2, _, hm2⟩ => ?_
    cases hm2
    refine v2Obs_if_mono h2 (fun _ h => v2Obs_retErr_nonzero h13 h) fun _ h2 => ?_
    have htag6 : hdrD.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htgD)
    have hscU8 : ∃ Ru, (bytes (decl + 32#64) [if isUnsafe then 1 else 0] ⋆ Ru) m := by
      have h32 : BitVec.ofNat 64 (8 + [lpPtr, npPtr, tpPtr].length * 8) = 32#64 := rfl
      rw [h32] at hmhD; exact ⟨_, by fperm hmhD⟩
    obtain ⟨RuU8, hRuU8⟩ := hscU8
    have hUnRun : v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ())
        (fun iu m3 => iu = (if isUnsafe then 1#32 else 0#32) ∧ m3 = m) m :=
      v2Obs_call1_of_has hUn (by
        refine ⟨hcD.2.1, hdrD, _, by fperm hmhD, ?_⟩
        rw [ite_eq_left htag6]
        refine ⟨if isUnsafe then 1#8 else 0#8, RuU8, ?_, ?_, rfl⟩
        · cases isUnsafe <;> exact hRuU8
        · cases isUnsafe <;> decide)
    refine v2Call1_mono (v2Obs_call1_conj hConj h2 hUnRun) fun iu m3 ⟨h3, hiu, hm3⟩ => ?_
    cases hm3
    refine v2Obs_if_mono h3 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hiu0 h3 => ?_
    have hSafeFalse : isUnsafe = false := by
      cases isUnsafe; rfl; simp only [↓reduceIte] at hiu; exact False.elim (hiu0 (hiu ▸ by decide))
    subst hSafeFalse
    have hNpRun : v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ())
        (fun npb m4 => npb = npPtr ∧ m4 = m) m :=
      v2Obs_call1_of_has hNp (hNpCell m hLh0 _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h3 hNpRun) fun npb m4 ⟨h4, hnpb, hm4⟩ => ?_
    cases hnpb; cases hm4
    have hScNp : v2Call1 Γc "lk_is_scalar" [i64] i32 (npPtr, ())
        (fun scN m5 => scN = (if isTaggedScalar npPtr then 1#32 else 0#32) ∧ m5 = m) m :=
      v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj h4 hScNp) fun scN m5 ⟨h5, hscN, hm5⟩ => ?_
    cases hm5
    refine v2Obs_if_mono h5 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscNne h5 => ?_
    have hNpSc : isTaggedScalar npPtr = true := by
      cases hs : isTaggedScalar npPtr
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hscN; exact False.elim (hscNne hscN)
      · rfl
    have hNpShift : (npPtr >>> 1).toNat = np := by
      rcases hNp0 with (⟨hlt, rfl⟩ | ⟨_, e, _, _, _, _, _, he, _⟩) | ⟨_, _, hns, _⟩
      · unfold lkMaxSmallNat at hlt
        have h1 : lkBox (BitVec.ofNat 64 np) = BitVec.ofNat 64 (2 * np + 1) := by
          unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero =>
            simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
              show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
            simp [show (2 * np + 1) % 2 = 1 by omega]
          | succ j =>
            have hj1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
              simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
            simp only [BitVec.getLsbD_or, hj1, Bool.or_false, BitVec.getLsbD_shiftLeft,
              BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
              show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
              show j < 64 by omega, Nat.testBit_succ]
            simp [show (2 * np + 1) / 2 = np by omega]
        rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * np + 1 < 2 ^ 64)]
        omega
      · have hns := (hInv0.1.1 npPtr e he).2; rw [hns] at hNpSc; cases hNpSc
      · rw [hns] at hNpSc; cases hNpSc
    have hTysRun : v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ())
        (fun tysP m6 => tysP = tpPtr ∧ m6 = m) m :=
      v2Obs_call1_of_has hTys (hTpCell m hLh0 _ _ ⟨rfl, rfl⟩)
    refine v2Call1_mono (v2Obs_call1_conj hConj h5 hTysRun) fun tysP m6 ⟨h6, htysP, hm6⟩ => ?_
    cases htysP; cases hm6
    refine v2Obs_if_mono h6 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hnpUlt h6 => ?_
    have hnpLe : (npPtr >>> 1).toNat ≤ 16 := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hnpUlt; omega
    have hScTp : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpPtr, ())
        (fun scT m7 => scT = (if isTaggedScalar tpPtr then 1#32 else 0#32) ∧ m7 = m) m :=
      v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
    refine v2Call1_mono (v2Obs_call1_conj hConj h6 hScTp) fun scT m7 ⟨h7, hscT, hm7⟩ => ?_
    cases hm7
    refine v2Obs_if_mono h7 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscT0 h7 => ?_
    cases tys with
    | nil =>
      subst hTys0
      have h1sc : isTaggedScalar 1#64 = true := by decide
      simp only [h1sc, ↓reduceIte] at hscT; exact False.elim (hscT0 (hscT ▸ by decide))
    | cons lkIt restTys =>
      rcases hTys0 with ⟨itPtr, tpTail, hcTp, hIndT0, hRestTys⟩
      have ⟨eIt, _, _, hTpGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 0) (by simp) (by simp)
      have ⟨_, _, _, hTpGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 1) (by simp) (by simp)
      have hIndTR0 : HeapReach H0 (rcSupp R0) itPtr := TwoZoneReach.step hTpR0 eIt
      have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 1#32, ())
          (fun tl m8 => tl = tpTail ∧ m8 = m) m :=
        v2Obs_call1_of_has hGet (hTpGet1 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
      refine v2Call1_mono (v2Obs_call1_conj hConj h7 hTlRun) fun tl m8 ⟨h8, htl, hm8⟩ => ?_
      cases htl; cases hm8
      have hScTl : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpTail, ())
          (fun scTl m9 => scTl = (if isTaggedScalar tpTail then 1#32 else 0#32) ∧ m9 = m) m :=
        v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
      refine v2Call1_mono (v2Obs_call1_conj hConj h8 hScTl) fun scTl m9 ⟨h9, hscTl, hm9⟩ => ?_
      cases hm9
      refine v2Obs_if_mono h9 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hscTlNe h9 => ?_
      cases restTys with
      | cons _ _ =>
        rcases hRestTys with ⟨_, _, hcT2, _, _⟩
        simp only [hcT2.2.1, Bool.false_eq_true, ↓reduceIte] at hscTl
        exact False.elim (hscTlNe hscTl)
      | nil =>
        -- Step 7: `lk_v2_ind_check_dup_lparams` using `v2HeapInv_strictSub` (0 `MpzBoundWf`!)
        have hLpRun : v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ())
            (fun lpsP m10 => lpsP = lpPtr ∧ m10 = m) m :=
          v2Obs_call1_of_has hLps (hLpCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h9 hLpRun) fun lpsP m10 ⟨h10, hlpsP, hm10⟩ => ?_
        cases hlpsP; cases hm10
        let Rtot0 := bagAdd td0.bag (bagAdd ed0.bag R0)
        let H_sub := lkHeapReachPart H0 (rcSupp Rtot0)
        have hSub := v2HeapInv_strictSub hInv0
        have hLhSub : LkLiveHeapInv rt H_sub m := lkLiveHeapInv_of_sub hLh0 hSub.1
        have hPairSub : LkNatPairCompat (LiveNatIn H_sub) m :=
          lkNatPairCompat_of_liveHeapInv_sub hLh0 hSub.1 hSub.2.1
        have hLePart : LkHeapLeOn (HeapReach H0 (rcSupp Rtot0)) H0 H_sub := fun p o hp hH0 =>
          ⟨o, hSub.2.2.2 p o hp hH0, rfl, rfl, rfl, rfl⟩
        have hLpsRTot : HeapReach H0 (rcSupp Rtot0) lpPtr :=
          heapReach_mono_roots (fun q hq => by dsimp only [Rtot0, rcSupp, bagAdd] at hq ⊢; omega)
            hLpsR0
        have hLpsSub : LiveLpsIn H_sub lpPtr lps :=
          liveLpsIn_mono_on hLePart (heapClosed_reach H0 _) hLpsRTot hLps0
        have hDupRef := v2Obs_call1_strengthen
          (P := fun r m11 => m11 = m ∧ (r = 0#32 → lps.Nodup)) h10 (fun Q0 hq =>
          v2Obs_check_dup_lparams_refine hConj hMono hDup hLhSub hPairSub hLpsSub hq)
        refine v2Call1_mono hDupRef fun drc m11 ⟨h11, hm11, hDupOk⟩ => ?_
        cases hm11
        refine v2Obs_if_mono h11 (fun hdrc h => v2Obs_retErr_nonzero hdrc h) fun hdrc0 h11 => ?_
        have hLpsNd : lps.Nodup := hDupOk (Classical.not_not.mp hdrc0)
        have hPreDom := v2All5ZeroHyp_indDecl_pre hIndDom
        have hCtLt : lkIt.ctors.length < 2 ^ 64 := by omega
        have hItRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 0#32, ())
            (fun it m12 => it = itPtr ∧ m12 = m) m :=
          v2Obs_call1_of_has hGet (hTpGet0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h11 hItRun) fun it m12 ⟨h12, hit, hm12⟩ => ?_
        cases hit; cases hm12
        have hIndT_copy := hIndT0
        rcases hIndT0 with ⟨indName, origTy, ctPtr, hcInd, hIndNm0, hOrig0, hCtors0⟩
        have ⟨_, _, hCtCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2) (by simp) (by simp)
        have hCtRun : v2Call1 Γc "lk_indtype_ctors" [i64] i64 (itPtr, ())
            (fun ct m13 => ct = ctPtr ∧ m13 = m) m :=
          v2Obs_call1_of_has hCt (hCtCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h12 hCtRun) fun ct m13 ⟨h13c, hct, hm13⟩ => ?_
        cases hct; cases hm13
        have hLenRun : v2Call1 Γc "lk_list_len" [i64] i64 (ctPtr, ())
            (fun nc m14 => nc = BitVec.ofNat 64 lkIt.ctors.length ∧ m14 = m) m :=
          v2Obs_call1_of_has hLen
            ⟨LkConstructor, fun _ _ => True, lkIt.ctors, hCtLt,
             zh_listRealizes_to_memAt hLh0 hCtors0, rfl, rfl⟩
        refine v2Call1_mono (v2Obs_call1_conj hConj h13c hLenRun) fun nc m14 ⟨h14, hnc, hm14⟩ => ?_
        cases hnc; cases hm14
        refine v2Obs_if_mono h14 (fun _ h => v2Obs_retErr_nonzero h13 h) fun hncUlt h14 => ?_
        have hncLe : lkIt.ctors.length ≤ 64 := hPreDom.2.2.1
        have hncEq : (BitVec.ofNat 64 lkIt.ctors.length).toNat = lkIt.ctors.length := by
          simp [Nat.mod_eq_of_lt hCtLt]
        have hmCtx : ∃ RCtx, (cell64 tcCtx stRaw ⋆ RCtx) m := by
          unfold sfCtxMem at hmFCall
          have h := sep_iff.mpr ⟨mZ0, mF_actual, hu0, hd0, hmZ0, hmFCall⟩
          exact ⟨_, by fperm h⟩
        obtain ⟨_, hmCtx⟩ := hmCtx
        refine v2Obs_rd64_step hmCtx h14 fun h15' => ?_
        refine v2Obs_if_mono h15' (fun _ h => v2Obs_retErr_nonzero h13 h) fun _ h15' => ?_
        let FM := td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆ Eq mF_actual
        have hm0M : (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆ FM) m := by
          dsimp only [FM]; fperm hm0'
        have hMalRun : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 4952#64, ())
            (fun st m16 => (st = 0#64 ∧ (LkTwoZoneExtInv rt H0 LkPersistMap.empty ext0 ⋆
                td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
                Eq mF_actual) m16) ∨
              (∃ stCap, st ≠ 0#64 ∧ 4952 ≤ stCap ∧ st.toNat + stCap < 2 ^ 64 ∧ ext0 st = none ∧
                (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆ region st stCap ⋆
                 td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
                 Eq mF_actual) m16)) m :=
          v2Obs_call1_of_has hMal (lkTwoZoneExt_malloc_buf hm0M fun p mx hres => by
            rcases hres with ⟨h0p, h0m⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, hnone, _, hmx⟩
            · exact Or.inl ⟨h0p, by dsimp only [FM] at h0m; fperm h0m⟩
            · exact Or.inr ⟨cap, hne, hsz, hfit, hnone, by dsimp only [FM] at hmx; fperm hmx⟩)
        refine v2Call1_mono (v2Obs_call1_conj hConj h15' hMalRun) fun st m16 ⟨h16, hmal⟩ => ?_
        refine v2Obs_if_mono h16 (fun _ h => v2Obs_retErr_nonzero h15 h) fun hstNe h16 => ?_
        rcases hmal with ⟨h0, _⟩ | ⟨stCap, _, hcap4952, hstFit, hstNone, hm16⟩
        · exact False.elim (hstNe h0)
        · have hInv0Swap : v2HeapInv H0 (bagAdd ed0.bag (bagAdd td0.bag R0)) :=
            v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv0
          have hEdIns : ∀ mx, ed0.mem (H0, ext0) envRaw mx →
              ed0.mem (H0, ext0.insert st stCap) envRaw mx := fun mx h => by
            unfold LkDecodeEnvData.mem at h ⊢
            by_cases hes : ed0.es = 0#64
            · rw [ite_eq_left hes] at h ⊢; exact h
            · rw [ite_eq_right hes] at h ⊢
              cases htok : ed0.tokEs with
              | none => simp only [htok] at h ⊢
              | some c =>
                simp only [htok] at h ⊢
                have hne : ed0.es ≠ st := fun he => by
                  have hr : ext0 ed0.es = some c := h.2.1.1
                  rw [he, hstNone] at hr; cases hr
                exact ⟨h.1, ⟨by simp only [AllocMap.insert, hne, ↓reduceIte]; exact h.2.1.1,
                  h.2.1.2⟩, h.2.2⟩
          have hm16Al : ∃ F16, (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
              ed0.mem (H0, ext0.insert st stCap) envRaw ⋆ F16) m16 := by
            have h1 := sep_mono hEdIns (by fperm hm16 : (ed0.mem (H0, ext0) envRaw ⋆ _) m16)
            exact ⟨_, by fperm h1⟩
          obtain ⟨_, hm16Al⟩ := hm16Al
          have hAl16 : V2IndObsEnvTableAligned m16 ed0 lkenv :=
            v2Obs_envTableAligned_of_subHeap hEnv0 (fun _ o _ ho => ⟨o, ho, rfl, rfl, rfl, rfl⟩)
              hInv0Swap hInv0Swap (by fperm hm0) hm16Al hAl0
          exact zh_header_init_walk hConj hInm hIty hLctx hNgen
            hrtNe hstNe hcap4952 hstFit hstNone hNpShift hnpLe hLpsNd hncEq hncLe
            hEnv0 hTc0 hAr0 hNg0 hInv0 hLps0 hLpsR0 hIndT_copy hIndTR0 hcInd hIndNm0 hOrig0 hCtors0
            hmFCall hSp0' hAl16 hSl0 hMt0 hPreDom.2.2.2.1 hm16
            (fun m43 hSt0 hp => hPipeExt st lps np lkIt m43 rfl hLpsNd hSt0 hp) h16

end

#assert_std3 v2All5ZeroHypEntryInv
#assert_std3 v2All5ZeroHypSt0
#assert_std3 v2All5ZeroHyp_align_to_entryInv
#assert_std3 v2All5ZeroHyp_header_walk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2All5ZeroHypIndHdr
