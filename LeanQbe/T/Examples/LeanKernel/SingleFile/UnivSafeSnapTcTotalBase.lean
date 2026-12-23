/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTcAd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermClose
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Safe-Snap Structural Bridges (`#65` ↔ `#80`) & `TcMemSafeLower` Wiring
(`SingleFile/UnivSafeSnapTcTotalBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) structural &
spatial bridges connecting `#65 StepSafe` (`lkDecodeModel.inv`, `sfSafeEnvInv`, `sfSafeTcInv`) to
`#80 TcTotalTerm` (`SfTcMemSafeInvAtMem`, `sfMsInvOps_compiled`, `AlgExt1..3b`, `TcMemSafeLower`):

1. **Cache & Env Bridges (`#65` → `#80`):**
   - `lkDecodeTcCacheBufs`, `lkDecodeMapToSfMap`, `lkDecodePsetToSfPset`, `lkDecodeTcToSfCaches`,
   - `sfSafeExprMapInv_to_sfMapState`, `sfSafeExprPsetInv_to_sfPsetState`,
   - `sfSafeTcInv_to_sfTcCaches`, `sfSafeEnvInv_to_lkEnvLiveMemVerCov`.
2. **Direct `#65` → `#80` `SfTcMemSafeInvAtMem` Entry (`sfDecodeInv_to_sfTcMemSafeInvAtMem`):**
   - Lifts `lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv` + `sfTcMem` (`hooks = 0#64`)
     directly into `#80`'s `SfTcMemSafeInvAtMem cfg Ψ`.
3. **Explicit Lower-Layer Residual (`SfTcTotalTermLowerRem` &
   `tcMemSafeLower_of_compiled_and_rem`):**
   - Wires `#80`'s compiled zero-mock Part 1/4 (`sfMsInvOps_compiled`, 42/42 fields!) +
     `sfMs_has_algExt` (`AlgExt1..3b`) and exposes ONLY Parts 2–4 cleanly
     (ZERO mocks, ZERO `→ False`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsCoreAlgExprMap Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpFullCic
open Kernel Wp FullWpCanon FullWpL1Check FullWpL2Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTc
open UnivTcCicRuntimeWpBase (LkExprEmptyMData)
open UnivTcCicEnvWpInv UnivTcCicUnifiedWpBase
open UnivTcWhnfDeepWpBase
  hiding LiveFootprint liveExprIn_liveObjAtH
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf lkEnvLiveMemCov allocMapUnion)
open UnivTcTotalTermBase UnivTcTotalTermEnv UnivTcTotalTermInvOps UnivTcTotalTermClose
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeSnapTcTotalBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Bag / RC / Heap / Slot Helpers -/

private theorem cell64_unique_ss {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem countPtr_eq_list_count_ss (p : BitVec 64) (cs : List (BitVec 64)) :
    countPtr p cs = cs.count p := by
  induction cs with
  | nil => rfl
  | cons c tl ih =>
    simp only [countPtr, List.count_cons, ih]
    by_cases h : c = p
    · subst h; simp [Nat.add_comm]
    · simp [h, beq_eq_false_iff_ne.mpr h]

private theorem internalRefsAux_eq_lkInDeg_ss (H : LkHeapMap) (p : BitVec 64)
    (addrs : List (BitVec 64)) :
    internalRefsAux H p addrs = lkInDeg H addrs p := by
  induction addrs with
  | nil => rfl
  | cons q qs ih =>
    simp only [internalRefsAux, lkInDeg, ih]
    cases H q with
    | none => rfl
    | some o => dsimp only; rw [countPtr_eq_list_count_ss]

private theorem lkMapSlots_to_entriesMem (base : BitVec 64) (ss : List LkExprMapSlot) :
    lkExprMapSlotsMem base ss =
      lkExprMapEntriesMem base (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkExprMapSlotsMem, lkExprMapEntriesMem, ih (base + 24#64)]; rfl

private theorem lkMapSlots_countUsed_eq (ss : List LkExprMapSlot) :
    lkExprMapCountUsed (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩) = sfExprMapCountUsed ss := by
  induction ss with
  | nil => rfl
  | cons s tl ih => simp only [List.map_cons, lkExprMapCountUsed, sfExprMapCountUsed, ih]

private theorem lkMapSlots_rc_eq_bag (ss : List LkExprMapSlot)
    (h01 : ∀ s ∈ ss, s.st = 0#32 ∨ s.st = 1#32) :
    sfMapSlotRc (ss.map fun s => ⟨s.key, s.val, s.kh, s.st⟩) = bagOfExprMapSlots ss := by
  funext p
  induction ss with
  | nil => rfl
  | cons s tl ih =>
    have hs := h01 s List.mem_cons_self
    have htl := ih (fun x hx => h01 x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, sfMapSlotRc, bagOfExprMapSlots]
    rcases hs with h0 | h1
    · rw [h0, ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) ≠ 0#32)),
        ite_eq_right (by decide : ¬ ((0#32 : BitVec 32) = 1#32)), Nat.zero_add, htl]
    · rw [h1, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_left rfl, htl]
      simp only [bagAdd, bagSingle, rcUnit]
      by_cases hk : s.key = p <;> by_cases hv : s.val = p <;> simp [hk, hv, eq_comm] <;> omega

private theorem lkPsetSlots_to_entriesMem (base : BitVec 64) (ss : List LkExprPsetSlot) :
    lkExprPsetSlotsMem base ss =
      lkExprPsetEntriesMem base (ss.map fun s => ⟨s.a, s.b, s.ha, s.hb, s.st⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkExprPsetSlotsMem, lkExprPsetEntriesMem, ih (base + 32#64)]; rfl

private theorem lkPsetSlots_countUsed_eq (ss : List LkExprPsetSlot) :
    lkExprPsetCountUsed (ss.map fun s => ⟨s.a, s.b, s.ha, s.hb, s.st⟩) =
      sfExprPsetCountUsed ss := by
  induction ss with
  | nil => rfl
  | cons s tl ih => simp only [List.map_cons, lkExprPsetCountUsed, sfExprPsetCountUsed, ih]

private theorem lkPsetSlots_rc_eq_bag (ss : List LkExprPsetSlot) :
    sfPsetSlotRc (ss.map fun s => ⟨s.a, s.b, s.ha, s.hb, s.st⟩) = bagOfExprPsetSlots ss := by
  funext p
  induction ss with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, sfPsetSlotRc, bagOfExprPsetSlots]
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1, ite_eq_left h1, ih]
      simp only [bagAdd, bagSingle, rcUnit]
      by_cases ha : s.a = p <;> by_cases hb : s.b = p <;> simp [ha, hb, eq_comm] <;> omega
    · rw [ite_eq_right h1, ite_eq_right h1, Nat.zero_add, ih]

private theorem bagOfExprPsetSlots_pos_ss {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hm : s ∈ ss) (hu : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprPsetSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · have ⟨ha, hb⟩ := ih htl
      by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right ha), bagAdd_pos_right (bagAdd_pos_right hb)⟩
      · rw [ite_eq_right hx]; exact ⟨ha, hb⟩

private theorem lkEnvSlots_eq_entriesMem_ss (base : BitVec 64) (ss : List LkEnvSlot) :
    lkEnvSlots base ss =
      lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
  induction ss generalizing base with
  | nil => rfl
  | cons s tl ih =>
    simp only [List.map_cons, lkEnvSlots, lkEnvEntriesMem, LkEnvSlot.atPtr, LkEnvEntryVal.atPtr,
      ih (base + 32#64)]

private theorem bagOfEnvSlots_pos_ss {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos _),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem lkDecodeRawLive_of_map_ss {d : LkDecodeExprMapData} {st : DecodeSt}
    {mp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st mp m) :
    ∃ allocSz, d.tokEs = some allocSz ∧ st.2 d.es = some allocSz := by
  unfold LkDecodeExprMapData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz => rw [htok] at hm; exact ⟨allocSz, rfl, hm.2.2.1.1⟩

private theorem lkDecodeRawLive_of_pset_ss {d : LkDecodeExprPsetData} {st : DecodeSt}
    {sp : BitVec 64} {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st sp m) :
    ∃ allocSz, d.tokEs = some allocSz ∧ st.2 d.es = some allocSz := by
  unfold LkDecodeExprPsetData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz => rw [htok] at hm; exact ⟨allocSz, rfl, hm.2.2.1.1⟩

private theorem lkPersistMem_empty_ss : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext; constructor
  · rintro ⟨ps, _, hdom, _, hmem⟩
    cases ps with
    | nil => exact hmem
    | cons x xs =>
      obtain ⟨_, ho⟩ := (hdom x).mpr List.mem_cons_self
      simp [LkPersistMap.empty] at ho
  · intro he
    refine ⟨[], List.nodup_nil, fun _ => ⟨fun ⟨_, ho⟩ => by simp [LkPersistMap.empty] at ho,
      fun h => by cases h⟩, fun _ _ ho => by simp [LkPersistMap.empty] at ho, he⟩

private theorem lkDecodeZone_to_twoZoneExt_ss {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {m : Mem 64} (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hm : w.mem m) :
    LkTwoZoneExtInv rt H LkPersistMap.empty raw m := by
  refine ⟨fun _ => Or.inr rfl, ?_⟩
  rw [lkPersistMem_empty_ss, sep_emp]
  refine ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes,
    w.nd, w.qnd, w.disjHQ, w.domH, w.domQ, w.delLen, w.delLe, Nat.zero_le _, w.liveObjs,
    w.cap0, w.capPos, w.rawInLive,
    fun p o ho =>
      let hw := w.objWf p o ho
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩,
    fun p => by
      rw [w.liveDom p]; constructor
      · rintro (h | h | h | h | ⟨_, hpop⟩ | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · simp [AllocMap.empty] at hpop
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    hm⟩

private theorem allocMapUnion_empty_right_ss (a : AllocMap) :
    allocMapUnion a AllocMap.empty = a := by
  funext p; unfold allocMapUnion AllocMap.empty; cases a p <;> rfl

public section

/-! ## 1. Exact Decode ↔ `SfTcMemSafe` Bridges (`#65` → `#80`) -/

/-- Cache backing-buffer `AllocMap` for a `LkDecodeTcStateData` (`7` tables: `c0..c4, s0..s1`). -/
@[expose] def lkDecodeTcCacheBufs (td : LkDecodeTcStateData) : AllocMap :=
  let ins (m : AllocMap) (es : BitVec 64) (tok : Option Nat) : AllocMap :=
    if es = 0#64 then m else match tok with | some c => AllocMap.insert m es c | none => m
  ins (ins (ins (ins (ins (ins (ins AllocMap.empty
    td.c0.es td.c0.tokEs)
    td.c1.es td.c1.tokEs)
    td.c2.es td.c2.tokEs)
    td.c3.es td.c3.tokEs)
    td.c4.es td.c4.tokEs)
    td.s0.es td.s0.tokEs)
    td.s1.es td.s1.tokEs

/-- Convert a `#65` `LkDecodeExprMapData` into a `#80` `SfMapState`. -/
@[expose] def lkDecodeMapToSfMap (d : LkDecodeExprMapData) : SfMapState :=
  { entries := d.es
    cap := d.cap
    len := d.len
    es := d.slots.map fun s => ⟨s.key, s.val, s.kh, s.st⟩
    allocCap := d.tokEs.getD 0 }

/-- Convert a `#65` `LkDecodeExprPsetData` into a `#80` `SfPsetState`. -/
@[expose] def lkDecodePsetToSfPset (d : LkDecodeExprPsetData) : SfPsetState :=
  { entries := d.es
    cap := d.cap
    len := d.len
    es := d.slots.map fun s => ⟨s.a, s.b, s.ha, s.hb, s.st⟩
    allocCap := d.tokEs.getD 0 }

/-- Convert all `7` `#65` cache descriptors of `td : LkDecodeTcStateData` into `#80` `SfTcCaches`.
-/
@[expose] def lkDecodeTcToSfCaches (td : LkDecodeTcStateData) : SfTcCaches :=
  { mInfer := lkDecodeMapToSfMap td.c0
    mInferOnly := lkDecodeMapToSfMap td.c1
    mWhnf := lkDecodeMapToSfMap td.c2
    mWhnfCore := lkDecodeMapToSfMap td.c3
    mUnfold := lkDecodeMapToSfMap td.c4
    pDefEq := lkDecodePsetToSfPset td.s0
    pFail := lkDecodePsetToSfPset td.s1 }

/-- Exact lift of `sfSafeExprMapInv` (`#65`) to `SfMapState.Wf` + `SfMapState01` +
`SfMapSemOk (SfMemSafePairOk st.1)` + spatial `SfMapState.mem` + exact RC equality (`#80`). -/
theorem sfSafeExprMapInv_to_sfMapState {st : DecodeSt} {mp : BitVec 64} {d : LkDecodeExprMapData}
    {m : Mem 64} (hInv : sfSafeExprMapInv st d) (hm : d.mem st mp m) :
    let ms := lkDecodeMapToSfMap d
    ms.Wf ∧ SfMapState01 ms.es ∧ SfMapSemOk (SfMemSafePairOk st.1) ms.es ∧
    ms.mem mp m ∧ sfMapSlotRc ms.es = d.bag := by
  dsimp only
  rcases hInv with ⟨h0, h1⟩
  unfold LkDecodeExprMapData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    obtain ⟨hcap, hlen, hsl, _⟩ := h0 hes
    have hmsE : (lkDecodeMapToSfMap d).entries = 0#64 := hes
    have hmsC : (lkDecodeMapToSfMap d).cap = 0#64 := hcap
    have hmsL : (lkDecodeMapToSfMap d).len = 0#64 := hlen
    have hmsS : (lkDecodeMapToSfMap d).es = [] := by simp [lkDecodeMapToSfMap, hsl]
    refine ⟨⟨by rw [hmsL, hmsC]; exact Nat.le_refl _, ⟨fun _ => hmsC, fun _ => hmsE⟩,
      fun _ => hmsS, fun h => absurd hmsE h⟩, fun e he => by simp [lkDecodeMapToSfMap, hsl] at he,
      fun e he => by simp [lkDecodeMapToSfMap, hsl] at he, ?_, ?_⟩
    · unfold SfMapState.mem lkExprMapBufFoot lkExprMapHdrMem
      rw [ite_eq_left hmsE, sep_emp, hmsE, hmsC, hmsL]
      unfold lkExprMapMem at hm; rw [hcap, hlen] at hm; exact hm.2.2
    · rw [hmsS]; simp [LkDecodeExprMapData.bag, hsl, bagOfExprMapSlots, sfMapSlotRc]
      funext p; rfl
  · rw [ite_eq_right hes] at hm
    obtain ⟨hcapPos, _, hcapLt, hleAc, hfitAc, htok, hslen, hlenLe, hcntLe, h01, hlive⟩ := h1 hes
    rw [htok] at hm
    rcases hm with ⟨_, _, _, hsp⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hac : (lkDecodeMapToSfMap d).allocCap = allocCap (d.cap.toNat * 24) := by
      simp [lkDecodeMapToSfMap, htok]
    have hposAc : 0 < allocCap (d.cap.toNat * 24) := by omega
    refine ⟨⟨hlenLe, ⟨fun h => absurd h hes, fun h => absurd h hcapNe⟩,
      fun h => absurd h hes, fun _ => ⟨by simp [lkDecodeMapToSfMap, hslen], hcapLt,
        by dsimp only [lkDecodeMapToSfMap]; rw [lkMapSlots_countUsed_eq]; exact hcntLe,
        by rw [hac]; exact hleAc, by rw [hac]; exact hfitAc, by rw [hac]; exact hposAc⟩⟩,
      fun e he => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; exact h01 s hs,
      fun e he hne => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
        have hs1 : s.st = 1#32 := (h01 s hs).resolve_left hne
        obtain ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hlive s hs hs1
        exact ⟨ek, ev, hek, hev⟩,
      ?_, ?_⟩
    · unfold SfMapState.mem lkExprMapBufFoot lkExprMapHdrMem
      simp only [lkDecodeMapToSfMap, hes, ↓reduceIte, htok, Option.getD]
      rw [← lkMapSlots_to_entriesMem]
      unfold lkExprMapMem lkDecodeModel lkDecodeRawSlack at hsp; fperm hsp
    · exact lkMapSlots_rc_eq_bag d.slots h01

/-- Exact lift of `sfSafeExprPsetInv` (`#65`) to `SfPsetState.Wf` + `SfPsetState01` +
`SfPsetSemOk (SfMemSafePairOk st.1)` + `HeapReach` pin coverage + spatial `SfPsetState.mem`. -/
theorem sfSafeExprPsetInv_to_sfPsetState {st : DecodeSt} {sp : BitVec 64} {d : LkDecodeExprPsetData}
    {m : Mem 64} (hInv : sfSafeExprPsetInv st d) (hm : d.mem st sp m) :
    let ps := lkDecodePsetToSfPset d
    ps.Wf ∧ SfPsetState01 ps.es ∧ SfPsetSemOk (SfMemSafePairOk st.1) ps.es ∧
    (∀ e ∈ ps.es, e.state ≠ 0#64 →
      HeapReach st.1 (rcSupp d.bag) e.a ∧ HeapReach st.1 (rcSupp d.bag) e.b) ∧
    ps.mem sp m := by
  dsimp only
  rcases hInv with ⟨h0, h1⟩
  unfold LkDecodeExprPsetData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    obtain ⟨hcap, hlen, hsl, _⟩ := h0 hes
    have hpsE : (lkDecodePsetToSfPset d).entries = 0#64 := hes
    have hpsC : (lkDecodePsetToSfPset d).cap = 0#64 := hcap
    have hpsL : (lkDecodePsetToSfPset d).len = 0#64 := hlen
    have hpsS : (lkDecodePsetToSfPset d).es = [] := by simp [lkDecodePsetToSfPset, hsl]
    refine ⟨⟨by rw [hpsL, hpsC]; exact Nat.le_refl _, ⟨fun _ => hpsC, fun _ => hpsE⟩,
      fun _ => hpsS, fun h => absurd hpsE h⟩, fun e he => by simp [lkDecodePsetToSfPset, hsl] at he,
      fun e he => by simp [lkDecodePsetToSfPset, hsl] at he,
      fun e he => by simp [lkDecodePsetToSfPset, hsl] at he, ?_⟩
    unfold SfPsetState.mem lkExprPsetBufFoot lkExprPsetHdrMem
    rw [ite_eq_left hpsE, sep_emp, hpsE, hpsC, hpsL]
    unfold lkExprPsetMem at hm; rw [hcap, hlen] at hm; exact hm.2.2
  · rw [ite_eq_right hes] at hm
    obtain ⟨hcapPos, _, hcapLt, hleAc, hfitAc, htok, hslen, hlenLe, hcntLe, h01, hlive⟩ := h1 hes
    rw [htok] at hm
    rcases hm with ⟨_, _, _, hsp⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hac : (lkDecodePsetToSfPset d).allocCap = allocCap (d.cap.toNat * 32) := by
      simp [lkDecodePsetToSfPset, htok]
    have hposAc : 0 < allocCap (d.cap.toNat * 32) := by omega
    refine ⟨⟨hlenLe, ⟨fun h => absurd h hes, fun h => absurd h hcapNe⟩,
      fun h => absurd h hes, fun _ => ⟨by simp [lkDecodePsetToSfPset, hslen], hcapLt,
        by dsimp only [lkDecodePsetToSfPset]; rw [lkPsetSlots_countUsed_eq]; exact hcntLe,
        by rw [hac]; exact hleAc, by rw [hac]; exact hfitAc, by rw [hac]; exact hposAc⟩⟩,
      fun e he => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he; exact h01 s hs,
      fun e he hne => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
        have hs1 : s.st = 1#64 := (h01 s hs).resolve_left hne
        obtain ⟨⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hlive s hs hs1
        exact ⟨ea, eb, hea, heb⟩,
      fun e he hne => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
        have hs1 : s.st = 1#64 := (h01 s hs).resolve_left hne
        have ⟨ha, hb⟩ := bagOfExprPsetSlots_pos_ss hs hs1
        exact ⟨TwoZoneReach.root ha, TwoZoneReach.root hb⟩,
      ?_⟩
    unfold SfPsetState.mem lkExprPsetBufFoot lkExprPsetHdrMem
    simp only [lkDecodePsetToSfPset, hes, ↓reduceIte, htok, Option.getD]
    rw [← lkPsetSlots_to_entriesMem]
    unfold lkExprPsetMem lkDecodeModel lkDecodeRawSlack at hsp; fperm hsp

/-- Exact lift of all `7` caches in `sfSafeTcInv` (`#65`) into `#80`'s `SfMemSafeCachesWf` +
exact `SfTcCaches.mem` + exact `sfTcCachesMapRc` + `bufLive` agreement with `lkDecodeTcCacheBufs`.
-/
theorem sfSafeTcInv_to_sfTcCaches {st : DecodeSt} {stRaw rt pool envRaw : BitVec 64}
    {td : LkDecodeTcStateData} {m : Mem 64}
    (hTc : sfSafeTcInv st stRaw envRaw td) (hm : td.mem st stRaw rt pool envRaw m) :
    let cs := lkDecodeTcToSfCaches td
    let R_pin := bagAdd td.s0.bag td.s1.bag
    SfMemSafeCachesWf st.1 R_pin cs ∧
    cs.bufLive = lkDecodeTcCacheBufs td ∧
    (∀ p, sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p = td.bag p) ∧
    (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
     lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cs.mem stRaw ⋆
     cell64 (stRaw + 208#64) td.envVer) m := by
  rcases hTc with ⟨_, _, _, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  unfold LkDecodeTcStateData.mem at hm
  obtain ⟨m0, mR0, hu0, hd0, hm0, hmR0⟩ := sep_iff.mp (by fperm hm :
    (td.c0.mem st (stRaw + 40#64) ⋆ (td.c1.mem st (stRaw + 64#64) ⋆
      (td.c2.mem st (stRaw + 88#64) ⋆ (td.c3.mem st (stRaw + 112#64) ⋆
      (td.c4.mem st (stRaw + 136#64) ⋆ (td.s0.mem st (stRaw + 160#64) ⋆
      (td.s1.mem st (stRaw + 184#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
       lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆ cell64 (stRaw + 208#64) td.envVer)))))))) m)
  obtain ⟨m1, mR1, hu1, hd1, hm1, hmR1⟩ := sep_iff.mp hmR0
  obtain ⟨m2, mR2, hu2, hd2, hm2, hmR2⟩ := sep_iff.mp hmR1
  obtain ⟨m3, mR3, hu3, hd3, hm3, hmR3⟩ := sep_iff.mp hmR2
  obtain ⟨m4, mR4, hu4, hd4, hm4, hmR4⟩ := sep_iff.mp hmR3
  obtain ⟨m5, mR5, hu5, hd5, hm5, hmR5⟩ := sep_iff.mp hmR4
  obtain ⟨m6, mHdr, hu6, hd6, hm6, hmHdr⟩ := sep_iff.mp hmR5
  obtain ⟨w0, z0, s0, b0, r0⟩ := sfSafeExprMapInv_to_sfMapState hc0 hm0
  obtain ⟨w1, z1, s1, b1, r1⟩ := sfSafeExprMapInv_to_sfMapState hc1 hm1
  obtain ⟨w2, z2, s2, b2, r2⟩ := sfSafeExprMapInv_to_sfMapState hc2 hm2
  obtain ⟨w3, z3, s3, b3, r3⟩ := sfSafeExprMapInv_to_sfMapState hc3 hm3
  obtain ⟨w4, z4, s4, b4, r4⟩ := sfSafeExprMapInv_to_sfMapState hc4 hm4
  obtain ⟨w5, z5, s5, p5, b5⟩ := sfSafeExprPsetInv_to_sfPsetState hs0 hm5
  obtain ⟨w6, z6, s6, p6, b6⟩ := sfSafeExprPsetInv_to_sfPsetState hs1 hm6
  have hBufEq : ∀ {es : BitVec 64} {tok : Option Nat} {A : AllocMap},
      (es ≠ 0#64 → ∃ c, tok = some c) →
      (if es = 0#64 then A else AllocMap.insert A es (tok.getD 0)) =
      (if es = 0#64 then A else match tok with | some c => AllocMap.insert A es c | none => A) := by
    intro es tok A hne
    by_cases h0 : es = 0#64
    · simp [h0]
    · obtain ⟨c, hc⟩ := hne h0; simp [h0, hc]
  have hcb : (lkDecodeTcToSfCaches td).bufLive = lkDecodeTcCacheBufs td := by
    unfold SfTcCaches.bufLive lkDecodeTcCacheBufs lkDecodeTcToSfCaches
      lkDecodeMapToSfMap lkDecodePsetToSfPset
    dsimp only
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_map_ss h hm0; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_map_ss h hm1; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_map_ss h hm2; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_map_ss h hm3; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_map_ss h hm4; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_pset_ss h hm5; ⟨c, hc⟩)]
    rw [hBufEq (fun h => let ⟨c, hc, _⟩ := lkDecodeRawLive_of_pset_ss h hm6; ⟨c, hc⟩)]
  have hrcEq : ∀ p, sfTcCachesMapRc (lkDecodeTcToSfCaches td) p +
      bagAdd td.s0.bag td.s1.bag p + rcUnit td.ngPfx p = td.bag p := by
    intro p
    unfold sfTcCachesMapRc lkDecodeTcToSfCaches LkDecodeTcStateData.bag
    dsimp only; rw [r0, r1, r2, r3, r4]
    simp only [bagAdd, bagSingle, rcUnit]
    by_cases hng : td.ngPfx = p <;> simp [hng, eq_comm] <;> omega
  have hMemCs : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envRaw ⋆
      lkNameGenMem (stRaw + 24#64) td.ngPfx td.ngIdx ⋆
      (lkDecodeTcToSfCaches td).mem stRaw ⋆ cell64 (stRaw + 208#64) td.envVer) m := by
    have hC6 := sep_iff.mpr ⟨m6, mHdr, hu6, hd6, b6, hmHdr⟩
    have hC5 := sep_iff.mpr ⟨m5, _, hu5, hd5, b5, hC6⟩
    have hC4 := sep_iff.mpr ⟨m4, _, hu4, hd4, b4, hC5⟩
    have hC3 := sep_iff.mpr ⟨m3, _, hu3, hd3, b3, hC4⟩
    have hC2 := sep_iff.mpr ⟨m2, _, hu2, hd2, b2, hC3⟩
    have hC1 := sep_iff.mpr ⟨m1, _, hu1, hd1, b1, hC2⟩
    have hC0 := sep_iff.mpr ⟨m0, _, hu0, hd0, b0, hC1⟩
    unfold SfTcCaches.mem lkDecodeTcToSfCaches; dsimp only; fperm hC0
  have hSlabM : ∀ {d : LkDecodeExprMapData}, sfSafeExprMapInv st d →
      SfMapSlabWf (lkDecodeMapToSfMap d) := fun hInv hne => by
    obtain ⟨_, hpow, _, _, _, htok, _⟩ := hInv.2 hne
    exact ⟨hpow, by simp [lkDecodeMapToSfMap, htok]⟩
  have hSlabP : ∀ {d : LkDecodeExprPsetData}, sfSafeExprPsetInv st d →
      SfPsetSlabWf (lkDecodePsetToSfPset d) := fun hInv hne => by
    obtain ⟨_, hpow, _, _, _, htok, _⟩ := hInv.2 hne
    exact ⟨hpow, by simp [lkDecodePsetToSfPset, htok]⟩
  refine ⟨⟨w0, z0, s0, w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4,
    w5, z5, s5, fun e he hst =>
      let ⟨ha, hb⟩ := p5 e he hst
      ⟨heapReach_mono_roots (fun _ h => bagAdd_pos_left h) ha,
       heapReach_mono_roots (fun _ h => bagAdd_pos_left h) hb⟩,
    w6, z6, s6, fun e he hst =>
      let ⟨ha, hb⟩ := p6 e he hst
      ⟨heapReach_mono_roots (fun _ h => bagAdd_pos_right h) ha,
       heapReach_mono_roots (fun _ h => bagAdd_pos_right h) hb⟩,
    hSlabM hc0, hSlabM hc1, hSlabM hc2, hSlabM hc3, hSlabM hc4,
    hSlabP hs0, hSlabP hs1, fun p => by
      dsimp only [lkDecodeTcToSfCaches, lkDecodePsetToSfPset]
      rw [lkPsetSlots_rc_eq_bag td.s0.slots, lkPsetSlots_rc_eq_bag td.s1.slots]
      exact Nat.le_refl _⟩,
    hcb, hrcEq, hMemCs⟩

/-- Exact lift of `sfSafeEnvInv` (`#65`) + `envData.mem` directly into `#80`'s
`lkEnvLiveMemVerCov` (with optional raw-allocation slack separated cleanly and exact slot backing
for every constant in `lkenv`). -/
theorem sfSafeEnvInv_to_lkEnvLiveMemVerCov {st : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {rest : Bag} {m : Mem 64}
    (hwfH : LkHeapWf st.1) (hInv : sfSafeEnvInv st envRaw d) (hm : d.mem st envRaw m) :
    ∃ lkenv : LkEnv,
      lkenv.quotInit = ((d.qi &&& 1#32) != 0#32) ∧
      lkenv.trustLevel = d.tl.toNat ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ s ∈ d.slots, (s.state &&& 3#64) = 1#64 ∧ LiveCInfoIn st.1 s.cinfo ci) ∧
      (lkEnvLiveMemVerCov st.1 (bagAdd d.bag rest) envRaw d.ver lkenv ⋆
       (if d.es = 0#64 then emp
        else match d.tokEs with
             | some allocSz => lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz
             | none => fun _ => False)) m := by
  rcases hInv with ⟨hne, h0, h1⟩
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢
    obtain ⟨hcap0, hlen0, _, _, _⟩ := h0 hes
    let lkenv : LkEnv :=
      { constants := [], quotInit := ((d.qi &&& 1#32) != 0#32), trustLevel := d.tl.toNat }
    have hm1 : (lkEnvStructMem envRaw 0#64 0#64 0#64 d.tombs d.qi d.tl ⋆
        cell64 (envRaw + 40#64) d.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) d.upGen ⋆ emp) m := by
      unfold lkEnvFullMem at hm; rw [hcap0, hlen0] at hm; rw [sep_emp]; fperm hm.2.2
    refine ⟨lkenv, rfl, rfl, fun _ _ hf => by simp [lkenv, LkEnv.find?] at hf, ?_⟩
    rw [sep_emp]
    refine ⟨⟨hne, 0#64, 0#64, 0#64, d.tombs, d.ver, d.upGen, d.qi, d.tl, [],
      rfl, rfl, rfl, (fun h => absurd rfl h), (fun _ h => by cases h),
      (fun _ _ hf => by simp [lkenv, LkEnv.find?] at hf),
      (by simp only [↓reduceIte]; exact hm1)⟩,
      ⟨_, by unfold lkEnvStructMem at hm1; fperm hm1⟩, fun cap' Rc hRc hcapNe' => by
        have hEq := cell64_unique_ss (a := envRaw + 8#64)
          (by unfold lkEnvStructMem at hm1; fperm hm1) hRc
        exact absurd hEq.symm hcapNe'⟩
  · rw [ite_eq_right hes] at hm ⊢
    obtain ⟨hcapPos, hpow, hcapLt, _, _, htok, hsl, _, _, _, hsnd, _, huniq⟩ := h1 hes
    rw [htok] at hm ⊢
    rcases hm with ⟨_, _, hsp⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    have hexAll : ∀ (xs : List LkEnvSlot),
        (∀ s ∈ xs, (s.state &&& 3#64) = 1#64 →
          ∃ nm ci, LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
            LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) →
        ∃ cs : List (LkName × LkConstInfo),
          (∀ p ∈ cs, ∃ s ∈ xs, (s.state &&& 3#64) = 1#64 ∧
            LiveNameIn st.1 s.name p.1 ∧ s.hash = p.1.hash ∧
            LiveCInfoIn st.1 s.cinfo p.2 ∧ p.2.name = p.1) ∧
          (∀ s ∈ xs, (s.state &&& 3#64) = 1#64 →
            ∃ nm ci, (nm, ci) ∈ cs ∧ LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
              LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons x tl ih =>
        intro hxs
        obtain ⟨csR, h1R, h2R⟩ := ih fun s hs => hxs s (List.mem_cons_of_mem _ hs)
        by_cases hx : (x.state &&& 3#64) = 1#64
        · obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := hxs x List.mem_cons_self hx
          refine ⟨(nm, ci) :: csR, ?_, ?_⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hpR
            · exact ⟨x, List.mem_cons_self, hx, hnm, hh, hci, hcn⟩
            · obtain ⟨s, hs, hrest⟩ := h1R p hpR; exact ⟨s, List.mem_cons_of_mem _ hs, hrest⟩
          · intro s hs hu; rcases List.mem_cons.mp hs with rfl | htl
            · exact ⟨nm, ci, List.mem_cons_self, hnm, hh, hci, hcn⟩
            · obtain ⟨nm', ci', hc', hrest⟩ := h2R s htl hu
              exact ⟨nm', ci', List.mem_cons_of_mem _ hc', hrest⟩
        · refine ⟨csR, ?_, ?_⟩
          · intro p hp; obtain ⟨s, hs, hrest⟩ := h1R p hp
            exact ⟨s, List.mem_cons_of_mem _ hs, hrest⟩
          · intro s hs hu; rcases List.mem_cons.mp hs with rfl | htl
            · exact absurd hu hx
            · exact h2R s htl hu
    obtain ⟨cs, hcs1, hcs2⟩ := hexAll d.slots hsnd
    have hcsUniq : ∀ nm ci1 ci2, (nm, ci1) ∈ cs → (nm, ci2) ∈ cs → ci1 = ci2 := by
      intro nm ci1 ci2 h1m h2m
      obtain ⟨s1, hs1, hu1, hnm1, _, hci1, _⟩ := hcs1 (nm, ci1) h1m
      obtain ⟨s2, hs2, hu2, hnm2, _, hci2, _⟩ := hcs1 (nm, ci2) h2m
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs2
      have hij := huniq i j hi hj hu1 hu2 nm hnm1 hnm2
      subst hij
      exact liveCInfoIn_func hwfH hci1 hci2
    let lkenv : LkEnv :=
      { constants := cs, quotInit := ((d.qi &&& 1#32) != 0#32), trustLevel := d.tl.toNat }
    have hfind_iff : ∀ nm ci, lkenv.find? nm = some ci ↔ (nm, ci) ∈ cs := by
      intro nm ci; unfold LkEnv.find?; dsimp only [lkenv]; constructor
      · intro hf
        have go : ∀ {l : List (LkName × LkConstInfo)},
            (l.find? fun p => p.1 == nm).map Prod.snd = some ci → (nm, ci) ∈ l := by
          intro l; induction l with
          | nil => intro h; cases h
          | cons hd tl ih =>
            intro h; simp only [List.find?_cons] at h
            by_cases he : (hd.1 == nm) = true
            · rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
              have h1 := beq_iff_eq.mp he; rcases hd with ⟨a, b⟩; dsimp only at h h1
              subst h1; subst h; exact List.mem_cons_self
            · rw [Bool.eq_false_iff.mpr he] at h; exact List.mem_cons_of_mem _ (ih h)
        exact go hf
      · intro hmem
        have go : ∀ {l : List (LkName × LkConstInfo)},
            (∀ a b, (nm, a) ∈ l → (nm, b) ∈ l → a = b) → (nm, ci) ∈ l →
            (l.find? fun p => p.1 == nm).map Prod.snd = some ci := by
          intro l; induction l with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            intro hu h; simp only [List.find?_cons]
            by_cases he : (hd.1 == nm) = true
            · rw [he]; simp only [Option.map_some, Option.some.injEq]
              have h1 := beq_iff_eq.mp he; rcases hd with ⟨a, b⟩; dsimp only at h1 ⊢
              subst h1; exact hu b ci List.mem_cons_self h
            · rw [Bool.eq_false_iff.mpr he]
              have htl : (nm, ci) ∈ tl := by
                rcases List.mem_cons.mp h with rfl | h'
                · exact absurd (beq_iff_eq.mpr rfl) he
                · exact h'
              exact ih (fun a b ha hb => hu a b (List.mem_cons_of_mem _ ha)
                (List.mem_cons_of_mem _ hb)) htl
        exact go (hcsUniq nm) hmem
    refine ⟨lkenv, rfl, rfl, fun nm ci hf => by
      obtain ⟨s, hs, hu, _, _, hci, _⟩ := hcs1 (nm, ci) ((hfind_iff nm ci).mp hf)
      exact ⟨s, hs, hu, hci⟩, ?_⟩
    refine sep_mono
      (P := lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen ⋆
            lkEnvSlots d.es d.slots) (fun m1 hm1 => ?_) (by fperm hsp)
    have hm1' : (lkEnvStructMem envRaw d.es d.cap d.len d.tombs d.qi d.tl ⋆
        cell64 (envRaw + 40#64) d.ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
        cell64 (envRaw + 56#64) d.upGen ⋆
        lkEnvEntriesMem d.es (d.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩)) m1 := by
      rw [← lkEnvSlots_eq_entriesMem_ss]
      unfold lkEnvFullMem at hm1; fperm hm1
    refine ⟨⟨hne, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl,
      d.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩,
      rfl, rfl, by simp [hsl], fun _ => hes,
      fun ent hmem hu => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨nm, ci, hcsM, hnm, hh, hci, hcn⟩ := hcs2 s hs hu
        have ⟨hpn, hpc⟩ := bagOfEnvSlots_pos_ss hs hu
        exact ⟨TwoZoneReach.root (bagAdd_pos_left hpn), TwoZoneReach.root (bagAdd_pos_left hpc),
          nm, ci, hnm, hh, hci, hcn, (hfind_iff nm ci).mpr hcsM⟩,
      fun nm ci hf => by
        obtain ⟨s, hs, hu, hnm, hh, hci, _⟩ := hcs1 (nm, ci) ((hfind_iff nm ci).mp hf)
        exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hs, hu, hnm, hh, hci⟩,
      by rw [ite_eq_right hcapNe]; exact hm1'⟩,
      ⟨_, by unfold lkEnvStructMem at hm1'; fperm hm1'⟩,
      fun cap' Rc hRc _ => by
        have hEq := cell64_unique_ss (a := envRaw + 8#64)
          (by unfold lkEnvStructMem at hm1'; fperm hm1') hRc
        rw [← hEq]; exact ⟨hpow, hcapLt⟩⟩

/-! ## 2. Direct `#65` → `#80` `SfTcMemSafeInvAtMem` Entry & Lower-Layer Residual -/

/-- Direct lift of `#65` `lkDecodeModel.inv` + `sfSafeEnvInv` + `sfSafeTcInv` into `#80`'s
`SfTcMemSafeInvAtMem` (`hooks = 0#64`, `A = AllocMap.empty`) under `#80`'s exact `SfTcMemSafeCfg`
side conditions. -/
theorem sfDecodeInv_to_sfTcMemSafeInvAtMem {Ψ : CodeSpecEnv}
    {rt tcRaw stRaw envRaw mrd fuel : BitVec 64} {safety : BitVec 32}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hrtNe : rt ≠ 0#64) (htc8Ne : tcRaw + 8#64 ≠ 0#64)
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hVer : td.envVer = lkTcEnvVerTag envRaw envData.ver)
    (hRawOnlyCaches : st.2 = lkDecodeTcCacheBufs td)
    (hMdata : ∀ p e, LiveExprIn st.1 p e → lkMDataDepth e ≤ 2 ^ 64 ∧ LkExprEmptyMData e)
    (hMpzWf : UnivTcWhnfDeepWpBase.LkHeapMpzWf st.1)
    (hMpzB : LkHeapMpzBoundWf st.1)
    (hNgIdx : td.ngIdx.toNat ≤ 0xFFFFFFFF)
    (hRecAr : ∀ (s : LkEnvSlot) (rv : LkRecursorVal),
      s ∈ envData.slots → (s.state &&& 3#64) = 1#64 →
      LiveCInfoIn st.1 s.cinfo (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
             0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
           td.mem st stRaw rt 0#64 envRaw ⋆ envData.mem st envRaw ⋆ F) m) :
    ∃ (lkenv : LkEnv) (cfg : SfTcMemSafeCfg),
      cfg.tc = tcRaw ∧ cfg.st = stRaw ∧ cfg.rt = rt ∧ cfg.pool = 0#64 ∧
      cfg.envP = envRaw ∧ cfg.envVer = envData.ver ∧ cfg.hooks = 0#64 ∧
      cfg.defSafety = safety ∧ cfg.natMax = (128#64 * 1024#64 * 1024#64) ∧
      cfg.M = 2 ^ 64 ∧ cfg.R_env = bagAdd envData.bag rest ∧ cfg.lkenv = lkenv ∧
      SfTcMemSafeInvAtMem cfg Ψ st.1 (fun _ => 0) AllocMap.empty
        ((if envData.es = 0#64 then emp
          else match envData.tokEs with
               | some allocSz => lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz
               | none => fun _ => False) ⋆ F)
        0 fuel.toNat m := by
  obtain ⟨mInv, mRest0, hu0, hd0, ⟨w, hrl, hnd, hrc, hwmem⟩, hmRest0⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
      (sfTcMem tcRaw stRaw 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 0#64 (128#64 * 1024#64 * 1024#64) ⋆
       (td.mem st stRaw rt 0#64 envRaw ⋆ (envData.mem st envRaw ⋆ F)))) m)
  have hwfH : LkHeapWf st.1 := fun p o hp =>
    let hw := w.objWf p o (Or.inl hp); ⟨hw.1, hw.2.1⟩
  have hndH : LkHeapNoDanglingH st.1 := hnd
  have hcsSzH : ∀ p o, st.1 p = some o → LkObjCsSzWf o := fun p o hp =>
    (w.objWf p o (Or.inl hp)).2.2.2.2.2.2.1
  obtain ⟨mTc, mRest1, hu1, hd1, hmTc, hmRest1⟩ := sep_iff.mp hmRest0
  obtain ⟨mTd, mRest2, hu2, hd2, hmTd, hmRest2⟩ := sep_iff.mp hmRest1
  obtain ⟨mEnv, mF, hu3, hd3, hmEnv, hmF⟩ := sep_iff.mp hmRest2
  obtain ⟨hCsWf, hBufEq, hRcCs, hmTdCs⟩ := sfSafeTcInv_to_sfTcCaches hTc hmTd
  obtain ⟨lkenv, _, _, hSlotBack, hmEnvCov⟩ :=
    sfSafeEnvInv_to_lkEnvLiveMemVerCov (rest := rest) hwfH hEnv hmEnv
  have hRecArLkenv : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 := fun nm rv hf =>
    let ⟨s, hs, hu, hci⟩ := hSlotBack nm (.recInfo rv) hf; hRecAr s rv hs hu hci
  let cfg : SfTcMemSafeCfg :=
    { tc := tcRaw, st := stRaw, rt := rt, pool := 0#64, envP := envRaw, envVer := envData.ver,
      hooks := 0#64, defSafety := safety, natMax := 128#64 * 1024#64 * 1024#64, M := 2 ^ 64,
      R_env := bagAdd envData.bag rest, lkenv := lkenv,
      tc8Ne := htc8Ne, rtNe := hrtNe, envPNe := hEnv.1,
      natMaxLt := by decide, mGe := Or.inr (Nat.le_refl _), recArityLt := hRecArLkenv }
  refine ⟨lkenv, cfg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  apply sfTcMemSafeInvAt_to_mem_empty
  let dyn : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64, maxRecD := mrd,
      fl := fuel, err := 0#32, pad := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let cs := lkDecodeTcToSfCaches td
  let R_pin := bagAdd td.s0.bag td.s1.bag
  obtain ⟨pfxNm, hPfxDen⟩ := hTc.2.2.1
  have hTwoZone : LkTwoZoneExtInv cfg.rt st.1 LkPersistMap.empty
      (allocMapUnion cs.bufLive AllocMap.empty) mInv := by
    rw [allocMapUnion_empty_right_ss, hBufEq, ← hRawOnlyCaches]
    exact lkDecodeZone_to_twoZoneExt_ss w hwmem
  have hRcInv : LkRcInv st.1 (fun p =>
      (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p + diagRc dyn p) +
        rcFull cfg.R_env (fun _ => 0) p) := by
    refine ⟨w.addrs, w.nd, w.domH, fun p o hp => ?_⟩
    have hns := (hwfH p o hp).2
    have hp1 : p ≠ 1#64 := fun h => by rw [h] at hns; exact absurd hns (by decide)
    have hp0 : p ≠ 0#64 := (hwfH p o hp).1
    have hEqSum : (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p +
        diagRc dyn p) + rcFull cfg.R_env (fun _ => 0) p =
        bagAdd td.bag (bagAdd envData.bag rest) p := by
      have h1 : rcUnit dyn.head p = 0 := by simp [dyn, rcUnit, hp1]
      have h2 : diagRc dyn p = 0 := by rw [diagRc_zero dyn rfl rfl rfl]
      have h3 : rcFull cfg.R_env (fun _ => 0) p = bagAdd envData.bag rest p := by
        simp [cfg, rcFull]
      have h4 : sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p = td.bag p := hRcCs p
      rw [h1, Nat.zero_add, h2, Nat.add_zero, h3, h4]; rfl
    dsimp only; rw [hEqSum, ← internalRefsAux_eq_lkInDeg_ss]
    rcases hrc p o hp with hst | ⟨heq, hpos, hlt⟩
    · exact Or.inl hst
    · exact Or.inr ⟨by omega, hpos, hlt⟩
  have hLiveAll : ∀ p, rcSupp (fun q =>
      (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit td.ngPfx q + diagRc dyn q) +
        rcFull cfg.R_env (fun _ => 0) q) p → LkLiveObjAtH st.1 p := by
    intro p hp
    by_cases hp0 : p = 0#64
    · exact Or.inl hp0
    · by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · have hpos : 0 < bagAdd td.bag (bagAdd envData.bag rest) p := by
          have h1 : rcUnit dyn.head p = 0 := by simp [dyn, rcUnit, hp1]
          have h2 : diagRc dyn p = 0 := by rw [diagRc_zero dyn rfl rfl rfl]
          have h3 : rcFull cfg.R_env (fun _ => 0) p = bagAdd envData.bag rest p := by
            simp [cfg, rcFull]
          have h4 : sfTcCachesMapRc cs p + R_pin p + rcUnit td.ngPfx p = td.bag p := hRcCs p
          dsimp only [rcSupp] at hp
          rw [h1, Nat.zero_add, h2, Nat.add_zero, h3, h4] at hp; exact hp
        exact hrl p hpos
  have hMemAll : (LkTwoZoneExtInv cfg.rt st.1 LkPersistMap.empty
        (allocMapUnion cs.bufLive AllocMap.empty) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆
      lkNameGenMem (cfg.st + 24#64) td.ngPfx td.ngIdx ⋆
      cs.mem cfg.st ⋆
      cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov st.1 cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg Ψ ⋆
      ((if envData.es = 0#64 then emp
        else match envData.tokEs with
             | some allocSz => lkDecodeModel.rawSlack envData.es (envData.cap.toNat * 32) allocSz
             | none => fun _ => False) ⋆ F)) m := by
    have hHk : SfMemSafeHooksMem cfg Ψ = emp := by
      funext mx; apply propext; exact ⟨fun h => by
        rcases h with ⟨_, he⟩ | ⟨hne, _⟩
        · exact he
        · exact absurd rfl hne, fun he => Or.inl ⟨rfl, he⟩⟩
    have hTcEq : lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
        dyn.d1 dyn.d2 dyn.dn cfg.hooks cfg.natMax mTc := by
      unfold sfTcMem FullWpL1Env2.sfLocalCtxMem sfKernelDiagMem at hmTc
      unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem
      dsimp only [cfg, dyn]; fperm hmTc
    have hM3 := sep_iff.mpr ⟨mEnv, mF, hu3, hd3, hmEnvCov, hmF⟩
    have hM2 := sep_iff.mpr ⟨mTd, _, hu2, hd2, hVer ▸ hmTdCs, hM3⟩
    have hM1 := sep_iff.mpr ⟨mTc, _, hu1, hd1, hTcEq, hM2⟩
    have hM0 := sep_iff.mpr ⟨mInv, _, hu0, hd0, hTwoZone, hM1⟩
    rw [hHk]; dsimp only [cfg]; fperm hM0
  exact ⟨lkExtFramed_empty _, dyn, cs, R_pin, td.ngPfx, td.ngIdx, pfxNm, [],
    fun _ => Or.inr rfl, hwfH, hndH, hMdata, hMpzWf, hMpzB, hcsSzH, hRcInv, hLiveAll, hCsWf,
    Nat.le_refl _, fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
    LiveLctxChainMemSafe.nil, Or.inl rfl, hPfxDen.2, hNgIdx, hMemAll⟩

/-- Lift `TcMsInvOps` monotonically along `Env.le Γ1 Γ2`. -/
theorem tcMsInvOps_lift_env {R_env rt pool st tc M invMs Γ1 Γ2}
    (hsub : Env.le Γ1 Γ2) (h : TcMsInvOps R_env rt pool st tc M invMs Γ1) :
    TcMsInvOps R_env rt pool st tc M invMs Γ2 :=
  { h with
    inc_ok := fun hm ho hQ => hsub _ _ _ _ _ _ _ (h.inc_ok hm ho hQ)
    dec_scalar_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_scalar_ok hm hQ)
    dec_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.dec_ok hm hQ)
    setErr_ok := fun hm hc h1 h2 h3 hQ => hsub _ _ _ _ _ _ _ (h.setErr_ok hm hc h1 h2 h3 hQ)
    syncEnv_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.syncEnv_ok hm hQ)
    box_ok := fun hm hQ => hsub _ _ _ _ _ _ _ (h.box_ok hm hQ)
    tag_expr_ok := fun hm he hQ => hsub _ _ _ _ _ _ _ (h.tag_expr_ok hm he hQ)
    tag_lit_ok := fun hm hl hQ => hsub _ _ _ _ _ _ _ (h.tag_lit_ok hm hl hQ)
    ctorGet_expr_ok := fun hm he hRe hi hQ =>
      hsub _ _ _ _ _ _ _ (h.ctorGet_expr_ok hm he hRe hi hQ)
    ctorGet_litNat_ok := fun hm hl hRl hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_litNat_ok hm hl hRl hQ)
    ctorGet_fvar_ok := fun hm he hRe hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_fvar_ok hm he hRe hQ)
    ctorGet_lctxType_ok := fun hm hd hQ => hsub _ _ _ _ _ _ _ (h.ctorGet_lctxType_ok hm hd hQ)
    mapFind_ok := fun hm hmp he hRe hQ => hsub _ _ _ _ _ _ _ (h.mapFind_ok hm hmp he hRe hQ)
    mapInsert_ok := fun hm hmp hk hRk hv hRv hQ =>
      hsub _ _ _ _ _ _ _ (h.mapInsert_ok hm hmp hk hRk hv hRv hQ)
    psetContains_ok := fun hm hps ha hb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetContains_ok hm hps ha hb hQ)
    psetInsert_ok := fun hm hps ha hRa hb hRb hQ =>
      hsub _ _ _ _ _ _ _ (h.psetInsert_ok hm hps ha hRa hb hRb hQ) }

/-- Minimal explicit residual for `#80 TcTotalTerm` over `SfTcMemSafeInvAtMem`:
Part 1/4 (`TcMsInvOps`, all `42` fields!) is ALREADY discharged unconditionally by `#80`'s
zero-mock `sfMsInvOps_compiled cfg Ψ` (plus `AlgExt1..3b` via `sfMs_has_algExt Ψ`).
This structure exposes ONLY Parts 2–4 (`TcMsVecLctxOps`, `TcMsExprOps`, `TcMsEnvOps`) over an
extension `Γext` of `sfTcTotalTermCompiledEnv Ψ` (ZERO mocks, ZERO hidden `→ False`). -/
structure SfTcTotalTermLowerRem (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) (Γext : Env) : Prop where
  hExt : Env.le (sfTcTotalTermCompiledEnv Ψ) Γext
  vl   : TcMsVecLctxOps cfg.R_env cfg.rt cfg.st cfg.tc (SfTcMemSafeInvAtMem cfg Ψ) Γext
  expr : TcMsExprOps cfg.R_env cfg.rt cfg.pool cfg.tc (SfTcMemSafeInvAtMem cfg Ψ) Γext
  env  : TcMsEnvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc (SfTcMemSafeInvAtMem cfg Ψ) Γext

/-- Assemble full `TcMemSafeLower` over `SfTcMemSafeInvAtMem` by wiring `#80`'s compiled Part 1/4
(`sfMsInvOps_compiled`) + `AlgExt1..3b` directly with `SfTcTotalTermLowerRem` (Parts 2–4). -/
theorem tcMemSafeLower_of_compiled_and_rem (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) {Γext : Env}
    (rem : SfTcTotalTermLowerRem cfg Ψ Γext) :
    TcMemSafeLower cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMem cfg Ψ) Γext :=
  { inv := tcMsInvOps_lift_env rem.hExt (sfMsInvOps_compiled cfg Ψ)
    vl := rem.vl
    expr := rem.expr
    env := rem.env }

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkDecodeTcCacheBufs
#assert_std3 lkDecodeMapToSfMap
#assert_std3 lkDecodePsetToSfPset
#assert_std3 lkDecodeTcToSfCaches
#assert_std3 sfSafeExprMapInv_to_sfMapState
#assert_std3 sfSafeExprPsetInv_to_sfPsetState
#assert_std3 sfSafeTcInv_to_sfTcCaches
#assert_std3 sfSafeEnvInv_to_lkEnvLiveMemVerCov
#assert_std3 sfDecodeInv_to_sfTcMemSafeInvAtMem
#assert_std3 tcMsInvOps_lift_env
#assert_std3 SfTcTotalTermLowerRem
#assert_std3 tcMemSafeLower_of_compiled_and_rem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapTcTotalBase
