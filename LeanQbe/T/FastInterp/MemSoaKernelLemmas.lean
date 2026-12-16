/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemSoaKernel
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.MemKernelBaseLemmas

/-!
# Soundness & Multi-Stream Commutativity Proofs for `MemSoaKernel` (`MemSoaKernelLemmas`)

Proves end-to-end soundness (`<= std3`, `0` `sorry`, `0` `unsafe`, `0` warnings) of
`LeanQbe.T.FastInterp.MemSoaKernel`:
1. Pure multi-stream non-overlap byte algebra (`soaTargetByte`, `soaTargetByte_at_src`,
   `soa_elem_copy_step`, `runMemCpy_soaTargetByte_step`), establishing that `n` interleaved
   `2..4`-stream copy iterations produce the exact byte-for-byte `ByteArray` of sequential
   per-stream `runMemCpy` / `runMemCpyU` execution.
2. Symbolic straight-line body simulation (`stepMemSoaSym_exec`, `evalMemSoaBody_exec`) across
   pointer (`ld*`/`st*`), displaced (`ld*d`/`st*d`), and scaled-indexed (`ld1x`/`st1x`,
   `ld4x`/`st4x`, `ld8x`/`st8x`) instructions.
3. Top-tested unrotated and bottom-tested rotated loop induction (`checkMemSoaAt_sound`,
   `checkMemSoaAt_packedStepRel_sound`, `checkMemSoaAt_vmStepSafe_sound`) plus side-table
   validator soundness (`checkMemSoaSideTable_sound`).
-/

namespace LeanQbe.T.FastInterp
open LeanQbe.T LeanQbe.T.Native

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with | false => rfl | true => cases h
private theorem lba2 {a b : Bool} {R : Prop} (h : (a && b) = true)
    (k : a = true → b = true → R) : R :=
  let h := (Bool.and_eq_true a b).mp h; k h.1 h.2
private theorem ite_none_elim {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then x else none) = some y) : c = true ∧ x = some y := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
private theorem ite_not_none_elim {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c = true then none else x) = some y) : c = false ∧ x = some y := by
  cases c with | false => exact ⟨rfl, h⟩ | true => cases h

/-! ## 1. Pure Descriptor Equality & Side-Table Validator Soundness (`0` `@[extern]`) -/

/-- `BEq` lawfulness for `SoaStreamDesc`. -/
public theorem soaStreamDesc_eq_of_beq {a b : SoaStreamDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨wa, s1, d1⟩; rcases b with ⟨wb, s2, d2⟩
  change ((wa == wb) && ((s1 == s2) && (d1 == d2))) = true at h
  exact lba2 h fun hw h2 => lba2 h2 fun hs hd => by
    rw [memWidth_eq_of_beq hw, memAddrSpec_eq_of_beq hs, memAddrSpec_eq_of_beq hd]
private theorem optSoaStreamDesc_eq_of_beq {a b : Option SoaStreamDesc}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rfl
  · exact congrArg some (soaStreamDesc_eq_of_beq h)

/-- `BEq` lawfulness for `MemSoaDesc`. -/
public theorem memSoaDesc_eq_of_beq {a b : MemSoaDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  change ((a0 == b0) && ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) &&
    ((a5 == b5) && ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) &&
    ((a10 == b10) && ((a11 == b11) && (a12 == b12))))))))))))) = true at h
  refine lba2 h fun h0 h => lba2 h fun h1 h => lba2 h fun h2 h => lba2 h fun h3 h =>
    lba2 h fun h4 h => lba2 h fun h5 h => lba2 h fun h6 h => lba2 h fun h7 h =>
    lba2 h fun h8 h => lba2 h fun h9 h => lba2 h fun h10 h => lba2 h fun h11 h12 => ?_
  rw [soaStreamDesc_eq_of_beq h0, soaStreamDesc_eq_of_beq h1,
    optSoaStreamDesc_eq_of_beq h2, optSoaStreamDesc_eq_of_beq h3,
    beq_iff_eq.mp h4, beq_iff_eq.mp h5, memLim_eq_of_beq h6,
    beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12]

/-- Side-table validator soundness for `checkMemSoaSideTable`. -/
public theorem checkMemSoaSideTable_sound {P : Prog} {entries : Array (Nat × MemSoaDesc)}
    (hchk : checkMemSoaSideTable P entries = true) {i fnIdx : Nat} {desc : MemSoaDesc}
    (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      memSoaDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true :=
  checkKernelSideTable_sound_of memSoaDesc_eq_of_beq
    (fun fn slice liveIn d => checkMemSoaAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => memSoaDescSlotsLive (liveIn.getD d.headerOff #[]) d) hchk hget

/-! ## 2. Straight-Line Symbolic Body Trace & Invariants -/

/-- Semantics of a symbolic `MemSoaSymVal` slot against start-of-iteration frame `hi0`
and loop-entry memory `mem0`. -/
private def MemSoaSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : MemSoaSymVal → UInt64 → Prop
  | .unk, _ => True
  | .init s, v => s.toNat < ns ∧ v = getSlotD hi0 s
  | .const c, v => v = c
  | .offIdx idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx
      | some sO => sO.toNat < ns ∧
        v = if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
            else getSlotD hi0 sO + getSlotD hi0 idx
  | .byteOff w idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx <<< w.shift.toUInt64
      | some sO => sO.toNat < ns ∧
        v = (if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
             else getSlotD hi0 sO + getSlotD hi0 idx) <<< w.shift.toUInt64
  | .ptrAddr w idx addr, v =>
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (getSlotD hi0 idx)
  | .loaded _ w src, v =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ h : a.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a h hmem0
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (getSlotD hi0 idx)
private theorem soaSetSlot_props {st st' : MemSoaSymState} {d : Slot} {v : MemSoaSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns) (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧ st'.slots.size = ns ∧ st'.written.size = ns ∧
    st'.loads = st.loads ∧ st'.dstIdx? = st.dstIdx? ∧ st'.streams = st.streams ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) := by
  unfold MemSoaSymState.setSlot at hs
  obtain ⟨hc, rfl⟩ := ite_some_eq_some hs
  refine lba2 hc fun hlt _ => ?_
  have hdS : d.toNat < st.slots.size := of_decide_eq_true hlt
  have hd : d.toNat < ns := hsz.1 ▸ hdS
  have hdW : d.toNat < st.written.size := hsz.2.symm ▸ hd
  have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v hdS := by
    simp [Array.set!, Array.setIfInBounds, hdS]
  have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true hdW := by
    simp [Array.set!, Array.setIfInBounds, hdW]
  exact ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
    by rw [hsetW, Array.size_set]; exact hsz.2, rfl, rfl, rfl,
    fun j => array_getD_setBang st.slots d.toNat j v .unk hdS,
    fun j => array_getD_setBang st.written d.toNat j true false hdW⟩
private theorem soaGetD_ne_unk_lt {a : Array MemSoaSymVal} {s : Slot}
    (hne : a.getD s.toNat .unk ≠ .unk) : s.toNat < a.size :=
  Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, Nat.not_lt.mpr h])
private def LoadsUsedInStreams (st : MemSoaSymState) : Prop :=
  ∀ i, i < st.loads.size →
    let e := st.loads.getD i (.w1, default, false)
    e.2.2 = true → ∃ s ∈ st.streams.toList, s.width = e.1 ∧ s.src = e.2.1
private def SoaTraceStep (ns : Nat) (st st' : MemSoaSymState) : Prop :=
  st'.slots.size = ns ∧
  st'.written.size = ns ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  st.loads.size ≤ st'.loads.size ∧
  (∀ i, i < st.loads.size →
    (st'.loads.getD i (.w1, default, false)).1 = (st.loads.getD i (.w1, default, false)).1 ∧
    (st'.loads.getD i (.w1, default, false)).2.1 = (st.loads.getD i (.w1, default, false)).2.1) ∧
  (∃ sfx, st'.streams.toList = st.streams.toList ++ sfx) ∧
  (∀ di, st.dstIdx? = some di → st'.dstIdx? = some di) ∧
  (LoadsUsedInStreams st → LoadsUsedInStreams st')
section TraceHelpers
variable {ns : Nat} {st st' : MemSoaSymState}
private theorem soaTraceStep_refl (hsz : st.slots.size = ns ∧ st.written.size = ns) :
    SoaTraceStep ns st st :=
  ⟨hsz.1, hsz.2, fun _ h => h, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
    ⟨[], (List.append_nil _).symm⟩, fun _ h => h, fun h => h⟩
private theorem soaTraceStep_trans {s1 s2 s3 : MemSoaSymState}
    (h1 : SoaTraceStep ns s1 s2) (h2 : SoaTraceStep ns s2 s3) : SoaTraceStep ns s1 s3 := by
  obtain ⟨_, _, hwr1, hld1, hp1, ⟨sfx1, hs1⟩, hdi1, hlu1⟩ := h1
  obtain ⟨hsl3, hwr3s, hwr2, hld2, hp2, ⟨sfx2, hs2⟩, hdi2, hlu2⟩ := h2
  refine ⟨hsl3, hwr3s, fun v hv => hwr2 v (hwr1 v hv), Nat.le_trans hld1 hld2, fun i hi => ?_,
    ⟨sfx1 ++ sfx2, by rw [hs2, hs1, List.append_assoc]⟩,
    fun di h => hdi2 di (hdi1 di h), fun h => hlu2 (hlu1 h)⟩
  have hi2 : i < s2.loads.size := Nat.lt_of_lt_of_le hi hld1
  exact ⟨(hp2 i hi2).1.trans (hp1 i hi).1, (hp2 i hi2).2.trans (hp1 i hi).2⟩
private theorem soaTraceStep_ofSet {d : Slot} {v : MemSoaSymVal}
    (hsz : st.slots.size = ns ∧ st.written.size = ns) (hs : st.setSlot d v = some st') :
    SoaTraceStep ns st st' := by
  obtain ⟨_, h1, h2, hld, hdi, hstr, _, hgW⟩ := soaSetSlot_props hsz hs
  exact ⟨h1, h2, fun v hv => by rw [hgW]; split <;> first | rfl | exact hv,
    hld ▸ Nat.le_refl _, fun _ _ => by rw [hld]; exact ⟨rfl, rfl⟩,
    ⟨[], by rw [hstr, List.append_nil]⟩, fun _ h => hdi.trans h,
    fun h => by unfold LoadsUsedInStreams; rw [hld, hstr]; exact h⟩
private theorem stepMemSoaLoad_trace {sIdx d idx : Slot} {w : MemWidth} {src : MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : stepMemSoaLoad sIdx st d w idx src = some st') :
    idx = sIdx ∧ st'.loads = st.loads.push (w, src, false) ∧ SoaTraceStep ns st st' := by
  unfold stepMemSoaLoad at hs; obtain ⟨hc, hs⟩ := ite_none_elim hs
  refine lba2 hc fun hidx _ => ?_
  obtain ⟨_, h1, h2, hld, hdi, hstr, _, hgW⟩ :=
    soaSetSlot_props (st := { st with loads := st.loads.push (w, src, false) }) hsz hs
  refine ⟨beq_iff_eq.mp hidx, hld, h1, h2,
    fun v hv => by rw [hgW]; split <;> first | rfl | exact hv,
    by rw [hld, Array.size_push]; exact Nat.le_succ _, fun i hi => ?_,
    ⟨[], by rw [hstr, List.append_nil]⟩, fun _ h => hdi.trans h, fun hlu i hi => ?_⟩
  · rw [hld]; simp [Array.getD, Array.size_push, hi, Nat.lt_succ_of_lt hi, Array.getElem_push_lt hi]
  · rw [hld, Array.size_push] at hi; rw [hld, hstr]
    by_cases heq : i = st.loads.size
    · subst heq; simp [Array.getD, Array.size_push]
    · have hlt : i < st.loads.size := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq
      simpa [Array.getD, Array.size_push, hi, hlt, Array.getElem_push_lt hlt] using hlu i hlt
private theorem stepMemSoaStore_props {w : MemWidth} {dstIdx : Slot}
    {dstAddr : MemAddrSpec} {vSlot : Slot} (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : stepMemSoaStore st w dstIdx dstAddr vSlot = some st') :
    ∃ lid src,
      st.slots.getD vSlot.toNat .unk = .loaded lid w src ∧
      st'.slots = st.slots ∧ st'.written = st.written ∧
      st'.dstIdx? = some dstIdx ∧
      st'.streams.toList = st.streams.toList ++ [{ width := w, src := src, dst := dstAddr }] ∧
      SoaTraceStep ns st st' := by
  unfold stepMemSoaStore at hs
  by_cases h4 : 4 ≤ st.streams.size; · rw [ite_eq_left h4] at hs; cases hs
  rw [ite_eq_right h4] at hs; obtain ⟨hdstF, hs1⟩ := ite_not_none_elim hs
  cases hv : st.slots.getD vSlot.toNat .unk with
  | loaded lid w' src =>
    rw [hv] at hs1; dsimp only at hs1; obtain ⟨hw, hs2⟩ := ite_none_elim hs1
    refine lba2 hw fun hwB hltB => ?_
    have hlt : lid < st.loads.size := of_decide_eq_true hltB
    cases memWidth_eq_of_beq hwB; obtain ⟨hent, rfl⟩ := ite_some_eq_some hs2
    refine lba2 hent fun hwe hse => ?_
    have hwEq := memWidth_eq_of_beq hwe; have hsEq := memAddrSpec_eq_of_beq hse
    have hszSet : (st.loads.set! lid (w, src, true)).size = st.loads.size := by
      simp [Array.set!, Array.setIfInBounds, hlt]
    refine ⟨lid, src, rfl, rfl, rfl, rfl, Array.toList_push,
      hsz.1, hsz.2, fun _ h => h, hszSet ▸ Nat.le_refl _, fun i hi => ?_,
      ⟨[{ width := w, src := src, dst := dstAddr }], Array.toList_push⟩,
      fun di hdi => by
        rw [hdi] at hdstF; exact congrArg some (by simpa using hdstF : di = dstIdx).symm,
      fun hlu i hi hused => ?_⟩
    · dsimp only; rw [array_getD_setBang _ _ _ _ _ hlt]
      by_cases heq : i = lid
      · subst heq; rw [ite_eq_left rfl]; exact ⟨hwEq.symm, hsEq.symm⟩
      · rw [ite_eq_right heq]; exact ⟨rfl, rfl⟩
    · dsimp only at hi hused ⊢
      rw [hszSet] at hi; rw [array_getD_setBang _ _ _ _ _ hlt] at hused ⊢; rw [Array.toList_push]
      by_cases heq : i = lid
      · subst heq; rw [ite_eq_left rfl]
        exact ⟨{ width := w, src := src, dst := dstAddr },
          List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
      · rw [ite_eq_right heq] at hused ⊢
        obtain ⟨s, hsM, h1, h2⟩ := hlu i hi hused
        exact ⟨s, List.mem_append_left _ hsM, h1, h2⟩
  | _ => rw [hv] at hs1; cases hs1
private theorem trace_scaleOff {d a : Slot} {w? : Option MemWidth}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (match w?, st.slots.getD a.toNat .unk with
      | some w, .init idx => st.setSlot d (.byteOff w idx none false)
      | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _, _ => none) = some st') : SoaTraceStep ns st st' := by
  cases w? with
  | none => cases h
  | some w =>
    cases hv : st.slots.getD a.toNat .unk with
    | init _ | offIdx _ _ _ => rw [hv] at h; exact soaTraceStep_ofSet hsz h
    | _ => rw [hv] at h; cases h
private theorem trace_mkOff {sIdx d sA sB : Slot} {b32 : Bool}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) b32)
      else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) b32)
      else none) = some st') : SoaTraceStep ns st st' := by
  by_cases c1 : (sB == sIdx && sA != sIdx) = true
  · rw [ite_eq_left c1] at h; exact soaTraceStep_ofSet hsz h
  rw [ite_eq_right c1] at h; obtain ⟨_, h1⟩ := ite_none_elim h; exact soaTraceStep_ofSet hsz h1
private theorem trace_addM {sIdx d a b : Slot} {mask : UInt64}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : stepMemSoaSym sIdx st (.addM d a b mask) = some st') : SoaTraceStep ns st st' := by
  dsimp only [stepMemSoaSym] at h
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [ite_eq_left hm64] at h
    cases hva : st.slots.getD a.toNat .unk with
    | init sA =>
      rw [hva] at h; cases hvb : st.slots.getD b.toNat .unk with
      | byteOff _ _ _ _ => rw [hvb] at h; exact soaTraceStep_ofSet hsz h
      | init sB => rw [hvb] at h; dsimp only at h; exact trace_mkOff hsz h
      | _ => rw [hvb] at h; cases h
    | byteOff _ _ _ _ =>
      rw [hva] at h; cases hvb : st.slots.getD b.toNat .unk with
      | init _ => rw [hvb] at h; exact soaTraceStep_ofSet hsz h
      | _ => rw [hvb] at h; cases h
    | _ => rw [hva] at h; cases h
  rw [ite_eq_right hm64] at h; obtain ⟨_, h1⟩ := ite_none_elim h
  cases hva : st.slots.getD a.toNat .unk with
  | init sA =>
    rw [hva] at h1; cases hvb : st.slots.getD b.toNat .unk with
    | init sB => rw [hvb] at h1; exact trace_mkOff hsz h1
    | _ => rw [hvb] at h1; cases h1
  | _ => rw [hva] at h1; cases h1
private theorem trace_addI {sIdx d a : Slot} {imm mask : UInt64}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : stepMemSoaSym sIdx st (.addI d a imm mask) = some st') : SoaTraceStep ns st st' := by
  dsimp only [stepMemSoaSym] at h
  by_cases h1 : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [ite_eq_left h1] at h
    cases hv : st.slots.getD a.toNat .unk with
    | init _ => rw [hv] at h; exact soaTraceStep_ofSet hsz h
    | _ => rw [hv] at h; cases h
  rw [ite_eq_right h1] at h; obtain ⟨_, h⟩ := ite_none_elim h
  cases hv : st.slots.getD a.toNat .unk with
  | ptrAddr _ _ _ => rw [hv] at h; exact soaTraceStep_ofSet hsz h
  | _ => rw [hv] at h; cases h
private theorem trace_opt_ld {sIdx d : Slot} {w : MemWidth} {mask : UInt64}
    {o : Option (Slot × MemAddrSpec)} {f : MemAddrSpec → MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (if mask == w.loadMask then
      match o with | some (idx, addr) => stepMemSoaLoad sIdx st d w idx (f addr) | none => none
      else none) = some st') : SoaTraceStep ns st st' := by
  obtain ⟨_, h⟩ := ite_none_elim h
  cases ho : o with
  | none => rw [ho] at h; cases h
  | some p => rcases p with ⟨idx, addr⟩; rw [ho] at h; exact (stepMemSoaLoad_trace hsz h).2.2
private theorem trace_opt_st {v : Slot} {w : MemWidth}
    {o : Option (Slot × MemAddrSpec)} {f : MemAddrSpec → MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (h : (match o with | some (idx, addr) => stepMemSoaStore st w idx (f addr) v | none => none) =
      some st') : SoaTraceStep ns st st' := by
  cases ho : o with
  | none => rw [ho] at h; cases h
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [ho] at h
    obtain ⟨_, _, _, _, _, _, _, ht⟩ := stepMemSoaStore_props hsz h; exact ht
private theorem stepMemSoaSym_trace {sIdx : Slot} {ins : Instr}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSoaSym sIdx st ins = some st') : SoaTraceStep ns st st' := by
  cases ins <;> try exact opt_none_ne_some hstep
  case mov d a | zext d a =>
    dsimp only [stepMemSoaSym] at hstep
    by_cases hc : a.toNat < st.slots.size
    · rw [ite_eq_left hc] at hstep; exact soaTraceStep_ofSet hsz hstep
    · rw [ite_eq_right hc] at hstep; cases hstep
  case movI => dsimp only [stepMemSoaSym] at hstep; exact soaTraceStep_ofSet hsz hstep
  case trunc d a mask =>
    dsimp only [stepMemSoaSym] at hstep
    cases hv : st.slots.getD a.toNat .unk with
    | const _ => rw [hv] at hstep; exact soaTraceStep_ofSet hsz hstep
    | loaded _ _ _ =>
      rw [hv] at hstep; obtain ⟨_, h⟩ := ite_none_elim hstep; exact soaTraceStep_ofSet hsz h
    | _ => rw [hv] at hstep; cases hstep
  case shlI | mulI =>
    dsimp only [stepMemSoaSym] at hstep
    obtain ⟨_, h⟩ := ite_none_elim hstep; exact trace_scaleOff hsz h
  case addM => exact trace_addM hsz hstep
  case addI => exact trace_addI hsz hstep
  case ld1 | ld4 | ld8 | ld1x | ld4x | ld8x =>
    dsimp only [stepMemSoaSym] at hstep; exact trace_opt_ld (f := id) hsz hstep
  case ld1d | ld4d | ld8d =>
    dsimp only [stepMemSoaSym] at hstep; exact trace_opt_ld hsz hstep
  case st1 | st4 | st8 | st1x | st4x | st8x =>
    dsimp only [stepMemSoaSym] at hstep; exact trace_opt_st (f := id) hsz hstep
  case st1d | st4d | st8d =>
    dsimp only [stepMemSoaSym] at hstep; exact trace_opt_st hsz hstep
end TraceHelpers
private def asSoaJmp? : Instr → Option UInt32 | .jmp tgtPc => some tgtPc | _ => none
private theorem asSoaJmp?_some {ins : Instr} {tgtPc : UInt32} (h : asSoaJmp? ins = some tgtPc) :
    ins = .jmp tgtPc := by
  cases ins <;> first | exact opt_none_ne_some h | exact congrArg Instr.jmp (Option.some.inj h)
private theorem evalMemSoaBody_step_eq (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot)
    (stopOff : Nat) (stopAtExact : Bool) (f cur : Nat) (st : MemSoaSymState) :
    evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact (f + 1) cur st =
      if stopAtExact && cur == stopOff then some st
      else if stopAtExact && stopOff < cur then none
      else match slice[cur]? with
        | none => none
        | some ins =>
          match asSoaJmp? ins with
          | some tgtPc =>
            if !stopAtExact && fnEntry ≤ tgtPc.toNat && tgtPc.toNat - fnEntry == stopOff then
              some st
            else none
          | none =>
            match stepMemSoaSym sIdx st ins with
            | none => none
            | some st' =>
              evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st' := by
  dsimp only [evalMemSoaBody]
  split; · rfl
  split; · rfl
  cases slice[cur]? with
  | none => rfl
  | some ins => cases ins <;> rfl
private theorem evalMemSoaBody_trace {fnEntry stopOff fuel cur ns : Nat} {sIdx : Slot}
    {slice : Array Instr} {stopAtExact : Bool} {st stEnd : MemSoaSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    SoaTraceStep ns st stEnd := by
  induction fuel generalizing cur st with
  | zero => cases heval
  | succ f ih =>
    rw [evalMemSoaBody_step_eq] at heval
    by_cases h1 : (stopAtExact && cur == stopOff) = true
    · rw [ite_eq_left h1] at heval; cases Option.some.inj heval; exact soaTraceStep_refl hsz
    rw [ite_eq_right h1] at heval
    by_cases h2 : (stopAtExact && stopOff < cur) = true
    · rw [ite_eq_left h2] at heval; cases heval
    rw [ite_eq_right h2] at heval
    cases hget : slice[cur]? with
    | none => rw [hget] at heval; cases heval
    | some ins =>
      rw [hget] at heval; dsimp only at heval
      cases hj : asSoaJmp? ins with
      | some tgtPc =>
        rw [hj] at heval; obtain ⟨_, heq⟩ := ite_some_eq_some heval
        subst heq; exact soaTraceStep_refl hsz
      | none =>
        rw [hj] at heval; dsimp only at heval
        cases hst1 : stepMemSoaSym sIdx st ins with
        | none => rw [hst1] at heval; cases heval
        | some st1 =>
          rw [hst1] at heval; dsimp only at heval
          have ht1 := stepMemSoaSym_trace hsz hst1
          exact soaTraceStep_trans ht1 (ih ⟨ht1.1, ht1.2.1⟩ heval)
private theorem stepMemSoaRotLatchSym_trace {ns : Nat} {linfo : MemRotLatchInfo}
    {stBody stEnd : MemSoaSymState} (hsz : stBody.slots.size = ns ∧ stBody.written.size = ns)
    (hs : stepMemSoaRotLatchSym linfo stBody = some stEnd) : SoaTraceStep ns stBody stEnd := by
  unfold stepMemSoaRotLatchSym at hs
  cases hinc : linfo.isIncJlt with
  | true =>
    rw [hinc, ite_eq_left rfl] at hs
    obtain ⟨_, hs1⟩ := ite_none_elim hs; exact soaTraceStep_ofSet hsz hs1
  | false =>
    rw [hinc, ite_eq_right (by decide)] at hs
    cases hhc : linfo.hCmp? with
    | none => rw [hhc] at hs; cases Option.some.inj hs; exact soaTraceStep_refl hsz
    | some _ => rw [hhc] at hs; exact soaTraceStep_ofSet hsz hs

/-! ## 3. Straight-Line Symbolic Body Simulation (`stepMemSoaSym_exec`, `evalMemSoaBody_exec`) -/
private def SoaIterCtxOk (k n : Nat) (sIdx dstIdx : Slot) (hi0 mem0 : ByteArray)
    (allStreams : List SoaStreamDesc) (allRes : List SoaResolved) : Prop :=
  SoaResolvedValid allRes n mem0.size ∧
  k < n ∧
  allStreams.length = allRes.length ∧
  ∀ (idx : Nat) (hs : idx < allStreams.length) (hr : idx < allRes.length),
    let s := allStreams[idx]'hs
    let r := allRes[idx]'hr
    r.w = s.width ∧
    (evalAddrSlotD s.width s.src hi0 (getSlotD hi0 sIdx)).toUSize =
      USize.ofNat (r.src + k * r.w.bytes) ∧
    (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes ∧
    r.src + k * r.w.bytes + r.w.bytes ≤ mem0.size ∧
    (evalAddrSlotD s.width s.dst hi0 (getSlotD hi0 dstIdx)).toUSize =
      USize.ofNat (r.dst + k * r.w.bytes) ∧
    (USize.ofNat (r.dst + k * r.w.bytes)).toNat = r.dst + k * r.w.bytes ∧
    r.dst + k * r.w.bytes + r.w.bytes ≤ mem0.size
private def MemSoaSymInv (ns k : Nat) (sIdx dstIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) (allStreams : List SoaStreamDesc)
    (allRes : List SoaResolved) (st : MemSoaSymState) (hi mem : ByteArray) : Prop :=
  st.slots.size = ns ∧
  st.written.size = ns ∧
  hi.size = hi0.size ∧
  mem.size = mem0.size ∧
  (∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    getSlotD hi s = getSlotD hi0 s) ∧
  (∀ s : Slot, s.toNat < ns →
    MemSoaSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (getSlotD hi s)) ∧
  (∀ di, st.dstIdx? = some di → di = dstIdx) ∧
  (∀ sfx, allStreams = st.streams.toList ++ sfx →
    let doneN := st.streams.size
    let rsDone := allRes.take doneN
    let rsRem  := allRes.drop doneN
    ∀ j (hj : j < mem0.size) (hj' : j < mem.size),
      mem[j]'hj' = soaTargetByte mem0 j hj (rsDone.map (·, k + 1) ++ rsRem.map (·, k)))
private def mkLdDisp (w : MemWidth) (d b : Slot) (disp mask : UInt64) : Instr :=
  match w with
  | .w1 => .ld1d d b disp mask | .w4 => .ld4d d b disp mask | .w8 => .ld8d d b disp mask
private def mkStDisp (w : MemWidth) (v b : Slot) (disp : UInt64) : Instr :=
  match w with | .w1 => .st1d v b disp | .w4 => .st4d v b disp | .w8 => .st8d v b disp
private def mkLdIdx (w : MemWidth) (d b i : Slot) (disp mask : UInt64) : Instr :=
  match w with
  | .w1 => .ld1x d b i disp mask | .w4 => .ld4x d b i disp mask | .w8 => .ld8x d b i disp mask
private def mkStIdx (w : MemWidth) (v b i : Slot) (disp : UInt64) : Instr :=
  match w with
  | .w1 => .st1x v b i disp | .w4 => .st4x v b i disp | .w8 => .st8x v b i disp
private theorem ldDisp_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {d b : Slot} {disp mask : UInt64} {aU : USize}
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkLdDisp w d b disp mask),
      vmStep0 P pc hi mem hmem hhi (mkLdDisp w d b disp mask) hins =
        .next (pc + 1) (Frame.set hi d (loadWidthBA w mem aU hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hd, hb, fun _ _ => by dsimp only; rw [haEq]; exact hfit⟩, ?_⟩ <;>
    dsimp only [mkLdDisp, vmStep0, VM.stepSafeAux, loadWidthBA]
  · rw [ld1_off_congr haEq _ (Nat.lt_of_succ_le hfit)]
  · rw [ld4_off_congr haEq _ hfit]
  · rw [ld8_off_congr haEq _ hfit]
private theorem stDisp_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {v b : Slot} {disp : UInt64} {aU : USize}
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkStDisp w v b disp),
      vmStep0 P pc hi mem hmem hhi (mkStDisp w v b disp) hins =
        .next (pc + 1) hi (storeWidthBA w mem aU (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hv, hb, fun _ _ => by dsimp only; rw [haEq]; exact hfit⟩, ?_⟩ <;>
    dsimp only [mkStDisp, vmStep0, VM.stepSafeAux, storeWidthBA] <;>
    (try simp only [Bool.false_eq_true, ↓reduceDIte]) <;>
    rw [getSlotD_eq hv hhi] <;> congr 1
  · exact st1_off_congr haEq _ (Nat.lt_of_succ_le hfit)
  · exact st4_off_congr haEq _ hfit
  · exact st8_off_congr haEq _ hfit
private theorem ldIdx_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {d b i : Slot} {disp mask : UInt64} {aU : USize}
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) +
      disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkLdIdx w d b i disp mask),
      vmStep0 P pc hi mem hmem hhi (mkLdIdx w d b i disp mask) hins =
        .next (pc + 1) (Frame.set hi d (loadWidthBA w mem aU hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes, MemWidth.shift] at hfit haEq
  · rw [show (0 : UInt8).toUInt64 = 0 from rfl, u64_shl0] at haEq
    exact ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact Nat.lt_of_succ_le hfit⟩, by
      dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]
      rw [ld1_off_congr haEq _ (Nat.lt_of_succ_le hfit)]⟩
  · rw [show (2 : UInt8).toUInt64 = 2 from rfl] at haEq
    exact ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact hfit⟩, by
      dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld4_off_congr haEq _ hfit]⟩
  · rw [show (3 : UInt8).toUInt64 = 3 from rfl] at haEq
    exact ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact hfit⟩, by
      dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld8_off_congr haEq _ hfit]⟩
private theorem stIdx_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {v b i : Slot} {disp : UInt64} {aU : USize}
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) +
      disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkStIdx w v b i disp),
      vmStep0 P pc hi mem hmem hhi (mkStIdx w v b i disp) hins =
        .next (pc + 1) hi (storeWidthBA w mem aU (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes, MemWidth.shift] at hfit haEq
  · rw [show (0 : UInt8).toUInt64 = 0 from rfl, u64_shl0] at haEq
    exact ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact Nat.lt_of_succ_le hfit⟩, by
      dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
      rw [getSlotD_eq hv hhi]; congr 1; exact st1_off_congr haEq _ (Nat.lt_of_succ_le hfit)⟩
  · rw [show (2 : UInt8).toUInt64 = 2 from rfl] at haEq
    exact ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact hfit⟩, by
      dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [getSlotD_eq hv hhi]; congr 1; exact st4_off_congr haEq _ hfit⟩
  · rw [show (3 : UInt8).toUInt64 = 3 from rfl] at haEq
    exact ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; exact hfit⟩, by
      dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [getSlotD_eq hv hhi]; congr 1; exact st8_off_congr haEq _ hfit⟩
section SymExec
variable {P : Prog} {ns k n : Nat} {sIdx dstIdx : Slot} {pc : USize}
  {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
  {allStreams : List SoaStreamDesc} {allRes : List SoaResolved} {st st' : MemSoaSymState}
private abbrev SoaStepOut (P : Prog) (ns k : Nat) (sIdx dstIdx : Slot) (pc : USize)
    (hi0 hi mem0 mem : ByteArray) (hmem0 : mem0.size < USize.size)
    (allStreams : List SoaStreamDesc) (allRes : List SoaResolved) (st' : MemSoaSymState) : Prop :=
  ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st' hi' mem'
private theorem initMemSoaSymState_inv {hCmp? : Option Slot}
    (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size) (hmemSz : mem.size = mem0.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → getSlotD hi s = getSlotD hi0 s)
    (hmem0Inv : ∀ j (hj : j < mem0.size),
      mem[j]'(hmemSz ▸ hj) = soaTargetByte mem0 j hj (allRes.map (·, k))) :
    MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes
      (initMemSoaSymState ns hCmp?) hi mem := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs hnsLe)])
  have hofFnGet : ∀ v,
      (Array.ofFn (n := ns) fun s => MemSoaSymVal.init (UInt16.ofNat s.val)).getD v .unk =
        if v < ns then .init (UInt16.ofNat v) else .unk := fun v => by
    by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
  have hofSz := @Array.size_ofFn _ ns (fun s => MemSoaSymVal.init (UInt16.ofNat s.val))
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  cases hCmp? with
  | none =>
    refine ⟨hofSz, hrepSz, hhiSz, hmemSz, fun s hs _ => hagree s hs (by simp),
      fun s hs => ?_, (fun _ h => by cases h), fun _ _ j hj _ => hmem0Inv j hj⟩
    unfold initMemSoaSymState; dsimp only; rw [hofFnGet, ite_eq_left hs, hbase s hs]
    exact ⟨hs, hagree s hs (by simp)⟩
  | some hcp =>
    unfold initMemSoaSymState; dsimp only
    by_cases hlt : hcp.toNat < ns
    · rw [ite_eq_left hlt]
      refine ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt],
        by simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt],
        hhiSz, hmemSz, fun s hs hunwr => ?_, fun s hs => ?_,
        (fun _ h => by cases h), fun _ _ j hj _ => hmem0Inv j hj⟩
      · rw [array_getD_setBang _ _ _ _ _ (hrepSz.symm ▸ hlt)] at hunwr
        have hne : s ≠ hcp := fun h => by subst h; simp at hunwr
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      · rw [array_getD_setBang _ _ _ _ _ (hofSz.symm ▸ hlt)]
        by_cases heq : s.toNat = hcp.toNat
        · rw [ite_eq_left heq]; trivial
        · rw [ite_eq_right heq, hofFnGet, ite_eq_left hs, hbase s hs]
          exact ⟨hs, hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)⟩
    · rw [ite_eq_right hlt]
      refine ⟨hofSz, hrepSz, hhiSz, hmemSz,
        fun s hs _ => hagree s hs (fun h => hlt (Option.some.inj h ▸ hs)), fun s hs => ?_,
        (fun _ h => by cases h), fun _ _ j hj _ => hmem0Inv j hj⟩
      rw [hofFnGet, ite_eq_left hs, hbase s hs]
      exact ⟨hs, hagree s hs (fun h => hlt (Option.some.inj h ▸ hs))⟩
private theorem memSoaSymInv_setSlot {d : Slot} {sv : MemSoaSymVal} {v : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hset : st.setSlot d sv = some st') (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd := slotOk_of_lt (hinv.2.2.1.symm ▸ hns) (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hset).1
    MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st'
      (Frame.set hi d v hd (hinv.2.2.1.symm ▸ hhi0)) mem := by
  obtain ⟨hsl, hwr, hhiSz, hmemSz, hunwr, hsem0, hdiC, hmemI⟩ := hinv
  obtain ⟨hdLt, hs1, hs2, _, hdi, hstr, hgS, hgW⟩ := soaSetSlot_props ⟨hsl, hwr⟩ hset
  have hhi : hi.size < USize.size := hhiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hhiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, (Frame.set_size ..).trans hhiSz, hmemSz,
    fun s hs hu => ?_, fun s hs => ?_, fun di h => hdiC di (hdi.symm.trans h),
    fun sfx hsfx => by rw [hstr] at hsfx ⊢; exact hmemI sfx hsfx⟩
  · rw [hgW] at hu
    have hne : s ≠ d := fun h => by subst h; simp at hu
    rw [ite_eq_right (fun h => hne (UInt16.toNat.inj h))] at hu
    rw [getSlotD_set_ne hd hhi hne]; exact hunwr s hs hu
  · rw [hgS]
    by_cases heq : s.toNat = d.toNat
    · have hsd : s = d := UInt16.toNat.inj heq
      subst hsd; rw [ite_eq_left rfl, getSlotD_set_same hd hhi]; exact hsem
    · have hne : s ≠ d := fun h => heq (congrArg UInt16.toNat h)
      rw [ite_eq_right heq, getSlotD_set_ne hd hhi hne]; exact hsem0 s hs
private theorem memSoaSymInv_reg_step {d : Slot} {ins : Instr} {sv : MemSoaSymVal} {v : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hset : st.setSlot d sv = some st') (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hvm : ∀ (hd : Frame.SlotOk hi d) (hmem' : mem.size < USize.size)
        (hhi' : hi.size < USize.size),
      vmStep0 P pc hi mem hmem' hhi' ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi') mem ⟨[], [], 0, 0⟩) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hd := slotOk_of_lt (hinv.2.2.1.symm ▸ hns) (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hset).1
  have hhi : hi.size < USize.size := hinv.2.2.1.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.2.2.2.1.symm ▸ hmem0
  exact ⟨_, mem, .one hpc hmem hhi hcode hcr hins (hvm hd hmem hhi),
    memSoaSymInv_setSlot hns hhi0 hinv hset hsem⟩
private theorem resolveSoaPtr?_sem {w : MemWidth} {sv : MemSoaSymVal} {v : UInt64}
    {idx : Slot} {addr : MemAddrSpec} (hr : resolveSoaPtr? w sv = some (idx, addr))
    (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (getSlotD hi0 idx) := by
  unfold resolveSoaPtr? at hr
  cases sv with
  | ptrAddr w' idx' addr' =>
    obtain ⟨hw, hr1⟩ := ite_none_elim hr
    rcases Prod.mk.inj (Option.some.inj hr1) with ⟨rfl, rfl⟩
    cases memWidth_eq_of_beq hw; exact hsem
  | offIdx idx' sOff? off32 =>
    cases w with
    | w1 =>
      cases sOff? with
      | none => cases hr
      | some base =>
        cases off32 with
        | true => cases hr
        | false =>
          rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩
          refine ⟨hsem.1, hsem.2.1, (fun _ h => by cases h), ?_⟩
          rw [hsem.2.2]; unfold evalAddrSlotD evalMemAddr; simp [MemWidth.shift]
    | w4 => cases sOff? <;> cases off32 <;> cases hr
    | w8 => cases sOff? <;> cases off32 <;> cases hr
  | _ => cases hr
private theorem resolveSoaIndexedAddr?_sem {b i idx : Slot} {disp : UInt64} {addr : MemAddrSpec}
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hr : resolveSoaIndexedAddr? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧
    ∀ w : MemWidth,
      getSlotD hi b + (getSlotD hi i <<< w.shift.toUInt64) + disp =
        evalAddrSlotD w addr hi0 (getSlotD hi0 idx) := by
  unfold resolveSoaIndexedAddr? at hr
  cases hb : st.slots.getD b.toNat .unk with
  | init base =>
    rw [hb] at hr
    have hbLt : b.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hB := hinv.2.2.2.2.2.1 b hbLt; rw [hb] at hB
    cases hiS : st.slots.getD i.toNat .unk with
    | init idx' =>
      rw [hiS] at hr; rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩
      have hiLt : i.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hiS]; intro h; cases h)
      have hI := hinv.2.2.2.2.2.1 i hiLt; rw [hiS] at hI
      exact ⟨hbLt, hiLt, fun _ => by rw [hB.2, hI.2]; unfold evalAddrSlotD evalMemAddr; rfl⟩
    | offIdx idx' sOff? off32 =>
      rw [hiS] at hr; rcases Prod.mk.inj (Option.some.inj hr) with ⟨rfl, rfl⟩
      have hiLt : i.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hiS]; intro h; cases h)
      have hI := hinv.2.2.2.2.2.1 i hiLt; rw [hiS] at hI
      refine ⟨hbLt, hiLt, fun _ => ?_⟩
      rw [hB.2]; unfold evalAddrSlotD evalMemAddr
      cases sOff? with | none => rw [hI.2] | some _ => rw [hI.2.2]
    | _ => rw [hiS] at hr; cases hr
  | _ => rw [hb] at hr; cases hr
private theorem soaIterCtx_find_src (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
    {w : MemWidth} {src : MemAddrSpec} (hmemS : ∃ s ∈ allStreams, s.width = w ∧ s.src = src) :
    ∃ r ∈ allRes, r.w = w ∧
      (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize =
        USize.ofNat (r.src + k * r.w.bytes) ∧
      (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes ∧
      r.src + k * r.w.bytes + r.w.bytes ≤ mem0.size := by
  obtain ⟨s, hs, rfl, rfl⟩ := hmemS
  obtain ⟨idx, hidx, hsEq⟩ := List.mem_iff_getElem.mp hs
  have hidxR : idx < allRes.length := hctx.2.2.1 ▸ hidx
  have hm := hctx.2.2.2 idx hidx hidxR; dsimp only at hm; rw [hsEq] at hm
  exact ⟨allRes[idx]'hidxR, List.getElem_mem hidxR, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
private theorem exec_soa_load_common {d idx : Slot} {w : MemWidth} {src : MemAddrSpec} {ins : Instr}
    (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hld : stepMemSoaLoad sIdx st d w idx src = some st')
    (hsrcInAll : ∃ s ∈ allStreams, s.width = w ∧ s.src = src)
    (hsfx : ∃ sfx, allStreams = st.streams.toList ++ sfx)
    (hvm : idx = sIdx → ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size)
        (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& w.loadMask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  obtain ⟨hidxEq, _, _⟩ := stepMemSoaLoad_trace ⟨hinv.1, hinv.2.1⟩ hld
  have hset : MemSoaSymState.setSlot { st with loads := st.loads.push (w, src, false) } d
      (.loaded st.loads.size w src) = some st' := (ite_none_elim hld).2
  obtain ⟨r, hrMem, hrW, haEq, huszNat, hrFit0⟩ := soaIterCtx_find_src hctx hsrcInAll
  have hfit0 : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
      w.bytes ≤ mem0.size := by rw [haEq, huszNat, ← hrW]; exact hrFit0
  have hhi : hi.size < USize.size := hinv.2.2.1.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.2.2.2.1.symm ▸ hmem0
  obtain ⟨hdLt, _⟩ := soaSetSlot_props
    (st := { st with loads := st.loads.push (w, src, false) }) ⟨hinv.1, hinv.2.1⟩ hset
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.2.2.1.symm ▸ hns) hdLt
  obtain ⟨hins, hstep⟩ := hvm hidxEq hd hmem hhi (hinv.2.2.2.1 ▸ hfit0)
  obtain ⟨sfx, hsfxEq⟩ := hsfx
  have hldEq : loadWidthBA w mem (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
      (hinv.2.2.2.1 ▸ hfit0) hmem &&& w.loadMask =
      loadWidthBA w mem0 (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize hfit0 hmem0 := by
    rw [loadWidthBA_mask]; apply loadWidthBA_congr_bytes; intro b hb
    have hlt0 : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + b < mem0.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) hfit0
    rw [hinv.2.2.2.2.2.2.2 sfx hsfxEq _ hlt0]
    have hkLt := hctx.2.1
    have hmul : (k + 1) * r.w.bytes ≤ n * r.w.bytes := Nat.mul_le_mul_right r.w.bytes hkLt
    have hmulS : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul k r.w.bytes
    have haNat : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat =
        r.src + k * r.w.bytes := by rw [haEq, huszNat]
    have hbR : b < r.w.bytes := hrW.symm ▸ hb
    refine soaTargetByte_at_src hctx.1 ?_ hrMem hlt0
      ⟨haNat.symm ▸ Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), ?_⟩
    · intro p hp; rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1; exact ⟨List.mem_of_mem_take hq, hkLt⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
        exact ⟨List.mem_of_mem_drop hq, Nat.le_of_lt hkLt⟩
    · rw [haNat, Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hmulS.symm ▸ Nat.add_lt_add_left hbR _) _)
        (Nat.add_le_add_left hmul _)
  exact ⟨_, mem, .one hpc hmem hhi hcode hcr hins hstep,
    memSoaSymInv_setSlot hns hhi0 (st := { st with loads := st.loads.push (w, src, false) })
      hinv hset ⟨hfit0, hldEq⟩⟩
private theorem exec_soa_store_common {dstIdxCand v : Slot} {w : MemWidth}
    {dstAddr : MemAddrSpec} {ins : Instr}
    (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hst : stepMemSoaStore st w dstIdxCand dstAddr v = some st')
    (hdiEq : st'.dstIdx? = some dstIdx)
    (hsfx' : ∃ sfx', allStreams = st'.streams.toList ++ sfx')
    (hvm : dstIdxCand = dstIdx → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  obtain ⟨hslI, hwrI, hhiSzI, hmemSzI, hunwrI, hsemI, _, hmemInvI⟩ := hinv
  obtain ⟨lid, src, hvSlot, hsl, hwr, hdiCand, hstrPush, _⟩ :=
    stepMemSoaStore_props ⟨hslI, hwrI⟩ hst
  have hdiSame : dstIdxCand = dstIdx := Option.some.inj (hdiCand.symm.trans hdiEq)
  have hvLt : v.toNat < ns := hslI ▸ soaGetD_ne_unk_lt (by rw [hvSlot]; intro h; cases h)
  have hsemV := hsemI v hvLt; rw [hvSlot] at hsemV
  obtain ⟨hfitS0_raw, hvVal⟩ := hsemV; obtain ⟨sfx', hsfxEq'⟩ := hsfx'
  let curStream : SoaStreamDesc := { width := w, src := src, dst := dstAddr }
  have hsfxOld : allStreams = st.streams.toList ++ (curStream :: sfx') := by
    rw [hsfxEq', hstrPush, List.append_assoc]; rfl
  let idx := st.streams.size
  have hidxLen : st.streams.toList.length = idx := Array.length_toList
  have hidxS : idx < allStreams.length := by rw [hsfxOld, List.length_append, hidxLen]; simp
  have hidxR : idx < allRes.length := hctx.2.2.1 ▸ hidxS
  have hsAt : allStreams[idx]'hidxS = curStream := by
    have h1 : (st.streams.toList ++ (curStream :: sfx'))[st.streams.toList.length]'(by
        rw [List.length_append, List.length_cons]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)) =
        curStream := by rw [List.getElem_append_right (Nat.le_refl _)]; simp
    have hgetC : ∀ (xs ys : List SoaStreamDesc) (_ : xs = ys) (i j : Nat)
        (hiL : i < xs.length) (hjL : j < ys.length), i = j → xs[i]'hiL = ys[j]'hjL := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    exact (hgetC _ _ hsfxOld idx st.streams.toList.length hidxS _ hidxLen.symm).trans h1
  let r := allRes[idx]'hidxR
  have hm := hctx.2.2.2 idx hidxS hidxR; dsimp only at hm; rw [hsAt] at hm
  obtain ⟨hrW, haSrcEq, huszSrc, _, haDstEq, huszDst, hrFitD⟩ := hm
  dsimp only [curStream] at hrW haSrcEq haDstEq
  have hhi : hi.size < USize.size := hhiSzI.symm ▸ hhi0
  have hmem : mem.size < USize.size := hmemSzI.symm ▸ hmem0
  have hfitD_mem : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
      w.bytes ≤ mem.size := by rw [hmemSzI, haDstEq, huszDst, ← hrW]; exact hrFitD
  obtain ⟨hins, hstepVm⟩ := hvm hdiSame hvLt hmem hhi hfitD_mem
  have hsplitR : allRes = allRes.take idx ++ r :: allRes.drop (idx + 1) := by
    conv => lhs; rw [← List.take_append_drop idx allRes]
    rw [List.drop_eq_getElem_cons hidxR]
  have hdropR : allRes.drop idx = r :: allRes.drop (idx + 1) := List.drop_eq_getElem_cons hidxR
  have hmemOld := hmemInvI (curStream :: sfx') hsfxOld
  have hfitDR : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
      r.w.bytes ≤ mem.size := hrW.symm ▸ hfitD_mem
  have hfitSR : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
      r.w.bytes ≤ mem0.size := hrW.symm ▸ hfitS0_raw
  have hstepByte := soa_elem_copy_step hmem0 hctx.1 hctx.2.1
    (pre := (allRes.take idx).map (·, k + 1)) (post := (allRes.drop (idx + 1)).map (·, k))
    (r := r) (by simp [List.map_map, Function.comp_def, ← hsplitR])
    (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact hctx.2.1) hmemSzI
    (fun j hj => by
      have hm0 := hmemOld j hj (hmemSzI.symm ▸ hj)
      change _ = soaTargetByte _ _ _
        ((allRes.take idx).map (·, k + 1) ++ (allRes.drop idx).map (·, k)) at hm0
      rw [hdropR] at hm0; exact hm0)
    (dU := (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize)
    (sU := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize)
    (by rw [haDstEq, huszDst]) (by rw [haSrcEq, huszSrc]) hfitDR hfitSR
  have hstCongr : storeWidthBA w mem
      (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
      (getSlotD hi v) hfitD_mem hmem =
      storeWidthBA r.w mem (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
      (loadWidthBA r.w mem0 (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize hfitSR hmem0)
      hfitDR (hmemSzI ▸ hmem0) :=
    storeWidthBA_proof_irrel hrW.symm (hvVal.trans (loadWidthBA_proof_irrel hrW.symm))
  have htakeSucc : allRes.take (idx + 1) = allRes.take idx ++ [r] :=
    List.take_succ_eq_append_getElem hidxR
  have hszStr' : st'.streams.size = idx + 1 := by
    rw [← Array.length_toList, hstrPush, List.length_append, hidxLen]; simp
  refine ⟨hi, _, .one hpc hmem hhi hcode hcr hins hstepVm,
    hsl ▸ hslI, hwr ▸ hwrI, hhiSzI, hstCongr ▸ hstepByte.1,
    fun s hs hu => hunwrI s hs (hwr ▸ hu), fun s hs => hsl ▸ hsemI s hs,
    fun di h => Option.some.inj (hdiEq.symm.trans h) ▸ rfl, fun _ _ j hj _ => ?_⟩
  rw [ba_getElem_eq_of_eq hstCongr j _, hstepByte.2 j hj]
  change _ = soaTargetByte mem0 j hj
    ((allRes.take st'.streams.size).map (·, k + 1) ++ (allRes.drop st'.streams.size).map (·, k))
  rw [hszStr', htakeSucc, List.map_append]; simp [List.append_assoc]
section SymReg
variable (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hpc : pc.toNat < P.code.size)
  (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
include hns hhi0 hpc hinv
private theorem exec_soa_scale_step {d a : Slot} {w : MemWidth} {v1 : UInt64} {ins : Instr}
    (hcode : P.code[pc.toNat]'hpc = ins)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ha : Frame.SlotOk hi a)
        (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d v1 hd hhi) mem ⟨[], [], 0, 0⟩)
    (hv1 : v1 = getSlotD hi a <<< w.shift.toUInt64) (hcr : isCallOrRet ins = false)
    (hinner : (match some w, st.slots.getD a.toNat .unk with
      | some w, .init idx => st.setSlot d (.byteOff w idx none false)
      | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _, _ => none) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.2.2.1.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.2.2.2.1.symm ▸ hmem0
  cases hva : st.slots.getD a.toNat .unk with
  | init idx =>
    rw [hva] at hinner
    have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.2.2.2.2.2.1 a haLt; rw [hva] at hA
    have hdLt := (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hinner).1
    obtain ⟨hins, hvm⟩ := hmk (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt) hmem hhi
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode hcr hinv hinner
      ⟨hA.1, by rw [hv1, hA.2]⟩ hins (fun _ _ _ => hvm)
  | offIdx idx sOff? off32 =>
    rw [hva] at hinner
    have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.2.2.2.2.2.1 a haLt; rw [hva] at hA
    have hdLt := (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hinner).1
    obtain ⟨hins, hvm⟩ := hmk (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt) hmem hhi
    refine memSoaSymInv_reg_step hns hhi0 hpc hcode hcr hinv hinner ?_ hins (fun _ _ _ => hvm)
    cases sOff? with
    | none => exact ⟨hA.1, by rw [hv1, hA.2]⟩
    | some _ => exact ⟨hA.1, hA.2.1, by rw [hv1, hA.2.2]⟩
  | _ => rw [hva] at hinner; cases hinner
private theorem exec_soa_addM_go {d a b : Slot} {mask : UInt64} {sv : MemSoaSymVal}
    (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (haLt : a.toNat < ns) (hbLt : b.toNat < ns) (hset : st.setSlot d sv = some st')
    (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask)) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
    ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hset).1,
      slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
    (fun _ _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
        ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
private theorem exec_soa_addM_bo {d a b s1 s2 base idx : Slot} {w : MemWidth}
    {sOff? : Option Slot} {off32 : Bool} {mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .addM d a b mask) (hmEq : mask = 0xffffffffffffffff)
    (hs1 : st.slots.getD s1.toNat .unk = .init base)
    (hs2 : st.slots.getD s2.toNat .unk = .byteOff w idx sOff? off32)
    (hor : (s1 = a ∧ s2 = b) ∨ (s1 = b ∧ s2 = a))
    (hset : st.setSlot d (.ptrAddr w idx ⟨base, sOff?, off32, 0⟩) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hs1Lt : s1.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hs1]; intro h; cases h)
  have hs2Lt : s2.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hs2]; intro h; cases h)
  have hS1 := hinv.2.2.2.2.2.1 s1 hs1Lt; rw [hs1] at hS1
  have hS2 := hinv.2.2.2.2.2.1 s2 hs2Lt; rw [hs2] at hS2
  have hab : a.toNat < ns ∧ b.toNat < ns ∧
      getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hs1Lt, hs2Lt, rfl⟩
    · exact ⟨hs2Lt, hs1Lt, UInt64.add_comm ..⟩
  refine exec_soa_addM_go hns hhi0 hpc hinv hcode hab.1 hab.2.1 hset ?_
  rw [hmEq, u64_and_all1]
  cases sOff? with
  | none =>
    exact ⟨hS2.1, hS1.1, (fun _ h => by cases h), by
      unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2]; simp⟩
  | some _ =>
    exact ⟨hS2.1, hS1.1, (fun _ h => by cases h; exact hS2.2.1), by
      unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2.2]; simp⟩
private theorem exec_soa_addM_ii {d a b sA sB : Slot} (off32 : Bool) {mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hmEq : mask = (if off32 then 0xffffffff else 0xffffffffffffffff))
    (hva : st.slots.getD a.toNat .unk = .init sA) (hvb : st.slots.getD b.toNat .unk = .init sB)
    (hst : (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
      else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
      else none) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
  have hbLt : b.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hvb]; intro h; cases h)
  have hA := hinv.2.2.2.2.2.1 a haLt; rw [hva] at hA
  have hB := hinv.2.2.2.2.2.1 b hbLt; rw [hvb] at hB
  by_cases hc1 : (sB == sIdx && sA != sIdx) = true
  · rw [ite_eq_left hc1] at hst; cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc1).1
    exact exec_soa_addM_go hns hhi0 hpc hinv hcode haLt hbLt hst
      ⟨hB.1, hA.1, by rw [hA.2, hB.2, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
  rw [ite_eq_right hc1] at hst; obtain ⟨hc2, hst1⟩ := ite_none_elim hst
  cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc2).1
  exact exec_soa_addM_go hns hhi0 hpc hinv hcode haLt hbLt hst1
    ⟨hA.1, hB.1, by rw [hA.2, hB.2, UInt64.add_comm, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
private theorem exec_soa_addM_step {d a b : Slot} {mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hstep : stepMemSoaSym sIdx st (.addM d a b mask) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  dsimp only [stepMemSoaSym] at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [ite_eq_left hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk with
    | init sA =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk with
      | init sB =>
        rw [hvb] at hstep; dsimp only at hstep
        exact exec_soa_addM_ii hns hhi0 hpc hinv false hcode hmEq hva hvb hstep
      | byteOff _ _ _ _ =>
        rw [hvb] at hstep
        exact exec_soa_addM_bo hns hhi0 hpc hinv hcode hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
      | _ => rw [hvb] at hstep; cases hstep
    | byteOff _ _ _ _ =>
      rw [hva] at hstep; cases hvb : st.slots.getD b.toNat .unk with
      | init _ =>
        rw [hvb] at hstep
        exact exec_soa_addM_bo hns hhi0 hpc hinv hcode hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
      | _ => rw [hvb] at hstep; cases hstep
    | _ => rw [hva] at hstep; cases hstep
  rw [ite_eq_right hm64] at hstep; obtain ⟨hm32, hstep1⟩ := ite_none_elim hstep
  cases hva : st.slots.getD a.toNat .unk with
  | init sA =>
    rw [hva] at hstep1; cases hvb : st.slots.getD b.toNat .unk with
    | init sB =>
      rw [hvb] at hstep1
      exact exec_soa_addM_ii hns hhi0 hpc hinv true hcode (beq_iff_eq.mp hm32) hva hvb hstep1
    | _ => rw [hvb] at hstep1; cases hstep1
  | _ => rw [hva] at hstep1; cases hstep1
private theorem exec_soa_addI_step {d a : Slot} {imm mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hstep : stepMemSoaSym sIdx st (.addI d a imm mask) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  dsimp only [stepMemSoaSym] at hstep
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [ite_eq_left hinc] at hstep; refine lba2 hinc fun himm hm => ?_
    cases beq_iff_eq.mp himm
    cases hva : st.slots.getD a.toNat .unk with
    | init idx =>
      rw [hva] at hstep
      have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.2.2.2.2.2.1 a haLt; rw [hva] at hA
      have hstepEq : (getSlotD hi0 idx + 1) &&& mask =
          stepMemIdx (mask == 0xffffffff) (getSlotD hi0 idx) := by
        rcases (Bool.or_eq_true ..).mp hm with h64 | h32
        · cases beq_iff_eq.mp h64; unfold stepMemIdx; rw [u64_and_all1]; rfl
        · cases beq_iff_eq.mp h32; rfl
      refine memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨hA.1, hstepEq⟩
        ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hstep).1,
          slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2])
    | _ => rw [hva] at hstep; cases hstep
  rw [ite_eq_right hinc] at hstep
  obtain ⟨hm64, hstep1⟩ := ite_none_elim hstep; have hmEq := beq_iff_eq.mp hm64
  cases hva : st.slots.getD a.toNat .unk with
  | ptrAddr w idx addr =>
    rw [hva] at hstep1
    have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.2.2.2.2.2.1 a haLt; rw [hva] at hA
    refine memSoaSymInv_reg_step (v := getSlotD hi a + imm) hns hhi0 hpc hcode rfl hinv hstep1
      ⟨hA.1, hA.2.1, hA.2.2.1, by
        rw [hA.2.2.2]; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
      ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hstep1).1,
        slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
  | _ => rw [hva] at hstep1; cases hstep1
end SymReg
private theorem soa_ptrEq {a idx : Slot} {w : MemWidth} {addr : MemAddrSpec}
    (hnsHi : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hr : resolveSoaPtr? w (st.slots.getD a.toNat .unk) = some (idx, addr)) :
    ∃ ha : Frame.SlotOk hi a,
      (Frame.get hi a ha hhi).toUSize = (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize := by
  have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
  exact ⟨slotOk_of_lt hnsHi haLt, by
    rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi,
      (resolveSoaPtr?_sem hr (hinv.2.2.2.2.2.1 a haLt)).2.2.2]⟩
private theorem soa_dispEq {b idx : Slot} {w : MemWidth} {disp : UInt64} {addr : MemAddrSpec}
    (hnsHi : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hr : resolveSoaPtr? w (st.slots.getD b.toNat .unk) = some (idx, addr)) :
    ∃ hb : Frame.SlotOk hi b,
      (Frame.get hi b hb hhi + disp).toUSize =
        (evalAddrSlotD w { addr with disp := addr.disp + disp } hi0 (getSlotD hi0 idx)).toUSize :=
  by
  have hbLt : b.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
  exact ⟨slotOk_of_lt hnsHi hbLt, by
    rw [← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi,
      (resolveSoaPtr?_sem hr (hinv.2.2.2.2.2.1 b hbLt)).2.2.2]
    congr 1; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
private theorem soa_idxEq {b i idx : Slot} {w : MemWidth} {disp : UInt64} {addr : MemAddrSpec}
    (hnsHi : ns * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hr : resolveSoaIndexedAddr? st b i disp = some (idx, addr)) :
    ∃ (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i),
      (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) + disp).toUSize =
        (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize := by
  have hix := resolveSoaIndexedAddr?_sem hinv hr
  exact ⟨slotOk_of_lt hnsHi hix.1, slotOk_of_lt hnsHi hix.2.1, by
    rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
      ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2 w]⟩
private theorem soa_ldSrcIn {d idx : Slot} {w : MemWidth} {src : MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hldsOk : ∀ i, i < st'.loads.size →
      let e := st'.loads.getD i (.w1, default, false)
      ∃ s ∈ allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hld : stepMemSoaLoad sIdx st d w idx src = some st') :
    ∃ s ∈ allStreams, s.width = w ∧ s.src = src := by
  obtain ⟨_, hpush, _⟩ := stepMemSoaLoad_trace hsz hld
  have hlt : st.loads.size < st'.loads.size := by
    rw [hpush, Array.size_push]; exact Nat.lt_succ_self _
  simpa [hpush, Array.getD, Array.size_push, Nat.lt_succ_self] using hldsOk st.loads.size hlt
private theorem soa_storeDi {idx v : Slot} {w : MemWidth} {da : MemAddrSpec}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hdiOk : ∀ di, st'.dstIdx? = some di → di = dstIdx)
    (hres : stepMemSoaStore st w idx da v = some st') : st'.dstIdx? = some dstIdx := by
  obtain ⟨_, _, _, _, _, hdiS, _, _⟩ := stepMemSoaStore_props hsz hres
  rw [hdiOk idx hdiS] at hdiS; exact hdiS
section SymLdSt
variable (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
  (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hpc : pc.toNat < P.code.size)
  (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
include hctx hns hhi0 hpc hinv
private theorem exec_soa_ld_any {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {o : Option (Slot × MemAddrSpec)} {f : MemAddrSpec → MemAddrSpec}
    (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hldsOk : ∀ i, i < st'.loads.size → let e := st'.loads.getD i (.w1, default, false)
      ∃ s ∈ allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hsfx : ∃ sfx, allStreams = st.streams.toList ++ sfx)
    (hres : (if mask == w.loadMask then
      match o with | some (idx, addr) => stepMemSoaLoad sIdx st d w idx (f addr) | none => none
      else none) = some st')
    (hvm : ∀ addr, o = some (sIdx, addr) → mask = w.loadMask →
      ∀ (hd : Frame.SlotOk hi d) (hmem' : mem.size < USize.size) (hhi' : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem' hhi' ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem' &&&
            w.loadMask) hd hhi') mem ⟨[], [], 0, 0⟩) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  obtain ⟨hm, hres1⟩ := ite_none_elim hres; have hmEq := beq_iff_eq.mp hm
  cases hr : o with
  | none => rw [hr] at hres1; cases hres1
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at hres1
    exact exec_soa_load_common hctx hns hhi0 hpc hcode hcr hinv hres1
      (soa_ldSrcIn ⟨hinv.1, hinv.2.1⟩ hldsOk hres1) hsfx fun hidx hd hmem' hhi' hfit =>
        hvm addr (hidx ▸ hr) hmEq hd hmem' hhi' hfit
omit hns in
private theorem exec_soa_st_any {v : Slot} {w : MemWidth} {ins : Instr}
    {o : Option (Slot × MemAddrSpec)} {f : MemAddrSpec → MemAddrSpec}
    (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hdiOk : ∀ di, st'.dstIdx? = some di → di = dstIdx)
    (hsfx' : ∃ sfx', allStreams = st'.streams.toList ++ sfx')
    (hres : (match o with | some (idx, addr) => stepMemSoaStore st w idx (f addr) v | none => none)
      = some st')
    (hvm : ∀ addr, o = some (dstIdx, addr) → v.toNat < ns →
      ∀ (hmem' : mem.size < USize.size) (hhi' : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem' hhi' ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 dstIdx)).toUSize
            (getSlotD hi v) hfit hmem') ⟨[], [], 0, 0⟩) :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  cases hr : o with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr⟩; rw [hr] at hres
    exact exec_soa_store_common hctx hhi0 hpc hcode hcr hinv hres
      (soa_storeDi ⟨hinv.1, hinv.2.1⟩ hdiOk hres) hsfx' fun hidx hvL hmem' hhi' hfit =>
        hvm addr (hidx ▸ hr) hvL hmem' hhi' hfit
end SymLdSt
section SymReg2
variable (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hpc : pc.toNat < P.code.size)
  (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
include hns hhi0 hpc hinv
private theorem exec_soa_copy {d a : Slot} {ins : Instr}
    (hcode : P.code[pc.toNat]'hpc = ins) (hnc : isCallOrRet ins = false)
    (hvm : ∀ (hd : Frame.SlotOk hi d) (_ha : Frame.SlotOk hi a),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins, ∀ hmem' hhi',
        vmStep0 P pc hi mem hmem' hhi' ins hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩)
    (hst : (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk)
      else none) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  by_cases ha : a.toNat < st.slots.size; rotate_left; · rw [ite_eq_right ha] at hst; cases hst
  rw [ite_eq_left ha] at hst
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  have haLt : a.toNat < ns := hinv.1 ▸ ha
  have hdLt := (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hst).1
  obtain ⟨hok, hvmEq⟩ := hvm (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt)
  exact memSoaSymInv_reg_step hns hhi0 hpc hcode hnc hinv hst (hinv.2.2.2.2.2.1 a haLt) hok
    (fun _ hmem' hhi' => hvmEq hmem' hhi')
private theorem exec_soa_trunc {d a : Slot} {mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .trunc d a mask)
    (hstep : stepMemSoaSym sIdx st (.trunc d a mask) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  dsimp only [stepMemSoaSym] at hstep
  cases hv : st.slots.getD a.toNat .unk with
  | const c =>
    rw [hv] at hstep
    have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hv]; intro h; cases h)
    have hA := hinv.2.2.2.2.2.1 a haLt; rw [hv] at hA
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep rfl
      ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hstep).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA])
  | loaded lid w src =>
    rw [hv] at hstep; obtain ⟨hm, hstep⟩ := ite_none_elim hstep
    have haLt : a.toNat < ns := hinv.1 ▸ soaGetD_ne_unk_lt (by rw [hv]; intro h; cases h)
    have hA := hinv.2.2.2.2.2.1 a haLt; rw [hv] at hA
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep hA
      ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hstep).1, slotOk_of_lt hnsHi haLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, beq_iff_eq.mp hm, loadWidthBA_mask])
  | _ => rw [hv] at hstep; cases hstep
private theorem exec_soa_scale_w48 {d a : Slot} {v1 : UInt64} {ins : Instr} {c4 c8 : Bool}
    (hcode : P.code[pc.toNat]'hpc = ins) (hcr : isCallOrRet ins = false)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ha : Frame.SlotOk hi a)
        (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d v1 hd hhi) mem ⟨[], [], 0, 0⟩)
    (hv4 : c4 = true → v1 = getSlotD hi a <<< MemWidth.w4.shift.toUInt64)
    (hv8 : c8 = true → v1 = getSlotD hi a <<< MemWidth.w8.shift.toUInt64)
    (hstep : (match (if c4 then some .w4 else if c8 then some .w8 else none),
        st.slots.getD a.toNat .unk with
      | some w, .init idx => st.setSlot d (.byteOff w idx none false)
      | some w, .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _, _ => none) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  by_cases h4 : c4 = true
  · rw [ite_eq_left h4] at hstep
    exact exec_soa_scale_step hns hhi0 hpc hinv (w := .w4) hcode hmk (hv4 h4) hcr hstep
  rw [ite_eq_right h4] at hstep
  by_cases h8 : c8 = true; rotate_left; · rw [ite_eq_right h8] at hstep; cases hstep
  rw [ite_eq_left h8] at hstep
  exact exec_soa_scale_step hns hhi0 hpc hinv (w := .w8) hcode hmk (hv8 h8) hcr hstep
private theorem exec_soa_shlI {d a : Slot} {amt : UInt8} {mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .shlI d a amt mask)
    (hstep : stepMemSoaSym sIdx st (.shlI d a amt mask) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  dsimp only [stepMemSoaSym] at hstep
  obtain ⟨hm, hstep1⟩ := ite_none_elim hstep; have hmEq := beq_iff_eq.mp hm
  exact exec_soa_scale_w48 hns hhi0 hpc hinv hcode rfl
    (fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩)
    (fun h => by rw [beq_iff_eq.mp h]; rfl) (fun h => by rw [beq_iff_eq.mp h]; rfl) hstep1
private theorem exec_soa_mulI {d a : Slot} {imm mask : UInt64}
    (hcode : P.code[pc.toNat]'hpc = .mulI d a imm mask)
    (hstep : stepMemSoaSym sIdx st (.mulI d a imm mask) = some st') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  dsimp only [stepMemSoaSym] at hstep
  obtain ⟨hm, hstep1⟩ := ite_none_elim hstep; have hmEq := beq_iff_eq.mp hm
  exact exec_soa_scale_w48 hns hhi0 hpc hinv hcode rfl
    (fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩)
    (fun h => by rw [beq_iff_eq.mp h, u64_mul4_eq_shl2]; rfl)
    (fun h => by rw [beq_iff_eq.mp h, u64_mul8_eq_shl3]; rfl) hstep1
end SymReg2
private theorem stepMemSoaSym_exec {ins : Instr}
    (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (hstep : stepMemSoaSym sIdx st ins = some st')
    (hldsOk : ∀ i, i < st'.loads.size →
      let e := st'.loads.getD i (.w1, default, false)
      ∃ s ∈ allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hdiOk : ∀ di, st'.dstIdx? = some di → di = dstIdx)
    (hsfx : ∃ sfx, allStreams = st.streams.toList ++ sfx)
    (hsfx' : ∃ sfx', allStreams = st'.streams.toList ++ sfx') :
    SoaStepOut P ns k sIdx dstIdx pc hi0 hi mem0 mem hmem0 allStreams allRes st' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  cases ins <;> try exact opt_none_ne_some hstep
  case mov d a | zext d a =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_copy hns hhi0 hpc hinv hcode rfl (fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩) hstep
  case movI d imm =>
    dsimp only [stepMemSoaSym] at hstep
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep rfl
      (slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hstep).1) (fun _ _ _ => rfl)
  case trunc => exact exec_soa_trunc hns hhi0 hpc hinv hcode hstep
  case shlI => exact exec_soa_shlI hns hhi0 hpc hinv hcode hstep
  case mulI => exact exec_soa_mulI hns hhi0 hpc hinv hcode hstep
  case addM => exact exec_soa_addM_step hns hhi0 hpc hinv hcode hstep
  case addI => exact exec_soa_addI_step hns hhi0 hpc hinv hcode hstep
  case ld1 d a m | ld4 d a m | ld8 d a m =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_ld_any (f := id) hctx hns hhi0 hpc hinv hcode rfl hldsOk hsfx hstep
      fun _ hr hm hd hm' hh' hf => by
        subst hm; obtain ⟨ha, he⟩ := soa_ptrEq hnsHi hh' hinv hr
        exact ldPtr_vm (w := _) hd ha hm' hh' he hf
  case ld1d d b disp m | ld4d d b disp m | ld8d d b disp m =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_ld_any hctx hns hhi0 hpc hinv hcode rfl hldsOk hsfx hstep
      fun _ hr hm hd hm' hh' hf => by
        subst hm; obtain ⟨hb, he⟩ := soa_dispEq hnsHi hh' hinv hr
        exact ldDisp_vm (w := _) hd hb hm' hh' he hf
  case ld1x d b i disp m | ld4x d b i disp m | ld8x d b i disp m =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_ld_any (f := id) hctx hns hhi0 hpc hinv hcode rfl hldsOk hsfx hstep
      fun _ hr hm hd hm' hh' hf => by
        subst hm; obtain ⟨hb, hiOk, he⟩ := soa_idxEq hnsHi hh' hinv hr
        exact ldIdx_vm (w := _) hd hb hiOk hm' hh' he hf
  case st1 v a | st4 v a | st8 v a =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_st_any (f := id) hctx hhi0 hpc hinv hcode rfl hdiOk hsfx' hstep
      fun _ hr hvL hm' hh' hf => by
        obtain ⟨ha, he⟩ := soa_ptrEq hnsHi hh' hinv hr
        exact stPtr_vm (w := _) (slotOk_of_lt hnsHi hvL) ha hm' hh' he hf
  case st1d v b disp | st4d v b disp | st8d v b disp =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_st_any hctx hhi0 hpc hinv hcode rfl hdiOk hsfx' hstep
      fun _ hr hvL hm' hh' hf => by
        obtain ⟨hb, he⟩ := soa_dispEq hnsHi hh' hinv hr
        exact stDisp_vm (w := _) (slotOk_of_lt hnsHi hvL) hb hm' hh' he hf
  case st1x v b i disp | st4x v b i disp | st8x v b i disp =>
    dsimp only [stepMemSoaSym] at hstep
    exact exec_soa_st_any (f := id) hctx hhi0 hpc hinv hcode rfl hdiOk hsfx' hstep
      fun _ hr hvL hm' hh' hf => by
        obtain ⟨hb, hiOk, he⟩ := soa_idxEq hnsHi hh' hinv hr
        exact stIdx_vm (w := _) (slotOk_of_lt hnsHi hvL) hb hiOk hm' hh' he hf
end SymExec
private theorem evalMemSoaBody_next_lt {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {sIdx : Slot} {stopOff f cur : Nat} {stopAtExact : Bool} {st1 stEnd : MemSoaSymState}
    {pc : USize} (hstopLt : stopOff < slice.size)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hpcEq : pc.toNat = fn.entry.toNat + cur)
    (heval : evalMemSoaBody fn.entry.toNat slice sIdx stopOff stopAtExact f (cur + 1) st1 =
      some stEnd) : pc.toNat + 1 < P.code.size := by
  cases f with
  | zero => cases heval
  | succ _ =>
    rw [evalMemSoaBody_step_eq] at heval
    by_cases h1 : (stopAtExact && cur + 1 == stopOff) = true
    · have hEq : cur + 1 = stopOff := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp h1).2
      rw [hpcEq, Nat.add_assoc, hEq]; exact (hcode stopOff hstopLt).1
    rw [ite_eq_right h1] at heval
    by_cases h2 : (stopAtExact && stopOff < cur + 1) = true
    · rw [ite_eq_left h2] at heval; cases heval
    rw [ite_eq_right h2] at heval
    cases hg : slice[cur + 1]? with
    | none => rw [hg] at heval; cases heval
    | some _ =>
      have hlt : cur + 1 < slice.size :=
        Nat.lt_of_not_ge fun hge => by simp [Array.getElem?_eq_none hge] at hg
      rw [hpcEq, Nat.add_assoc]; exact (hcode (cur + 1) hlt).1
private theorem evalMemSoaBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns k n stopOff fuel cur : Nat} {sIdx dstIdx : Slot} {stopAtExact : Bool}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {allStreams : List SoaStreamDesc} {allRes : List SoaResolved} {st stEnd : MemSoaSymState}
    (hctx : SoaIterCtxOk k n sIdx dstIdx hi0 mem0 allStreams allRes)
    (hwf : Prog.wf P = true) (hstopLt : stopOff < slice.size)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes st hi mem)
    (heval : evalMemSoaBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd)
    (hstreamsEnd : allStreams = stEnd.streams.toList)
    (hdiEnd : stEnd.dstIdx? = some dstIdx)
    (hldsEnd : ∀ i, i < stEnd.loads.size →
      let e := stEnd.loads.getD i (.w1, default, false)
      ∃ s ∈ allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hsfx0 : ∃ sfx, allStreams = st.streams.toList ++ sfx) :
    ∀ (pc : USize), pc.toNat = fn.entry.toNat + cur →
      ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray), pcEnd.toNat = fn.entry.toNat + stopOff ∧
        ((pcEnd = pc ∧ hiEnd = hi ∧ memEnd = mem ∧ stEnd = st) ∨
          LocalSteps P pc hi mem pcEnd hiEnd memEnd) ∧
        MemSoaSymInv ns k sIdx dstIdx hi0 mem0 hmem0 allStreams allRes stEnd hiEnd memEnd := by
  induction fuel generalizing cur st hi mem with
  | zero => cases heval
  | succ f ih =>
    intro pc hpcEq; rw [evalMemSoaBody_step_eq] at heval
    by_cases hstop : (stopAtExact && cur == stopOff) = true
    · rw [ite_eq_left hstop] at heval; cases Option.some.inj heval
      have heq := beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hstop).2
      exact ⟨pc, hi, mem, by rw [hpcEq, heq], Or.inl ⟨rfl, rfl, rfl, rfl⟩, hinv⟩
    rw [ite_eq_right hstop] at heval
    by_cases hgt : (stopAtExact && stopOff < cur) = true
    · rw [ite_eq_left hgt] at heval; cases heval
    rw [ite_eq_right hgt] at heval
    cases hget : slice[cur]? with
    | none => rw [hget] at heval; cases heval
    | some ins =>
      rw [hget] at heval; dsimp only at heval
      cases hjmp : asSoaJmp? ins with
      | some tgtPc =>
        rw [hjmp] at heval; dsimp only at heval
        have hget' : slice[cur]? = some (.jmp tgtPc) := asSoaJmp?_some hjmp ▸ hget
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget'
        obtain ⟨hj, rfl⟩ := ite_some_eq_some heval
        refine lba2 hj fun hj1 hsub => lba2 hj1 fun _ hle => ?_
        have hge := of_decide_eq_true hle; have hsubEq := beq_iff_eq.mp hsub
        exact ⟨tgtPc.toUSize, hi, mem, by
            rw [UInt32.toNat_toUSize, ← hsubEq, Nat.add_sub_of_le hge],
          Or.inr (.one hpcLt (hinv.2.2.2.1.symm ▸ hmem0) (hinv.2.2.1.symm ▸ hhi0) hcodeAt rfl
            trivial rfl), hinv⟩
      | none =>
        rw [hjmp] at heval; dsimp only at heval
        cases hst : stepMemSoaSym sIdx st ins with
        | none => rw [hst] at heval; cases heval
        | some st1 =>
        rw [hst] at heval; dsimp only at heval
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
        have ht1 := stepMemSoaSym_trace ⟨hinv.1, hinv.2.1⟩ hst
        have htRest := evalMemSoaBody_trace ⟨ht1.1, ht1.2.1⟩ heval
        obtain ⟨sfxRest, hsfxRest⟩ := htRest.2.2.2.2.2.1
        have hsfx1 : ∃ sfx1, allStreams = st1.streams.toList ++ sfx1 :=
          ⟨sfxRest, hstreamsEnd.trans hsfxRest⟩
        obtain ⟨hi1, mem1, hstep1, hinv1⟩ := stepMemSoaSym_exec hctx hns hhi0 hpcLt hcodeAt hinv hst
          (fun i hi1Lt => by
            have hiEnd : i < stEnd.loads.size := Nat.lt_of_lt_of_le hi1Lt htRest.2.2.2.1
            obtain ⟨s, hsM, h1, h2⟩ := hldsEnd i hiEnd
            have hp := htRest.2.2.2.2.1 i hi1Lt
            exact ⟨s, hsM, h1.trans hp.1, h2.trans hp.2⟩)
          (fun di hdi1 => Option.some.inj (hdiEnd.symm.trans (htRest.2.2.2.2.2.2.1 di hdi1)).symm)
          hsfx0 hsfx1
        have hlt1 := evalMemSoaBody_next_lt hstopLt hcode hpcEq heval
        obtain ⟨pcE, hiE, memE, hpcEEq, hsteps2, hinvE⟩ :=
          ih hinv1 heval hsfx1 (pc + 1) (by rw [pc_add1_toNat hwf hlt1, hpcEq, Nat.add_assoc])
        refine ⟨pcE, hiE, memE, hpcEEq, Or.inr ?_, hinvE⟩
        rcases hsteps2 with ⟨rfl, rfl, rfl, _⟩ | hloc2
        · exact hstep1
        · exact .trans hstep1 hloc2

/-! ## 4. Rotated Latch, `execMemSoaHi` Unpacking, and Loop Induction -/
private theorem matchMemSoaRotLatch_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns k hdr latch : Nat} {linfo : MemRotLatchInfo} {dstIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {allStreams : List SoaStreamDesc} {allRes : List SoaResolved}
    {stBody stEnd : MemSoaSymState}
    (hwf : Prog.wf P = true)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd)
    (hinv : MemSoaSymInv ns k linfo.sIdx dstIdx hi0 mem0 hmem0 allStreams allRes stBody hi mem)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    {pc : USize} (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧
        MemSoaSymInv ns k linfo.sIdx dstIdx hi0 mem0 hmem0 allStreams allRes stEnd hi' mem := by
  have hhi : hi.size < USize.size := hinv.2.2.1.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.2.2.2.1.symm ▸ hmem0
  have hnsHi : ns * 8 ≤ hi.size := hinv.2.2.1.symm ▸ hns
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, hhi'Sz, hinc, hnone, hcmp⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hnsHi hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, ?_⟩
  cases hincF : linfo.isIncJlt
  · cases hhc : linfo.hCmp?
    · rw [hnone hincF hhc]; unfold stepMemSoaRotLatchSym at hsym
      rw [hincF, ite_eq_right (by decide), hhc] at hsym; exact (Option.some.inj hsym) ▸ hinv
    · rename_i hcSlot; unfold stepMemSoaRotLatchSym at hsym
      rw [hincF, ite_eq_right (by decide), hhc] at hsym
      obtain ⟨_, hs1, hs2, _, hdi, hstr, hgS, hgW⟩ := soaSetSlot_props ⟨hinv.1, hinv.2.1⟩ hsym
      have hag := hcmp hincF hcSlot hhc
      refine ⟨hs1, hs2, hhi'Sz.trans hinv.2.2.1, hinv.2.2.2.1,
        fun s hs hunwr => ?_, fun s hs => ?_,
        fun di h => hinv.2.2.2.2.2.2.1 di (hdi.symm.trans h),
        fun sfx hsfx => by rw [hstr] at hsfx ⊢; exact hinv.2.2.2.2.2.2.2 sfx hsfx⟩
      · rw [hgW] at hunwr; have hne : s ≠ hcSlot := fun h => by subst h; simp at hunwr
        rw [ite_eq_right (fun h => hne (UInt16.toNat.inj h))] at hunwr
        rw [hag s hs (fun h => hne (Option.some.inj h).symm)]; exact hinv.2.2.2.2.1 s hs hunwr
      · rw [hgS]; by_cases heq : s.toNat = hcSlot.toNat
        · rw [ite_eq_left heq]; trivial
        · rw [ite_eq_right heq,
            hag s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)]
          exact hinv.2.2.2.2.2.1 s hs
  · obtain ⟨_, hhi'Eq⟩ := hinc hincF; rw [hhi'Eq]
    unfold stepMemSoaRotLatchSym at hsym; rw [hincF, ite_eq_left rfl] at hsym
    obtain ⟨hinit, hsym1⟩ := ite_none_elim hsym
    have hinitEq : stBody.slots.getD linfo.sIdx.toNat .unk = .init linfo.sIdx := by
      cases hv : stBody.slots.getD linfo.sIdx.toNat .unk with
      | init _ => rw [hv] at hinit; exact congrArg MemSoaSymVal.init (beq_iff_eq.mp hinit)
      | _ => rw [hv] at hinit; cases hinit
    have hA := hinv.2.2.2.2.2.1 linfo.sIdx hsIdx; rw [hinitEq] at hA
    exact memSoaSymInv_setSlot hns hhi0 hinv hsym1
      (v := getSlotD hi linfo.sIdx + 1) ⟨hsIdx, by unfold stepMemIdx; simp [hA.2]⟩
private def evalOptSlotSoaD (s? : Option Slot) (hi : ByteArray) : UInt64 :=
  match s? with | none => 0 | some s => getSlotD hi s
private theorem soaReadAddr_eq_getSlotD {hi : ByteArray} {hhi : hi.size < USize.size}
    {a : MemAddrSpec} (ha : SoaAddrSlotOk hi a) :
    soaReadBaseHi hi hhi a ha = getSlotD hi a.sBase ∧
    soaReadOffHi hi hhi a ha = evalOptSlotSoaD a.sOff? hi := by
  rcases a with ⟨sBase, sOff?, off32, disp⟩
  refine ⟨(getSlotD_eq ha.1 hhi).symm, ?_⟩
  cases sOff? with | none => rfl | some sO => exact (getSlotD_eq ha.2 hhi).symm
private theorem soaFinishHi_size {d : MemSoaDesc} {hi : ByteArray}
    {hhi : hi.size < USize.size} (hs : SoaDescSlotOk hi d) (iEnd dstIdx0 nU64 : UInt64) :
    (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64).size = hi.size := by
  rcases d with ⟨_, _, _, _, _, sDstIdx?, _, _, _, _, _, _, _⟩
  unfold soaFinishHi; dsimp only
  cases sDstIdx? with
  | none => exact Frame.set_size ..
  | some _ => exact (Frame.set_size ..).trans (Frame.set_size ..)
private theorem soaFinishHi_getSlotD {d : MemSoaDesc} {hi : ByteArray}
    {hhi : hi.size < USize.size} (hs : SoaDescSlotOk hi d) (iEnd dstIdx0 nU64 : UInt64)
    (hdstNe : ∀ sO, d.sDstIdx? = some sO → sO ≠ d.sIdx) (s : Slot) :
    getSlotD (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) s =
      if s = d.sIdx then iEnd
      else if d.sDstIdx? = some s then dstIdx0 + nU64
      else getSlotD hi s := by
  rcases d with ⟨_, _, _, _, sIdx, sDstIdx?, _, _, _, _, _, _, _⟩
  have hsz1 : (Frame.set hi sIdx iEnd hs.sIdxOk hhi).size = hi.size := Frame.set_size ..
  unfold soaFinishHi; dsimp only
  cases sDstIdx? with
  | none => dsimp only; rw [getSlotD_set hs.sIdxOk hhi]; simp
  | some sO =>
    dsimp only
    have hsO1 : Frame.SlotOk (Frame.set hi sIdx iEnd hs.sIdxOk hhi) sO := by
      unfold Frame.SlotOk; rw [hsz1]; exact hs.sDstOk
    rw [getSlotD_set hsO1 (hsz1 ▸ hhi), getSlotD_set hs.sIdxOk hhi]
    have hne := hdstNe sO rfl
    by_cases hs1 : s = sIdx
    · subst hs1; simp [Ne.symm hne]
    · by_cases hs2 : s = sO
      · subst hs2; simp [hs1]
      · simp [hs1, hs2, show (some sO = some s) = False from propext ⟨fun h => hs2
          (Option.some.inj h).symm, False.elim⟩]
private def SoaStreamRangeProp (memSize : Nat) (i0 dstIdx0 nU64 : UInt64) (hi : ByteArray)
    (s : SoaStreamDesc) (r : SoaResolved) : Prop :=
  r.w = s.width ∧
  ∃ (srcU dstU : UInt64),
    srcU.toNat = r.src ∧ dstU.toNat = r.dst ∧
    checkAddrRangeU64 memSize.toUInt64 s.width i0 nU64
      (getSlotD hi s.src.sBase) (evalOptSlotSoaD s.src.sOff? hi) s.src.disp
      s.src.sOff?.isSome s.src.off32 = some srcU ∧
    checkAddrRangeU64 memSize.toUInt64 s.width dstIdx0 nU64
      (getSlotD hi s.dst.sBase) (evalOptSlotSoaD s.dst.sOff? hi) s.dst.disp
      s.dst.sOff?.isSome s.dst.off32 = some dstU
private theorem unpack_one_stream {memSize : Nat} {i0 dstIdx0 nU64 srcU dstU : UInt64}
    {s : SoaStreamDesc} {hi : ByteArray} {hhi : hi.size < USize.size}
    {hs : SoaStreamSlotOk hi s} (hmem : memSize < USize.size)
    (hS : evalSoaSrcRange memSize.toUInt64 i0 nU64 s hi hhi hs = some srcU)
    (hD : evalSoaDstRange memSize.toUInt64 dstIdx0 nU64 s hi hhi hs = some dstU)
    (hself : soaSelfOkU64 dstU srcU (soaByteLenU64 nU64 s.width) = true) :
    let r : SoaResolved := ⟨s.width, srcU.toNat, dstU.toNat⟩
    r.src + nU64.toNat * r.w.bytes ≤ memSize ∧
    r.dst + nU64.toNat * r.w.bytes ≤ memSize ∧
    (r.dst = r.src ∨ r.dst + nU64.toNat * r.w.bytes ≤ r.src ∨
      r.src + nU64.toNat * r.w.bytes ≤ r.dst) ∧
    (soaByteLenU64 nU64 s.width).toNat = nU64.toNat * s.width.bytes ∧
    SoaStreamRangeProp memSize i0 dstIdx0 nU64 hi s r := by
  have hlt64 : memSize < 2 ^ 64 := Nat.lt_of_lt_of_le hmem USize.size_le
  have hfS := checkAddrRangeU64_fit hmem hS; have hfD := checkAddrRangeU64_fit hmem hD
  have hlen := soaByteLenU64_toNat nU64 s.width
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) hfS) hlt64)
  have hsf := soaSelfOkU64_spec
    (by rw [hlen]; exact Nat.lt_of_le_of_lt hfD hlt64)
    (by rw [hlen]; exact Nat.lt_of_le_of_lt hfS hlt64) hself
  rw [hlen] at hsf
  obtain ⟨hbS, hoS⟩ := soaReadAddr_eq_getSlotD (hhi := hhi) hs.1
  obtain ⟨hbD, hoD⟩ := soaReadAddr_eq_getSlotD (hhi := hhi) hs.2
  unfold evalSoaSrcRange at hS; rw [hbS, hoS] at hS
  unfold evalSoaDstRange at hD; rw [hbD, hoD] at hD
  refine ⟨hfS, hfD, ?_, hlen, rfl, srcU, dstU, rfl, rfl, hS, hD⟩
  rcases hsf with rfl | hdisj; · exact Or.inl rfl
  · exact Or.inr hdisj
private theorem unpack_pair_disj {n : Nat} {wA wB : MemWidth}
    {dA sA lA dB sB lB : UInt64} {memSize : Nat} (hmem : memSize < USize.size)
    (hlA : lA.toNat = n * wA.bytes) (hlB : lB.toNat = n * wB.bytes)
    (hfDA : dA.toNat + n * wA.bytes ≤ memSize) (hfSA : sA.toNat + n * wA.bytes ≤ memSize)
    (hfDB : dB.toNat + n * wB.bytes ≤ memSize) (hfSB : sB.toNat + n * wB.bytes ≤ memSize)
    (hp : soaPairOkU64 dA sA lA dB sB lB = true) :
    SoaPairDisj n ⟨wA, sA.toNat, dA.toNat⟩ ⟨wB, sB.toNat, dB.toNat⟩ := by
  have hlt64 : memSize < 2 ^ 64 := Nat.lt_of_lt_of_le hmem USize.size_le
  have h := soaPairOkU64_spec (by rw [hlA]; exact Nat.lt_of_le_of_lt hfDA hlt64)
    (by rw [hlA]; exact Nat.lt_of_le_of_lt hfSA hlt64)
    (by rw [hlB]; exact Nat.lt_of_le_of_lt hfDB hlt64)
    (by rw [hlB]; exact Nat.lt_of_le_of_lt hfSB hlt64) hp
  rw [hlA, hlB] at h; exact h
private def SoaExecUnpacked (d : MemSoaDesc) (hi mem hi' mem' : ByteArray)
    (nU64 iEnd : UInt64) : Prop :=
  mem.size < USize.size ∧
  hi'.size = hi.size ∧
  mem'.size = mem.size ∧
  computeTripCount? (getSlotD hi d.sIdx) (evalLimSlotD d.lim hi)
    d.inclusive d.idx32 d.isRotated = some (nU64, iEnd) ∧
  ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
    (nU64 ≠ 0 ∧ ∃ (dstIdx0 : UInt64) (rs : List SoaResolved),
      dstIdx0 = getSlotD hi (d.sDstIdx?.getD d.sIdx) ∧
      (d.sDstIdx? = none → dstIdx0 = getSlotD hi d.sIdx) ∧
      (∀ sO, d.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 d.idx32 = true) ∧
      d.streamsList.length = rs.length ∧
      SoaResolvedValid rs nU64.toNat mem.size ∧
      (∀ (idx : Nat) (h1 : idx < d.streamsList.length) (h2 : idx < rs.length),
        SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
          (d.streamsList[idx]'h1) (rs[idx]'h2)) ∧
      (∀ j (hj : j < mem.size) (hj' : j < mem'.size),
        mem'[j]'hj' = soaTargetByte mem j hj (rs.map (·, nU64.toNat))) ∧
      ((∀ sO, d.sDstIdx? = some sO → sO ≠ d.sIdx) →
        ∀ s : Slot, getSlotD hi' s =
          if s = d.sIdx then iEnd
          else if d.sDstIdx? = some s then dstIdx0 + nU64
          else getSlotD hi s)))
private theorem ok_dite_elim {p : Prop} [Decidable p] {hi mem hi' mem' : ByteArray}
    {f : p → KernelLinOut Unit}
    (h : (if hp : p then f hp else .fallback hi mem) = .ok () hi' mem') :
    ∃ hp : p, f hp = .ok () hi' mem' := by
  by_cases hp : p
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h
private theorem ok_ite_elim {c : Bool} {hi mem hi' mem' : ByteArray} {t : KernelLinOut Unit}
    (h : (if c = true then t else .fallback hi mem) = .ok () hi' mem') :
    c = true ∧ t = .ok () hi' mem' := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
section UnpackHelpers
variable {d : MemSoaDesc} {hi mem : ByteArray} {hhi : hi.size < USize.size}
  {dstIdx0 nU64 src0 dst0 src1 dst1 : UInt64}
private theorem unpack_soa_finish {hi' mem' : ByteArray} {hs : SoaDescSlotOk hi d}
    {iEnd : UInt64} (hmem : mem.size < USize.size)
    (htc : computeTripCount? (getSlotD hi d.sIdx) (evalLimSlotD d.lim hi)
      d.inclusive d.idx32 d.isRotated = some (nU64, iEnd))
    (hnNe : nU64 ≠ 0) (hdi0Eq : dstIdx0 = getSlotD hi (d.sDstIdx?.getD d.sIdx))
    (hdi0None : d.sDstIdx? = none → dstIdx0 = getSlotD hi d.sIdx)
    (hwrapP : ∀ sO, d.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 d.idx32 = true)
    (todo : List (SoaResolved × UInt64 × UInt64))
    (hhiEq : soaFinishHi d hi hhi hs iEnd dstIdx0 nU64 = hi')
    (hmEq : foldRunMemCpy todo nU64.toNat mem = mem')
    (hlen : d.streamsList.length = (todo.map Prod.fst).length)
    (hval : SoaResolvedValid (todo.map Prod.fst) nU64.toNat mem.size)
    (htodo : ∀ t ∈ todo, t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src)
    (hrp : ∀ (idx : Nat) (h1 : idx < d.streamsList.length)
        (h2 : idx < (todo.map Prod.fst).length),
      SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
        (d.streamsList[idx]'h1) ((todo.map Prod.fst)[idx]'h2)) :
    ∃ nU64 iEnd, SoaExecUnpacked d hi mem hi' mem' nU64 iEnd := by
  obtain ⟨hmSz, hbyte⟩ := foldRunMemCpy_soaTargetByte hmem hval todo rfl htodo
  subst hhiEq; subst hmEq
  exact ⟨nU64, iEnd, hmem, soaFinishHi_size hs iEnd dstIdx0 nU64, hmSz, htc,
    Or.inr ⟨hnNe, dstIdx0, todo.map Prod.fst, hdi0Eq, hdi0None, hwrapP, hlen, hval, hrp,
      fun j hj _ => hbyte j hj, fun hne s => soaFinishHi_getSlotD hs iEnd dstIdx0 nU64 hne s⟩⟩
section UnpackValid
variable {hs0 : SoaStreamSlotOk hi d.s0} {hs1 : SoaStreamSlotOk hi d.s1}
  (hmem : mem.size < USize.size)
  (hS0 : evalSoaSrcRange mem.size.toUInt64 (getSlotD hi d.sIdx) nU64 d.s0 hi hhi hs0 = some src0)
  (hD0 : evalSoaDstRange mem.size.toUInt64 dstIdx0 nU64 d.s0 hi hhi hs0 = some dst0)
  (hS1 : evalSoaSrcRange mem.size.toUInt64 (getSlotD hi d.sIdx) nU64 d.s1 hi hhi hs1 = some src1)
  (hD1 : evalSoaDstRange mem.size.toUInt64 dstIdx0 nU64 d.s1 hi hhi hs1 = some dst1)
include hmem hS0 hD0 hS1 hD1
private theorem unpack_soa_valid2 (hm2 : d.s2? = none) (hm3 : d.s3? = none)
    (hno : soaNoOverlap2U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
      dst1 src1 (soaByteLenU64 nU64 d.s1.width) = true) :
    let r0 : SoaResolved := ⟨d.s0.width, src0.toNat, dst0.toNat⟩
    let r1 : SoaResolved := ⟨d.s1.width, src1.toNat, dst1.toNat⟩
    d.streamsList.length = ([r0, r1]).length ∧ SoaResolvedValid [r0, r1] nU64.toNat mem.size ∧
    (∀ (idx : Nat) (h1 : idx < d.streamsList.length) (h2 : idx < ([r0, r1]).length),
      SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
        (d.streamsList[idx]'h1) (([r0, r1])[idx]'h2)) := by
  unfold soaNoOverlap2U64 at hno
  refine lba2 hno fun h01 hp01 => lba2 h01 fun hself0 hself1 => ?_
  have u0 := unpack_one_stream hmem hS0 hD0 hself0; have u1 := unpack_one_stream hmem hS1 hD1 hself1
  have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hp01
  have hSL : d.streamsList = [d.s0, d.s1] := by unfold MemSoaDesc.streamsList; rw [hm2, hm3]
  refine ⟨by rw [hSL]; rfl, ⟨?_, .cons (fun _ hb => by
      rcases List.mem_singleton.mp hb with rfl; exact pd01)
      (.cons (fun _ hb => by cases hb) .nil)⟩, fun idx h1 h2 => ?_⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
    rcases List.mem_singleton.mp hr with rfl; exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
  · revert h1; rw [hSL]; intro h1; rcases idx with _ | _ | idx
    · exact u0.2.2.2.2
    · exact u1.2.2.2.2
    · exact absurd h2 (Nat.not_lt_of_ge (Nat.le_add_left 2 idx))
private theorem unpack_soa_valid3 {s2 : SoaStreamDesc} {hs2 : SoaStreamSlotOk hi s2}
    {src2 dst2 : UInt64} (hm2 : d.s2? = some s2) (hm3 : d.s3? = none)
    (hS2 : evalSoaSrcRange mem.size.toUInt64 (getSlotD hi d.sIdx) nU64 s2 hi hhi hs2 = some src2)
    (hD2 : evalSoaDstRange mem.size.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = some dst2)
    (hno : soaNoOverlap3U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
      dst1 src1 (soaByteLenU64 nU64 d.s1.width) dst2 src2 (soaByteLenU64 nU64 s2.width) = true) :
    let r0 : SoaResolved := ⟨d.s0.width, src0.toNat, dst0.toNat⟩
    let r1 : SoaResolved := ⟨d.s1.width, src1.toNat, dst1.toNat⟩
    let r2 : SoaResolved := ⟨s2.width, src2.toNat, dst2.toNat⟩
    d.streamsList.length = ([r0, r1, r2]).length ∧
    SoaResolvedValid [r0, r1, r2] nU64.toNat mem.size ∧
    (∀ (idx : Nat) (h1 : idx < d.streamsList.length) (h2 : idx < ([r0, r1, r2]).length),
      SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
        (d.streamsList[idx]'h1) (([r0, r1, r2])[idx]'h2)) := by
  unfold soaNoOverlap3U64 soaNoOverlap2U64 at hno
  refine lba2 hno fun h1 hp12 => lba2 h1 fun h2 hp02 => lba2 h2 fun h3 hself2 =>
    lba2 h3 fun h4 hp01 => lba2 h4 fun hself0 hself1 => ?_
  have u0 := unpack_one_stream hmem hS0 hD0 hself0; have u1 := unpack_one_stream hmem hS1 hD1 hself1
  have u2 := unpack_one_stream hmem hS2 hD2 hself2
  have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hp01
  have pd02 := unpack_pair_disj hmem u0.2.2.2.1 u2.2.2.2.1 u0.2.1 u0.1 u2.2.1 u2.1 hp02
  have pd12 := unpack_pair_disj hmem u1.2.2.2.1 u2.2.2.2.1 u1.2.1 u1.1 u2.2.1 u2.1 hp12
  have hSL : d.streamsList = [d.s0, d.s1, s2] := by unfold MemSoaDesc.streamsList; rw [hm2, hm3]
  refine ⟨by rw [hSL]; rfl, ⟨?_, .cons (fun _ hb => by
      rcases List.mem_cons.mp hb with rfl | hb; · exact pd01
      rcases List.mem_singleton.mp hb with rfl; exact pd02)
      (.cons (fun _ hb => by rcases List.mem_singleton.mp hb with rfl; exact pd12)
        (.cons (fun _ hb => by cases hb) .nil))⟩, fun idx h1 h2 => ?_⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
    rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
    rcases List.mem_singleton.mp hr with rfl; exact ⟨u2.1, u2.2.1, u2.2.2.1⟩
  · revert h1; rw [hSL]; intro h1; rcases idx with _ | _ | _ | idx
    · exact u0.2.2.2.2
    · exact u1.2.2.2.2
    · exact u2.2.2.2.2
    · exact absurd h2 (Nat.not_lt_of_ge (Nat.le_add_left 3 idx))
private theorem unpack_soa_valid4 {s2 s3 : SoaStreamDesc}
    {hs2 : SoaStreamSlotOk hi s2} {hs3 : SoaStreamSlotOk hi s3}
    {src2 dst2 src3 dst3 : UInt64} (hm2 : d.s2? = some s2) (hm3 : d.s3? = some s3)
    (hS2 : evalSoaSrcRange mem.size.toUInt64 (getSlotD hi d.sIdx) nU64 s2 hi hhi hs2 = some src2)
    (hD2 : evalSoaDstRange mem.size.toUInt64 dstIdx0 nU64 s2 hi hhi hs2 = some dst2)
    (hS3 : evalSoaSrcRange mem.size.toUInt64 (getSlotD hi d.sIdx) nU64 s3 hi hhi hs3 = some src3)
    (hD3 : evalSoaDstRange mem.size.toUInt64 dstIdx0 nU64 s3 hi hhi hs3 = some dst3)
    (hno : soaNoOverlap4U64 dst0 src0 (soaByteLenU64 nU64 d.s0.width)
      dst1 src1 (soaByteLenU64 nU64 d.s1.width) dst2 src2 (soaByteLenU64 nU64 s2.width)
      dst3 src3 (soaByteLenU64 nU64 s3.width) = true) :
    let r0 : SoaResolved := ⟨d.s0.width, src0.toNat, dst0.toNat⟩
    let r1 : SoaResolved := ⟨d.s1.width, src1.toNat, dst1.toNat⟩
    let r2 : SoaResolved := ⟨s2.width, src2.toNat, dst2.toNat⟩
    let r3 : SoaResolved := ⟨s3.width, src3.toNat, dst3.toNat⟩
    d.streamsList.length = ([r0, r1, r2, r3]).length ∧
    SoaResolvedValid [r0, r1, r2, r3] nU64.toNat mem.size ∧
    (∀ (idx : Nat) (h1 : idx < d.streamsList.length) (h2 : idx < ([r0, r1, r2, r3]).length),
      SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
        (d.streamsList[idx]'h1) (([r0, r1, r2, r3])[idx]'h2)) := by
  unfold soaNoOverlap4U64 soaNoOverlap3U64 soaNoOverlap2U64 at hno
  refine lba2 hno fun h1 hp23 => lba2 h1 fun h2 hp13 => lba2 h2 fun h3 hp03 =>
    lba2 h3 fun h4 hself3 => lba2 h4 fun h5 hp12 => lba2 h5 fun h6 hp02 =>
    lba2 h6 fun h7 hself2 => lba2 h7 fun h8 hp01 => lba2 h8 fun hself0 hself1 => ?_
  have u0 := unpack_one_stream hmem hS0 hD0 hself0; have u1 := unpack_one_stream hmem hS1 hD1 hself1
  have u2 := unpack_one_stream hmem hS2 hD2 hself2; have u3 := unpack_one_stream hmem hS3 hD3 hself3
  have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hp01
  have pd02 := unpack_pair_disj hmem u0.2.2.2.1 u2.2.2.2.1 u0.2.1 u0.1 u2.2.1 u2.1 hp02
  have pd12 := unpack_pair_disj hmem u1.2.2.2.1 u2.2.2.2.1 u1.2.1 u1.1 u2.2.1 u2.1 hp12
  have pd03 := unpack_pair_disj hmem u0.2.2.2.1 u3.2.2.2.1 u0.2.1 u0.1 u3.2.1 u3.1 hp03
  have pd13 := unpack_pair_disj hmem u1.2.2.2.1 u3.2.2.2.1 u1.2.1 u1.1 u3.2.1 u3.1 hp13
  have pd23 := unpack_pair_disj hmem u2.2.2.2.1 u3.2.2.2.1 u2.2.1 u2.1 u3.2.1 u3.1 hp23
  have hSL : d.streamsList = [d.s0, d.s1, s2, s3] := by unfold MemSoaDesc.streamsList; rw [hm2, hm3]
  refine ⟨by rw [hSL]; rfl, ⟨?_, .cons (fun _ hb => by
      rcases List.mem_cons.mp hb with rfl | hb; · exact pd01
      rcases List.mem_cons.mp hb with rfl | hb; · exact pd02
      rcases List.mem_singleton.mp hb with rfl; exact pd03)
      (.cons (fun _ hb => by
        rcases List.mem_cons.mp hb with rfl | hb; · exact pd12
        rcases List.mem_singleton.mp hb with rfl; exact pd13)
        (.cons (fun _ hb => by rcases List.mem_singleton.mp hb with rfl; exact pd23)
          (.cons (fun _ hb => by cases hb) .nil)))⟩, fun idx h1 h2 => ?_⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
    rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
    rcases List.mem_cons.mp hr with rfl | hr; · exact ⟨u2.1, u2.2.1, u2.2.2.1⟩
    rcases List.mem_singleton.mp hr with rfl; exact ⟨u3.1, u3.2.1, u3.2.2.1⟩
  · revert h1; rw [hSL]; intro h1; rcases idx with _ | _ | _ | _ | idx
    · exact u0.2.2.2.2
    · exact u1.2.2.2.2
    · exact u2.2.2.2.2
    · exact u3.2.2.2.2
    · exact absurd h2 (Nat.not_lt_of_ge (Nat.le_add_left 4 idx))
end UnpackValid
end UnpackHelpers
private theorem soa_todo_mem_nil :
    ∀ t ∈ ([] : List (SoaResolved × UInt64 × UInt64)),
      t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src := fun _ h => by cases h
private theorem soa_todo_mem_cons {w : MemWidth} {dU sU : UInt64}
    {tl : List (SoaResolved × UInt64 × UInt64)}
    (htl : ∀ t ∈ tl, t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src) :
    ∀ t ∈ ((⟨w, sU.toNat, dU.toNat⟩ : SoaResolved), dU, sU) :: tl,
      t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src := fun _ h => by
  rcases List.mem_cons.mp h with rfl | h; · exact ⟨rfl, rfl⟩
  exact htl _ h
private theorem execMemSoaHi_unpack {d : MemSoaDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size} (hrun : execMemSoaHi d hi mem hhi = .ok () hi' mem') :
    ∃ nU64 iEnd, SoaExecUnpacked d hi mem hi' mem' nU64 iEnd := by
  unfold execMemSoaHi at hrun
  obtain ⟨hmem, hrun⟩ := ok_dite_elim hrun; obtain ⟨hsU, hrun⟩ := ok_dite_elim hrun
  have hs := soaDescSlotsOkU_props hhi hsU
  change execMemSoaHiCore d hi mem hhi hs = .ok () hi' mem' at hrun
  have hi0Eq : Frame.get hi d.sIdx hs.sIdxOk hhi = getSlotD hi d.sIdx :=
    (getSlotD_eq hs.sIdxOk hhi).symm
  have hlimEq : soaReadLimHi hi hhi d.lim hs.limOk = evalLimSlotD d.lim hi := by
    have hL := hs.limOk; generalize hs.limOk = pL at hL ⊢; revert pL hL
    cases d.lim with
    | imm _ => intro _ _; rfl
    | slot _ => intro pL _; exact (getSlotD_eq pL hhi).symm
  unfold execMemSoaHiCore at hrun; dsimp only at hrun
  cases htcRaw : computeTripCount? (Frame.get hi d.sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi d.lim hs.limOk) d.inclusive d.idx32 d.isRotated with
  | none => rw [htcRaw] at hrun; cases hrun
  | some p =>
  rcases p with ⟨nU64, iEnd⟩; rw [htcRaw] at hrun; dsimp (config := { zeta := false }) only at hrun
  have htc : computeTripCount? (getSlotD hi d.sIdx) (evalLimSlotD d.lim hi)
      d.inclusive d.idx32 d.isRotated = some (nU64, iEnd) := by rw [← hi0Eq, ← hlimEq]; exact htcRaw
  by_cases hn0 : (nU64 == 0) = true
  · rw [ite_eq_left hn0] at hrun; injection hrun with _ hhiEq hmemEq
    exact ⟨nU64, iEnd, hmem, hhiEq ▸ rfl, hmemEq ▸ rfl, htc,
      Or.inl ⟨beq_iff_eq.mp hn0, hhiEq.symm, hmemEq.symm⟩⟩
  rw [ite_eq_right hn0] at hrun; have hnNe : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
  let dstIdx0 := soaReadDstIdxHi hi hhi (Frame.get hi d.sIdx hs.sIdxOk hhi) d.sDstIdx? hs.sDstOk
  have hdi0Eq : dstIdx0 = getSlotD hi (d.sDstIdx?.getD d.sIdx) := by
    dsimp only [dstIdx0]; generalize hs.sDstOk = pD; revert pD
    cases d.sDstIdx? with
    | none => exact fun _ => hi0Eq
    | some _ => exact fun p => (getSlotD_eq p hhi).symm
  have hdi0None : d.sDstIdx? = none → dstIdx0 = getSlotD hi d.sIdx := fun hN => by
    rw [hdi0Eq, hN]; rfl
  obtain ⟨hwr, hrun⟩ := ok_ite_elim hrun
  have hwrapP : ∀ sO, d.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 d.idx32 = true := by
    intro sO hO; have h := hwr; unfold soaDstWrapOk at h
    change (match d.sDstIdx? with
      | none => true | some _ => checkDstIdxWrap dstIdx0 nU64 d.idx32) = true at h
    rw [hO] at h; exact h
  have hszEq : mem.usize.toUInt64 = mem.size.toUInt64 := mem_usize_toUInt64 hmem
  cases hS0 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s0 hi
      hhi hs.s0Ok with
  | none => rw [hS0] at hrun; cases hrun
  | some src0 =>
  rw [hS0] at hrun; dsimp (config := { zeta := false }) only at hrun
  cases hD0 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 d.s0 hi hhi hs.s0Ok with
  | none => rw [hD0] at hrun; cases hrun
  | some dst0 =>
  rw [hD0] at hrun; dsimp (config := { zeta := false }) only at hrun
  cases hS1 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 d.s1 hi
      hhi hs.s1Ok with
  | none => rw [hS1] at hrun; cases hrun
  | some src1 =>
  rw [hS1] at hrun; dsimp (config := { zeta := false }) only at hrun
  cases hD1 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 d.s1 hi hhi hs.s1Ok with
  | none => rw [hD1] at hrun; cases hrun
  | some dst1 =>
  rw [hD1] at hrun; dsimp (config := { zeta := false }) only at hrun; rw [hszEq, hi0Eq] at hS0 hS1
  rw [hszEq] at hD0 hD1; generalize hs.s2Ok = p2 at hrun; generalize hs.s3Ok = p3 at hrun
  cases hm2 : d.s2? <;> cases hm3 : d.s3? <;>
    (revert p2 p3 hrun; rw [hm2, hm3]; intro p2 p3 hrun;
     dsimp (config := { zeta := false }) only at p2 p3 hrun)
  · obtain ⟨hno, hrun⟩ := ok_ite_elim hrun; injection hrun with _ hhiEq hmEq
    have hv := unpack_soa_valid2 hmem hS0 hD0 hS1 hD1 hm2 hm3 hno
    exact unpack_soa_finish hmem htc hnNe hdi0Eq hdi0None hwrapP
      [(⟨d.s0.width, src0.toNat, dst0.toNat⟩, dst0, src0),
       (⟨d.s1.width, src1.toNat, dst1.toNat⟩, dst1, src1)] hhiEq hmEq hv.1 hv.2.1
      (soa_todo_mem_cons (soa_todo_mem_cons soa_todo_mem_nil)) hv.2.2
  · cases hrun
  · rename_i s2
    cases hS2 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi
        hhi p2 with
    | none => rw [hS2] at hrun; cases hrun
    | some src2 =>
    rw [hS2] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi p2 with
    | none => rw [hD2] at hrun; cases hrun
    | some dst2 =>
    rw [hD2] at hrun; dsimp (config := { zeta := false }) only at hrun
    rw [hszEq, hi0Eq] at hS2; rw [hszEq] at hD2
    obtain ⟨hno, hrun⟩ := ok_ite_elim hrun; injection hrun with _ hhiEq hmEq
    have hv := unpack_soa_valid3 hmem hS0 hD0 hS1 hD1 hm2 hm3 hS2 hD2 hno
    exact unpack_soa_finish hmem htc hnNe hdi0Eq hdi0None hwrapP
      [(⟨d.s0.width, src0.toNat, dst0.toNat⟩, dst0, src0),
       (⟨d.s1.width, src1.toNat, dst1.toNat⟩, dst1, src1),
       (⟨s2.width, src2.toNat, dst2.toNat⟩, dst2, src2)] hhiEq hmEq hv.1 hv.2.1
      (soa_todo_mem_cons (soa_todo_mem_cons (soa_todo_mem_cons soa_todo_mem_nil))) hv.2.2
  · rename_i s2 s3
    cases hS2 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s2 hi
        hhi p2 with
    | none => rw [hS2] at hrun; cases hrun
    | some src2 =>
    rw [hS2] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi p2 with
    | none => rw [hD2] at hrun; cases hrun
    | some dst2 =>
    rw [hD2] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hS3 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi d.sIdx hs.sIdxOk hhi) nU64 s3 hi
        hhi p3 with
    | none => rw [hS3] at hrun; cases hrun
    | some src3 =>
    rw [hS3] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hD3 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s3 hi hhi p3 with
    | none => rw [hD3] at hrun; cases hrun
    | some dst3 =>
    rw [hD3] at hrun; dsimp (config := { zeta := false }) only at hrun
    rw [hszEq, hi0Eq] at hS2 hS3; rw [hszEq] at hD2 hD3
    obtain ⟨hno, hrun⟩ := ok_ite_elim hrun; injection hrun with _ hhiEq hmEq
    have hv := unpack_soa_valid4 hmem hS0 hD0 hS1 hD1 hm2 hm3 hS2 hD2 hS3 hD3 hno
    exact unpack_soa_finish hmem htc hnNe hdi0Eq hdi0None hwrapP
      [(⟨d.s0.width, src0.toNat, dst0.toNat⟩, dst0, src0),
       (⟨d.s1.width, src1.toNat, dst1.toNat⟩, dst1, src1),
       (⟨s2.width, src2.toNat, dst2.toNat⟩, dst2, src2),
       (⟨s3.width, src3.toNat, dst3.toNat⟩, dst3, src3)] hhiEq hmEq hv.1 hv.2.1
      (soa_todo_mem_cons (soa_todo_mem_cons (soa_todo_mem_cons (soa_todo_mem_cons
        soa_todo_mem_nil)))) hv.2.2
private theorem soaInv_slots_agree_addr {ns : Nat} {w : MemWidth} {addr : MemAddrSpec}
    {wr : Array Bool} {hiA hiB : ByteArray} (hinv : memAddrInvariant addr wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s)
    (idxVal : UInt64) : evalAddrSlotD w addr hiA idxVal = evalAddrSlotD w addr hiB idxVal := by
  unfold memAddrInvariant at hinv
  refine lba2 hinv fun hb ho => lba2 hb fun hblt hbwr => ?_
  unfold evalAddrSlotD; rw [hag addr.sBase (of_decide_eq_true hblt) (bool_not_true hbwr)]
  cases h : addr.sOff? with
  | none => rfl
  | some sO =>
    rw [h] at ho; dsimp only at ho ⊢
    exact lba2 ho fun holt howr => by rw [hag sO (of_decide_eq_true holt) (bool_not_true howr)]
private theorem soaInv_slots_agree_lim {ns : Nat} {lim : MemLim} {wr : Array Bool}
    {hiA hiB : ByteArray} (hinv : memLimInvariant lim wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s) : evalLimSlotD lim hiA = evalLimSlotD lim hiB := by
  cases lim with
  | imm _ => rfl
  | slot sL =>
    unfold memLimInvariant at hinv
    exact lba2 hinv fun hlt hwr => hag sL (of_decide_eq_true hlt) (bool_not_true hwr)
private theorem byteArray_eq_of_size_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ j (hj : j < b.size), a[j]'(hsz.symm ▸ hj) = b[j]'hj) : a = b := by
  rcases a with ⟨da⟩; rcases b with ⟨db⟩; congr 1
  exact Array.ext hsz fun j _ hj2 => by
    simpa only [ByteArray.getElem_eq_getElem_data] using hget j hj2
private def SoaLoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemSoaDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 nU64 : UInt64) (rs : List SoaResolved) : Prop :=
  Prog.wf P = true ∧
  (∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
    P.code[fn.entry.toNat + k]? = slice[k]?) ∧
  fn.numSlots.toNat * 8 ≤ hiStart.size ∧
  hiStart.size < USize.size ∧
  memStart.size < USize.size ∧
  (desc.sDstIdx? = none → dstIdx0 = i0) ∧
  (∀ k, k < nU64.toNat → (i0 + UInt64.ofNat k).toNat = i0.toNat + k) ∧
  (∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)) ∧
  (∀ k, k < nU64.toNat → (dstIdx0 + UInt64.ofNat k).toNat = dstIdx0.toNat + k) ∧
  (∀ sO, desc.sDstIdx? = some sO → ∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (dstIdx0 + UInt64.ofNat k) = dstIdx0 + UInt64.ofNat (k + 1)) ∧
  desc.streamsList.length = rs.length ∧
  SoaResolvedValid rs nU64.toNat memStart.size ∧
  (∀ (idx : Nat) (h1 : idx < desc.streamsList.length) (h2 : idx < rs.length),
    SoaStreamRangeProp memStart.size i0 dstIdx0 nU64 hiStart (desc.streamsList[idx]'h1)
      (rs[idx]'h2))
private def SoaIterPost (ns : Nat) (liveIn : Array (Array Bool)) (k : Nat)
    (stEnd : MemSoaSymState) (desc : MemSoaDesc)
    (hiStart hi0 hi1 memStart mem1 : ByteArray) (i0 dstIdx0 : UInt64)
    (rs : List SoaResolved) : Prop :=
  hi1.size = hi0.size ∧
  mem1.size = memStart.size ∧
  getSlotD hi1 desc.sIdx = i0 + UInt64.ofNat (k + 1) ∧
  getSlotD hi1 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat (k + 1) ∧
  (∀ s : Slot, s.toNat < ns → stEnd.written.getD s.toNat false = false →
    getSlotD hi1 s = getSlotD hiStart s) ∧
  (∀ s : Slot, s.toNat < ns →
    (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
    (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hi1 s = getSlotD hiStart s) ∧
  (∀ j (hj : j < memStart.size) (hj' : j < mem1.size),
    mem1[j]'hj' = soaTargetByte memStart j hj (rs.map (·, k + 1)))
private def SoaLoopPost (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemSoaDesc) (hiStart memStart : ByteArray) (i0 dstIdx0 nU64 : UInt64)
    (rs : List SoaResolved) (pc : USize) (hi mem : ByteArray) : Prop :=
  ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray) (hMSz : memEnd.size = memStart.size),
    pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧ LocalSteps P pc hi mem pcEnd hiEnd memEnd ∧
    hiEnd.size = hiStart.size ∧
    getSlotD hiEnd desc.sIdx = i0 + UInt64.ofNat nU64.toNat ∧
    (∀ sO, desc.sDstIdx? = some sO → getSlotD hiEnd sO = dstIdx0 + UInt64.ofNat nU64.toNat) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
      (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hiEnd s = getSlotD hiStart s) ∧
    (∀ j (hj : j < memStart.size),
      memEnd[j]'(hMSz.symm ▸ hj) = soaTargetByte memStart j hj (rs.map (·, nU64.toNat)))
private theorem soaHcmp_dead_unrot {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {hinfo : MemHeaderInfo}
    {stEnd : MemSoaSymState} {desc : MemSoaDesc}
    (heval : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    {hc : Slot} (hC : hinfo.hCmp? = some hc) :
    (liveIn.getD desc.exitOff #[]).getD hc.toNat false = false := by
  obtain ⟨hcLt, hneI, hneO, _⟩ := hv.hCmpOk hc hC
  have hwrInit :
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).written.getD hc.toNat false = true := by
    unfold initMemSoaSymState; rw [hC]; dsimp only; rw [ite_eq_left hcLt]
    simpa using array_getD_setBang (Array.replicate fn.numSlots.toNat false)
      hc.toNat hc.toNat true false (by simp [Array.size_replicate]; exact hcLt)
  have hinitSz :
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).slots.size = fn.numSlots.toNat ∧
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).written.size = fn.numSlots.toNat := by
    unfold initMemSoaSymState; rw [hC]; simp [hcLt, Array.size_ofFn, Array.size_replicate]
  have hwrEnd := (evalMemSoaBody_trace hinitSz heval).2.2.1 hc.toNat hwrInit
  rcases hv.wrLiveOk hc.toNat hcLt with hu | hi | ⟨sO, hO, hvO⟩ | ⟨_, hdE⟩
  · rw [hwrEnd] at hu; cases hu
  · exact absurd (UInt16.toNat.inj hi) hneI
  · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
  · rw [hv.exitEq]; exact hdE
private theorem initMemSoaSymState_sz_lu (ns : Nat) (hCmp? : Option Slot) :
    (initMemSoaSymState ns hCmp?).slots.size = ns ∧
    (initMemSoaSymState ns hCmp?).written.size = ns ∧
    (initMemSoaSymState ns hCmp?).streams.toList = [] ∧
    LoadsUsedInStreams (initMemSoaSymState ns hCmp?) := by
  unfold initMemSoaSymState
  cases hCmp? with
  | none => exact ⟨Array.size_ofFn, Array.size_replicate, rfl, fun _ hi => by simp at hi⟩
  | some hc =>
    dsimp only
    by_cases h : hc.toNat < ns
    · rw [ite_eq_left h]
      exact ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_ofFn, h],
        by simp [Array.set!, Array.setIfInBounds, Array.size_replicate, h],
        by simp, fun _ hi => by simp at hi⟩
    · rw [ite_eq_right h]
      exact ⟨Array.size_ofFn, Array.size_replicate, by simp, fun _ hi => by simp at hi⟩
section LoopHelpers
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {liveIn : Array (Array Bool)}
  {desc : MemSoaDesc} {hiStart memStart : ByteArray} {i0 dstIdx0 nU64 : UInt64}
  {rs : List SoaResolved}
private theorem mkSoaIterCtxOk {hi : ByteArray} {hdr bodyOff exitOff k : Nat}
    {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool} {hCmp? : Option Slot}
    {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive
      isRotated hCmp? stEnd desc)
    (hkLt : k < nU64.toNat) (hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiStart s) :
    SoaIterCtxOk k nU64.toNat sIdx (desc.sDstIdx?.getD sIdx) hi memStart desc.streamsList rs := by
  obtain ⟨_, _, _, _, hmemS, _, haddI, _, haddD, _, hlenEq, hval, hranges⟩ := ld
  refine ⟨hval, hkLt, hlenEq, fun idx hs hr => ?_⟩
  let s := desc.streamsList[idx]'hs; let r := rs[idx]'hr
  have hsi := hv.streamsInv s (List.getElem_mem hs); unfold soaStreamInvariant at hsi
  refine lba2 hsi fun hsi1 hsi2 => ?_
  obtain ⟨hrW, srcU, dstU, hsrcNat, hdstNat, hSrcChk, hDstChk⟩ := hranges idx hs hr
  have hEs := checkAddrRangeU64_elem hmemS hSrcChk hkLt (haddI k hkLt)
  have hEd := checkAddrRangeU64_elem hmemS hDstChk hkLt (haddD k hkLt)
  have haS : evalAddrSlotD s.width s.src hi (getSlotD hi sIdx) =
      srcU + UInt64.ofNat (k * s.width.bytes) := by
    rw [← hv.sIdxEq, hidx, soaInv_slots_agree_addr (w := s.width) hsi1 hinv0]; exact hEs.1
  have haD : evalAddrSlotD s.width s.dst hi (getSlotD hi (desc.sDstIdx?.getD sIdx)) =
      dstU + UInt64.ofNat (k * s.width.bytes) := by
    rw [← hv.sIdxEq, hdidx, soaInv_slots_agree_addr (w := s.width) hsi2 hinv0]; exact hEd.1
  rw [hsrcNat, ← hrW] at hEs; rw [hdstNat, ← hrW] at hEd
  have hUs : (evalAddrSlotD s.width s.src hi (getSlotD hi sIdx)).toUSize =
      USize.ofNat (r.src + k * r.w.bytes) := by
    rw [haS, ← hrW, ← hEs.2.1]; exact usize_ofNat_eq_u64_toUSize (hEs.2.2.1.trans hEs.2.1.symm)
  have hUd : (evalAddrSlotD s.width s.dst hi (getSlotD hi (desc.sDstIdx?.getD sIdx))).toUSize =
      USize.ofNat (r.dst + k * r.w.bytes) := by
    rw [haD, ← hrW, ← hEd.2.1]; exact usize_ofNat_eq_u64_toUSize (hEd.2.2.1.trans hEd.2.1.symm)
  exact ⟨hrW, hUs, by rw [← hUs, haS, ← hrW]; exact hEs.2.2.1, hEs.2.2.2,
    hUd, by rw [← hUd, haD, ← hrW]; exact hEd.2.2.1, hEd.2.2.2⟩
private theorem soa_iter_post_step {hi0 hi1 mem1 : ByteArray} {hdr bodyOff exitOff k : Nat}
    {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool} {hCmp? : Option Slot}
    {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive
      isRotated hCmp? stEnd desc)
    (hkLt : k < nU64.toNat) (hidx0 : getSlotD hi0 desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx0 : getSlotD hi0 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi0 s = getSlotD hiStart s)
    (hinvStep : MemSoaSymInv fn.numSlots.toNat k sIdx (desc.sDstIdx?.getD sIdx) hi0 memStart
      ld.2.2.2.2.1 desc.streamsList rs stEnd hi1 mem1) :
    SoaIterPost fn.numSlots.toNat liveIn k stEnd desc hiStart hi0 hi1 memStart mem1 i0 dstIdx0 rs :=
  by
  obtain ⟨_, _, _, _, _, hdst0Eq, _, hstepI, _, hstepD, hlenEq, _, _⟩ := ld
  obtain ⟨_, _, hhiSz, hmemSz, hunwr, hsem, _, hmemInv⟩ := hinvStep
  have hI1 : getSlotD hi1 desc.sIdx = i0 + UInt64.ofNat (k + 1) := by
    have h := hsem sIdx hv.sIdxLt; rw [hv.sIdxNext] at h
    dsimp only [MemSoaSymValSem] at h; rw [← hv.sIdxEq, hidx0] at h
    exact hv.sIdxEq.symm ▸ (h.2.trans (hstepI k hkLt))
  have hD1 : getSlotD hi1 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat (k + 1) := by
    rcases hv.dstIdxProp with hN | ⟨sO, hS, _, hLt, hNx⟩
    · rw [hN, hdst0Eq hN]; exact hI1
    · rw [hS]; have h := hsem sO hLt; rw [hNx] at h; dsimp only [MemSoaSymValSem] at h
      rw [(by simpa [hS] using hdidx0 : getSlotD hi0 sO = dstIdx0 + UInt64.ofNat k)] at h
      exact h.2.trans (hstepD sO hS k hkLt)
  refine ⟨hhiSz, hmemSz, hI1, hD1, fun s hs hu => (hunwr s hs hu).trans (hinv0 s hs hu), ?_, ?_⟩
  · intro s hs hlv hneI hneO
    rcases hv.wrLiveOk s.toNat hs with hu | hi | ⟨sO, hO, hvO⟩ | ⟨_, hdE⟩
    · exact (hunwr s hs hu).trans (hinv0 s hs hu)
    · exact absurd (UInt16.toNat.inj hi) (hv.sIdxEq ▸ hneI)
    · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
    · rw [hv.exitEq] at hlv; rw [hlv] at hdE; cases hdE
  · intro j hj _
    have hm := hmemInv [] (by rw [hv.streamsEq, List.append_nil]) j hj (hmemSz.symm ▸ hj)
    have hlen : stEnd.streams.size = rs.length := by
      rw [← Array.length_toList, ← hv.streamsEq]; exact hlenEq
    simpa [hlen] using hm
private theorem memSoa_unrot_loop {hdr : Nat} {hinfo : MemHeaderInfo} {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (heval : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k < nU64.toNat →
      loopCond hinfo.inclusive (i0 + UInt64.ofNat k) (evalLimSlotD hinfo.lim hiStart) = true)
    (hcondF : loopCond hinfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD hinfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (_hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
      (_hlive0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
        (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hi s = getSlotD hiStart s)
      (_hmemInv : ∀ j (hj : j < memStart.size),
        mem[j]'(hmemSz.symm ▸ hj) = soaTargetByte memStart j hj (rs.map (·, k))),
      SoaLoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 nU64 rs pc hi mem := by
  have hwf := ld.1; have hcode := ld.2.1; have hns := ld.2.2.1
  have hhiS := ld.2.2.2.1; have hmemS := ld.2.2.2.2.1
  have hinitP := initMemSoaSymState_sz_lu fn.numSlots.toNat hinfo.hCmp?
  have hldsEnd : ∀ i, i < stEnd.loads.size →
      let e := stEnd.loads.getD i (.w1, default, false)
      ∃ s ∈ desc.streamsList, s.width = e.1 ∧ s.src = e.2.1 := by
    have hlu := (evalMemSoaBody_trace ⟨hinitP.1, hinitP.2.1⟩ heval).2.2.2.2.2.2.2 hinitP.2.2.2
    intro i hi; obtain ⟨s, hs, h1, h2⟩ := hlu i hi (hv.loadsUsed i hi)
    exact ⟨s, hv.streamsEq.symm ▸ hs, h1, h2⟩
  have hinitStr : (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).streams.toList = [] :=
    hinitP.2.2.1
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0 hmemInv
    have hkEq : k = nU64.toNat := (Nat.add_zero k).symm.trans hk; subst hkEq
    obtain ⟨_, _, _, pc', hi', hpc', hsteps, hhi'Sz, hag⟩ := matchMemHeaders?_exec hwf hcode
      (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) (hmemSz.symm ▸ hmemS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        false from by rw [← hv.sIdxEq, hidx, soaInv_slots_agree_lim hv.limInv hinv0]; exact hcondF]
      at hpc'
    rw [ite_eq_right (by decide), ← hv.exitEq] at hpc'
    refine ⟨pc', hi', mem, hmemSz, hpc', hsteps, hhi'Sz.trans hhiSz,
      (hag desc.sIdx (hv.sIdxEq.symm ▸ hv.sIdxLt)
        (fun h => (hv.hCmpOk _ h).2.1 hv.sIdxEq)).trans hidx, fun sO hO => ?_,
      fun s hs hlv hneI hneO =>
        (hag s hs (fun h => by rw [soaHcmp_dead_unrot heval hv h] at hlv; cases hlv)).trans
          (hlive0 s hs hlv hneI hneO), hmemInv⟩
    rcases hv.dstIdxProp with hN | ⟨_, hS, _, hL, _⟩
    · rw [hN] at hO; cases hO
    · rw [hS] at hO; cases Option.some.inj hO
      rw [hag sO hL (fun h => (hv.hCmpOk sO h).2.2.1 sO hS rfl)]; simpa [hS] using hdidx
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 _ hmemInv
    have hkLt : k < nU64.toNat := hk ▸ Nat.lt_add_of_pos_right (Nat.succ_pos r)
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hstepH, hhiBSz, hagH⟩ := matchMemHeaders?_exec hwf
      hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) (hmemSz.symm ▸ hmemS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        true from by
          rw [← hv.sIdxEq, hidx, soaInv_slots_agree_lim hv.limInv hinv0]; exact hcondT k hkLt]
      at hpcB
    rw [ite_eq_left rfl] at hpcB
    have hctx := mkSoaIterCtxOk ld hv hkLt hidx hdidx hinv0
    obtain ⟨pcNext, hiNext, memNext, hpcNext, hstepsB, hinvEnd⟩ :=
      evalMemSoaBody_exec hctx hwf hhdrLt hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS)
        (initMemSoaSymState_inv hv.nsLe hhiBSz hmemSz hagH hmemInv) heval
        hv.streamsEq hv.diEq hldsEnd ⟨desc.streamsList, by rw [hinitStr, List.nil_append]⟩
        pcB hpcB
    have hsteps1 : LocalSteps P pc hi mem pcNext hiNext memNext := by
      rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepH
      exact .trans hstepH hloc
    obtain ⟨ipHi, ipMem, ipI1, ipD1, ipUnwr, ipLive, ipMemInv⟩ :=
      soa_iter_post_step ld hv hkLt hidx hdidx hinv0 hinvEnd
    have hkN : k + 1 + r = nU64.toNat :=
      (Nat.add_right_comm k 1 r).trans ((Nat.add_assoc k r 1).trans hk)
    obtain ⟨pcE, hiE, memE, hmemE, hpcE, hstepsR, hhiE, hIE, hDE, hLE, hME⟩ :=
      ih (k + 1) hkN pcNext hiNext memNext hpcNext (ipHi.trans hhiSz) ipMem
        ipI1 ipD1 ipUnwr ipLive (fun j hj => ipMemInv j hj (ipMem.symm ▸ hj))
    exact ⟨pcE, hiE, memE, hmemE, hpcE, .trans hsteps1 hstepsR, hhiE, hIE, hDE, hLE, hME⟩
private theorem memSoa_rot_bodyEq {ns : Nat} {linfo : MemRotLatchInfo}
    {stBody stEnd : MemSoaSymState} (hsz : stBody.slots.size = ns ∧ stBody.written.size = ns)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd) :
    stEnd.loads = stBody.loads ∧ stEnd.dstIdx? = stBody.dstIdx? ∧
    stEnd.streams = stBody.streams := by
  unfold stepMemSoaRotLatchSym at hsym
  cases hinc : linfo.isIncJlt with
  | true =>
    rw [hinc, ite_eq_left rfl] at hsym; obtain ⟨_, hs1⟩ := ite_none_elim hsym
    obtain ⟨_, _, _, hld, hdi, hstr, _, _⟩ := soaSetSlot_props hsz hs1; exact ⟨hld, hdi, hstr⟩
  | false =>
    rw [hinc, ite_eq_right (by decide)] at hsym
    cases hhc : linfo.hCmp? with
    | none => rw [hhc] at hsym; cases Option.some.inj hsym; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
      rw [hhc] at hsym
      obtain ⟨_, _, _, hld, hdi, hstr, _, _⟩ := soaSetSlot_props hsz hsym; exact ⟨hld, hdi, hstr⟩
private theorem memSoa_rot_stepOne {hi mem : ByteArray} {hdr latch k : Nat} {pc : USize}
    {linfo : MemRotLatchInfo} {stBody stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initMemSoaSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
      linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc)
    (hstreamsBody : desc.streamsList = stBody.streams.toList)
    (hdiBody : stBody.dstIdx? = some (desc.sDstIdx?.getD linfo.sIdx))
    (hldsBody : ∀ i, i < stBody.loads.size →
      let e := stBody.loads.getD i (.w1, default, false)
      ∃ s ∈ desc.streamsList, s.width = e.1 ∧ s.src = e.2.1)
    (hkLt : k < nU64.toNat) (hpc : pc.toNat = fn.entry.toNat + hdr)
    (hhiSz : hi.size = hiStart.size) (hmemSz : mem.size = memStart.size)
    (hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
    (hmemInv : ∀ j (hj : j < memStart.size),
      mem[j]'(hmemSz.symm ▸ hj) = soaTargetByte memStart j hj (rs.map (·, k))) :
    ∃ (pcNext : USize) (hiNext memNext : ByteArray),
      pcNext.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart)
         then hdr else linfo.exitOff) ∧ LocalSteps P pc hi mem pcNext hiNext memNext ∧
      SoaIterPost fn.numSlots.toNat liveIn k stEnd desc hiStart hi hiNext memStart memNext
        i0 dstIdx0 rs := by
  have hwf := ld.1; have hcode := ld.2.1; have hns := ld.2.2.1; have hhiS := ld.2.2.2.1
  have hctx := mkSoaIterCtxOk ld hv hkLt hidx hdidx hinv0
  obtain ⟨pcL, hiL, memL, hpcL, hstepsB, hinvB⟩ :=
    evalMemSoaBody_exec hctx hwf (matchMemRotLatch?_latch_lt hm) hcode (hhiSz.symm ▸ hns)
      (hhiSz.symm ▸ hhiS)
      (initMemSoaSymState_inv hv.nsLe rfl hmemSz (fun _ _ _ => rfl) hmemInv) heval
      hstreamsBody hdiBody hldsBody ⟨desc.streamsList, rfl⟩ pc hpc
  obtain ⟨_, _, _, pcNext, hiNext, hpcNext, hstepL, hinvEnd⟩ :=
    matchMemSoaRotLatch_exec hwf hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS)
      hm hsym hinvB hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpcL
  have ip := soa_iter_post_step ld hv hkLt hidx hdidx hinv0 hinvEnd
  have hI1L : getSlotD hiNext linfo.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq ▸ ip.2.2.1
  rw [hI1L, soaInv_slots_agree_lim hv.limInv ip.2.2.2.2.1] at hpcNext
  refine ⟨pcNext, hiNext, memL, hpcNext, ?_, ip⟩
  rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepL
  · exact .trans hloc hstepL
private theorem memSoa_rot_loop {hdr latch : Nat} {linfo : MemRotLatchInfo}
    {stBody stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initMemSoaSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
      linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k + 1 < nU64.toNat →
      loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart) = true)
    (hcondF : loopCond linfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD linfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (_hk : k + (rem + 1) = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
      (_hmemInv : ∀ j (hj : j < memStart.size),
        mem[j]'(hmemSz.symm ▸ hj) = soaTargetByte memStart j hj (rs.map (·, k))),
      SoaLoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 nU64 rs pc hi mem := by
  have hinitP := initMemSoaSymState_sz_lu fn.numSlots.toNat none
  have htrB := evalMemSoaBody_trace ⟨hinitP.1, hinitP.2.1⟩ heval
  have hbodyEq := memSoa_rot_bodyEq ⟨htrB.1, htrB.2.1⟩ hsym
  have hldsBody : ∀ i, i < stBody.loads.size →
      let e := stBody.loads.getD i (.w1, default, false)
      ∃ s ∈ desc.streamsList, s.width = e.1 ∧ s.src = e.2.1 := by
    have hlu := (stepMemSoaRotLatchSym_trace ⟨htrB.1, htrB.2.1⟩ hsym).2.2.2.2.2.2.2
      (htrB.2.2.2.2.2.2.2 hinitP.2.2.2)
    intro i hi; have hiE : i < stEnd.loads.size := hbodyEq.1.symm ▸ hi
    obtain ⟨s, hs, h1, h2⟩ := hlu i hiE (hv.loadsUsed i hiE)
    dsimp only at h1 h2 ⊢; rw [hbodyEq.1] at h1 h2
    exact ⟨s, hv.streamsEq.symm ▸ hs, h1, h2⟩
  have hstreamsBody : desc.streamsList = stBody.streams.toList :=
    hv.streamsEq.trans (congrArg Array.toList hbodyEq.2.2)
  have hdiBody : stBody.dstIdx? = some (desc.sDstIdx?.getD linfo.sIdx) :=
    hbodyEq.2.1.symm.trans hv.diEq
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    have hk1 : k + 1 = nU64.toNat := by simpa [Nat.zero_add] using hk
    obtain ⟨pcE, hiE, memE, hpcE, hsteps1, ipHi, ipMem, ipI1, ipD1, _, ipLive, ipMemInv⟩ :=
      memSoa_rot_stepOne ld hm heval hsym hv hstreamsBody hdiBody hldsBody
        (hk1 ▸ Nat.lt_succ_self k) hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    rw [hk1, hcondF, ite_eq_right (by decide), ← hv.exitEq] at hpcE
    refine ⟨pcE, hiE, memE, ipMem, hpcE, hsteps1, ipHi.trans hhiSz, hk1 ▸ ipI1,
      fun sO hO => ?_, ipLive, fun j hj => hk1 ▸ ipMemInv j hj (ipMem.symm ▸ hj)⟩
    rw [hO, hk1] at ipD1; exact ipD1
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    have hkLt : k < nU64.toNat := hk ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have hkN : k + 1 + (r + 1) = nU64.toNat :=
      (Nat.add_right_comm k 1 (r + 1)).trans ((Nat.add_assoc k (r + 1) 1).trans hk)
    have hk1Lt : k + 1 < nU64.toNat := hkN ▸ Nat.lt_add_of_pos_right (Nat.succ_pos r)
    obtain ⟨pcN, hiN, memN, hpcN, hsteps1, ipHi, ipMem, ipI1, ipD1, ipUnwr, _, ipMemInv⟩ :=
      memSoa_rot_stepOne ld hm heval hsym hv hstreamsBody hdiBody hldsBody
        hkLt hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    rw [hcondT k hk1Lt, ite_eq_left rfl] at hpcN
    obtain ⟨pcE, hiE, memE, hmemE, hpcE, hstepsR, hhiE, hIE, hDE, hLE, hME⟩ :=
      ih (k + 1) hkN pcN hiN memN hpcN (ipHi.trans hhiSz) ipMem ipI1 ipD1 ipUnwr
        (fun j hj => ipMemInv j hj (ipMem.symm ▸ hj))
    exact ⟨pcE, hiE, memE, hmemE, hpcE, .trans hsteps1 hstepsR, hhiE, hIE, hDE, hLE, hME⟩
end LoopHelpers
private theorem tryMemSoaHeaders_sound {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {cands : List MemHeaderInfo}
    {desc : MemSoaDesc} (ht : tryMemSoaHeaders fn slice liveIn hdr cands = some desc) :
    ∃ hinfo stEnd, hinfo ∈ cands ∧
      evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc := by
  induction cands with
  | nil => cases ht
  | cons hinfo rest ih =>
    unfold tryMemSoaHeaders at ht; dsimp only at ht
    cases he : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) with
    | none =>
      rw [he] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
      exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
    | some st =>
      rw [he] at ht; dsimp only at ht
      cases hv : validateMemSoaState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some d =>
        rw [hv] at ht; cases Option.some.inj ht
        exact ⟨hinfo, st, List.mem_cons_self, he, validateMemSoaState_props hv⟩
      | none =>
        rw [hv] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
        exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
private theorem checkMemSoaAt_cases {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : MemSoaDesc}
    (hchk : checkMemSoaAt fns fn slice liveIn hdr = some desc) :
    (∃ hinfo stEnd, hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc) ∨
    (∃ latch linfo stBody stEnd, matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initMemSoaSymState fn.numSlots.toNat none) = some stBody ∧
      stepMemSoaRotLatchSym linfo stBody = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
        linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc) := by
  unfold checkMemSoaAt at hchk; dsimp only at hchk; obtain ⟨_, hchk1⟩ := ite_not_none_elim hchk
  cases ht : tryMemSoaHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
  | some d =>
    rw [ht] at hchk1; cases Option.some.inj hchk1; exact Or.inl (tryMemSoaHeaders_sound ht)
  | none =>
    rw [ht] at hchk1; dsimp only at hchk1
    cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
    | none => rw [hf] at hchk1; cases hchk1
    | some linfo =>
      rw [hf] at hchk1; dsimp only at hchk1
      cases he : evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
          (initMemSoaSymState fn.numSlots.toNat none) with
      | none => rw [he] at hchk1; cases hchk1
      | some stBody =>
        rw [he] at hchk1; dsimp only at hchk1
        cases hs : stepMemSoaRotLatchSym linfo stBody with
        | none => rw [hs] at hchk1; cases hchk1
        | some stEnd =>
          rw [hs] at hchk1; dsimp only at hchk1
          obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
          exact Or.inr ⟨latch, linfo, stBody, stEnd, hm, he, hs, validateMemSoaState_props hchk1⟩

/-! ## 5. Public Soundness Theorems (`<= std3`) -/
section PubHelpers
variable {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
  {hi mem : ByteArray}
private theorem soa_mkAgree {hi' hiEnd : ByteArray} (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hhi : hi.size < USize.size) (hhi'Sz : hi'.size = hi.size) (hESz : hiEnd.size = hi.size)
    (hRowSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
    (hag : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD desc.exitOff #[]).getD s.toNat false = true →
      getSlotD hiEnd s = getSlotD hi' s) :
    FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
  ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
    fun s hs hlv ha hb hza hzb => by
      rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
private theorem soa_finishNonZero {pc : USize} {hi' mem' : ByteArray}
    {nU64 iEnd dstIdx0 : UInt64} {rs : List SoaResolved}
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hhi'Sz : hi'.size = hi.size) (hmem'Sz : mem'.size = mem.size)
    (hiEndEq : iEnd = getSlotD hi desc.sIdx + nU64)
    (lp : SoaLoopPost P fn liveIn desc hi mem (getSlotD hi desc.sIdx) dstIdx0 nU64 rs pc hi mem)
    (hRowSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
    (hByte : ∀ j (hj : j < mem.size) (hj' : j < mem'.size),
      mem'[j]'hj' = soaTargetByte mem j hj (rs.map (·, nU64.toNat)))
    (hSlot : ∀ s : Slot, getSlotD hi' s =
      if s = desc.sIdx then iEnd
      else if desc.sDstIdx? = some s then dstIdx0 + nU64
      else getSlotD hi s) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  obtain ⟨pcEnd, hiEnd, memEnd, hMSz, hpcEnd, hsteps, hESz, hIE, hDE, hLE, hME⟩ := lp
  have hmemEq : memEnd = mem' := byteArray_eq_of_size_getElem (hMSz.trans hmem'Sz.symm)
    fun j hj => (hME j (hmem'Sz ▸ hj)).trans (hByte j (hmem'Sz ▸ hj) hj).symm
  subst hmemEq; have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  refine ⟨pcEnd, hiEnd, hpcEnd, hsteps,
    soa_mkAgree hns hhi hhi'Sz hESz hRowSz fun s hs hlv => ?_, hESz, hhi'Sz, hmem'Sz⟩
  rw [hSlot s]
  by_cases hs1 : s = desc.sIdx
  · subst hs1; simp [hIE, hofNatEq, hiEndEq]
  · by_cases hs2 : desc.sDstIdx? = some s
    · simp [hs1, hs2, hDE s hs2, hofNatEq]
    · simp only [hs1, hs2, ↓reduceIte]; exact hLE s hs hlv hs1 (fun sO hO hEq => hs2 (hEq ▸ hO))
private theorem soa_mkLoopData {slice : Array Instr} {nU64 dstIdx0 : UInt64}
    {rs : List SoaResolved} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size)
    (hmem : mem.size < USize.size)
    (hstepI0 : ∀ k, k < nU64.toNat →
      (getSlotD hi desc.sIdx + UInt64.ofNat k).toNat = (getSlotD hi desc.sIdx).toNat + k ∧
      stepMemIdx desc.idx32 (getSlotD hi desc.sIdx + UInt64.ofNat k) =
        getSlotD hi desc.sIdx + UInt64.ofNat (k + 1))
    (hdi0N : desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx)
    (hwrap : ∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true)
    (hlen : desc.streamsList.length = rs.length) (hval : SoaResolvedValid rs nU64.toNat mem.size)
    (hrp : ∀ (idx : Nat) (h1 : idx < desc.streamsList.length) (h2 : idx < rs.length),
      SoaStreamRangeProp mem.size (getSlotD hi desc.sIdx) dstIdx0 nU64 hi
        (desc.streamsList[idx]'h1) (rs[idx]'h2)) :
    SoaLoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 nU64 rs :=
  let hstepD := fun sO hO k hk => (checkDstIdxWrap_elem (hwrap sO hO)).2.2 k hk
  ⟨hwf, hcode, hns, hhi, hmem, hdi0N, fun k hk => (hstepI0 k hk).1, fun k hk => (hstepI0 k hk).2,
    fun k hk => by
      cases hsd : desc.sDstIdx? with
      | none => rw [hdi0N hsd]; exact (hstepI0 k hk).1
      | some sO => exact (hstepD sO hsd k hk).1,
    fun sO hO k hk => (hstepD sO hO k hk).2, hlen, hval, hrp⟩
end PubHelpers

/-- Main `LocalSteps` soundness theorem for `checkMemSoaAt` (`<= std3`): whenever `checkMemSoaAt`
accepts `desc` and `execMemSoaHi` returns `.ok () hi' mem'`, multi-step `LocalSteps` execution of
the original loop reaches `desc.exitOff` with identical memory `mem'` and `FrameLiveAgree` on all
exit-live slots. -/
public theorem checkMemSoaAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemSoaHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have hcode := extractSlice_code_props hbound hslice
  obtain ⟨nU64, iEnd, hmem, hhi'Sz, hmem'Sz, htc, hcases⟩ := execMemSoaHi_unpack hrun
  obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, hRotTC⟩ := computeTripCount?_props htc
  have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  rcases checkMemSoaAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ | ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩
  · rcases hcases with ⟨hn0, hhiEq, hmemEq⟩ |
      ⟨hnNe, dstIdx0, rs, hdi0, hdi0N, hwrap, hlen, hval, hrp, hByte, hSlot⟩
    · subst hi'; subst mem'
      obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 hn0
      obtain ⟨_, _, _, pcEnd, hiEnd, hpcEnd, hsteps, hESz, hagH⟩ := matchMemHeaders?_exec hwf hcode
        hns hhi hmem hmemL hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
      rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0] at hpcEnd
      rw [ite_eq_right (by decide), ← hv.exitEq] at hpcEnd
      exact ⟨pcEnd, hiEnd, hpcEnd, hsteps,
        soa_mkAgree hns hhi rfl hESz (hv.exitEq ▸ hv.exitLiveSz)
          (fun s hs hlv => hagH s hs
            (fun h => by rw [soaHcmp_dead_unrot heval hv h] at hlv; cases hlv)),
        hESz, rfl, rfl⟩
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 hnNe
      have ld := soa_mkLoopData hwf hcode hns hhi hmem hstepI0 hdi0N hwrap hlen hval hrp
      exact soa_finishNonZero hns hhi hhi'Sz hmem'Sz hiEndEq
        (memSoa_unrot_loop ld hmemL heval hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp)
          (by simp [hdi0]) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
          (fun j hj => (soaTargetByte_zeros mem j hj rs).symm))
        (hv.exitEq ▸ hv.exitLiveSz) hByte (hSlot hv.dstIdx_ne)
  · obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hcases with ⟨rfl, _, _⟩ |
      ⟨_, dstIdx0, rs, hdi0, hdi0N, hwrap, hlen, hval, hrp, hByte, hSlot⟩
    · simp at hnPos
    · have ld := soa_mkLoopData hwf hcode hns hhi hmem hstepI0 hdi0N hwrap hlen hval hrp
      obtain ⟨rem0, hrem0⟩ : ∃ rem0, nU64.toNat = rem0 + 1 :=
        ⟨nU64.toNat - 1, (Nat.sub_add_cancel hnPos).symm⟩
      exact soa_finishNonZero hns hhi hhi'Sz hmem'Sz hiEndEq
        (memSoa_rot_loop ld hm heval hsym hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          rem0 0 ((Nat.zero_add _).trans hrem0.symm) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp)
          (by simp [hdi0]) (fun _ _ _ => rfl) (fun j hj => (soaTargetByte_zeros mem j hj rs).symm))
        (hv.exitEq ▸ hv.exitLiveSz) hByte (hSlot hv.dstIdx_ne)

/-- Main Wave-2 `PackedStepRel` soundness theorem for `MemSoaKernel` (`<= std3`). -/
public theorem checkMemSoaAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {c : BankCfg} {hi' mem' : ByteArray} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execMemSoaHi desc c.hi c.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size ∧ mem'.size = c.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemSoaAt_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz, hmem'Sz⟩

/-- Direct multi-step `VM.stepSafe` (`VMSafeSteps`) soundness theorem for `MemSoaKernel`
(`<= std3`). -/
public theorem checkMemSoaAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {s : VM.State} {hi' mem' : ByteArray} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execMemSoaHi desc s.hi s.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, mem', s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size ∧ mem'.size = s.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemSoaAt_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz, hmem'Sz⟩
end LeanQbe.T.FastInterp
