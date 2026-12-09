/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep

/-!
# Soundness Proofs for Chain-Validated Superinstruction Executors (`Pack64SuperChainLemmas`)

Proves `execSupN_sound` (`PackStepOutSpec`) for all `K=32` specialized superinstruction executors
in `Pack64SuperChain`, including the `LiveStateRel` / `FrameLiveAgree` dead-intermediate-slot
soundness bridge for `skipDead > 0` superops (`2, 14, 23, 33, 38, 40, 56, 71`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Byte-Level `Frame.set` Overwrite & Commutativity Lemmas -/

private theorem byteArray_eq_of_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ j (ha : j < a.size) (hb : j < b.size), a[j]'ha = b[j]'hb) : a = b := by
  cases a with | mk da => cases b with | mk db =>
  congr 1
  exact Array.ext hsz fun j ha hb => hget j ha hb

private theorem frame_set_getElem (hi : ByteArray) (d : Slot) (v : UInt64)
    (hd : Frame.SlotOk hi d) (hhi : hi.size < USize.size)
    (j : Nat) (hj : j < (Frame.set hi d v hd hhi).size) :
    (Frame.set hi d v hd hhi)[j]'hj =
      if d.toNat * 8 ≤ j ∧ j < d.toNat * 8 + 8 then
        (v >>> UInt64.ofNat ((j - d.toNat * 8) * 8)).toUInt8
      else hi[j]'(by rw [Frame.set_size] at hj; exact hj) := by
  unfold Frame.set Frame.slotSet st8
  have h := ByteArray.getElem_usetUInt64LE hi (Frame.slotOff d) v
    (by rw [Frame.slotOff_toNat]; exact hd) j hj
  simp only [Frame.slotOff_toNat] at h
  exact h

private theorem frame_set_set_same {hi : ByteArray} {d : Slot} {v1 v2 : UInt64}
    {hd : Frame.SlotOk hi d} {hhi : hi.size < USize.size}
    {hd' : Frame.SlotOk (Frame.set hi d v1 hd hhi) d}
    {hhi' : (Frame.set hi d v1 hd hhi).size < USize.size} :
    Frame.set (Frame.set hi d v1 hd hhi) d v2 hd' hhi' = Frame.set hi d v2 hd hhi := by
  refine byteArray_eq_of_getElem (by simp only [Frame.set_size]) fun j hj1 hj2 => ?_
  rw [frame_set_getElem]
  conv => rhs; rw [frame_set_getElem]
  by_cases hr : d.toNat * 8 ≤ j ∧ j < d.toNat * 8 + 8
  · simp only [hr, and_self, ↓reduceIte]
  · simp only [hr, ↓reduceIte]
    rw [frame_set_getElem]
    simp only [hr, ↓reduceIte]

private theorem frame_set_set_comm {hi : ByteArray} {d1 d2 : Slot} {v1 v2 : UInt64}
    (hne : d1 ≠ d2) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
    {hhi : hi.size < USize.size}
    {hd2' : Frame.SlotOk (Frame.set hi d1 v1 hd1 hhi) d2}
    {hhi1 : (Frame.set hi d1 v1 hd1 hhi).size < USize.size}
    {hd1' : Frame.SlotOk (Frame.set hi d2 v2 hd2 hhi) d1}
    {hhi2 : (Frame.set hi d2 v2 hd2 hhi).size < USize.size} :
    Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2 hd2' hhi1 =
      Frame.set (Frame.set hi d2 v2 hd2 hhi) d1 v1 hd1' hhi2 := by
  have hneN : d1.toNat ≠ d2.toNat := fun h => hne (UInt16.toNat.inj h)
  refine byteArray_eq_of_getElem (by simp only [Frame.set_size]) fun j hj1 hj2 => ?_
  rw [frame_set_getElem]
  conv => rhs; rw [frame_set_getElem]
  by_cases hr2 : d2.toNat * 8 ≤ j ∧ j < d2.toNat * 8 + 8
  · have hr1 : ¬(d1.toNat * 8 ≤ j ∧ j < d1.toNat * 8 + 8) := by omega
    simp only [hr2, and_self, hr1, ↓reduceIte]
    rw [frame_set_getElem]
    simp only [hr2, and_self, ↓reduceIte]
  · simp only [hr2, ↓reduceIte]
    rw [frame_set_getElem]
    by_cases hr1 : d1.toNat * 8 ≤ j ∧ j < d1.toNat * 8 + 8
    · simp only [hr1, and_self, ↓reduceIte]
    · simp only [hr1, ↓reduceIte]
      rw [frame_set_getElem]
      simp only [hr2, ↓reduceIte]

private theorem cset3_eq_cset2_of_eq12 {hi : ByteArray} {hhi : hi.size < USize.size}
    {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq : d1 =
      d2) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = cset2 hi hhi d2 d3 v2 v3 hd2 hd3 := by
  subst heq
  unfold cset3 cset2
  dsimp only
  congr 1
  exact frame_set_set_same

private theorem cset3_eq_cset2_of_eq13 {hi : ByteArray} {hhi : hi.size < USize.size}
    {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq : d1 =
      d3) {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = cset2 hi hhi d2 d3 v2 v3 hd2 hd3 := by
  subst heq
  by_cases h12 : d1 = d2
  · exact cset3_eq_cset2_of_eq12 h12
  · unfold cset3 cset2
    dsimp only
    have hcomm :
        Frame.set (Frame.set hi d1 v1 hd1 hhi) d2 v2
          (chain_slotOk_of_eq (Frame.set_size hi d1 v1 hd1 hhi).symm hd2)
          (chain_lt_of_eq (Frame.set_size hi d1 v1 hd1 hhi) hhi) =
        Frame.set (Frame.set hi d2 v2 hd2 hhi) d1 v1
          (chain_slotOk_of_eq (Frame.set_size hi d2 v2 hd2 hhi).symm hd1)
          (chain_lt_of_eq (Frame.set_size hi d2 v2 hd2 hhi) hhi) :=
      frame_set_set_comm h12
    have hcongr : ∀ (a b : ByteArray) (hab : a = b)
        (ha : Frame.SlotOk a d1) (hb : Frame.SlotOk b d1)
        (hza : a.size < USize.size) (hzb : b.size < USize.size),
        Frame.set a d1 v3 ha hza = Frame.set b d1 v3 hb hzb := by
      intro a b hab _ _ _ _; subst hab; rfl
    exact (hcongr _ _ hcomm _
      (chain_slotOk_of_eq ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _ _ _ _)).symm hd1)
      _ (chain_lt_of_eq ((Frame.set_size _ _ _ _ _).trans (Frame.set_size _ _ _ _ _)) hhi)).trans
      frame_set_set_same

public theorem cset3_eq_set_of_eq13_23 {hi : ByteArray} {hhi : hi.size < USize.size}
    {d1 d2 d3 : Slot} {v1 v2 v3 : UInt64}
    (heq1 : d1 = d3) (heq2 : d2 = d3)
    {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} {hd3 : Frame.SlotOk hi d3} :
    cset3 hi hhi d1 d2 d3 v1 v2 v3 hd1 hd2 hd3 = Frame.set hi d3 v3 hd3 hhi := by
  subst heq1; subst heq2
  have h1 := cset3_eq_cset2_of_eq12 (hi := hi) (hhi := hhi) (v1 := v1) (v2 := v2) (v3 := v3)
    (hd1 := hd1) (hd2 := hd2) (hd3 := hd3) rfl
  rw [h1]
  unfold cset2; dsimp only
  exact frame_set_set_same

public theorem cset2_size {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 : Slot} {v0 v1 : UInt64} {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} :
    (cset2 hi hhi d0 d1 v0 v1 hd0 hd1).size = hi.size := by
  unfold cset2; dsimp only; rw [Frame.set_size, Frame.set_size]

public theorem cset3_size {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 d2 : Slot} {v0 v1 v2 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2} :
    (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2).size = hi.size := by
  unfold cset3; dsimp only; rw [Frame.set_size, Frame.set_size, Frame.set_size]

/-! ## 2. Additional `VM.stepSafeAux` Equations for Pair/Triple Tail Ops -/

private theorem aux_mov {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .mov w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .mov w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz) (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux_cmpIult32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .cmpIult32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .cmpIult32 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (if Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi < (simm w o hf hz).toUInt64
           then 1 else 0)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  simp only [decide_eq_true_eq]

public theorem aux_cmpIuge32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc, hi, mem, [], 0⟩ (decodeBaseWord .cmpIuge32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl pc hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk false
      (fun hm => Bool.noConfusion hm) (decodeBaseWord .cmpIuge32 w o hf hz) hs =
      .next (pc + 1)
        (Frame.set hi (ss1 w o hf hz)
          (if (simm w o hf hz).toUInt64 ≤ Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi
           then 1 else 0)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [VM.vmEvalCmp_eq, evalCmp, evalCmpBool]
  simp only [decide_eq_true_eq]

private theorem aux2_jmp {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .jmp w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jmp w o hf hz) hs =
      .next (simm w o hf hz >>> 3).toUSize hi mem ⟨[], [], 0, 0⟩ := rfl

private theorem aux2_jult {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .jult w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jult w o hf hz) hs =
      .next
        (if Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi <
            Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi
         then (simm w o hf hz >>> 3).toUSize else pc + 2)
        hi mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_one_add_one]

private theorem aux2_juge {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .juge w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .juge w o hf hz) hs =
      .next
        (if Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi ≤
            Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi
         then (simm w o hf hz >>> 3).toUSize else pc + 2)
        hi mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_one_add_one]

public theorem aux2_jnz {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .jnz w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jnz w o hf hz) hs =
      .next
        (if Frame.get hi (ss1 w o hf hz) (aux_ok hs) hhi != 0
         then (simm w o hf hz >>> 3).toUSize else pc + 2)
        hi mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_one_add_one]

private theorem aux2_ld4 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .ld4 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld4 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (ld4 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_ld4 hs

public theorem aux2_ld1 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .ld1 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld1 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (ld1 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)))
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_one_add_one, superLd1_and_ff]

public theorem aux2_ld4x {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .ld4x w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld4x w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (ld4 mem
            (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
              (Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2.1) hhi <<< 2) +
              (simm w o hf hz).toUInt64).toUSize
            (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_ld4x hs

public theorem aux2_ld1x {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .ld1x w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld1x w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          (ld1 mem
            (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
              Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2.1) hhi +
              (simm w o hf hz).toUInt64).toUSize
            (aux_lt (hs.2.2.2 hhi hs.2.1 hs.2.2.1)))
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_one_add_one, superLd1_and_ff]

public theorem aux2_st4 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 1, hi, mem, [], 0⟩ (decodeBaseWord .st4 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .st4 w o hf hz) hs =
      .next (pc + 2) hi
        (st4 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
          (Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi)
          (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
        ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  simp only [Bool.false_eq_true, ↓reduceDIte, usize_add_one_add_one]

public theorem aux2_addI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc +
      1, hi, mem, [], 0⟩ (decodeBaseWord .addI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 1) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .addI32 w o hf hz) hs =
      .next (pc + 2)
        (Frame.set hi (ss1 w o hf hz)
          ((Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi + (simm w o hf hz).toUInt64) &&&
            0xffffffff)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_one_add_one] using aux_addI32 hs

private theorem aux3_ld8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .ld8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld8 w o hf hz) hs =
      .next (pc + 3)
        (Frame.set hi (ss1 w o hf hz)
          (ld8 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_two_add_one] using aux_ld8 hs

private theorem aux3_ld4 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .ld4 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .ld4 w o hf hz) hs =
      .next (pc + 3)
        (Frame.set hi (ss1 w o hf hz)
          (ld4 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
            (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_two_add_one] using aux_ld4 hs

public theorem aux3_st8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .st8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .st8 w o hf hz) hs =
      .next (pc + 3) hi
        (st8 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
          (Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi)
          (aux_lt (hs.2.2 hhi hs.2.1)) hmem)
        ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_two_add_one] using aux_st8 hs

public theorem aux3_st1 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .st1 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .st1 w o hf hz) hs =
      .next (pc + 3) hi
        (st1 mem (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi).toUSize
          (Frame.get hi (ss1 w o hf hz) (aux_ok hs.1) hhi)
          (aux_lt (hs.2.2 hhi hs.2.1)))
        ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_two_add_one]

public theorem aux3_addM64 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc +
      2, hi, mem, [], 0⟩ (decodeBaseWord .addM64 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .addM64 w o hf hz) hs =
      .next (pc + 3)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2.1) hhi +
            Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2) hhi)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  simpa only [usize_add_two_add_one] using aux_addM64 hs

public theorem aux3_jmp {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .jmp w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jmp w o hf hz) hs =
      .next (simm w o hf hz >>> 3).toUSize hi mem ⟨[], [], 0, 0⟩ := rfl

public theorem aux3_jeqI8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .jeqI8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jeqI8 w o hf hz) hs =
      .next
        (if Frame.get hi (ss1 w o hf hz) (aux_ok hs) hhi == (sb2 w o hf hz).toUInt64
         then (simm w o hf hz >>> 3).toUSize else pc + 3)
        hi mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_two_add_one]

public theorem aux3_jneI8 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .jneI8 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .jneI8 w o hf hz) hs =
      .next
        (if Frame.get hi (ss1 w o hf hz) (aux_ok hs) hhi != (sb2 w o hf hz).toUInt64
         then (simm w o hf hz >>> 3).toUSize else pc + 3)
        hi mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_two_add_one]

public theorem aux3_andI32 {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc +
      2, hi, mem, [], 0⟩ (decodeBaseWord .andI32 w o hf hz)) :
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .andI32 w o hf hz) hs =
      .next (pc + 3)
        (Frame.set hi (ss1 w o hf hz)
          (Frame.get hi (ss2 w o hf hz) (aux_ok hs.2) hhi &&& (simm w o hf hz).toUInt64)
          (aux_ok hs.1) hhi)
        mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux]
  rw [usize_add_two_add_one]

public theorem aux3_subb {w : ByteArray} {o pc : USize} {hf : o.toNat + 8 ≤ w.size}
    {hz : w.size < superWordsLimit} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    (hs : VM.InstrSafe ⟨#[], #[], #[]⟩ ⟨pc + 2, hi, mem, [], 0⟩ (decodeBaseWord .subb w o hf hz)) :
    let va := Frame.get hi (ss3 w o hf hz) (aux_ok hs.2.2.1) hhi
    let vb := Frame.get hi (ss4 w o hf hz) (aux_ok hs.2.2.2.1) hhi
    let cin : UInt64 :=
      (decide (Frame.get hi (ss5 w o hf hz) (aux_ok hs.2.2.2.2) hhi != 0)).toUInt64
    let r1 : UInt64 := (decide (va < vb)).toUInt64 ||| ((decide (va == vb)).toUInt64 &&& cin)
    VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pc + 2) hi mem ⟨[], [], 0, 0⟩ hmem hhi superNilPoolOk
      false (fun hm => Bool.noConfusion hm) (decodeBaseWord .subb w o hf hz) hs =
      .next (pc + 3) (cset2 hi hhi (ss1 w o hf hz) (ss2 w o hf hz) (va - vb - cin) r1
        (aux_ok hs.1) (aux_ok hs.2.1)) mem ⟨[], [], 0, 0⟩ := by
  dsimp only [decodeBaseWord, VM.stepSafeAux, cset2]
  simp only [u64_and_allOnes_eq, usize_add_two_add_one]

/-! ## 3. Shared Pair / Triple `stepBank` Chain & `LiveStateRel` Skip-Dead Bridges -/

public theorem pair_bankSteps {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 : BaseKind} {ch : SuperChain}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 k2 ch)
    {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 = op) {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩)
    {hi1 mem1 hi2 mem2 : ByteArray} {pc2 : USize}
    (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) (hInv.h2 haux1) =
      .next pc2 hi2 mem2 ⟨[], [], 0, 0⟩) :
    let hm := (checkPacked_sound hchk).1
    let hbh := packHaltsByte_bankHalts hm hpB
    ∃ (hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩),
      isCallOrRet (P.code[(pcByte >>> 3).toNat]'hbh.bankSafe.hpc) = false ∧
      stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hbh.bankSafe =
        .next ((pcByte >>> 3) + 1) hi1 mem1 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 = .next pc2 hi2 mem2 bank ∧
      PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pc2 hi2 mem2 bank) := by
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe
  have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .pair k1 k2 :=
    ⟨⟨op, .pair k1 k2, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hinfo := superPair_info hchk hw hs.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hInv.h1
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P hInv.h1 hs.hmem hs.hhi).trans haux1
  have hstep1 := stepBank_of_baseAux hs hcode1 haux1P
  have hbh1 := hbh.next hstep1
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hbh1.bankSafe.hpc =
      decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
    (baseWord_code_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.1).trans
      (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
  have hins2P := instrSafe_decodeBaseWord_prog (P2 := P) k2 w (pcByte + 8) hf2 hz (hInv.h2 haux1)
  have haux2P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz)
    hins2P (hInv.h2 haux1) hmem1 hhi1).trans haux2
  have hstep2 := stepBank_of_baseAux hbh1.bankSafe hcode2 haux2P
  have hcr1 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hs.hpc) = false := by
    change isCallOrRet (P.code.uget (pcByte >>> 3) hs.hpc) = false
    rw [hcode1]; exact isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz
  have hcr2 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hbh1.bankSafe.hpc) = false := by
    change isCallOrRet (P.code.uget ((pcByte >>> 3) + 1) hbh1.bankSafe.hpc) = false
    rw [hcode2]; exact isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz
  exact ⟨hbh1.bankSafe, hcr1, hstep1, hcr2, hstep2,
    PackedStepRel.trans hs hstep1 _ (PackedStepRel.one hbh1.bankSafe _ hstep2)⟩

public theorem triple_bankSteps {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 = op) {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch, sd⟩)
    {hi1 mem1 hi2 mem2 hi3 mem3 : ByteArray} {pc3 : USize}
    (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (hhi2 : hi2.size < USize.size) (hmem2 : mem2.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (hInv.h2 haux1) =
      .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩)
    (haux3 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩
      hmem2 hhi2 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k3 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (hInv.h3 hhi1 hmem1 haux1 haux2) =
      .next pc3 hi3 mem3 ⟨[], [], 0, 0⟩) :
    let hm := (checkPacked_sound hchk).1
    let hbh := packHaltsByte_bankHalts hm hpB
    ∃ (hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩)
      (hc2 : BankSafe P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩),
      isCallOrRet (P.code[(pcByte >>> 3).toNat]'hbh.bankSafe.hpc) = false ∧
      stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hbh.bankSafe =
        .next ((pcByte >>> 3) + 1) hi1 mem1 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 =
        .next ((pcByte >>> 3) + 2) hi2 mem2 bank ∧
      isCallOrRet (P.code[((pcByte >>> 3) + 2).toNat]'hc2.hpc) = false ∧
      stepBank P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2 = .next pc3 hi3 mem3 bank ∧
      PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pc3 hi3 mem3 bank) := by
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe
  have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2.1
  have hf3 := hInv.props.2.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .triple k1 k2 k3 :=
    ⟨⟨op, .triple k1 k2 k3, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hInv.h1
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P hInv.h1 hs.hmem hs.hhi).trans haux1
  have hstep1 := stepBank_of_baseAux hs hcode1 haux1P
  have hbh1 := hbh.next hstep1
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hbh1.bankSafe.hpc =
      decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
    (baseWord_code_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.2.1).trans
      (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
  have hins2P := instrSafe_decodeBaseWord_prog (P2 := P) k2 w (pcByte + 8) hf2 hz (hInv.h2 haux1)
  have haux2P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz)
    hins2P (hInv.h2 haux1) hmem1 hhi1).trans haux2
  have hstep2 := stepBank_of_baseAux hbh1.bankSafe hcode2 haux2P
  have hbh2 := hbh1.next hstep2
  have hcode3 : P.code.uget ((pcByte >>> 3) + 2) hbh2.bankSafe.hpc =
      decodeBaseWord k3 w (pcByte + 16) hf3 hz :=
    (baseWord_code_at_off hchk hw hbh2.bankSafe.hpc hinfo.2.2.1 hinfo.2.2.2.2.1).trans
      (decodeBaseWord_off_eq ho3.symm hinfo.2.2.1 hf3 hz)
  have hins3P := instrSafe_decodeBaseWord_prog (P2 := P) k3 w (pcByte + 16) hf3 hz
    (hInv.h3 hhi1 hmem1 haux1 haux2)
  have haux3P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k3 w (pcByte + 16) hf3 hz)
    hins3P (hInv.h3 hhi1 hmem1 haux1 haux2) hmem2 hhi2).trans haux3
  have hstep3 := stepBank_of_baseAux hbh2.bankSafe hcode3 haux3P
  have hcr1 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hs.hpc) = false := by
    change isCallOrRet (P.code.uget (pcByte >>> 3) hs.hpc) = false
    rw [hcode1]; exact isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz
  have hcr2 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hbh1.bankSafe.hpc) = false := by
    change isCallOrRet (P.code.uget ((pcByte >>> 3) + 1) hbh1.bankSafe.hpc) = false
    rw [hcode2]; exact isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz
  have hcr3 : isCallOrRet (P.code[((pcByte >>> 3) + 2).toNat]'hbh2.bankSafe.hpc) = false := by
    change isCallOrRet (P.code.uget ((pcByte >>> 3) + 2) hbh2.bankSafe.hpc) = false
    rw [hcode3]; exact isCallOrRet_decodeBaseWord k3 w (pcByte + 16) hf3 hz
  exact ⟨hbh1.bankSafe, hbh2.bankSafe, hcr1, hstep1, hcr2, hstep2, hcr3, hstep3,
    PackedStepRel.trans hs hstep1 _
      (PackedStepRel.trans hbh1.bankSafe hstep2 _ (PackedStepRel.one hbh2.bankSafe _ hstep3))⟩

public theorem pair_tgt_align {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 : BaseKind} {ch : SuperChain}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem k1 k2 ch)
    {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 = op) {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .pair k1 k2, ch, sd⟩)
    (hbr2 : k2.isFallthrough = false)
    {hi1 mem1 : ByteArray}
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩) :
    (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize * 8 =
      (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1).toUSize := by
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe
  have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .pair k1 k2 :=
    ⟨⟨op, .pair k1 k2, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hinfo := superPair_info hchk hw hs.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hInv.h1
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P hInv.h1 hs.hmem hs.hhi).trans haux1
  have hbh1 := hbh.next (stepBank_of_baseAux hs hcode1 haux1P)
  have hal2' := baseWord_tgt_align_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.1 hbr2
  have hal2 : (simm w (pcByte + 8) hf2 hz &&& 7) = 0 := by
    rw [simm_off_eq ho2 hf2 hinfo.2.1 hz]; exact hal2'
  exact u32_and7_eq_zero_shr3_mul8 hal2

public theorem triple_tgt_align {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    {k1 k2 k3 : BaseKind} {ch : SuperChain}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem k1 k2 k3 ch)
    {op : UInt8} (hOp : pb0 w hInv.props.2.2.2.1 = op) {sd : UInt8}
    (hdesc : superDescOfOp? op = some ⟨op, .triple k1 k2 k3, ch, sd⟩)
    (hbr3 : k3.isFallthrough = false)
    {hi1 mem1 hi2 mem2 : ByteArray}
    (hhi1 : hi1.size < USize.size) (hmem1 : mem1.size < USize.size)
    (haux1 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl (pcByte >>> 3) hi mem ⟨[], [], 0, 0⟩
      hInv.props.2.1 hInv.props.1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩)
    (haux2 : VM.stepSafeAux ⟨#[], #[], #[]⟩ #[] rfl ((pcByte >>> 3) + 1) hi1 mem1 ⟨[], [], 0, 0⟩
      hmem1 hhi1 superNilPoolOk false (fun hm => Bool.noConfusion hm)
      (decodeBaseWord k2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (hInv.h2 haux1) =
      .next ((pcByte >>> 3) + 2) hi2 mem2 ⟨[], [], 0, 0⟩) :
    (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize * 8 =
      (simm w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1).toUSize := by
  have hm := (checkPacked_sound hchk).1
  have hbh := packHaltsByte_bankHalts hm hpB
  have hs := hbh.bankSafe
  have hpcB := packHaltsByte_pcByte hm hpB
  have hf1 := hInv.props.2.2.2.1
  have hf2 := hInv.props.2.2.2.2.1
  have hf3 := hInv.props.2.2.2.2.2
  have hz := hInv.props.2.2.1
  have hf1' : ((pcByte >>> 3) * 8).toNat + 8 ≤ w.size := hpcB ▸ hf1
  have hd' : ∃ desc, superDescOfOp? (@pb0 w ((pcByte >>> 3) * 8) hf1') = some desc ∧
      desc.shape = .triple k1 k2 k3 :=
    ⟨⟨op, .triple k1 k2 k3, ch, sd⟩, by rw [pb0_off_eq hpcB.symm hf1' hf1, hOp]; exact hdesc, rfl⟩
  have hinfo := superTriple_info hchk hw hs.hpc hf1' hd'
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  have hcode1 : P.code.uget (pcByte >>> 3) hs.hpc = decodeBaseWord k1 w pcByte hf1 hz :=
    hinfo.2.2.2.2.2.trans (decodeBaseWord_off_eq hpcB.symm hf1' hf1 hz)
  have hins1P := instrSafe_decodeBaseWord_prog (P2 := P) k1 w pcByte hf1 hz hInv.h1
  have haux1P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k1 w pcByte hf1 hz)
    hins1P hInv.h1 hs.hmem hs.hhi).trans haux1
  have hbh1 := hbh.next (stepBank_of_baseAux hs hcode1 haux1P)
  have hcode2 : P.code.uget ((pcByte >>> 3) + 1) hbh1.bankSafe.hpc =
      decodeBaseWord k2 w (pcByte + 8) hf2 hz :=
    (baseWord_code_at_off hchk hw hbh1.bankSafe.hpc hinfo.2.1 hinfo.2.2.2.1).trans
      (decodeBaseWord_off_eq ho2.symm hinfo.2.1 hf2 hz)
  have hins2P := instrSafe_decodeBaseWord_prog (P2 := P) k2 w (pcByte + 8) hf2 hz (hInv.h2 haux1)
  have haux2P := (stepSafeAux_congr_prog (isCallOrRet_decodeBaseWord k2 w (pcByte + 8) hf2 hz)
    hins2P (hInv.h2 haux1) hmem1 hhi1).trans haux2
  have hbh2 := hbh1.next (stepBank_of_baseAux hbh1.bankSafe hcode2 haux2P)
  have hal3' := baseWord_tgt_align_at_off hchk hw hbh2.bankSafe.hpc hinfo.2.2.1 hinfo.2.2.2.2.1 hbr3
  have hal3 : (simm w (pcByte + 16) hf3 hz &&& 7) = 0 := by
    rw [simm_off_eq ho3 hf3 hinfo.2.2.1 hz]; exact hal3'
  exact u32_and7_eq_zero_shr3_mul8 hal3

public theorem of_packedStepRel_pcByte {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte pcByte' pcEnd : USize} {hi mem hiEnd memEnd : ByteArray} {bank : CallBank}
    (hpcScale : pcByte' = pcEnd * 8)
    (hrel : PackedStepRel P ⟨pcByte >>> 3, hi, mem, bank⟩ (.next pcEnd hiEnd memEnd bank)) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiEnd memEnd bank) := by
  have hm := (checkPacked_sound hchk).1
  refine PackStepSpec.of_packedStepRel fun pc hpcEq hc => ?_
  have hpcSame : pc = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc.hpc]
  subst hpcSame
  exact ⟨.next pcEnd hiEnd memEnd bank,
    (by dsimp only [bankOutToByte]; rw [pack_pc_shl3_u, hpcScale]), hrel⟩

public theorem packStepSpec_of_liveSteps2 {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) (hdir : pp.dirtyOk = true)
    {pcByte pcByte' pcEnd : USize} {hi mem hi1 mem1 hiFull hiSkip memEnd : ByteArray}
    {bank : CallBank} (hdirB : bank.dirtyOk = true)
    {hc0 : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩}
    {hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩}
    (hcr0 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hc0.hpc) = false)
    (hstep0 : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank)
    (hcr1 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false)
    (hstep1 : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 =
      .next pcEnd hiFull memEnd bank)
    (hpcScale : pcByte' = pcEnd * 8)
    (hsz : hiSkip.size = hiFull.size)
    {desc : SuperDesc}
    (hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have := checkMeta_words_size (checkPacked_sound hchk).1
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := hc0.hpc; omega)) = some desc)
    (hagree : ∀ (idx : Nat) (hidx : idx < P.fns.size),
      let fn := P.fns[idx]'hidx
      fn.entry.toNat ≤ (pcByte >>> 3).toNat →
      (pcByte >>> 3).toNat < fn.entry.toNat + fn.codeLen.toNat →
      fn.entry.toNat ≤ pcEnd.toNat →
      pcEnd.toNat < fn.entry.toNat + fn.codeLen.toNat →
      let liveBits := computeLiveHintsBits P.fns fn (extractSlice P.code fn)
      superDeadAt desc pp.words P.code.size (checkMeta_words_size (checkPacked_sound hchk).1)
        (checkMeta_words_lt (checkPacked_sound hchk).1) (pcByte >>> 3).toNat fn.entry.toNat
        (some liveBits) = true →
      ∀ (s : Slot), s.toNat < fn.numSlots.toNat →
        liveBitGet (liveBits.getD (pcEnd.toNat - fn.entry.toNat) #[]) s.toNat = true →
        ∀ (h1 : Frame.SlotOk hiFull s) (h2 : Frame.SlotOk hiSkip s)
          (hz1 : hiFull.size < USize.size),
          Frame.get hiSkip s h2 (hsz ▸ hz1) = Frame.get hiFull s h1 hz1) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiSkip memEnd bank) := by
  have hm := (checkPacked_sound hchk).1
  intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  unfold PackStateRel at hsr
  simp only [hdirB, ↓reduceIte] at hsr
  obtain ⟨hg, hpc0, hmem0, hrc0, hbk0, hstk0, idx, hidx, hge0, hlt0, hfnrc0, hag0⟩ := hsr
  have hs0 := VM.SafeHalts.safeStep ⟨n, hn⟩
  have hcr0' : isCallOrRet (P.code[s.pc.toNat]'hs0.hpc) = false := by
    have : P.code[s.pc.toNat]'hs0.hpc = P.code[(pcByte >>> 3).toNat]'hc0.hpc := by
      congr 1; exact congrArg USize.toNat hpc0.symm
    rw [this]; exact hcr0
  obtain ⟨hc0', hm0⟩ := stepBank_preserves_live_nonCallRet hg hs0 hpc0 hmem0 hrc0 hbk0 hstk0
    hidx hge0 hlt0 hfnrc0 hag0 hcr0'
  have hstep0' : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0' =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank := hstep0
  rw [hstep0'] at hm0
  cases hA0 : VM.stepSafe P s hs0 with
  | done _ _ => rw [hA0] at hm0; exact False.elim hm0
  | next s1 =>
    rw [hA0] at hm0
    obtain ⟨hpc1, hmem1, hrc1, hbk1, hstk1, hge1, hlt1, hfnrc1, hag1⟩ := hm0
    obtain ⟨m1, rfl, hm1⟩ := safeHaltsIn_step_pred hn hs0 hA0
    have hrun1 := runSafeSlow_next_eq ⟨m1 + 1, hn⟩ ⟨m1, hm1⟩ hA0
    have hmsz1 : mem1.size = mem.size := by
      have h := stepBank_mem_size P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0
      rw [hstep0] at h; exact h
    have hs1 := VM.SafeHalts.safeStep ⟨m1, hm1⟩
    have hcr1' : isCallOrRet (P.code[s1.pc.toNat]'hs1.hpc) = false := by
      have : P.code[s1.pc.toNat]'hs1.hpc = P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc := by
        congr 1; exact congrArg USize.toNat hpc1.symm
      rw [this]; exact hcr1
    obtain ⟨hc1', hm1'⟩ := stepBank_preserves_live_nonCallRet
      (c := ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩) hg hs1 hpc1 hmem1 hrc1 hbk1 hstk1
      hidx hge1 hlt1 hfnrc1 hag1 hcr1'
    have hstep1' : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1' =
        .next pcEnd hiFull memEnd bank := hstep1
    rw [hstep1'] at hm1'
    cases hA1 : VM.stepSafe P s1 hs1 with
    | done _ _ => rw [hA1] at hm1'; exact False.elim hm1'
    | next s2 =>
      rw [hA1] at hm1'
      obtain ⟨hpc2, hmem2, hrc2, hbk2, hstk2, hge2, hlt2, hfnrc2, hag2⟩ := hm1'
      obtain ⟨m2, rfl, hm2⟩ := safeHaltsIn_step_pred hm1 hs1 hA1
      have hrun2 := runSafeSlow_next_eq ⟨m2 + 1, hm1⟩ ⟨m2, hm2⟩ hA1
      have hmsz2 : memEnd.size = mem1.size := by
        have h := stepBank_mem_size P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1
        rw [hstep1] at h; exact h
      have hge0' : (P.fns[idx]'hidx).entry.toNat ≤ (pcByte >>> 3).toNat := by
        dsimp only at hpc0; rw [hpc0]; exact hge0
      have hlt0' : (pcByte >>> 3).toNat < (P.fns[idx]'hidx).entry.toNat +
          (P.fns[idx]'hidx).codeLen.toNat := by dsimp only at hpc0; rw [hpc0]; exact hlt0
      have hge2' : (P.fns[idx]'hidx).entry.toNat ≤ pcEnd.toNat := by rw [hpc2]; exact hge2
      have hlt2' : pcEnd.toNat < (P.fns[idx]'hidx).entry.toNat +
          (P.fns[idx]'hidx).codeLen.toNat := by rw [hpc2]; exact hlt2
      have hpc0lt : (pcByte >>> 3).toNat < P.code.size := hc0.hpc
      have hsd := checkPacked_superDead_dirty hchk hdir hidx
        (k := (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat) (by omega)
        (by omega) hpc0lt hdescW
      have hagSkip : FrameLiveAgree (P.fns[idx]'hidx).numSlots
          (fnLiveRow P idx (s2.pc.toNat - (P.fns[idx]'hidx).entry.toNat)) s2.hi hiSkip := by
        refine hag2.congr_right hsz fun sl hsl hlv h1 h2 => ?_
        have hlv' : liveBitGet ((computeLiveHintsBits P.fns (P.fns[idx]'hidx)
            (extractSlice P.code (P.fns[idx]'hidx))).getD
            (pcEnd.toNat - (P.fns[idx]'hidx).entry.toNat) #[]) sl.toNat = true := by
          rw [← hpc2] at hlv
          rw [hg.fnLiveRow_getD_eq_liveBitGet hidx (by omega) hsl] at hlv
          exact hlv
        exact hagree idx hidx hge0' hlt0' hge2' hlt2' hsd sl hsl hlv' h1 h2 hag2.hiB_lt
      refine ⟨pcEnd, m2, s2, hm2, hpcScale, by omega, ?_, hmsz2.trans hmsz1, hrun2.trans hrun1⟩
      unfold PackStateRel
      simp only [hdirB, ↓reduceIte]
      exact ⟨hg, hpc2, hmem2, hrc2, hbk2, hstk2, idx, hidx, hge2, hlt2, hfnrc2, hagSkip⟩

public theorem packStepSpec_of_liveSteps3 {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) (hdir : pp.dirtyOk = true)
    {pcByte pcByte' pcEnd : USize}
    {hi mem hi1 mem1 hi2 mem2 hiFull hiSkip memEnd : ByteArray}
    {bank : CallBank} (hdirB : bank.dirtyOk = true)
    {hc0 : BankSafe P ⟨pcByte >>> 3, hi, mem, bank⟩}
    {hc1 : BankSafe P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩}
    {hc2 : BankSafe P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩}
    (hcr0 : isCallOrRet (P.code[(pcByte >>> 3).toNat]'hc0.hpc) = false)
    (hstep0 : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0 =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank)
    (hcr1 : isCallOrRet (P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc) = false)
    (hstep1 : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1 =
      .next ((pcByte >>> 3) + 2) hi2 mem2 bank)
    (hcr2 : isCallOrRet (P.code[((pcByte >>> 3) + 2).toNat]'hc2.hpc) = false)
    (hstep2 : stepBank P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2 =
      .next pcEnd hiFull memEnd bank)
    (hpcScale : pcByte' = pcEnd * 8)
    (hsz : hiSkip.size = hiFull.size)
    {desc : SuperDesc}
    (hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have := checkMeta_words_size (checkPacked_sound hchk).1
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := hc0.hpc; omega)) = some desc)
    (hagree : ∀ (idx : Nat) (hidx : idx < P.fns.size),
      let fn := P.fns[idx]'hidx
      fn.entry.toNat ≤ (pcByte >>> 3).toNat →
      (pcByte >>> 3).toNat < fn.entry.toNat + fn.codeLen.toNat →
      fn.entry.toNat ≤ pcEnd.toNat →
      pcEnd.toNat < fn.entry.toNat + fn.codeLen.toNat →
      let liveBits := computeLiveHintsBits P.fns fn (extractSlice P.code fn)
      superDeadAt desc pp.words P.code.size (checkMeta_words_size (checkPacked_sound hchk).1)
        (checkMeta_words_lt (checkPacked_sound hchk).1) (pcByte >>> 3).toNat fn.entry.toNat
        (some liveBits) = true →
      ∀ (s : Slot), s.toNat < fn.numSlots.toNat →
        liveBitGet (liveBits.getD (pcEnd.toNat - fn.entry.toNat) #[]) s.toNat = true →
        ∀ (h1 : Frame.SlotOk hiFull s) (h2 : Frame.SlotOk hiSkip s)
          (hz1 : hiFull.size < USize.size),
          Frame.get hiSkip s h2 (hsz ▸ hz1) = Frame.get hiFull s h1 hz1) :
    PackStepSpec P pcByte hi mem bank (.next pcByte' hiSkip memEnd bank) := by
  have hm := (checkPacked_sound hchk).1
  intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  unfold PackStateRel at hsr
  simp only [hdirB, ↓reduceIte] at hsr
  obtain ⟨hg, hpc0, hmem0, hrc0, hbk0, hstk0, idx, hidx, hge0, hlt0, hfnrc0, hag0⟩ := hsr
  have hs0 := VM.SafeHalts.safeStep ⟨n, hn⟩
  have hcr0' : isCallOrRet (P.code[s.pc.toNat]'hs0.hpc) = false := by
    have : P.code[s.pc.toNat]'hs0.hpc = P.code[(pcByte >>> 3).toNat]'hc0.hpc := by
      congr 1; exact congrArg USize.toNat hpc0.symm
    rw [this]; exact hcr0
  obtain ⟨hc0', hm0⟩ := stepBank_preserves_live_nonCallRet hg hs0 hpc0 hmem0 hrc0 hbk0 hstk0
    hidx hge0 hlt0 hfnrc0 hag0 hcr0'
  have hstep0' : stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0' =
      .next ((pcByte >>> 3) + 1) hi1 mem1 bank := hstep0
  rw [hstep0'] at hm0
  cases hA0 : VM.stepSafe P s hs0 with
  | done _ _ => rw [hA0] at hm0; exact False.elim hm0
  | next s1 =>
    rw [hA0] at hm0
    obtain ⟨hpc1, hmem1, hrc1, hbk1, hstk1, hge1, hlt1, hfnrc1, hag1⟩ := hm0
    obtain ⟨m1, rfl, hm1⟩ := safeHaltsIn_step_pred hn hs0 hA0
    have hrun1 := runSafeSlow_next_eq ⟨m1 + 1, hn⟩ ⟨m1, hm1⟩ hA0
    have hmsz1 : mem1.size = mem.size := by
      have h := stepBank_mem_size P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0
      rw [hstep0] at h; exact h
    have hs1 := VM.SafeHalts.safeStep ⟨m1, hm1⟩
    have hcr1' : isCallOrRet (P.code[s1.pc.toNat]'hs1.hpc) = false := by
      have : P.code[s1.pc.toNat]'hs1.hpc = P.code[((pcByte >>> 3) + 1).toNat]'hc1.hpc := by
        congr 1; exact congrArg USize.toNat hpc1.symm
      rw [this]; exact hcr1
    obtain ⟨hc1', hm1'⟩ := stepBank_preserves_live_nonCallRet
      (c := ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩) hg hs1 hpc1 hmem1 hrc1 hbk1 hstk1
      hidx hge1 hlt1 hfnrc1 hag1 hcr1'
    have hstep1' : stepBank P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1' =
        .next ((pcByte >>> 3) + 2) hi2 mem2 bank := hstep1
    rw [hstep1'] at hm1'
    cases hA1 : VM.stepSafe P s1 hs1 with
    | done _ _ => rw [hA1] at hm1'; exact False.elim hm1'
    | next s2 =>
      rw [hA1] at hm1'
      obtain ⟨hpc2, hmem2, hrc2, hbk2, hstk2, hge2, hlt2, hfnrc2, hag2⟩ := hm1'
      obtain ⟨m2, rfl, hm2⟩ := safeHaltsIn_step_pred hm1 hs1 hA1
      have hrun2 := runSafeSlow_next_eq ⟨m2 + 1, hm1⟩ ⟨m2, hm2⟩ hA1
      have hmsz2 : mem2.size = mem1.size := by
        have h := stepBank_mem_size P ⟨(pcByte >>> 3) + 1, hi1, mem1, bank⟩ hc1
        rw [hstep1] at h; exact h
      have hs2 := VM.SafeHalts.safeStep ⟨m2, hm2⟩
      have hcr2' : isCallOrRet (P.code[s2.pc.toNat]'hs2.hpc) = false := by
        have : P.code[s2.pc.toNat]'hs2.hpc = P.code[((pcByte >>> 3) + 2).toNat]'hc2.hpc := by
          congr 1; exact congrArg USize.toNat hpc2.symm
        rw [this]; exact hcr2
      obtain ⟨hc2', hm2'⟩ := stepBank_preserves_live_nonCallRet
        (c := ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩) hg hs2 hpc2 hmem2 hrc2 hbk2
        hstk2 hidx hge2 hlt2 hfnrc2 hag2 hcr2'
      have hstep2' : stepBank P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2' =
          .next pcEnd hiFull memEnd bank := hstep2
      rw [hstep2'] at hm2'
      cases hA2 : VM.stepSafe P s2 hs2 with
      | done _ _ => rw [hA2] at hm2'; exact False.elim hm2'
      | next s3 =>
        rw [hA2] at hm2'
        obtain ⟨hpc3, hmem3, hrc3, hbk3, hstk3, hge3, hlt3, hfnrc3, hag3⟩ := hm2'
        obtain ⟨m3, rfl, hm3⟩ := safeHaltsIn_step_pred hm2 hs2 hA2
        have hrun3 := runSafeSlow_next_eq ⟨m3 + 1, hm2⟩ ⟨m3, hm3⟩ hA2
        have hmsz3 : memEnd.size = mem2.size := by
          have h := stepBank_mem_size P ⟨(pcByte >>> 3) + 2, hi2, mem2, bank⟩ hc2
          rw [hstep2] at h; exact h
        have hge0' : (P.fns[idx]'hidx).entry.toNat ≤ (pcByte >>> 3).toNat := by
          dsimp only at hpc0; rw [hpc0]; exact hge0
        have hlt0' : (pcByte >>> 3).toNat < (P.fns[idx]'hidx).entry.toNat +
            (P.fns[idx]'hidx).codeLen.toNat := by dsimp only at hpc0; rw [hpc0]; exact hlt0
        have hge3' : (P.fns[idx]'hidx).entry.toNat ≤ pcEnd.toNat := by rw [hpc3]; exact hge3
        have hlt3' : pcEnd.toNat < (P.fns[idx]'hidx).entry.toNat +
            (P.fns[idx]'hidx).codeLen.toNat := by rw [hpc3]; exact hlt3
        have hpc0lt : (pcByte >>> 3).toNat < P.code.size := hc0.hpc
        have hsd := checkPacked_superDead_dirty hchk hdir hidx
          (k := (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat) (by omega)
          (by omega) hpc0lt hdescW
        have hagSkip : FrameLiveAgree (P.fns[idx]'hidx).numSlots
            (fnLiveRow P idx (s3.pc.toNat - (P.fns[idx]'hidx).entry.toNat)) s3.hi hiSkip := by
          refine hag3.congr_right hsz fun sl hsl hlv h1 h2 => ?_
          have hlv' : liveBitGet ((computeLiveHintsBits P.fns (P.fns[idx]'hidx)
              (extractSlice P.code (P.fns[idx]'hidx))).getD
              (pcEnd.toNat - (P.fns[idx]'hidx).entry.toNat) #[]) sl.toNat = true := by
            rw [← hpc3] at hlv
            rw [hg.fnLiveRow_getD_eq_liveBitGet hidx (by omega) hsl] at hlv
            exact hlv
          exact hagree idx hidx hge0' hlt0' hge3' hlt3' hsd sl hsl hlv' h1 h2 hag3.hiB_lt
        refine ⟨pcEnd, m3, s3, hm3, hpcScale, by omega, ?_,
          hmsz3.trans (hmsz2.trans hmsz1), hrun3.trans (hrun2.trans hrun1)⟩
        unfold PackStateRel
        simp only [hdirB, ↓reduceIte]
        exact ⟨hg, hpc3, hmem3, hrc3, hbk3, hstk3, idx, hidx, hge3, hlt3, hfnrc3, hagSkip⟩

public theorem sb1_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : pcByte.toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) :
    sb1 pp.words pcByte hf hz =
      pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
        have hm := (checkPacked_sound hchk).1
        have hpc : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
        have := checkMeta_words_size hm; omega) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hpc : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hidx : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hpc, ← hpcB]
  change pp.words[(pcByte + 1).toNat]'_ = _
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  unfold superWordsLimit at hz
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : 1 <
      2 ^ System.Platform.numBits))
  have hto : (pcByte + 1).toNat = (pcByte >>> 3).toNat * 8 + 1 := by
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega), hidx]
  congr 1

public theorem sb1_add8_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) (h1lt : (pcByte >>> 3).toNat + 1 < P.code.size) :
    sb1 pp.words (pcByte + 8) hf hz =
      pp.words[((pcByte >>> 3).toNat + 1) * 8 + 1]'(by
        have hm := (checkPacked_sound hchk).1
        have := checkMeta_words_size hm; omega) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm h1lt]; exact h1lt
  have hidx : ((pcByte >>> 3).toNat + 1) * 8 = (pcByte + 8).toNat := by
    rw [ho2, pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm h1lt]
  change pp.words[((pcByte + 8) + 1).toNat]'_ = _
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  unfold superWordsLimit at hz
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : 1 <
      2 ^ System.Platform.numBits))
  have hto : ((pcByte + 8) + 1).toNat = ((pcByte >>> 3).toNat + 1) * 8 + 1 := by
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega), hidx]
  congr 1

public theorem sb1_add16_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 16).toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) (h2lt : (pcByte >>> 3).toNat + 2 < P.code.size) :
    sb1 pp.words (pcByte + 16) hf hz =
      pp.words[((pcByte >>> 3).toNat + 2) * 8 + 1]'(by
        have hm := (checkPacked_sound hchk).1
        have := checkMeta_words_size hm; omega) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  have hpc2 : ((pcByte >>> 3) + 2).toNat < P.code.size := by
    rw [pack_pc_add2_toNat hm h2lt]; exact h2lt
  have hidx : ((pcByte >>> 3).toNat + 2) * 8 = (pcByte + 16).toNat := by
    rw [ho3, pack_pc_mul8_toNat hm hpc2, pack_pc_add2_toNat hm h2lt]
  change pp.words[((pcByte + 16) + 1).toNat]'_ = _
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  unfold superWordsLimit at hz
  have h1 : (1 : USize).toNat = 1 := by
    change 1 % USize.size = 1
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : 1 <
      2 ^ System.Platform.numBits))
  have hto : ((pcByte + 16) + 1).toNat = ((pcByte >>> 3).toNat + 2) * 8 + 1 := by
    rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega), hidx]
  congr 1

public theorem pb0_eq_words_get {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : pcByte.toNat + 8 ≤ pp.words.size} :
    pb0 pp.words hf =
      pp.words[(pcByte >>> 3).toNat * 8]'(by
        have hm := (checkPacked_sound hchk).1
        have hpc : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
        have := checkMeta_words_size hm; omega) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hpc : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
  have hidx : (pcByte >>> 3).toNat * 8 = pcByte.toNat := by
    rw [← pack_pc_mul8_toNat hm hpc, ← hpcB]
  change pp.words[pcByte.toNat]'_ = _
  congr 1; exact hidx.symm

public theorem pimm_ofNat_eq_simm_add8 {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 8).toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) (h1lt : (pcByte >>> 3).toNat + 1 < P.code.size)
    (hoff : (USize.ofNat (((pcByte >>> 3).toNat + 1) * 8)).toNat + 8 ≤ pp.words.size) :
    pimm pp.words (USize.ofNat (((pcByte >>> 3).toNat + 1) * 8)) hoff hz =
      simm pp.words (pcByte + 8) hf hz := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have ho2 : pcByte + (8 : USize) = ((pcByte >>> 3) + (1 : USize)) * 8 := by
    rw [pack_pcByte_add8_u, ← hpcB]
  have hpc1 : ((pcByte >>> 3) + 1).toNat < P.code.size := by
    rw [pack_pc_add1_toNat hm h1lt]; exact h1lt
  have hof : USize.ofNat (((pcByte >>> 3).toNat + 1) * 8) = pcByte + 8 := by
    have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
    have hw := checkMeta_words_size hm
    unfold superWordsLimit at hz
    apply USize.toNat.inj
    rw [ho2, pack_pc_mul8_toNat hm hpc1, pack_pc_add1_toNat hm h1lt]
    change (((pcByte >>> 3).toNat + 1) * 8) % USize.size = ((pcByte >>> 3).toNat + 1) * 8
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : ((pcByte >>> 3).toNat +
      1) * 8 < 2 ^ System.Platform.numBits))
  exact simm_off_eq hof hoff hf hz

public theorem pimm_ofNat_eq_simm_add16 {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp =
  true)
    {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank) {hf : (pcByte + 16).toNat + 8 ≤ pp.words.size}
    (hz : pp.words.size < superWordsLimit) (h2lt : (pcByte >>> 3).toNat + 2 < P.code.size)
    (hoff : (USize.ofNat (((pcByte >>> 3).toNat + 2) * 8)).toNat + 8 ≤ pp.words.size) :
    pimm pp.words (USize.ofNat (((pcByte >>> 3).toNat + 2) * 8)) hoff hz =
      simm pp.words (pcByte + 16) hf hz := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have ho3 : pcByte + (16 : USize) = ((pcByte >>> 3) + (2 : USize)) * 8 := by
    rw [pack_pcByte_add16_u, ← hpcB]
  have hpc2 : ((pcByte >>> 3) + 2).toNat < P.code.size := by
    rw [pack_pc_add2_toNat hm h2lt]; exact h2lt
  have hof : USize.ofNat (((pcByte >>> 3).toNat + 2) * 8) = pcByte + 16 := by
    have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
    have hw := checkMeta_words_size hm
    unfold superWordsLimit at hz
    apply USize.toNat.inj
    rw [ho3, pack_pc_mul8_toNat hm hpc2, pack_pc_add2_toNat hm h2lt]
    change (((pcByte >>> 3).toNat + 2) * 8) % USize.size = ((pcByte >>> 3).toNat + 2) * 8
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : ((pcByte >>> 3).toNat +
      2) * 8 < 2 ^ System.Platform.numBits))
  exact simm_off_eq hof hoff hf hz

public theorem pc_add2_toNat_of_lt {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat < P.code.size) : (pc + 2).toNat = pc.toNat + 2 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h2 : (2 : USize).toNat = 2 := by
    change 2 % USize.size = 2
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : 2 <
      2 ^ System.Platform.numBits))
  rw [USize.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]

public theorem pc_add3_toNat_of_lt {P : Prog} {pp : PackedProg} (hm : checkMeta P pp = true)
    {pc : USize} (h : pc.toNat < P.code.size) : (pc + 3).toNat = pc.toNat + 3 := by
  have hc := checkMeta_code_lt hm
  unfold packCodeLimit at hc
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have h3 : (3 : USize).toNat = 3 := by
    change 3 % USize.size = 3
    exact Nat.mod_eq_of_lt (by simpa [USize.size] using (by omega : 3 <
      2 ^ System.Platform.numBits))
  rw [USize.toNat_add, h3, Nat.mod_eq_of_lt (by omega)]

public theorem slot_toNat_u8 (b : UInt8) : b.toUInt16.toNat = b.toNat :=
  UInt8.toNat_toUInt16 b

public theorem u16_eq_of_u8_eq {a b : UInt8} (h : a = b) : a.toUInt16 = b.toUInt16 :=
  congrArg UInt8.toUInt16 h

public theorem if_lt_eq {a a' b b' : UInt64} {t f : USize} (ha : a = a') (hb : b = b') :
    (if a < b then t else f) = (if a' < b' then t else f) := by
  subst ha; subst hb; rfl

public theorem if_le_eq {a a' b b' : UInt64} {t f : USize} (ha : a = a') (hb : b = b') :
    (if a ≤ b then t else f) = (if a' ≤ b' then t else f) := by
  subst ha; subst hb; rfl

public theorem if_beq_eq {a a' b : UInt64} {t f : USize} (ha : a = a') :
    (if (a == b) = true then t else f) = (if (a' == b) = true then t else f) := by
  subst ha; rfl

public theorem if_bne_eq {a a' b : UInt64} {t f : USize} (ha : a = a') :
    (if (a != b) = true then t else f) = (if (a' != b) = true then t else f) := by
  subst ha; rfl

public theorem frame_get_cset2_eq {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 s : Slot} {v0 v1 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1}
    {hs : Frame.SlotOk (cset2 hi hhi d0 d1 v0 v1 hd0 hd1) s}
    {hhi' : (cset2 hi hhi d0 d1 v0 v1 hd0 hd1).size < USize.size} :
    Frame.get (cset2 hi hhi d0 d1 v0 v1 hd0 hd1) s hs hhi' =
      if s = d1 then v1
      else if s = d0 then v0
      else Frame.get hi s (chain_slotOk_of_eq cset2_size hs) hhi := by
  unfold cset2 at hs hhi' ⊢; dsimp only at hs hhi' ⊢
  by_cases h1 : s = d1
  · simp only [h1, ↓reduceIte]; exact frame_get_set_same' rfl
  · simp only [h1, ↓reduceIte]
    have hs1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) s := chain_slotOk_set hs
    rw [frame_get_set_other' (Ne.symm h1) hs1]
    by_cases h0 : s = d0
    · simp only [h0, ↓reduceIte]; exact frame_get_set_same' rfl
    · simp only [h0, ↓reduceIte]
      exact frame_get_set_other' (Ne.symm h0) (chain_slotOk_set hs1)

public theorem frame_get_cset3_eq {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 d2 s : Slot} {v0 v1 v2 : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd1 : Frame.SlotOk hi d1} {hd2 : Frame.SlotOk hi d2}
    {hs : Frame.SlotOk (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2) s}
    {hhi' : (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2).size < USize.size} :
    Frame.get (cset3 hi hhi d0 d1 d2 v0 v1 v2 hd0 hd1 hd2) s hs hhi' =
      if s = d2 then v2
      else if s = d1 then v1
      else if s = d0 then v0
      else Frame.get hi s (chain_slotOk_of_eq cset3_size hs) hhi := by
  unfold cset3 at hs hhi' ⊢; dsimp only at hs hhi' ⊢
  by_cases h2 : s = d2
  · simp only [h2, ↓reduceIte]; exact frame_get_set_same' rfl
  · simp only [h2, ↓reduceIte]
    have hs2 : Frame.SlotOk (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1
        (chain_slotOk_of_eq (Frame.set_size hi d0 v0 hd0 hhi).symm hd1)
        (chain_lt_of_eq (Frame.set_size hi d0 v0 hd0 hhi) hhi)) s :=
      chain_slotOk_set hs
    rw [frame_get_set_other' (Ne.symm h2) hs2]
    by_cases h1 : s = d1
    · simp only [h1, ↓reduceIte]; exact frame_get_set_same' rfl
    · simp only [h1, ↓reduceIte]
      have hs1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) s := chain_slotOk_set hs2
      rw [frame_get_set_other' (Ne.symm h1) hs1]
      by_cases h0 : s = d0
      · simp only [h0, ↓reduceIte]; exact frame_get_set_same' rfl
      · simp only [h0, ↓reduceIte]
        exact frame_get_set_other' (Ne.symm h0) (chain_slotOk_set hs1)

public theorem frame_set_congr {hi1 hi2 : ByteArray} {d : Slot} {v1 v2 : UInt64}
    {hd1 : Frame.SlotOk hi1 d} {hd2 : Frame.SlotOk hi2 d}
    {hz1 : hi1.size < USize.size} {hz2 : hi2.size < USize.size}
    (hhi : hi1 = hi2) (hv : v1 = v2) :
    Frame.set hi1 d v1 hd1 hz1 = Frame.set hi2 d v2 hd2 hz2 := by
  subst hhi; subst hv; rfl

public theorem cset2_congr {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 : Slot} {v0 v0' v1 v1' : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd0' : Frame.SlotOk hi d0}
    {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1} {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size}
    (h0 : v0 = v0') (h1 : v1 = v1') :
    Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1 =
      cset2 hi hhi d0 d1 v0' v1' hd0' hd1' := by
  subst h0; subst h1; rfl

public theorem cset3_congr {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 d2 : Slot} {v0 v0' v1 v1' v2 v2' : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd0' : Frame.SlotOk hi d0}
    {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1} {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size}
    {hd2 : Frame.SlotOk (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2}
    {hd2' : Frame.SlotOk hi d2}
    {hhi2 : (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1).size < USize.size}
    (h0 : v0 = v0') (h1 : v1 = v1') (h2 : v2 = v2') :
    Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2 hhi2 =
      cset3 hi hhi d0 d1 d2 v0' v1' v2' hd0' hd1' hd2' := by
  subst h0; subst h1; subst h2; rfl

public theorem cset4_congr {hi : ByteArray} {hhi : hi.size < USize.size}
    {d0 d1 d2 d3 : Slot} {v0 v0' v1 v1' v2 v2' v3 v3' : UInt64}
    {hd0 : Frame.SlotOk hi d0} {hd0' : Frame.SlotOk hi d0}
    {hd1 : Frame.SlotOk (Frame.set hi d0 v0 hd0 hhi) d1} {hd1' : Frame.SlotOk hi d1}
    {hhi1 : (Frame.set hi d0 v0 hd0 hhi).size < USize.size}
    {hd2 : Frame.SlotOk (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2}
    {hd2' : Frame.SlotOk hi d2}
    {hhi2 : (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1).size < USize.size}
    {hd3 : Frame.SlotOk (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2
      hhi2) d3}
    {hd3' : Frame.SlotOk hi d3}
    {hhi3 : (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2
      hhi2).size < USize.size}
    (h0 : v0 = v0') (h1 : v1 = v1') (h2 : v2 = v2') (h3 : v3 = v3') :
    Frame.set (Frame.set (Frame.set (Frame.set hi d0 v0 hd0 hhi) d1 v1 hd1 hhi1) d2 v2 hd2 hhi2) d3
      v3 hd3 hhi3 =
      cset4 hi hhi d0 d1 d2 d3 v0' v1' v2' v3' hd0' hd1' hd2' hd3' := by
  subst h0; subst h1; subst h2; subst h3; rfl

public theorem cld1_congr {mem : ByteArray} {a b : UInt64} (h : a = b)
    {ha : a.toUSize.toNat < mem.size} {hb : b.toUSize.toNat < mem.size} :
    ld1 mem a.toUSize ha = ld1 mem b.toUSize hb := by
  subst h; rfl

public theorem cld4_congr {mem : ByteArray} {a b : UInt64} (h : a = b)
    {ha : a.toUSize.toNat + 3 < mem.size} {hb : b.toUSize.toNat + 3 < mem.size}
    {hmem : mem.size < USize.size} :
    ld4 mem a.toUSize ha hmem = ld4 mem b.toUSize hb hmem := by
  subst h; rfl

public theorem cld8_congr {mem : ByteArray} {a b : UInt64} (h : a = b)
    {ha : a.toUSize.toNat + 7 < mem.size} {hb : b.toUSize.toNat + 7 < mem.size}
    {hmem : mem.size < USize.size} :
    ld8 mem a.toUSize ha hmem = ld8 mem b.toUSize hb hmem := by
  subst h; rfl

public theorem cst1_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 = v2)
    {h1 : a1.toUSize.toNat < mem.size} {h2 : a2.toUSize.toNat < mem.size} :
    st1 mem a1.toUSize v1 h1 = st1 mem a2.toUSize v2 h2 := by
  subst ha; subst hv; rfl

public theorem cst4_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 = v2)
    {h1 : a1.toUSize.toNat + 3 < mem.size} {h2 : a2.toUSize.toNat + 3 < mem.size}
    {hmem : mem.size < USize.size} :
    st4 mem a1.toUSize v1 h1 hmem = st4 mem a2.toUSize v2 h2 hmem := by
  subst ha; subst hv; rfl

public theorem cst8_congr {mem : ByteArray} {a1 a2 v1 v2 : UInt64} (ha : a1 = a2) (hv : v1 = v2)
    {h1 : a1.toUSize.toNat + 7 < mem.size} {h2 : a2.toUSize.toNat + 7 < mem.size}
    {hmem : mem.size < USize.size} :
    st8 mem a1.toUSize v1 h1 hmem = st8 mem a2.toUSize v2 h2 hmem := by
  subst ha; subst hv; rfl

public theorem packedStepRel_congr_next {P : Prog} {c : BankCfg} {pc1 pc2 : USize}
    {hi1 hi2 mem1 mem2 : ByteArray} {bank : CallBank}
    (hpc : pc1 = pc2) (hhi : hi1 = hi2) (hmem : mem1 = mem2)
    (h : PackedStepRel P c (.next pc1 hi1 mem1 bank)) :
    PackedStepRel P c (.next pc2 hi2 mem2 bank) := by
  subst hpc; subst hhi; subst hmem; exact h

public theorem stepBank_congr_next {P : Prog} {c : BankCfg} {hc : BankSafe P c}
    {pc1 pc2 : USize} {hi1 hi2 mem1 mem2 : ByteArray} {bank : CallBank}
    (hpc : pc1 = pc2) (hhi : hi1 = hi2) (hmem : mem1 = mem2)
    (h : stepBank P c hc = .next pc1 hi1 mem1 bank) :
    stepBank P c hc = .next pc2 hi2 mem2 bank := by
  subst hpc; subst hhi; subst hmem; exact h

/-! ## 4. Soundness of All `K=32` Specialized Superinstruction Executors -/

local macro "cok" h:term : tactic =>
  `(tactic| (have h_ := $h; dsimp only [VM.InstrSafe, decodeBaseWord, Frame.SlotOk] at h_ ⊢;
             (try rw [Frame.set_size] at h_); (try rw [Frame.set_size] at h_); exact h_))

/-- Soundness of `execSup5` (`op=5`: `shlI64 + addM64`, `pairD1EqS3NeS2`). -/
public theorem execSup5_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .shlI64 .addM64 .pairD1EqS3NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 5) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup5 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 <<< (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hInv.h1.1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.1
  have hv2Eq :
      Frame.get _ (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
      Frame.get _ (ss3 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
          hInv.props.1 <<< (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) :=
    chain_bin_congr (· + ·)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.2) ha2Ok)
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm))
  dsimp only [execSup5, PackStepOutSpec]
  refine of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB]) ?_
  exact packedStepRel_congr_next rfl (cset2_congr rfl hv2Eq) rfl hrel

/-- Soundness of `execSup7` (`op=7`: `shlI64 + addM64 + ld4`, `triShlAddLd`). -/
public theorem execSup7_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld4 .triShlAddLd)
    (hOp : pb0 w hInv.props.2.2.2.1 = 7) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup7 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 <<< (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 (ss1 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi1 (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
       Frame.get hi1 (ss3 w (pcByte +
         8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1)
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_ld4 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨_, _, _, _, _, _, _, _, hrel⟩ :=
    triple_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have ha2Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) :=
    by cok hs2.2.1
  have hv2Eq :
      Frame.get hi1 (ss2 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
      Frame.get hi1 (ss3 w (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
          hInv.props.1 <<< (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) :=
    chain_bin_congr (· + ·)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) ha2Ok)
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm))
  have ha3Eq : Frame.get hi2 (ss2 w (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3.2.1) hhi2 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
          hInv.props.1 <<< (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) :=
    frame_get_set2_same_add (hd2 := aux_ok hs2.1) (chain_u8_toUInt16_eq hch.2.symm)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  dsimp only [execSup7, PackStepOutSpec]
  refine of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB]) ?_
  exact packedStepRel_congr_next rfl
    (cset3_congr rfl hv2Eq (cld4_congr ha3Eq)) rfl hrel

public theorem superDeadAt_skip1_not2_clean {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc : Nat}
    (hs1 : desc.skipDead = 1) (hn2 : desc.op ≠ 2)
    (hsd : superDeadAt desc words codeSize hw hlt pc 0 none = true) : False := by
  unfold superDeadAt at hsd
  have hn0 : (desc.skipDead == 0) = false := by rw [hs1]; rfl
  have h1 : (desc.skipDead == 1) = true := by rw [hs1]; rfl
  have hne2 : (desc.op == 2) = false := beq_false_of_ne hn2
  simp only [hn0, Bool.false_eq_true, ↓reduceIte, h1, hne2] at hsd
  split at hsd <;> cases hsd

public theorem superDeadAt_skip3_not33_clean {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc : Nat}
    (hs3 : desc.skipDead = 3) (hn33 : desc.op ≠ 33)
    (hsd : superDeadAt desc words codeSize hw hlt pc 0 none = true) : False := by
  unfold superDeadAt at hsd
  have hn0 : (desc.skipDead == 0) = false := by rw [hs3]; rfl
  have hn1 : (desc.skipDead == 1) = false := by rw [hs3]; rfl
  have h3 : (desc.skipDead == 3) = true := by rw [hs3]; rfl
  have hne33 : (desc.op == 33) = false := beq_false_of_ne hn33
  simp only [hn0, hn1, Bool.false_eq_true, ↓reduceIte, h3, hne33, Bool.false_and] at hsd
  split at hsd
  · split at hsd <;> cases hsd
  · cases hsd

private theorem superDeadAt_op2_clean {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc : Nat}
    (hsd : superDeadAt ⟨2, .triple .shlI64 .addM64 .ld8, .triShlAddLd, 1⟩
      words codeSize hw hlt pc 0 none = true) :
    ∃ h2 : pc + 2 < codeSize,
      words[pc * 8 + 1]'(by omega) = words[(pc + 1) * 8 + 1]'(by omega) ∨
      words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((1 : UInt8) == 0) = false := rfl
  have h1 : ((1 : UInt8) == 1) = true := rfl
  have h2 : ((2 : UInt8) == 2) = true := rfl
  simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · next hL =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hov
      exact ⟨h2lt, hov⟩
    · cases hsd
  · cases hsd

private theorem superDeadAt_op2_dirty {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨2, .triple .shlI64 .addM64 .ld8, .triShlAddLd, 1⟩
      words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ h2 : pc + 2 < codeSize,
      words[pc * 8 + 1]'(by omega) = words[(pc + 1) * 8 + 1]'(by omega) ∨
      words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
      (entry ≤ pc ∧
        liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat =
          false) := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((1 : UInt8) == 0) = false := rfl
  have h1 : ((1 : UInt8) == 1) = true := rfl
  have h2 : ((2 : UInt8) == 2) = true := rfl
  have hn23 : ((2 : UInt8) == 23 || (2 : UInt8) == 56) = false := rfl
  simp only [h0, h1, h2, hn23, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · next hL =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov =>
      simp only [Bool.or_eq_true, beq_iff_eq] at hov
      exact ⟨h2lt, hov.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · split at hsd
      · next hge =>
        simp only [Bool.not_eq_true'] at hsd
        exact ⟨h2lt, Or.inr (Or.inr ⟨hge, hsd⟩)⟩
      · cases hsd
  · cases hsd

public theorem superDeadAt_skip1_br_dirty {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hs1 : desc.skipDead = 1) (hL : desc.shape.len = 2)
    (hn2 : desc.op ≠ 2) (hbr : (desc.op == 23 || desc.op == 56) = true)
    (hsd : superDeadAt desc words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ (h1lt : pc + 1 < codeSize) (_ : entry ≤ pc),
      let offLast := USize.ofNat ((pc + 1) * 8)
      let hoffLast : offLast.toNat + 8 ≤ words.size := pack_ofNat_mul8_le (by omega) hlt
      let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
      liveBitGet (liveBits.getD (pc - entry + 2) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      entry ≤ tgt ∧
      liveBitGet (liveBits.getD (tgt - entry) #[]) (words[pc * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd
  have h0 : (desc.skipDead == 0) = false := by rw [hs1]; rfl
  have h1 : (desc.skipDead == 1) = true := by rw [hs1]; rfl
  have hne2 : (desc.op == 2) = false := beq_false_of_ne hn2
  simp only [h0, h1, hne2, hbr, hL, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    split at hsd
    · next hge =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsd
      exact ⟨by omega, hge, hsd.1.1, hsd.1.2, hsd.2⟩
    · cases hsd
  · cases hsd

public theorem superDeadAt_op40_dirty {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨40, .triple .addM64 .movI32 .st1, .triAddMovSt1, 1⟩
      words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc),
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((1 : UInt8) == 0) = false := rfl
  have h1 : ((1 : UInt8) == 1) = true := rfl
  have hn2 : ((40 : UInt8) == 2) = false := rfl
  have hn23 : ((40 : UInt8) == 23 || (40 : UInt8) == 56) = false := rfl
  simp only [h0, h1, hn2, hn23, Bool.false_eq_true, ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    split at hsd
    · next hge =>
      simp only [Bool.not_eq_true'] at hsd
      exact ⟨by omega, hge, hsd⟩
    · cases hsd
  · cases hsd

public theorem superDeadAt_op33_clean {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit} {pc : Nat}
    (hsd : superDeadAt ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd, 3⟩
      words codeSize hw hlt pc 0 none = true) :
    ∃ h2 : pc + 2 < codeSize,
      words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∧
      words[(pc + 1) * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((3 : UInt8) == 0) = false := rfl
  have h1 : ((3 : UInt8) == 1) = false := rfl
  have h3 : ((3 : UInt8) == 3) = true := rfl
  have h33 : ((33 : UInt8) == 33) = true := rfl
  simp only [h0, h1, h3, h33, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hov
      exact ⟨h2lt, hov⟩
    · cases hsd
  · cases hsd

public theorem superDeadAt_op33_dirty {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨33, .triple .addI32 .shlI64 .addM64, .triAddI32ShlAdd, 3⟩
      words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ h2 : pc + 2 < codeSize,
      (words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∧
       words[(pc + 1) * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega)) ∨
      (entry ≤ pc ∧
        (words[pc * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
          liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat =
            false) ∧
        (words[(pc + 1) * 8 + 1]'(by omega) = words[(pc + 2) * 8 + 1]'(by omega) ∨
          liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[(pc + 1) * 8 +
            1]'(by omega)).toNat = false)) := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((3 : UInt8) == 0) = false := rfl
  have h1 : ((3 : UInt8) == 1) = false := rfl
  have h3 : ((3 : UInt8) == 3) = true := rfl
  have h33 : ((33 : UInt8) == 33) = true := rfl
  have hn71 : ((33 : UInt8) == 71) = false := rfl
  simp only [h0, h1, h3, h33, hn71, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hov =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hov
      exact ⟨h2lt, Or.inl hov⟩
    · split at hsd
      · next hge =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsd
        exact ⟨h2lt, Or.inr ⟨hge, hsd.1, hsd.2⟩⟩
      · cases hsd
  · cases hsd

public theorem superDeadAt_skip3_ft_dirty {desc : SuperDesc} {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hs3 : desc.skipDead = 3) (hL : desc.shape.len = 3)
    (hn33 : desc.op ≠ 33) (hn71 : desc.op ≠ 71)
    (hsd : superDeadAt desc words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc),
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd
  have h0 : (desc.skipDead == 0) = false := by rw [hs3]; rfl
  have h1 : (desc.skipDead == 1) = false := by rw [hs3]; rfl
  have h3 : (desc.skipDead == 3) = true := by rw [hs3]; rfl
  have hne33 : (desc.op == 33) = false := beq_false_of_ne hn33
  have hne71 : (desc.op == 71) = false := beq_false_of_ne hn71
  simp only [h0, h1, h3, hne33, hne71, hL, Bool.false_eq_true, Bool.false_and, Bool.false_or,
    ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hge =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsd
      exact ⟨h2lt, hge, hsd.1, hsd.2⟩
    · cases hsd
  · cases hsd

public theorem superDeadAt_op71_dirty {words : ByteArray} {codeSize : Nat}
    {hw : words.size = codeSize * 8} {hlt : words.size < packWordsLimit}
    {pc entry : Nat} {liveBits : Array (Array UInt64)}
    (hsd : superDeadAt ⟨71, .triple .shlI32 .ld1x .jeqI8, .triOpLd1xBr, 3⟩
      words codeSize hw hlt pc entry (some liveBits) = true) :
    ∃ (h2lt : pc + 2 < codeSize) (_ : entry ≤ pc),
      let offLast := USize.ofNat ((pc + 2) * 8)
      let hoffLast : offLast.toNat + 8 ≤ words.size := pack_ofNat_mul8_le (by omega) hlt
      let tgt := (pimm words offLast hoffLast hlt >>> 3).toNat
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (pc - entry + 3) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false ∧
      entry ≤ tgt ∧
      liveBitGet (liveBits.getD (tgt - entry) #[]) (words[pc * 8 + 1]'(by omega)).toNat = false ∧
      liveBitGet (liveBits.getD (tgt - entry) #[]) (words[(pc + 1) * 8 + 1]'(by omega)).toNat =
        false := by
  unfold superDeadAt at hsd
  dsimp only [SuperShape.len] at hsd
  have h0 : ((3 : UInt8) == 0) = false := rfl
  have h1 : ((3 : UInt8) == 1) = false := rfl
  have h3 : ((3 : UInt8) == 3) = true := rfl
  have hne33 : ((71 : UInt8) == 33) = false := rfl
  have h71 : ((71 : UInt8) == 71) = true := rfl
  simp only [h0, h1, h3, hne33, h71, Bool.false_eq_true, Bool.false_and, Bool.false_or,
    ↓reduceIte] at hsd
  split at hsd
  · next hfit =>
    have h2lt : pc + 2 < codeSize := by omega
    simp only [h2lt, ↓reduceDIte] at hsd
    split at hsd
    · next hge =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsd
      exact ⟨h2lt, hge, hsd.1.1.1.1, hsd.1.1.1.2, hsd.1.1.2, hsd.1.2, hsd.2⟩
    · cases hsd
  · cases hsd

/-- Soundness of `execSup2` (`op=2`: `shlI64 + addM64 + ld8`, `triShlAddLd`, `skipDead = 1`). -/
public theorem execSup2_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hdirImpl : pp.dirtyOk = true → bank.dirtyOk = true)
    (hInv : Chain3Inv w pcByte hi mem .shlI64 .addM64 .ld8 .triShlAddLd)
    (hOp : pb0 w hInv.props.2.2.2.1 = 2) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup2 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  subst hw
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainTripleBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_shlI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let hi1 := Frame.set hi (ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 <<< (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_addM64 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  let hi2 := Frame.set hi1 (ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
       Frame.get hi1 (ss3 pp.words (pcByte +
         8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1)
      (aux_ok hs2.1) hhi1
  have hhi2 : hi2.size < USize.size := chain_set_lt
  have hs3 := hInv.h3 hhi1 hInv.props.2.1 haux1 haux2
  have haux3 := aux3_ld8 (hhi := hhi2) (hmem := hInv.props.2.1) hs3
  obtain ⟨hc1, hc2, hcr0, hstep0, hcr1, hstep1, hcr2, hstep2, hrel⟩ :=
    triple_bankSteps hchk rfl hpB hInv hOp (sd := 1) rfl
      hhi1 hInv.props.2.1 hhi2 hInv.props.2.1 haux1 haux2 haux3
  have ha2Ok : Frame.SlotOk hi (ss2 pp.words (pcByte +
    8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by cok hs2.2.1
  have hd2Ok : Frame.SlotOk hi (ss1 pp.words (pcByte +
    8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) := by cok hs2.1
  have hd3Ok : Frame.SlotOk hi (ss1 pp.words (pcByte +
    16) hInv.props.2.2.2.2.2 hInv.props.2.2.1) := by cok hs3.1
  have hv2Eq :
      Frame.get hi1 (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 +
      Frame.get hi1 (ss3 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) (aux_ok hs2.2.2) hhi1 =
      Frame.get hi (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
          hInv.props.1 <<< (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) :=
    chain_bin_congr (· + ·)
      (frame_get_set_other' (chain_u8_toUInt16_ne hch.1.2) ha2Ok)
      (frame_get_set_same' (chain_u8_toUInt16_eq hch.1.1.symm))
  have ha3Eq : Frame.get hi2 (ss2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
      (aux_ok hs3.2.1) hhi2 =
      Frame.get hi (ss2 pp.words (pcByte +
        8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 +
        (Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
          hInv.props.1 <<< (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) :=
    frame_get_set2_same_add (hd2 := aux_ok hs2.1) (chain_u8_toUInt16_eq hch.2.symm)
      (chain_u8_toUInt16_ne hch.1.2) (chain_u8_toUInt16_eq hch.1.1.symm) ha2Ok
  let d1 := ss1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let d2 := ss1 pp.words (pcByte + 8) hInv.props.2.2.2.2.1 hInv.props.2.2.1
  let d3 := ss1 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1
  let v1 :=
    Frame.get hi (ss2 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
    hInv.props.1 <<<
    (sb3 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let v2 :=
    Frame.get hi (ss2 pp.words (pcByte +
    8) hInv.props.2.2.2.2.1 hInv.props.2.2.1) ha2Ok hInv.props.1 + v1
  have haddr3 : v2.toUSize.toNat + 7 < mem.size :=
    chain_addr_eq ha3Eq (hs3.2.2 hhi2 hs3.2.1)
  let v3 := ld8 mem v2.toUSize haddr3 hInv.props.2.1
  have hfullEq : Frame.set hi2 d3
      (ld8 mem (Frame.get hi2 (ss2 pp.words (pcByte + 16) hInv.props.2.2.2.2.2 hInv.props.2.2.1)
        (aux_ok hs3.2.1) hhi2).toUSize (aux_lt (hs3.2.2 hhi2 hs3.2.1)) hInv.props.2.1)
      (aux_ok hs3.1) hhi2 =
      cset3 hi hInv.props.1 d1 d2 d3 v1 v2 v3 hInv.h1.1 hd2Ok hd3Ok :=
    cset3_congr rfl hv2Eq (cld8_congr ha3Eq)
  have hstep2' := stepBank_congr_next rfl hfullEq rfl hstep2
  have hrel' := packedStepRel_congr_next rfl hfullEq rfl hrel
  have hdescW : superDescOfOp? (pp.words[(pcByte >>> 3).toNat * 8]'(by
      have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
      have := checkMeta_words_size hm; omega)) =
      some ⟨2, .triple .shlI64 .addM64 .ld8, .triShlAddLd, 1⟩ := by
    rw [← pb0_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1), hOp]; rfl
  dsimp only [execSup2, PackStepOutSpec]
  cases hdir : pp.dirtyOk with
  | false =>
    have hpc0 : (pcByte >>> 3).toNat < P.code.size := (packHaltsByte_bankSafe hm hpB).hpc
    obtain ⟨h2lt, hov⟩ := superDeadAt_op2_clean (checkPacked_superDead_clean hchk hdir hpc0 hdescW)
    have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
    have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
      hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
    have h3eq := sb1_add16_eq_words_get hchk hpB (hf := hInv.props.2.2.2.2.2) hInv.props.2.2.1 h2lt
    have hEqHi : cset2 hi hInv.props.1 d2 d3 v2 v3 hd2Ok hd3Ok =
        cset3 hi hInv.props.1 d1 d2 d3 v1 v2 v3 hInv.h1.1 hd2Ok hd3Ok := by
      rcases hov with h12 | h13
      · exact (cset3_eq_cset2_of_eq12 (u16_eq_of_u8_eq (h1eq.trans (h12.trans h2eq.symm)))).symm
      · exact (cset3_eq_cset2_of_eq13 (u16_eq_of_u8_eq (h1eq.trans (h13.trans h3eq.symm)))).symm
    refine of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add24_u, ← hpcB]) ?_
    exact packedStepRel_congr_next rfl hEqHi.symm rfl hrel'
  | true =>
    refine packStepSpec_of_liveSteps3 hchk hdir (hdirImpl hdir) hcr0 hstep0 hcr1 hstep1 hcr2 hstep2'
      (by rw [pack_pcByte_add24_u, ← hpcB]) (by rw [cset2_size, cset3_size]) hdescW
      fun idx hidx hge0 hlt0 hge3 hlt3 hsd sl hsl hlv h1 h2 hz1 => ?_
    rw [frame_get_cset2_eq, frame_get_cset3_eq]
    change (if sl = d3 then v3 else if sl = d2 then v2 else Frame.get hi sl _ _) =
      (if sl = d3 then v3 else if sl = d2 then v2 else if sl = d1 then v1 else Frame.get hi sl _ _)
    by_cases hs3eq : sl = d3
    · simp only [hs3eq, ↓reduceIte]
    · simp only [hs3eq, ↓reduceIte]
      by_cases hs2eq : sl = d2
      · simp only [hs2eq, ↓reduceIte]
      · simp only [hs2eq, ↓reduceIte]
        by_cases hs1eq : sl = d1
        · exfalso
          subst hs1eq
          obtain ⟨h2lt, hov⟩ := superDeadAt_op2_dirty hsd
          have h1eq := sb1_eq_words_get hchk hpB (hf := hInv.props.2.2.2.1) hInv.props.2.2.1
          have h2eq := sb1_add8_eq_words_get hchk hpB (hf :=
            hInv.props.2.2.2.2.1) hInv.props.2.2.1 (by omega)
          have h3eq := sb1_add16_eq_words_get hchk hpB (hf :=
            hInv.props.2.2.2.2.2) hInv.props.2.2.1 h2lt
          rcases hov with h12 | h13 | ⟨_, hdead⟩
          · exact hs2eq (u16_eq_of_u8_eq (h1eq.trans (h12.trans h2eq.symm)))
          · exact hs3eq (u16_eq_of_u8_eq (h1eq.trans (h13.trans h3eq.symm)))
          · have hpc3 : ((pcByte >>> 3) + 3).toNat = (pcByte >>> 3).toNat + 3 :=
              pc_add3_toNat_of_lt hm (packHaltsByte_bankSafe hm hpB).hpc
            have hoff : ((pcByte >>> 3) + 3).toNat - (P.fns[idx]'hidx).entry.toNat =
                (pcByte >>> 3).toNat - (P.fns[idx]'hidx).entry.toNat + 3 := by omega
            have hd1Nat : d1.toNat = (pp.words[(pcByte >>> 3).toNat * 8 + 1]'(by
              have := checkMeta_words_size hm; omega)).toNat := by
              change (sb1 pp.words pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt16.toNat = _
              rw [slot_toNat_u8, h1eq]
            rw [hoff, hd1Nat, hdead] at hlv; cases hlv
        · simp only [hs1eq, ↓reduceIte]

/-! ### Secondary Pairs (`8, 15, 19, 20, 23, 24, 30, 36, 43, 52, 53, 55, 56, 62, 63, 64, 73, 79`) -/

public theorem execSup8_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI32 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 8) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup8 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      ((Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&& 0xffffffff)
      (aux_ok hInv.h1.1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_jmp (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  dsimp only [execSup8, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup19_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 19) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup19 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hInv.h1.1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_jmp (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  dsimp only [execSup19, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup36_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .mov .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 36) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup36 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_mov (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1) (aux_ok hInv.h1.1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_jmp (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  dsimp only [execSup36, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup55_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .jmp .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 55) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup55 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have haux1 := aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
      (aux_ok hInv.h1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_jmp (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  dsimp only [execSup55, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk hal.symm hrel

public theorem execSup43_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .movI32 .movI32 .none)
    (hOp : pb0 w hInv.props.2.2.2.1 = 43) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup43 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have haux1 := aux_movI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  have hhi1 : (Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
      (aux_ok hInv.h1) hInv.props.1).size < USize.size := chain_set_lt
  have haux2 := aux2_movI32 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  dsimp only [execSup43, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl rfl) rfl hrel)

public theorem execSup15_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .jult .pairD1NeS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 15) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup15 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, bne_iff_ne] at hch
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1)
      (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
        hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64)
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_jult (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  have hs21Ok : Frame.SlotOk hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.1
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  have haEq : Frame.get hi1 (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.1) hhi1 =
      Frame.get hi (ss1 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs21Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.1) hs21Ok
  have hbEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok
  have hpcIf := if_lt_eq (t :=
    (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
    (f := (pcByte >>> 3) + 2) haEq hbEq
  have hrel' := packedStepRel_congr_next hpcIf rfl rfl hrel
  dsimp only [execSup15, PackStepOutSpec]
  by_cases hc : Frame.get hi (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs21Ok hInv.props.1 <
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal.symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  · simp only [hc, ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')

public theorem execSup79_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI32 .jult .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 79) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup79 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_addI32 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
      hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&& 0xffffffff
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_jult (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  have haEq : Frame.get hi1 (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
  have hbEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok
  have hpcIf := if_lt_eq (t :=
    (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
    (f := (pcByte >>> 3) + 2) haEq hbEq
  have hrel' := packedStepRel_congr_next hpcIf rfl rfl hrel
  dsimp only [execSup79, PackStepOutSpec]
  by_cases hc : v1 < Frame.get hi (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1
  · have hc' : (Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
    hInv.props.1 +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&& 0xffffffff <
        Frame.get hi (ss2 w (pcByte +
          8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 := hc
    simp only [hc', ↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal.symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  · have hc' : ¬((Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2
    hInv.props.1 +
        (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) &&& 0xffffffff <
        Frame.get hi (ss2 w (pcByte +
          8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1) := hc
    simp only [hc', ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')

public theorem execSup53_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .lshrI .juge .pairD1EqS1NeS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 53) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup53 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hch
  have haux1 := aux_lshrI (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
      hInv.props.1 >>> (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_juge (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have hal := pair_tgt_align hchk hw hpB hInv hOp (sd := 0) rfl rfl haux1
  have hs22Ok : Frame.SlotOk hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) := by
    cok hs2.2
  have haEq : Frame.get hi1 (ss1 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.1.symm)
  have hbEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2) hhi1 =
      Frame.get hi (ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 :=
    frame_get_set_other' (chain_u8_toUInt16_ne hch.2) hs22Ok
  have hpcIf := if_le_eq (t :=
    (simm w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1 >>> 3).toUSize)
    (f := (pcByte >>> 3) + 2) hbEq haEq
  have hrel' := packedStepRel_congr_next hpcIf rfl rfl hrel
  dsimp only [execSup53, PackStepOutSpec]
  by_cases hc : Frame.get hi (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 ≤ v1
  · have hc' : Frame.get hi (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 ≤
        Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2 hInv.props.1 >>>
          (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64 := hc
    simp only [hc', ↓reduceIte]
    exact of_packedStepRel_pcByte hchk hal.symm
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')
  · have hc' : ¬(Frame.get hi (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) hs22Ok hInv.props.1 ≤
        Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) hInv.h1.2 hInv.props.1 >>>
          (sb3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64) := hc
    simp only [hc', ↓reduceIte]
    exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
      (packedStepRel_congr_next (by simp only [hc, ↓reduceIte]) rfl rfl hrel')

public theorem execSup20_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .ld4 .pairD1EqS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 20) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup20 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 := Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
      hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have haEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
  dsimp only [execSup20, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl (cld4_congr haEq)) rfl hrel)

public theorem execSup30_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld4 .pairD1EqS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 30) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup30 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 :=
    Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld4 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have haEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
  dsimp only [execSup30, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl (cld4_congr haEq)) rfl hrel)

public theorem execSup73_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addM64 .ld8 .pairD1EqS2)
    (hOp : pb0 w hInv.props.2.2.2.1 = 73) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup73 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have hch := hInv.hch
  simp only [checkSuperChainPairBytes, beq_iff_eq] at hch
  have haux1 := aux_addM64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let v1 :=
    Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.1)
    hInv.props.1 +
      Frame.get hi (ss3 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2.2)
        hInv.props.1
  let hi1 := Frame.set hi (ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) v1
      (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  have haEq : Frame.get hi1 (ss2 w (pcByte +
    8) hInv.props.2.2.2.2 hInv.props.2.2.1) (aux_ok hs2.2.1) hhi1 = v1 :=
    frame_get_set_same' (chain_u8_toUInt16_eq hch.symm)
  dsimp only [execSup73, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl (cld8_congr haEq)) rfl hrel)

public theorem execSup52_sound {P : Prog} {pp : PackedProg} (hchk : checkPacked P pp = true)
    {w : ByteArray} (hw : w = pp.words) {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpB : PackHaltsByte P pcByte hi mem bank)
    (hInv : Chain2Inv w pcByte hi mem .addI64 .ld8 .pairAny)
    (hOp : pb0 w hInv.props.2.2.2.1 = 52) :
    PackStepOutSpec P w pcByte hi mem bank
      (execSup52 w pcByte hi mem hInv fun pc' hi' mem' => .next pc' hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB := packHaltsByte_pcByte hm hpB
  have haux1 := aux_addI64 (hhi := hInv.props.1) (hmem := hInv.props.2.1) hInv.h1
  have hs2 := hInv.h2 haux1
  let d1 := ss1 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1
  let v1 := Frame.get hi (ss2 w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1) (aux_ok hInv.h1.2)
      hInv.props.1 + (simm w pcByte hInv.props.2.2.2.1 hInv.props.2.2.1).toUInt64
  let hi1 := Frame.set hi d1 v1 (aux_ok hInv.h1.1) hInv.props.1
  have hhi1 : hi1.size < USize.size := chain_set_lt
  have haux2 := aux2_ld8 (hhi := hhi1) (hmem := hInv.props.2.1) hs2
  obtain ⟨_, _, _, _, _, hrel⟩ :=
    pair_bankSteps hchk hw hpB hInv hOp (sd := 0) rfl hhi1 hInv.props.2.1 haux1 haux2
  let a2 := ss2 w (pcByte + 8) hInv.props.2.2.2.2 hInv.props.2.2.1
  have ha2Ok : Frame.SlotOk hi a2 := by cok hs2.2.1
  have haEq : Frame.get hi1 a2 (aux_ok hs2.2.1) hhi1 =
      (if a2 == d1 then v1 else Frame.get hi a2 ha2Ok hInv.props.1) := by
    by_cases heq : a2 = d1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      exact frame_get_set_same' rfl
    · have hb : (a2 == d1) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact frame_get_set_other' (Ne.symm heq) ha2Ok
  dsimp only [execSup52, PackStepOutSpec]
  exact of_packedStepRel_pcByte hchk (by rw [pack_pcByte_add16_u, ← hpcB])
    (packedStepRel_congr_next rfl (cset2_congr rfl (cld8_congr haEq)) rfl hrel)

end LeanQbe.T.FastInterp
